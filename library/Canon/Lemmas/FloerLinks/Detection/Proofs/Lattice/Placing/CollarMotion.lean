/-
Lemmas only: the motion from a model to its shrunk models along which an extended sheet stays one.
-/
import Canon.Lemmas.FloerLinks.Detection.Collar.Band
import Canon.Lemmas.FloerLinks.Detection.Collar.Weighted
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.Extend
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Placing.PushDown
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Placing.SheetMotion
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Shrink

/-!
# From a rounding to its shrunk roundings through the collar

Let the map of an extended sheet be invariant along the field below a level of the smoothed
indicator.  The piece is pushed down along the field below this level, shrunk to a small overlap
and let go again.  All the way it stays in the open region, and where the map is one on its edge
the zero set is transversal to the edge: along the levels at first, then since the map is invariant
along a field that is transversal to every rounding.  At the end it is a model at the small overlap.

## Main definitions

* `FloerLinks.Lattice.spaceValue`, `FloerLinks.Lattice.collarSpaceField`
* `FloerLinks.Lattice.IsPushedShrink`

## Main results

* `FloerLinks.Lattice.exists_collarMotion`
-/

noncomputable section

open Set Function Filter Topology Canon.Sutured Grid.Cubical
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

/-- The smoothed indicator between the sheets, in space. -/
def spaceValue (N : ℕ) (κ : ℝ) (sheets : Set Square) (y : Space) : ℝ :=
  cellValue sheets κ (latticeCoords N y)

/-- The field between the sheets, in space. -/
def collarSpaceField (N : ℕ) (sheets : Set Square) (y : Space) : Space :=
  let W := collarField sheets (latticeCoords N y)
  (N : ℝ)⁻¹ • !₂[W.2.1, W.1, W.2.2]

/-- A map is a member of the family of shrinks followed by a motion against the field: each point
then moves along a curve against the field in the open region. -/
def IsPushedShrink (N : ℕ) (L : Layout) (c₀ : Vertex) (S : ℝ → Space → Space)
    (H : Space → Space) : Prop :=
  ∃ (D : ℝ → Space → Space) (b s : ℝ), b ∈ Ioc (0 : ℝ) 1 ∧ 0 ≤ s ∧ (∀ y, H y = D s (S b y)) ∧
    ContDiff ℝ ∞ (fun p : ℝ × Space => D p.1 p.2) ∧ (∀ y, D 0 y = y) ∧
    ∀ y ∈ openRegion N L.sheets c₀, ∀ t, D t y ∈ openRegion N L.sheets c₀ ∧
      ∃ k : ℝ, 0 ≤ k ∧
        HasDerivAt (fun r => D r y) (-(k • collarSpaceField N L.sheets (D t y))) t

variable {N : ℕ} {κ : ℝ} {L : Layout} {c₀ : Vertex} {P : Piece SphereThree}
  {φ : SphereThree → ℂ} {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} {g : Space → ℂ}

/-- The smoothed indicator in space at the nearest vertex. -/
theorem spaceValue_eq (y : Space) :
    spaceValue N κ L.sheets y = sectorValue N κ L.sheets (vertexNear N y) (octantOf N y) y :=
  rfl

/-- In the open region the smoothed indicator is near a point the one of its sector. -/
theorem eventually_spaceValue_eq (hac : ∀ u, IsAcuteAt L.sheets u) (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    {y : Space} (hy : y ∈ openRegion N L.sheets c₀) : spaceValue N κ L.sheets =ᶠ[𝓝 y]
      sectorValue N κ L.sheets (vertexNear N y) (octantOf N y) := by
  obtain ⟨T, hT⟩ := exists_latticeCoords_eq N
  rw [openRegion_eq hac, ← hT, mem_preimage] at hy
  have hev := eventually_cellValue_eq hac hκ hκ₁ hy (isNear_nearestVertex _) (nearOctant_mem _)
  filter_upwards [T.continuous.continuousAt.eventually hev] with z hz
  simp only [spaceValue, ← hT]
  rw [hz, hT]
  rfl

/-- The smoothed indicator in space is smooth in the open region. -/
theorem contDiffOn_spaceValue (hac : ∀ u, IsAcuteAt L.sheets u) (hκ : 0 < κ) (hκ₁ : κ ≤ 1) :
    ContDiffOn ℝ ∞ (spaceValue N κ L.sheets) (openRegion N L.sheets c₀) := fun y hy =>
  (contDiff_sectorValue.contDiffAt.congr_of_eventuallyEq
    (eventually_spaceValue_eq hac hκ hκ₁ hy)).contDiffWithinAt

/-- The field is smooth in the open region and raises the smoothed indicator of every overlap. -/
theorem contDiffOn_collarSpaceField (hN : 0 < N) (hac : ∀ u, IsAcuteAt L.sheets u) :
    ContDiffOn ℝ ∞ (collarSpaceField N L.sheets) (openRegion N L.sheets c₀) ∧
      ∀ κ', 0 < κ' → κ' ≤ 1 → ∀ y ∈ openRegion N L.sheets c₀, spaceValue N κ' L.sheets y < 1 →
        0 < fderiv ℝ (spaceValue N κ' L.sheets) y (collarSpaceField N L.sheets y) := by
  obtain ⟨T, hT, hTs⟩ := exists_latticeEquiv hN
  have hW : collarSpaceField N L.sheets =
      fun y => T.symm (collarField L.sheets (T y)) := funext fun y => by
    rw [hTs, hT]; rfl
  rw [hW, openRegion_eq hac, ← hT]
  refine ⟨T.symm.contDiff.comp_contDiffOn ((contDiffOn_collarField hac _).comp
    T.contDiff.contDiffOn fun y hy => hy), fun κ' hκ' hκ'₁ y hy h1 => ?_⟩
  have e₁ : fderiv ℝ (spaceValue N κ' L.sheets) y =
      (fderiv ℝ (cellValue L.sheets κ') (T y)).comp (T : Space →L[ℝ] ℝ × ℝ × ℝ) := by
    rw [show spaceValue N κ' L.sheets = cellValue L.sheets κ' ∘ T by rw [hT]; rfl]
    exact T.comp_right_fderiv (f := cellValue L.sheets κ') (x := y)
  rw [e₁]
  simpa using fderiv_cellValue_collarField_pos hac hκ' hκ'₁ hy
    (show cellValue L.sheets κ' (T y) < 1 by rw [hT]; exact h1)

/-- The bands of values inside `(7 / 8, 1)` are compact. -/
theorem isCompact_spaceBand (hN : 0 < N) (hac : ∀ u, IsAcuteAt L.sheets u) (hκ : 0 < κ)
    (hκ₁ : κ ≤ 1) {a c : ℝ} (ha : 7 / 8 < a) (hc : c < 1) :
    IsCompact {y ∈ openRegion N L.sheets c₀ | spaceValue N κ L.sheets y ∈ Icc a c} := by
  obtain ⟨T, hT, -⟩ := exists_latticeEquiv hN
  have hR : ∀ s : Square, s ∉ L.sheets → (s.cubeOn true ∈ {c | SameRegion L.sheets c₀ c} ↔
      s.cubeOn false ∈ {c | SameRegion L.sheets c₀ c}) := fun s hs =>
    ⟨fun ht => Relation.ReflTransGen.tail ht ⟨s, hs, true, rfl, rfl⟩,
      fun hf => Relation.ReflTransGen.tail hf ⟨s, hs, false, rfl, rfl⟩⟩
  have h := T.toHomeomorph.isCompact_preimage.2
    (isCompact_band hac L.squares.finite_toSet hR hκ hκ₁ ha hc)
  refine (congrArg IsCompact (Set.ext fun y => ?_)).mp h
  simp [openRegion_eq hac, spaceValue, ← hT]
  tauto

/-- An octant has no weight at a magnified point exactly when the point is a quarter of the overlap
off its side on some axis. -/
theorem octantWeight_magnify_eq_zero_iff (hκ : 0 < κ) {v : Vertex} {a : Octant}
    {p : ℝ × ℝ × ℝ} : octantWeight v a (magnify κ v p) = 0 ↔
      ∃ q, sideSgn (a.side q) * (pointCoord q p - normalCoord q v) ≤ -(κ / 4) := by
  constructor
  · intro h0
    obtain ⟨q, -, hq⟩ := Finset.prod_eq_zero_iff.1 h0
    refine ⟨q, le_of_not_gt fun hlt => hq.not_gt ?_⟩
    rw [pointCoord_magnify, sideWeight_pos_iff, mul_div_assoc', lt_div_iff₀ hκ]
    linarith
  · rintro ⟨q, hq⟩
    refine Finset.prod_eq_zero (mem_planes q) ?_
    refine le_antisymm (le_of_not_gt fun hlt => hq.not_gt ?_) (sideWeight_nonneg _ _)
    rw [pointCoord_magnify, sideWeight_pos_iff, mul_div_assoc', lt_div_iff₀ hκ] at hlt
    linarith

/-- The value is one exactly when no octant outside the sector has a weight. -/
theorem cellValue_eq_one_iff {sheets : Set Square} {p : ℝ × ℝ × ℝ} :
    cellValue sheets κ p = 1 ↔ ∀ a, ¬SameSector sheets (nearestVertex p) (nearOctant p) a →
      octantWeight (nearestVertex p) a (magnify κ (nearestVertex p) p) = 0 := by
  classical
  rw [cellValue, sectorFun, ← sum_octantWeight (nearestVertex p)
    (magnify κ (nearestVertex p) p), ← Finset.sum_sdiff (Finset.subset_univ
      (sector sheets (nearestVertex p) (nearOctant p))), right_eq_add,
    Finset.sum_eq_zero_iff_of_nonneg fun a _ => octantWeight_nonneg _ _ _]
  simp [mem_sector]

/-- Where the value is one it is one at every smaller overlap. -/
theorem cellValue_eq_one_of_le {sheets : Set Square} {p : ℝ × ℝ × ℝ} {κ' : ℝ} (hκ' : 0 < κ')
    (hle : κ' ≤ κ) (h : cellValue sheets κ p = 1) : cellValue sheets κ' p = 1 := by
  rw [cellValue_eq_one_iff] at h ⊢
  intro a ha
  obtain ⟨q, hq⟩ := (octantWeight_magnify_eq_zero_iff (hκ'.trans_le hle)).1 (h a ha)
  exact (octantWeight_magnify_eq_zero_iff hκ').2 ⟨q, by linarith⟩

/-- Between the sheets the value is one near a point at all small overlaps. -/
theorem eventually_cellValue_eq_one {sheets : Set Square} {R : Set Vertex} {p : ℝ × ℝ × ℝ}
    (hac : ∀ u, IsAcuteAt sheets u) (hp : p ∈ openCells sheets R) :
    ∃ η > 0, ∀ᶠ z in 𝓝 p, ∀ κ', 0 < κ' → κ' ≤ η → cellValue sheets κ' z = 1 := by
  classical
  set v := nearestVertex p
  have hgap : ∀ a, ¬SameSector sheets v (nearOctant p) a →
      ∃ q, sideSgn (a.side q) * (pointCoord q p - normalCoord q v) < 0 := fun a ha => by
    by_contra! hall
    refine ha (sameSector_of_pairwise hac hp.2 (nearOctant_mem p) fun q => ?_)
    have h := abs_le.1 (abs_sub_nearestVertex p q)
    have hs := hall q
    rw [normalCoord_octantCube]
    cases hb : a.side q <;>
      simp only [sideSgn, hb, if_true, Bool.false_eq_true, if_false, one_mul, neg_one_mul,
        Int.cast_sub, Int.cast_one, sub_zero] at hs ⊢
    · exact ⟨by linarith [h.1], by linarith⟩
    · exact ⟨by linarith, by linarith [h.2]⟩
  obtain ⟨η, hη, hη₁, hlt⟩ : ∃ η, 0 < η ∧ η ≤ 1 ∧ ∀ a, ¬SameSector sheets v (nearOctant p) a →
      ∃ q, sideSgn (a.side q) * (pointCoord q p - normalCoord q v) < -(η / 4) := by
    have : ∀ᶠ η in 𝓝 (0 : ℝ), η ≤ 1 ∧ ∀ a, ¬SameSector sheets v (nearOctant p) a →
        ∃ q, sideSgn (a.side q) * (pointCoord q p - normalCoord q v) < -(η / 4) := by
      refine (eventually_le_nhds zero_lt_one).and (Filter.eventually_all.2 fun a => ?_)
      by_cases ha : SameSector sheets v (nearOctant p) a
      · exact Eventually.of_forall fun _ h => absurd ha h
      · obtain ⟨q, hq⟩ := hgap a ha
        filter_upwards [((continuous_id.div_const 4).neg.tendsto' (0 : ℝ) 0 (by simp)).eventually
          (lt_mem_nhds hq)] with η hη _ using ⟨q, hη⟩
    obtain ⟨η, ⟨hη₁, hlt⟩, hpos⟩ :=
      ((this.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and self_mem_nhdsWithin).exists
    exact ⟨η, hpos, hη₁, hlt⟩
  refine ⟨η, hη, ?_⟩
  have hopen : ∀ᶠ z in 𝓝 p, ∀ a, ¬SameSector sheets v (nearOctant p) a →
      ∃ q, sideSgn (a.side q) * (pointCoord q z - normalCoord q v) < -(η / 4) := by
    refine Filter.eventually_all.2 fun a => ?_
    by_cases ha : SameSector sheets v (nearOctant p) a
    · exact Eventually.of_forall fun _ h => absurd ha h
    · obtain ⟨q, hq⟩ := hlt a ha
      filter_upwards [(continuous_const.mul ((contDiff_pointCoord q).continuous.sub
        continuous_const)).continuousAt.eventually_lt continuousAt_const hq] with z hz _
        using ⟨q, hz⟩
  filter_upwards [hopen, (isOpen_openCells sheets R).mem_nhds hp,
    eventually_isNear (isNear_nearestVertex p), eventually_cubesAt_subset p] with z hz hzU hzv
      hsub κ' hκ' hle
  obtain ⟨o, ho⟩ := exists_octantCube_mem hzv
  have hs : SameSector sheets v (nearOctant p) o :=
    sameSector_of_pairwise hac hp.2 (nearOctant_mem p) (hsub ho)
  rw [cellValue_eq hac hκ' (hle.trans hη₁) hzU hzv ho, sectorFun,
    ← sum_octantWeight v (magnify κ' v z)]
  refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
  rw [mem_sector] at ha
  obtain ⟨q, hq⟩ := hz a fun h => ha (hs.symm.trans h)
  exact (octantWeight_magnify_eq_zero_iff hκ').2 ⟨q, by linarith⟩

/-- The piece is the rounded part, its edge the level of the rounding, with the same kernel. -/
theorem readHeight_spaceValue (hN : 0 < N) (hac : ∀ u, IsAcuteAt L.sheets u)
    (h : IsModel N κ L c₀ P e) :
    (∀ y, 0 ≤ readHeight P e y ↔ y ∈ roundedPart N κ L.sheets c₀) ∧
    ∀ y, readHeight P e y = 0 → y ∈ openRegion N L.sheets c₀ ∧
      spaceValue N κ L.sheets y = 15 / 16 ∧
      ∀ w, fderiv ℝ (spaceValue N κ L.sheets) y w = 0 →
        fderiv ℝ (readHeight P e) y w = 0 := by
  have hiff : ∀ y, 0 ≤ readHeight P e y ↔ y ∈ roundedPart N κ L.sheets c₀ := fun y => by
    rw [← toSphereThree_mem_roundedSide_iff hac h.pos h.le_one, ← h.side]
    refine ⟨fun hy => ⟨_, hy, e.apply_symm_apply _⟩, fun ⟨x, hx, hxy⟩ => ?_⟩
    show 0 ≤ P.height _
    rw [← hxy, e.symm_apply_apply]
    exact hx
  refine ⟨hiff, fun y hy => ?_⟩
  have hfr : y ∈ frontier (roundedPart N κ L.sheets c₀) := by
    rw [← toSphereThree_mem_frontier_roundedSide_iff hac h.pos h.le_one, ← h.edge]
    exact ⟨_, hy, e.apply_symm_apply _⟩
  obtain ⟨hy₁, hy₂⟩ := (mem_frontier_roundedPart_iff hN hac h.pos h.le_one).1 hfr
  have hyU : y ∈ openRegion N L.sheets c₀ := roundedPart_subset_openRegion hac h.pos h.le_one hy₁
  refine ⟨hyU, hy₂, fun w hw => ?_⟩
  have hF : DifferentiableAt ℝ (spaceValue N κ L.sheets) y :=
    ((contDiffOn_spaceValue hac h.pos h.le_one).contDiffAt
      ((isOpen_openRegion hac).mem_nhds hyU)).differentiableAt (by simp)
  have hne : fderiv ℝ (spaceValue N κ L.sheets) y ≠ 0 := fun h0 => by
    have := (contDiffOn_collarSpaceField hN hac).2 κ h.pos h.le_one y hyU
      (by rw [spaceValue_eq, hy₂]; norm_num)
    simp [h0] at this
  have hev : ∀ᶠ z in 𝓝 y, 15 / 16 ≤ spaceValue N κ L.sheets z → 0 ≤ readHeight P e z := by
    filter_upwards [eventually_mem_roundedPart_iff hac h.pos h.le_one hy₁,
      eventually_spaceValue_eq hac h.pos h.le_one hyU] with z hz hze hF
    exact (hiff z).2 (hz.1.2 (hze ▸ hF))
  obtain ⟨c, hc⟩ := exists_eq_smul_of_eventually_nonneg (a := 15 / 16) hF.hasFDerivAt
    (contDiff_readHeight.differentiable (by simp) y).hasFDerivAt hy₂ hy hne hev
  simp [hc, hw]

/-- A bijective differential from an inverse. -/
theorem surjective_fderiv_of_leftInverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f h : E → E} (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h)
    (he : ∀ y, h (f y) = y) (y : E) : Surjective (fderiv ℝ f y) := by
  have e₁ := fderiv_comp y (hh.differentiable (by simp) (f y)) (hf.differentiable (by simp) y)
  rw [show h ∘ f = id from funext he, fderiv_id] at e₁
  refine (LinearMap.injective_iff_surjective (f := (fderiv ℝ f y).toLinearMap)).1 fun u w huw => ?_
  have := congrArg (fderiv ℝ h (f y)) (huw : fderiv ℝ f y u = fderiv ℝ f y w)
  simpa [← ContinuousLinearMap.comp_apply, ← e₁] using this

/-- At small overlaps the frontiers of the roundings are below a level above seven eighths. -/
theorem exists_low_overlap (hN : 0 < N) (hac : ∀ u, IsAcuteAt L.sheets u) (hκ : 0 < κ)
    (hκ₁ : κ ≤ 1) {b₀ : ℝ} (hb₀ : 7 / 8 < b₀) :
    ∃ η > 0, η ≤ κ ∧ ∀ κ'', 0 < κ'' → κ'' ≤ η → ∀ z ∈ openRegion N L.sheets c₀,
      spaceValue N κ'' L.sheets z = 15 / 16 → spaceValue N κ L.sheets z < b₀ := by
  classical
  set U := openRegion N L.sheets c₀
  set F := spaceValue N κ L.sheets
  obtain ⟨T, hT, -⟩ := exists_latticeEquiv hN
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ∀ z : Space, ρ < ‖z‖ →
      ∀ lam, spaceValue N lam L.sheets z = 1 := by
    obtain ⟨ρ, -, hρ⟩ := exists_radius L.squares.finite_toSet
    refine ⟨‖(T.symm : ℝ × ℝ × ℝ →L[ℝ] Space)‖ * max ρ 0, fun z hz lam => ?_⟩
    have : ρ < ‖T z‖ := by
      by_contra! hn
      refine hz.not_ge ?_
      calc ‖z‖ = ‖(T.symm : ℝ × ℝ × ℝ →L[ℝ] Space) (T z)‖ := by simp
        _ ≤ ‖(T.symm : ℝ × ℝ × ℝ →L[ℝ] Space)‖ * ‖T z‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ _ := by gcongr; exact hn.trans (le_max_left _ _)
    simpa [spaceValue, ← hT, Layout.sheets] using (far_from_sheets (κ := lam) (hρ (T z) this)).2
  have hK₀ : IsCompact ({y ∈ U | F y ∈ Icc b₀ (15 / 16)} ∪
      roundedPart N κ L.sheets c₀ ∩ Metric.closedBall 0 ρ) :=
    (isCompact_spaceBand hN hac hκ hκ₁ hb₀ (by norm_num)).union
      ((isCompact_closedBall _ _).inter_left (isClosed_roundedPart hac hκ hκ₁))
  have hKU : {y ∈ U | F y ∈ Icc b₀ (15 / 16)} ∪
      roundedPart N κ L.sheets c₀ ∩ Metric.closedBall 0 ρ ⊆ U :=
    union_subset (fun y hy => hy.1)
      fun y hy => roundedPart_subset_openRegion hac hκ hκ₁ hy.1
  obtain ⟨η, hη, hηK⟩ : ∃ η > 0, ∀ z ∈ {y ∈ U | F y ∈ Icc b₀ (15 / 16)} ∪
      roundedPart N κ L.sheets c₀ ∩ Metric.closedBall 0 ρ,
      ∀ κ'', 0 < κ'' → κ'' ≤ η → spaceValue N κ'' L.sheets z = 1 := by
    have hloc : ∀ p ∈ U, ∃ η > 0, ∀ᶠ z in 𝓝 p, ∀ κ'', 0 < κ'' → κ'' ≤ η →
        spaceValue N κ'' L.sheets z = 1 := fun p hp => by
      rw [show p ∈ U ↔ T p ∈ openCells L.sheets {c | SameRegion L.sheets c₀ c} by
        simp [U, openRegion_eq hac, hT]] at hp
      obtain ⟨η, hη, hev⟩ := eventually_cellValue_eq_one hac hp
      refine ⟨η, hη, (T.continuous.continuousAt.eventually hev).mono fun z hz κ'' h₁ h₂ => ?_⟩
      rw [spaceValue, ← hT]
      exact hz κ'' h₁ h₂
    choose! ηp hηp hev using hloc
    obtain ⟨t, ht, hcov⟩ := hK₀.elim_nhds_subcover
      (fun p => {z | ∀ κ'', 0 < κ'' → κ'' ≤ ηp p → spaceValue N κ'' L.sheets z = 1})
      fun p hp => hev p (hKU hp)
    rcases t.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, fun z hz => absurd (hcov hz) (by simp)⟩
    refine ⟨t.inf' hne ηp, (Finset.lt_inf'_iff _).2 fun p hp => hηp p (hKU (ht p hp)),
      fun z hz κ'' h₁ h₂ => ?_⟩
    obtain ⟨p, hp, hpz⟩ := mem_iUnion₂.1 (hcov hz)
    exact hpz κ'' h₁ (h₂.trans (Finset.inf'_le _ hp))
  refine ⟨min η κ, lt_min hη hκ, min_le_right _ _, fun κ'' h₁ h₂ z hzU hz => ?_⟩
  by_contra! hge
  have hne : spaceValue N κ'' L.sheets z ≠ 1 := by rw [hz]; norm_num
  refine hne (hηK z ?_ κ'' h₁ (h₂.trans (min_le_left _ _)))
  rcases le_or_gt (F z) (15 / 16) with hF | hF
  · exact .inl ⟨hzU, hge, hF⟩
  · refine .inr ⟨⟨?_, hF.le⟩, ?_⟩
    · obtain ⟨T', hT'⟩ := exists_latticeCoords_eq N
      rw [show z ∈ U ↔ latticeCoords N z ∈ openCells L.sheets {c | SameRegion L.sheets c₀ c} by
        simp [U, openRegion_eq hac]] at hzU
      exact hzU.1 (mem_closedCube_cubeOf _ z)
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact le_of_not_gt fun hlt => hne (hρ z hlt κ'')

/-- A map that moves levels to lower levels in their order keeps the zero set transversal to the
level it starts from. -/
theorem exists_transverse_level (hN : 0 < N) (hac : ∀ u, IsAcuteAt L.sheets u)
    (h : IsExtendedSheet N κ L c₀ P φ e g) {y : Space}
    (hyU : y ∈ openRegion N L.sheets c₀) (hyv : spaceValue N κ L.sheets y = 15 / 16)
    {E : Space → Space} (hE : ContDiff ℝ ∞ E) (hsurj : ∀ x, Surjective (fderiv ℝ E x))
    (hmaps : ∀ x ∈ openRegion N L.sheets c₀, E x ∈ openRegion N L.sheets c₀)
    (hle : ∀ x ∈ openRegion N L.sheets c₀,
      spaceValue N κ L.sheets (E x) ≤ spaceValue N κ L.sheets x)
    (hmono : ∀ x ∈ openRegion N L.sheets c₀, spaceValue N κ L.sheets y ≤ spaceValue N κ L.sheets x →
      spaceValue N κ L.sheets (E y) ≤ spaceValue N κ L.sheets (E x))
    (hg1 : g (E y) = 1) :
    ∃ w, fderiv ℝ (spaceValue N κ L.sheets) y w = 0 ∧
      fderiv ℝ (fun x => (g (E x)).im) y w ≠ 0 := by
  have hκ := h.model.pos
  have hκ₁ := h.model.le_one
  set U := openRegion N L.sheets c₀
  set F := spaceValue N κ L.sheets
  have hU : IsOpen U := isOpen_openRegion hac
  have hFd : ∀ x ∈ U, DifferentiableAt ℝ F x := fun x hx =>
    ((contDiffOn_spaceValue hac hκ hκ₁).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hqU := hmaps y hyU
  have hgd : DifferentiableAt ℝ (fun x => (g x).im) (E y) :=
    Complex.imCLM.differentiableAt.comp _
      ((h.contDiffOn.contDiffAt (hU.mem_nhds hqU)).differentiableAt (by simp))
  have htr := h.transverse (E y) hqU hg1 ((hle y hyU).trans_eq hyv)
  rw [(contDiff_sectorValue.differentiable (by simp) (E y)).fderiv_prodMk hgd] at htr
  obtain ⟨v, hv⟩ := htr (0, 1)
  obtain ⟨w, hw⟩ := hsurj y v
  have hcd : fderiv ℝ (fun x => F (E x) - F (E y)) y = (fderiv ℝ F (E y)).comp (fderiv ℝ E y) := by
    rw [fderiv_sub_const]
    exact fderiv_comp y (hFd _ hqU) (hE.differentiable (by simp) y)
  have hpos := (contDiffOn_collarSpaceField (c₀ := c₀) hN hac).2 κ hκ hκ₁
  have hne : fderiv ℝ F y ≠ 0 := fun h0 => by
    have := hpos y hyU (by rw [show spaceValue N κ L.sheets y = _ from hyv]; norm_num)
    simp [F, h0] at this
  obtain ⟨c, hc⟩ := exists_eq_smul_of_eventually_nonneg (a := F y) (hFd y hyU).hasFDerivAt
    (((hFd _ hqU).comp y (hE.differentiable (by simp) y)).sub_const (F (E y))).hasFDerivAt rfl
    (sub_self _) hne
    (eventually_of_mem (hU.mem_nhds hyU) fun x hx hle => sub_nonneg.2 (hmono x hx hle))
  replace hc : (fderiv ℝ F (E y)).comp (fderiv ℝ E y) = c • fderiv ℝ F y := hcd ▸ hc
  refine ⟨w, ?_, ?_⟩
  · have e₀ : fderiv ℝ F (E y) v = 0 := by
      rw [(eventually_spaceValue_eq hac hκ hκ₁ hqU).fderiv_eq]
      exact congrArg Prod.fst hv
    have e₁ : c * fderiv ℝ F y w = 0 := by
      have := congrArg (fun A => A w) hc
      simpa [hw, e₀] using this.symm
    refine (mul_eq_zero.1 e₁).resolve_left fun hc0 => ?_
    obtain ⟨w', hw'⟩ := hsurj y (collarSpaceField N L.sheets (E y))
    have := hpos _ hqU (by linarith [hle y hyU, hyv])
    have e₂ := congrArg (fun A => A w') hc
    simp [hw', hc0] at e₂
    exact this.ne' e₂
  · rw [show (fun x => (g (E x)).im) = (fun x => (g x).im) ∘ E from rfl,
      fderiv_comp y hgd (hE.differentiable (by simp) y), ContinuousLinearMap.comp_apply, hw,
      show fderiv ℝ (fun x => (g x).im) (E y) v = 1 from congrArg Prod.snd hv]
    exact one_ne_zero

/-- Pushed by a time after which the point is below the level of invariance, the map is invariant
along the field. -/
theorem fderiv_invariant (hac : ∀ u, IsAcuteAt L.sheets u)
    (h : IsExtendedSheet N κ L c₀ P φ e g) {b₀ a c : ℝ}
    (hinv : ∀ y ∈ openRegion N L.sheets c₀, spaceValue N κ L.sheets y ≤ b₀ →
      fderiv ℝ g y (collarSpaceField N L.sheets y) = 0)
    {D : ℝ → Space → Space} (hD0 : ∀ x, D 0 x = x)
    (hDU : ∀ s, ∀ x ∈ openRegion N L.sheets c₀, D s x ∈ openRegion N L.sheets c₀)
    (hDle : ∀ s, 0 ≤ s → ∀ x ∈ openRegion N L.sheets c₀,
      spaceValue N κ L.sheets (D s x) ≤ spaceValue N κ L.sheets x)
    (hvel : ∀ x ∈ openRegion N L.sheets c₀, ∀ t, ∃ k : ℝ, 0 ≤ k ∧
      HasDerivAt (fun r => D r x) (-(k • collarSpaceField N L.sheets (D t x))) t)
    (hfield : ∀ s, ∀ x ∈ openRegion N L.sheets c₀, spaceValue N κ L.sheets x ∈ Ioo a c →
      ∃ k : ℝ, fderiv ℝ (D s) x (collarSpaceField N L.sheets x) =
        k • collarSpaceField N L.sheets (D s x))
    (hDs : ∀ s, ContDiff ℝ ∞ (D s)) {s : ℝ} (hs : 0 ≤ s) {z : Space}
    (hz : z ∈ openRegion N L.sheets c₀)
    (hcase : spaceValue N κ L.sheets z < b₀ ∨
      spaceValue N κ L.sheets z ∈ Ioo a c ∧ spaceValue N κ L.sheets (D s z) ≤ b₀) :
    fderiv ℝ (fun x => (g (D s x)).im) z (collarSpaceField N L.sheets z) = 0 := by
  set U := openRegion N L.sheets c₀
  set F := spaceValue N κ L.sheets
  have hU : IsOpen U := isOpen_openRegion hac
  have hgd : ∀ x ∈ U, DifferentiableAt ℝ g x := fun x hx =>
    (h.contDiffOn.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  rcases hcase with hlow | ⟨hzI, hqb⟩
  · have heq : (fun x => (g (D s x)).im) =ᶠ[𝓝 z] fun x => (g x).im := by
      filter_upwards [hU.mem_nhds hz, ((contDiffOn_spaceValue hac h.model.pos
        h.model.le_one).continuousOn.continuousAt (hU.mem_nhds hz)).eventually
          (gt_mem_nhds hlow)] with x hx hxb
      have hd : ∀ t ∈ Icc 0 s, HasDerivAt (fun r => g (D r x)) 0 t := fun t ht => by
        obtain ⟨k, -, hk⟩ := hvel x hx t
        refine ((hgd _ (hDU t x hx)).hasFDerivAt.comp_hasDerivAt t hk).congr_deriv ?_
        rw [map_neg, map_smul,
          hinv _ (hDU t x hx) ((hDle t ht.1 x hx).trans hxb.le), smul_zero, neg_zero]
      have := constant_of_has_deriv_right_zero
        (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt) s (right_mem_Icc.2 hs)
      simp only [hD0] at this
      simp [this]
    rw [heq.fderiv_eq, show (fun x => (g x).im) = Complex.imCLM ∘ g from rfl,
      fderiv_comp z Complex.imCLM.differentiableAt (hgd z hz), ContinuousLinearMap.comp_apply,
      hinv z hz hlow.le, map_zero]
  · obtain ⟨k, hk⟩ := hfield s z hz hzI
    have hqU := hDU s z hz
    rw [show (fun x => (g (D s x)).im) = (Complex.imCLM ∘ g) ∘ D s from rfl,
      fderiv_comp z (Complex.imCLM.differentiableAt.comp _ (hgd _ hqU))
        ((hDs s).differentiable (by simp) z),
      fderiv_comp _ Complex.imCLM.differentiableAt (hgd _ hqU)]
    simp only [ContinuousLinearMap.comp_apply, hk, map_smul, hinv _ hqU hqb, map_zero, smul_zero]

/-- Where a map after a shrink and a motion is invariant along the field, its zero set is
transversal to the level from which the shrink starts. -/
theorem exists_transverse_invariant (hN : 0 < N) (hac : ∀ u, IsAcuteAt L.sheets u)
    (h : IsExtendedSheet N κ L c₀ P φ e g) {y : Space} (hyU : y ∈ openRegion N L.sheets c₀)
    {S E : Space → Space} (hS : ContDiff ℝ ∞ S) (hSy : Surjective (fderiv ℝ S y)) {κ' : ℝ}
    (hκ' : 0 < κ') (hκ'₁ : κ' ≤ 1) (hzU : S y ∈ openRegion N L.sheets c₀)
    (hzv : spaceValue N κ' L.sheets (S y) = 15 / 16)
    (hvo : vertexNear N (S y) = vertexNear N y ∧ octantOf N (S y) = octantOf N y)
    (hev : ∀ᶠ x in 𝓝 y, sectorValue N κ' L.sheets (vertexNear N y) (octantOf N y) (S x) =
      sectorValue N κ L.sheets (vertexNear N y) (octantOf N y) x)
    (hE : ContDiff ℝ ∞ E) (hEz : Surjective (fderiv ℝ E (S y)))
    (hqU : E (S y) ∈ openRegion N L.sheets c₀) (hg1 : g (E (S y)) = 1)
    (hkill : fderiv ℝ (fun x => (g (E x)).im) (S y) (collarSpaceField N L.sheets (S y)) = 0) :
    ∃ w, fderiv ℝ (spaceValue N κ L.sheets) y w = 0 ∧
      fderiv ℝ (fun x => (g (E (S x))).im) y w ≠ 0 := by
  set U := openRegion N L.sheets c₀
  set z := S y
  set W := collarSpaceField N L.sheets z
  set G := fderiv ℝ (spaceValue N κ' L.sheets) z
  have hU : IsOpen U := isOpen_openRegion hac
  have hW : 0 < G W := (contDiffOn_collarSpaceField (c₀ := c₀) hN hac).2 κ' hκ' hκ'₁ z hzU
    (by rw [hzv]; norm_num)
  have hgd : DifferentiableAt ℝ (fun x => (g x).im) (E z) :=
    Complex.imCLM.differentiableAt.comp _
      ((h.contDiffOn.contDiffAt (hU.mem_nhds hqU)).differentiableAt (by simp))
  have hk : fderiv ℝ (fun x => (g (E x)).im) z =
      (fderiv ℝ (fun x => (g x).im) (E z)).comp (fderiv ℝ E z) :=
    fderiv_comp z hgd (hE.differentiable (by simp) z)
  obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 (h.regular _ hqU hg1)
  obtain ⟨v₁, rfl⟩ := hEz v
  obtain ⟨w, hw⟩ := hSy (v₁ - (G v₁ / G W) • W)
  refine ⟨w, ?_, ?_⟩
  · have hev₁ : spaceValue N κ' L.sheets ∘ S =ᶠ[𝓝 y] spaceValue N κ L.sheets := by
      have h2 := eventually_spaceValue_eq hac hκ' hκ'₁ hzU
      rw [hvo.1, hvo.2] at h2
      filter_upwards [hS.continuous.continuousAt.eventually h2, hev,
        eventually_spaceValue_eq hac h.model.pos h.model.le_one hyU] with x hx₁ hx₂ hx₃
      rw [comp_apply, hx₁, hx₂, hx₃]
    rw [← hev₁.fderiv_eq, fderiv_comp y (((contDiffOn_spaceValue hac hκ' hκ'₁).contDiffAt
      (hU.mem_nhds hzU)).differentiableAt (by simp)) (hS.differentiable (by simp) y),
      ContinuousLinearMap.comp_apply, hw]
    show G _ = 0
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hW.ne', sub_self]
  · rw [show (fun x => (g (E (S x))).im) = (fun x => (g (E x)).im) ∘ S from rfl,
      fderiv_comp (g := fun x => (g (E x)).im) y (hgd.comp z (hE.differentiable (by simp) z))
        (hS.differentiable (by simp) y),
      ContinuousLinearMap.comp_apply, hw, map_sub, map_smul, hkill, smul_zero, sub_zero, hk]
    exact hv

/-- Schedules that first push, then shrink and then let go. -/
theorem exists_schedule {b' τ : ℝ} (hb'1 : b' ≤ 1) (hτ : 0 ≤ τ) : ∃ α β : ℝ → ℝ,
    ContDiff ℝ ∞ α ∧ ContDiff ℝ ∞ β ∧ (∀ u, 0 ≤ α u) ∧ (∀ u, β u ∈ Icc b' 1) ∧ α 0 = 0 ∧
      β 0 = 1 ∧ α 1 = 0 ∧ β 1 = b' ∧ ∀ u, β u = 1 ∨ α u = τ ∨ β u = b' := by
  set σ : ℝ → ℝ := Real.smoothTransition
  have hσs : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  have h0 : ∀ x, x ≤ 0 → σ x = 0 := fun x => Real.smoothTransition.zero_of_nonpos
  have h1 : ∀ x, 1 ≤ x → σ x = 1 := fun x => Real.smoothTransition.one_of_one_le
  refine ⟨fun u => τ * (σ (3 * u) * (1 - σ (3 * u - 2))), fun u => 1 - (1 - b') * σ (3 * u - 1),
    contDiff_const.mul ((hσs.comp (contDiff_const.mul contDiff_id)).mul (contDiff_const.sub
      (hσs.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))),
    contDiff_const.sub (contDiff_const.mul
      (hσs.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))),
    fun u => mul_nonneg hτ (mul_nonneg (Real.smoothTransition.nonneg _)
      (sub_nonneg.2 (Real.smoothTransition.le_one _))), fun u => ?_,
    by simp [h0 0 le_rfl], by simp [h0 (-1) (by norm_num)],
    by norm_num [h1 1 le_rfl, h1 3 (by norm_num)], by norm_num [h1 2 one_le_two], fun u => ?_⟩
  · have h₁ := Real.smoothTransition.nonneg (3 * u - 1)
    have h₂ := Real.smoothTransition.le_one (3 * u - 1)
    simp only [σ, mem_Icc]
    constructor <;> nlinarith
  rcases le_or_gt u (1 / 3) with h₁ | h₁
  · exact .inl (by simp [h0 (3 * u - 1) (by linarith)])
  rcases le_or_gt u (2 / 3) with h₂ | h₂
  · exact .inr (.inl (by simp [h1 (3 * u) (by linarith), h0 (3 * u - 2) (by linarith)]))
  · exact .inr (.inr (by simp [h1 (3 * u - 1) (by linarith)]))

/-- The shrunk edges are in the open region, at most at one value less than one. -/
theorem exists_shrunk_bound (hN : 0 < N) (hac : ∀ u, IsAcuteAt L.sheets u)
    (hm : IsModel N κ L c₀ P e) {b' : ℝ} (hb' : 0 < b') (hb'1 : b' ≤ 1)
    {S : ℝ → Space → Space} (hS : ContDiff ℝ ∞ fun p : ℝ × Space => S p.1 p.2)
    (hSb : ∀ b ∈ Ioc (0 : ℝ) 1, ∃ (_ : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree) (_ : Space → Space),
      (∀ y, vertexNear N (S b y) = vertexNear N y ∧ octantOf N (S b y) = octantOf N y) ∧
      (∀ y o, ∀ᶠ z in 𝓝 y, sectorValue N (b * κ) L.sheets (vertexNear N y) o (S b z) =
        sectorValue N κ L.sheets (vertexNear N y) o z) ∧
      ∀ c y, S b y ∈ roundedPart N (b * κ) L.sheets c ↔ y ∈ roundedPart N κ L.sheets c) :
    (∀ b ∈ Ioc (0 : ℝ) 1, ∀ y, readHeight P e y = 0 → S b y ∈ openRegion N L.sheets c₀ ∧
      spaceValue N (b * κ) L.sheets (S b y) = 15 / 16 ∧ spaceValue N κ L.sheets (S b y) < 1) ∧
    ∃ c', 15 / 16 ≤ c' ∧ c' < 1 ∧ ∀ b ∈ Icc b' 1, ∀ y, readHeight P e y = 0 →
      spaceValue N κ L.sheets (S b y) ≤ c' := by
  have hκ := hm.pos
  have hκ₁ := hm.le_one
  obtain ⟨hside, hedge⟩ := readHeight_spaceValue hN hac hm
  set U := openRegion N L.sheets c₀
  set F := spaceValue N κ L.sheets
  have hFs : ContDiffOn ℝ ∞ F U := contDiffOn_spaceValue hac hκ hκ₁
  set E₀ := {y | readHeight P e y = 0}
  have hE₀ : IsCompact E₀ := by
    have hcl : IsClosed E₀ := isClosed_eq contDiff_readHeight.continuous continuous_const
    refine (isCompact_spaceBand (c₀ := c₀) hN hac hκ hκ₁ (a := 15 / 16) (c := 15 / 16) (by norm_num)
      (by norm_num)).of_isClosed_subset hcl fun y hy => ?_
    exact ⟨(hedge y hy).1, (hedge y hy).2.1.ge, (hedge y hy).2.1.le⟩
  have hval : ∀ b ∈ Ioc (0 : ℝ) 1, ∀ y, readHeight P e y = 0 → S b y ∈ U ∧
      spaceValue N (b * κ) L.sheets (S b y) = 15 / 16 ∧ F (S b y) < 1 := by
    intro b hb y hy
    obtain ⟨-, -, hvo, hev, hpart⟩ := hSb b hb
    have hyA := (hside y).1 hy.ge
    have hz := roundedPart_subset_openRegion hac (mul_pos hb.1 hκ)
      ((mul_le_of_le_one_left hκ.le hb.2).trans hκ₁) ((hpart c₀ y).2 hyA)
    have hv : spaceValue N (b * κ) L.sheets (S b y) = 15 / 16 := by
      rw [spaceValue_eq, (hvo y).1, (hvo y).2, (hev y (octantOf N y)).self_of_nhds, ← spaceValue_eq]
      exact (hedge y hy).2.1
    refine ⟨hz, hv, lt_of_le_of_ne (sectorFun_le_one _) fun h1 => ?_⟩
    have := cellValue_eq_one_of_le (mul_pos hb.1 hκ) (mul_le_of_le_one_left hκ.le hb.2) h1
    rw [show cellValue L.sheets (b * κ) (latticeCoords N (S b y)) =
      spaceValue N (b * κ) L.sheets (S b y) from rfl, hv] at this
    norm_num at this
  refine ⟨hval, ?_⟩
  rcases E₀.eq_empty_or_nonempty with h0 | hne
  · exact ⟨15 / 16, le_rfl, by norm_num, fun b _ y hy => (h0.le hy).elim⟩
  have hin : ∀ p ∈ Icc b' 1 ×ˢ E₀, S p.1 p.2 ∈ U ∧ F (S p.1 p.2) < 1 := fun p hp =>
    ⟨(hval p.1 ⟨hb'.trans_le hp.1.1, hp.1.2⟩ p.2 hp.2).1,
      (hval p.1 ⟨hb'.trans_le hp.1.1, hp.1.2⟩ p.2 hp.2).2.2⟩
  have hcont : ContinuousOn (fun p : ℝ × Space => F (S p.1 p.2)) (Icc b' 1 ×ˢ E₀) :=
    hFs.continuousOn.comp hS.continuous.continuousOn fun p hp => (hin p hp).1
  obtain ⟨p, hp, hmax⟩ := (isCompact_Icc.prod hE₀).exists_isMaxOn
    ((nonempty_Icc.2 hb'1).prod hne) hcont
  exact ⟨max (15 / 16) (F (S p.1 p.2)), le_max_left _ _,
    max_lt (by norm_num) (hin p hp).2,
    fun b hb y hy => (isMaxOn_iff.1 hmax (b, y) (mk_mem_prod hb hy)).trans (le_max_right _ _)⟩

/-- **The motion through the collar.** -/
theorem exists_collarMotion (hN : 0 < N) (hac : ∀ u, IsAcuteAt L.sheets u)
    (h : IsExtendedSheet N κ L c₀ P φ e g) {b₀ : ℝ} (hb₀ : 7 / 8 < b₀) (hb₁ : b₀ < 15 / 16)
    (hinv : ∀ y ∈ openRegion N L.sheets c₀, spaceValue N κ L.sheets y ≤ b₀ →
      fderiv ℝ g y (collarSpaceField N L.sheets y) = 0)
    {S : ℝ → Space → Space} (hShrink : IsShrinkFamily N κ L S) :
    ∃ ν > 0, ∀ κ' ∈ Ioc (0 : ℝ) ν,
      ∃ (H : ℝ → Space → Space) (e' : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree),
        ContDiff ℝ ∞ (fun p : ℝ × Space => H p.1 p.2) ∧
        (∃ C, IsCompact C ∧ ∀ u y, y ∉ C → H u y = y) ∧ (∀ y, H 0 y = y) ∧
        IsModel N κ' L c₀ P e' ∧
        (∀ y, e' (e.symm (Canon.toSphereThree y)) = Canon.toSphereThree (H 1 y)) ∧
        (∀ u ∈ Icc (0 : ℝ) 1, ∀ y, 0 ≤ readHeight P e y →
          H u y ∈ openRegion N L.sheets c₀ ∧ Surjective (fderiv ℝ (H u) y)) ∧
        (∀ u ∈ Icc (0 : ℝ) 1, ∀ y, readHeight P e y = 0 → g (H u y) = 1 →
          ∃ w, fderiv ℝ (readHeight P e) y w = 0 ∧
            fderiv ℝ (fun z => (g (H u z)).im) y w ≠ 0) ∧
        ∀ u ∈ Icc (0 : ℝ) 1, IsPushedShrink N L c₀ S (H u) := by
  classical
  have hκ := h.model.pos
  have hκ₁ := h.model.le_one
  set U := openRegion N L.sheets c₀
  set F := spaceValue N κ L.sheets
  set W := collarSpaceField N L.sheets
  have hU : IsOpen U := isOpen_openRegion hac
  have hFs : ContDiffOn ℝ ∞ F U := contDiffOn_spaceValue hac hκ hκ₁
  obtain ⟨hWs, hWpos⟩ := contDiffOn_collarSpaceField (L := L) (c₀ := c₀) hN hac
  obtain ⟨hside, hedge⟩ := readHeight_spaceValue hN hac h.model
  obtain ⟨hS, ⟨KS, hKS, hSfix⟩, hS1, -, hSb⟩ := hShrink
  obtain ⟨η, hη, hηκ, hlow⟩ := exists_low_overlap (L := L) (c₀ := c₀) hN hac hκ hκ₁ hb₀
  refine ⟨η, hη, fun κ' ⟨hκ', hκ'η⟩ => ?_⟩
  set b' := κ' / κ with hb'_def
  have hb' : 0 < b' := div_pos hκ' hκ
  have hb'1 : b' ≤ 1 := (div_le_one hκ).2 (hκ'η.trans hηκ)
  have hb'κ : b' * κ = κ' := div_mul_cancel₀ _ hκ.ne'
  -- the shrunk edges are below one level less than one
  obtain ⟨hval, c', hc'₀, hc'1, hc'⟩ := exists_shrunk_bound hN hac h.model hb' hb'1 hS
    fun b hb => (hSb b hb).imp fun Φ hΦ => hΦ.imp fun H hH =>
      ⟨hH.2.2.2.2.1, hH.2.2.2.2.2.1, hH.2.2.2.2.2.2.1⟩
  obtain ⟨D, τ, hτ, hD, hD0, hDadd, hDfix, hDU, hDle, hDlow, hDlev, hDvel, hDfield⟩ :=
    Detection.exists_pushDown hU hFs hWs (a := (7 / 8 + b₀) / 2) (b := b₀) (c' := c')
      (c := (c' + 1) / 2) (by linarith) (by linarith) (by linarith)
      (isCompact_spaceBand hN hac hκ hκ₁ (by linarith) (by linarith))
      fun x hx hF => hWpos κ hκ hκ₁ x hx (by linarith [hF.2])
  have hDs : ∀ s, ContDiff ℝ ∞ (D s) := fun s => hD.comp (contDiff_const.prodMk contDiff_id)
  have hDsurj : ∀ s y, Surjective (fderiv ℝ (D s) y) := fun s =>
    surjective_fderiv_of_leftInverse (hDs s) (hDs (-s)) fun y => by
      rw [← hDadd, neg_add_cancel, hD0]
  have hSs : ∀ b, ContDiff ℝ ∞ (S b) := fun b => hS.comp (contDiff_const.prodMk contDiff_id)
  -- the levels are carried to levels in their order
  have hlevels : ∀ s, 0 ≤ s → ∀ y ∈ U, ∀ x ∈ U, F y ≤ F x → F (D s y) ≤ F (D s x) :=
    fun s hs y hy x hx hle => by
    by_contra! hlt
    have hcont : ∀ {p}, p ∈ U → Continuous fun t => F (D t p) := fun {p} hp =>
      hFs.continuousOn.comp_continuous
        (hD.continuous.comp (continuous_id.prodMk continuous_const)) fun t => hDU t p hp
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc' hs ((hcont hx).sub (hcont hy)).continuousOn
      (show (0 : ℝ) ∈ Icc _ _ from ⟨(sub_neg.2 hlt).le, by simp [hD0]; exact hle⟩)
    have e₁ : F (D s x) = F (D s y) := by
      have := hDlev (s - t) _ (hDU t x hx) _ (hDU t y hy) (sub_eq_zero.1 ht)
      rwa [← hDadd, ← hDadd, sub_add_cancel] at this
    exact hlt.ne e₁
  obtain ⟨α, β, hαs, hβs, hα0, hβI, hα₀, hβ₀, hα₁, hβ₁, hstage⟩ := exists_schedule hb'1 hτ
  set H : ℝ → Space → Space := fun u y => D (α u) (S (β u) y) with hH
  obtain ⟨Φ₁, Hi₁, hΦ₁, -, -, hGH₁, hvo₁, -, hpart₁, hside₁, hpure₁, -, htr₁⟩ := hSb b' ⟨hb', hb'1⟩
  have hH1 : ∀ y, H 1 y = S b' y := fun y => by simp only [H, hα₁, hβ₁, hD0]
  rw [hb'κ] at hside₁ hpure₁ htr₁
  refine ⟨H, e.trans Φ₁, hD.comp ((hαs.comp contDiff_fst).prodMk (hS.comp
    ((hβs.comp contDiff_fst).prodMk contDiff_snd))), ?_, fun y => ?_,
    h.model.trans_shrinkMap hκ' (hκ'η.trans hηκ) hΦ₁ (fun y => ⟨_, hGH₁ y⟩) hside₁ hpure₁ htr₁,
    fun y => ?_, fun u _ y hy => ?_, fun u _ y hy hg1 => ?_, fun u _ => ?_⟩
  · refine ⟨KS ∪ {y ∈ U | F y ∈ Icc ((7 / 8 + b₀) / 2) ((c' + 1) / 2)}, hKS.union
      (isCompact_spaceBand hN hac hκ hκ₁ (by linarith) (by linarith)), fun u y hy => ?_⟩
    rw [mem_union, not_or] at hy
    show D (α u) (S (β u) y) = y
    rw [hSfix _ _ hy.1, hDfix _ _ hy.2]
  · simp only [H, hα₀, hβ₀, hS1, hD0]
  · simp [hΦ₁, hH1]
  · obtain ⟨-, Hi, -, hHi, hHG, -, -, -, hpart, -⟩ :=
      hSb (β u) ⟨hb'.trans_le (hβI u).1, (hβI u).2⟩
    have hz : S (β u) y ∈ U := roundedPart_subset_openRegion hac
      (mul_pos (hb'.trans_le (hβI u).1) hκ) ((mul_le_of_le_one_left hκ.le (hβI u).2).trans hκ₁)
      ((hpart c₀ y).2 ((hside y).1 hy))
    refine ⟨hDU _ _ hz, ?_⟩
    rw [show H u = D (α u) ∘ S (β u) from rfl,
      fderiv_comp y ((hDs _).differentiable (by simp) _) ((hSs _).differentiable (by simp) _)]
    exact (hDsurj _ _).comp (surjective_fderiv_of_leftInverse (hSs _) hHi hHG y)
  · -- transversality along the edge
    have hbI : β u ∈ Ioc (0 : ℝ) 1 := ⟨hb'.trans_le (hβI u).1, (hβI u).2⟩
    obtain ⟨hzU, hzv, -⟩ := hval _ hbI y hy
    obtain ⟨hyU, hyv, hker⟩ := hedge y hy
    by_cases hb1 : β u = 1
    · have hSy : S (β u) = id := funext fun x => by rw [hb1]; exact hS1 x
      have hsimp : ∀ x, H u x = D (α u) x := fun x => by simp [H, hSy]
      obtain ⟨w, hw, hw'⟩ := exists_transverse_level hN hac h hyU hyv (hDs _) (hDsurj _)
        (hDU _) (fun x hx => hDle _ (hα0 u) x hx) (hlevels (α u) (hα0 u) y hyU)
        (hsimp y ▸ hg1)
      exact ⟨w, hker w hw, by simpa [hsimp] using hw'⟩
    · obtain ⟨Φ, Hi, -, hHi, hHG, -, hvo, hev, -⟩ := hSb _ hbI
      have hcase : F (S (β u) y) < b₀ ∨
          F (S (β u) y) ∈ Ioo ((7 / 8 + b₀) / 2) ((c' + 1) / 2) ∧
            F (D (α u) (S (β u) y)) ≤ b₀ := by
        by_cases hzlow : F (S (β u) y) < b₀
        · exact .inl hzlow
        have hst : α u = τ := by
          rcases hstage u with h' | h' | h'
          · exact absurd h' hb1
          · exact h'
          · refine absurd (hlow _ (mul_pos hbI.1 hκ) ?_ _ hzU hzv) hzlow
            rw [h', hb'κ]; exact hκ'η
        have hzc : F (S (β u) y) ≤ c' := hc' _ (hβI u) y hy
        exact .inr ⟨⟨by linarith [not_lt.1 hzlow], by linarith⟩, hst ▸ hDlow _ hzU hzc⟩
      obtain ⟨w, hw, hw'⟩ := exists_transverse_invariant hN hac h hyU (hSs (β u))
        (surjective_fderiv_of_leftInverse (hSs _) hHi hHG y) (mul_pos hbI.1 hκ)
        ((mul_le_of_le_one_left hκ.le hbI.2).trans hκ₁) hzU hzv (hvo y) (hev y (octantOf N y))
        (hDs (α u)) (hDsurj _ _) (hDU _ _ hzU) hg1 (fderiv_invariant hac h hinv hD0 hDU
          hDle hDvel hDfield hDs (hα0 u) hzU hcase)
      exact ⟨w, hker w hw, hw'⟩
  · exact ⟨D, β u, α u, ⟨hb'.trans_le (hβI u).1, (hβI u).2⟩, hα0 u, fun y => rfl, hD, hD0,
      fun y hy t => ⟨hDU t y hy, hDvel y hy t⟩⟩

end FloerLinks.Lattice

end
