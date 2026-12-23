/-
A fixed long neck with paths that look like those of all longer ones.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.FixedNeckData
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.NeckTransfer
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.Proofs.SplitImage

/-!
# Longer necks compared with a fixed one

On the model of a fixed long neck there are paths that tend to its path and are carried to the split
paths of longer and longer necks by maps defined near the split tuples.  So the discs of the split
path of every very long neck can be studied on one surface.

## Main definitions

* `FurtherTheory.FloerNaturality.FixedNeck`: such a model with the paths.

## Main results

* `FurtherTheory.FloerNaturality.exists_fixedNeck`: the model exists.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer
  HeegaardFloer.PathCoefficients

open scoped Manifold ContDiff NNReal

noncomputable section

namespace FurtherTheory.FloerNaturality

open FloerAnalysis FloerAnalysis.Stab FloerAnalysis.PairBlend

variable {D : PointedDiagram} {A : AnalyticData D} {J : MinusContinuation.DiagramPath D}

/-- The model of a long neck of parameter `t` with paths on it, one for every factor `l`, that tend
to its path.  Maps defined at the split tuples carry them to the split paths of the necks of size
`l`; the images of these maps hold the values of the discs of the latter. -/
structure FixedNeck (S : StabSetup D A J) (B : ℝ) (K : ℝ≥0) (χ : AngleTorus → ℝ)
    (O : Set (SymmetricProductSpace D.Surface D.d)) (r t : ℝ) where
  /-- The coordinate of the model. -/
  c : BoundaryCoordinates D.Surface 1
  /-- Its image is the disc of radius four. -/
  target : (c.coord 0).target = ball 0 4
  /-- It avoids the circles and the basepoints. -/
  disjoint : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)
  /-- The cut-off. -/
  β : ℂ → ℝ
  /-- The data of the model. -/
  data : AnalyticData (modelDiagram D c target disjoint)
  /-- The path of the model. -/
  path : EndomorphismPath 𝓘(ℝ, Fin (modelDiagram D c target disjoint).d → ℂ)
    (SymmetricProductSpace (modelDiagram D c target disjoint).Surface
      (modelDiagram D c target disjoint).d)
  /-- The map of the symmetric products. -/
  Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))
  /-- It is a long neck. -/
  isNeckModel : IsNeckModel S B K χ O t c target disjoint β data path Θ
  /-- The split tuples at which necks are compared are in the domain of the map. -/
  goodTuples_subset : goodTuples S.coord r O ⊆ Θ.source
  /-- They form an open set. -/
  isOpen_goodTuples : IsOpen (goodTuples S.coord r O)
  /-- Data for all paths. -/
  nearData : AnalyticData (modelDiagram D c target disjoint)
  /-- The path of the model is one of them. -/
  isPath : nearData.IsPath path
  /-- The paths that look like those of longer necks. -/
  nearPath : ℝ → EndomorphismPath 𝓘(ℝ, Fin (modelDiagram D c target disjoint).d → ℂ)
    (SymmetricProductSpace (modelDiagram D c target disjoint).Surface
      (modelDiagram D c target disjoint).d)
  /-- They tend to the path of the model. -/
  tendsto_nearPath : Tendsto nearPath (𝓝[>] 0) (𝓝 path)
  /-- They are paths of the data, and look like those of longer necks. -/
  eventually_nearPath : ∀ᶠ l : ℝ in 𝓝[>] 0, nearData.IsPath (nearPath l) ∧
    ∀ (c' : BoundaryCoordinates D.Surface 1) (hc' : (c'.coord 0).target = ball 0 4)
      (hdis' : Disjoint (c'.coord 0).source
        (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)),
      IsShrunkCoordinate c' S.coord l →
      ∀ χ' : AngleTorus → ℝ, (∀ e ∈ crossNbhd 1, χ' e = 1) →
      ∃ T, IsNeckTransfer S.coord (nearPath l) (plainPath c' hc' hdis' χ' J) T ∧
        T.source = Θ '' goodTuples S.coord r O ∧
        ∀ (B₁ : ℝ) (β₁ : ℂ → ℝ), IsNeckCutoff β₁ B₁ 1 →
          confinedTuples c' S.coord (9 * r / 8) l (7 / 8) β₁ O ⊆ T.target

/-- The split tuples at which necks are compared are in the domain of the maps to the models. -/
theorem IsTupleMap.goodTuples_subset {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] [Nonempty X] {d : ℕ} {c c₀ : BoundaryCoordinates X 1} {l r r' : ℝ}
    {β : ℂ → ℝ} {O : Set (SymmetricProductSpace X d)}
    {Θ : OpenPartialHomeomorph (SymmetricProductSpace (X ⊕ AngleTorus) (d + 1))
      (SymmetricProductSpace (ModelSurface c) (d + 1))} (h : IsTupleMap c c₀ l r' β O Θ)
    (hr : r' ≤ 9 * r / 8) : goodTuples c₀ r O ⊆ Θ.source := by
  rintro _ ⟨⟨x, e⟩, ⟨hx, he⟩ | ⟨hx, he⟩, rfl⟩
  · exact h.mem_source (Or.inl fun a ha h => hx a ha
      (image_mono (closedBall_subset_closedBall (by linarith)) h)) he
  · exact h.mem_source (Or.inr hx) (crossNbhd_mono (by norm_num) he)

/-- The paths of data with a given metric and open set. -/
theorem isPath_of_eq {E : PointedDiagram} {A : AnalyticData E}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : E.Surface => TangentSpace 𝓘(ℝ, ℂ) p}
    {V : Set (SymmetricProductSpace E.Surface E.d)} {F : MinusContinuation.DiagramPath E}
    (hg : A.metric = g) (hV : A.nearDiagonal = V)
    (h : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g F) : A.IsPath F := by
  subst hg hV
  exact h

/-- **Fixed necks to which all longer ones are compared** exist, for every small radius. -/
theorem exists_fixedNeck (S : StabSetup D A J) :
    ∃ (B : ℝ) (K : ℝ≥0) (χ : AngleTorus → ℝ) (O : Set (SymmetricProductSpace D.Surface D.d)),
      (∀ e ∈ crossNbhd (3 / 2), χ e = 1) ∧ IsOpen O ∧ (∀ ξ ∈ S.crossings, ξ ∈ O) ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ t : ℝ in 𝓝[>] 0, Nonempty (FixedNeck S B K χ O r t) := by
  classical
  obtain ⟨g₀, k₀, d, hd₁, hd, Srf, hty, lo, up, wb, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ := D
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have : CompactSpace Srf := hty.compactSpace
  have hMk : A.marked.Finite := A.isData.1
  set c₀ := S.coord with hc₀
  have hJI : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x : SymmetricProductSpace Srf (m + 1),
      (∃ a ∈ points x, a ∈ (c₀.coord 0).source) → ∀ v : Fin (m + 1) → ℂ,
        J s x v = Complex.I • v :=
    fun s hs x hx => S.good.1.2.1 s hs x (S.mem_nearDiagonal x hx)
  have hJ1 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, Scaling.scaleToI 1 (Scaling.modelMap (J s x)) = J s x :=
    fun s hs x => scaleToI_one_of_isPath S.good.1 hs x
  obtain ⟨χ₃, K₃, O, hχ₃, hχ₃I, hχ₃0, hK₃, hnd, hfarMk, hOo, hΞO, hO⟩ :=
    exists_othersCutoff (m := m) (c₀ := c₀) S.target
      (hMk.isClosed.union (isClosed_closure (s := S.guard))) S.crossings.finite_toSet
      S.points_crossing
      fun ξ hξ a ha hne => fun h => h.elim (S.notMem_marked ξ hξ a ha hne)
        (S.notMem_guard ξ hξ a ha)
  have hsplit : ∀ x ∈ O, ∃ (b : Srf) (x₃ : SymmetricProductSpace Srf m),
      points x = b ::ₘ points x₃ ∧ (b ∈ (c₀.coord 0).source ∧ ‖c₀.coord 0 b‖ < 1) ∧
        ∀ a ∈ points x₃, a ∈ farSide c₀ :=
    fun x hx => let ⟨b, x₃, h, h', _, h''⟩ := hO x hx; ⟨b, x₃, h, h', h''⟩
  obtain ⟨B, K, χ, hχ1, hfix⟩ := exists_eventually_isFixedMap S (m := m) rfl
    ⟨hχ₃, hχ₃I, hχ₃0, hK₃, hnd, hfarMk, hOo, hO⟩
  obtain ⟨B', hB', hcut⟩ := exists_neckCutoff
  obtain ⟨ε, M, hrange⟩ := exists_isPairRange hB'
  refine ⟨B, K, χ, O, hχ1, hOo, hΞO, ?_⟩
  have hannulus : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ a ∈ A.marked, a ∈ (c₀.coord 0).source →
      ‖c₀.coord 0 a‖ < 3 * r / 4 ∨ 9 * r / 4 < ‖c₀.coord 0 a‖ := by
    refine hMk.eventually_all.2 fun a _ => ?_
    rcases (norm_nonneg (c₀.coord 0 a)).eq_or_lt with h | h
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r) _
      exact Or.inl (h ▸ by positivity)
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show 0 < 4 / 9 * ‖c₀.coord 0 a‖ by
        positivity))] with r (hr : r < _) _
      exact Or.inr (by linarith)
  have hT : ∀ (a : ℝ) (n : ℕ) (b : ℝ), n ≠ 0 → 0 < b → ∀ᶠ t : ℝ in 𝓝[>] 0, a * t ^ n < b :=
    fun a n b hn hb => (tendsto_nhdsWithin_of_tendsto_nhds
      ((by fun_prop : Continuous fun t : ℝ => a * t ^ n).tendsto' 0 0
        (by simp [hn]))).eventually (Iio_mem_nhds hb)
  filter_upwards [self_mem_nhdsWithin, hannulus,
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 / 8 by norm_num))] with r (hr0 : 0 < r)
    hann (hr8 : r < 1 / 8)
  have hr3 : 3 * r ≤ 1 := by linarith
  obtain ⟨β, hβ⟩ := hcut r hr0 (by linarith)
  filter_upwards [hfix, hT 8 20 r (by norm_num) hr0, hT 4 5 r (by norm_num) hr0,
    hT 2 4 r (by norm_num) hr0] with t hex ht20 ht5 ht4
  obtain ⟨c₁, hc₁, hdis₁, β₁, A₁, J₁, Θ₁, hM, hF₁, hmk⟩ := hex
  have hs₁ : IsShrunkCoordinate c₁ c₀ (t ^ 20) := hM.shrunk
  have hfar : ∀ x ∈ K₃, ∀ a ∈ points x, a ∈ farSide c₀ := fun x hx a ha => (hfarMk x hx a ha).1
  have hsub := untwistCore_subset hs₁ ht20.le hr3 hfar
  set C := neckZoneChart c₁ c₀ r '' untwistCore r K₃ with hC
  have hCc : IsClosed C := ((isCompact_untwistCore hK₃).image_of_continuousOn
    ((neckZoneChart c₁ c₀ r).continuousOn.mono hsub)).isClosed
  have hCn : ∀ y ∈ C, (points y).Nodup := by
    rintro _ ⟨q, hq, rfl⟩
    exact nodup_points_zoneChart _ _ _ _ _ _ _ hsub (fun q hq => hnd q.1 hq.1) hq
  have hCB : ∀ y ∈ C, ∀ a ∈ points y, a ∉ A₁.marked := by
    rintro _ ⟨q, hq, rfl⟩ a ha
    rw [hmk]
    exact notMem_modelMarked_of_mem_untwistCore hs₁ ht20.le hr3
      (fun x hx a ha => ⟨(hfarMk x hx a ha).1, fun h => (hfarMk x hx a ha).2 (Or.inl h)⟩) hann hq ha
  obtain ⟨hpath, A₂, hm₂, hn₂, hA₂⟩ := exists_analyticData_isNeckModel hM hCc hCn hCB
  have hV : MapsTo (neckZoneChart (m := m) c₁ c₀ r) (neckZoneChart (m := m) c₁ c₀ r).source
      (A₁.nearDiagonal ∪ {y | ∃ a ∈ points y, a ∈ neckBand c₁ c₀ (t ^ 4) 2}) := by
    intro q hq
    obtain ⟨-, ⟨h1, h2⟩, -⟩ := (mem_neckZoneChart_source_iff hs₁ ht20.le hr3).1 hq
    obtain ⟨-, hζ, hfζ, -, -⟩ := (mem_zoneChart_source _ _ _ _ _ _ _).1 hq
    have hval : c₀.coord 0 ((neckAnnulus c₀ r).symm q.2.1) = q.2.1 := (c₀.coord 0).right_inv hζ.2
    refine Or.inr ⟨oldMap c₁ ((neckAnnulus c₀ r).symm q.2.1), ?_, _, ⟨oldPiece_source_subset c₁ hfζ,
      (c₀.coord 0).map_target hζ.2, ?_⟩, rfl⟩
    · have hpts : points (neckZoneChart c₁ c₀ r q) = newMap c₁ q.2.2 ::ₘ
          oldMap c₁ ((neckAnnulus c₀ r).symm q.2.1) ::ₘ (points q.1).map (oldMap c₁) :=
        points_zoneChart _ _ _ _ _ _ _ q
      rw [hpts]
      exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
    · show t ^ 4 < ‖c₀.coord 0 _‖ ∧ ‖c₀.coord 0 _‖ < 2
      rw [hval]
      constructor <;> linarith
  have hχO : ∀ x ∈ othersTuples c₀ O, χ₃ x = 1 := by
    intro x hx
    obtain ⟨b, x₃, hbx, ⟨hb₀, hb1⟩, hχ₃1, hfar₃⟩ := hO _ hx
    rw [points_appendPoint] at hbx
    have hcf : c₀.point 0 ∉ points x₃ := fun hc' => by
      have := norm_coord_of_mem_farSide (hfar₃ _ hc') (c₀.point_mem 0)
      rw [c₀.coord_point 0, norm_zero] at this
      linarith
    have hb' : c₀.point 0 = b := (Multiset.mem_cons.1
      (hbx ▸ Multiset.mem_cons_self _ _)).resolve_right hcf
    rw [← hb', Multiset.cons_inj_right] at hbx
    obtain rfl : x = x₃ := SymmetricProductSpace.ext hbx
    exact hχ₃1
  obtain ⟨F, hF, hev⟩ := exists_untwistedPaths hs₁ ht20.le hr3 hβ hχ₃ hχ₃I hχ₃0 hK₃ hnd hfar hχO hV
    A₁.isData.2.2.2.2.2.2 hpath
  have hgood₁ : goodTuples c₀ r O ⊆ Θ₁.source :=
    hF₁.toIsTupleMap.goodTuples_subset (by linarith [pow_pos hM.pos 5])
  refine ⟨⟨c₁, hc₁, hdis₁, β₁, A₁, J₁, Θ₁, hM, hgood₁, isOpen_goodTuples hsplit S.target hr3 hOo,
    A₂, hA₂, F, hF.mono_left nhdsWithin_le_nhds, ?_⟩⟩
  filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin, hT 8 1 r one_ne_zero hr0,
    hT (ε⁻¹ + M + 1) 1 r one_ne_zero hr0, hT (4 * (m + 2)) 1 r one_ne_zero hr0] with l hFl
    (hl0 : 0 < l) hl8 hlε hlm
  simp only [pow_one] at hl8 hlε hlm
  refine ⟨?_, fun c' hc' hdis' hs' χ' hχ' => ?_⟩
  · exact isPath_of_eq hm₂ hn₂ hFl.1
  obtain ⟨N, hN, hU⟩ := hFl.2
  obtain ⟨Θ, hΘ⟩ := exists_isSplitMap hsplit hs' (β := β) (r := r) (B := B') (ε := ε) (M := M)
    ⟨hrange, by positivity, hβ, by linarith, hr8.le⟩ hl8.le (by linarith) hOo hN
  have hgood : goodTuples c₀ r O ⊆ Θ.source := hΘ.toIsTupleMap.goodTuples_subset (by linarith)
  have hl₁ : 4 * t ^ 20 ≤ t ^ 5 := hM.four_mul_le
  obtain ⟨T, hT', hTs, hTt⟩ := exists_isNeckTransfer (hc₁ := hc₁) (hdis₁ := hdis₁) (hc := hc')
    (hdis := hdis') hF₁.toIsTupleMap hΘ.toIsTupleMap hs₁ hs' hl₁ (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith)
    (isOpen_goodTuples hsplit S.target hr3 hOo) hgood₁ hgood
    (fun x => ⟨(x.1, AngleTorus.mk 1 1), Or.inl ⟨fun a ha =>
      (notMem_disc_iff S.target (by linarith)).2 fun h =>
        absurd h (S.generator_notMem_source x a ha),
      mk_one_mem_crossNbhd one_pos⟩, rfl⟩) (fun y hy => hM.map_modelCollapse (hgood₁ hy))
    (fun y hy => hΘ.map_modelCollapse hsplit hs' hOo (by linarith) hr3 (hgood hy))
    (F := F l) (P := plainPath _ hc' hdis' χ' J) fun s hs y hy v =>
      hF₁.mfderiv_transfer hsplit hU hs₁ ht20.le ht5.le hr3 hOo hfar hJ1 hJI hs' (by linarith)
        (by linarith) hχ' hΘ hs hy v
  exact ⟨T, hT', hTs, fun B₁ β₂ hβ₂ => hTt ▸
    hΘ.confinedTuples_subset hsplit hs' hOo (by linarith) hr3 hβ hβ₂ (by linarith)⟩

end FurtherTheory.FloerNaturality

end
