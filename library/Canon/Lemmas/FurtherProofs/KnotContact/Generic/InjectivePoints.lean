import Canon.Lemmas.FurtherProofs.HolomorphicCurve.Repeats
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.NearCylinder
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.OffLink
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.OneScale
/-
Injective points of holomorphic discs with boundary on the Legendrian link.
-/

/-!
# Injective points

A disc that is not contained in a plane over a line of the Reeb flow has an open set of points with
unit covectors that no other point of the disc comes near.  Otherwise all points of a strip near
infinity would have the unit covector of another point, with one quotient of the sizes, and the
strip would be in the plane over the line of the chord.

## Main definitions

* `KnotContact.LinkDisc.chordPoints`: the points of the chords of a disc.
* `KnotContact.LinkDisc.freePoints`: the points off the chords without tangency.

## Main results

* `KnotContact.LinkDisc.exists_isOpen_separated`: injectivity near the positive end.
-/

open Set Filter Topology Bornology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}

namespace LinkDisc

variable (D : LinkDisc K p J)

/-- The points of the chords of a disc. -/
def chordPoints : Set Phase :=
  D.top.segment ∪ ⋃ i, (D.chord i).segment

theorem isClosed_chordPoints : IsClosed D.chordPoints :=
  D.top.isCompact_segment.isClosed.union
    (isClosed_iUnion_of_finite fun i => (D.chord i).isCompact_segment.isClosed)

/-- A point of a disc with a unit covector that no other point has and that is on no chord is far
from the other points. -/
theorem exists_nhds_separated {z : ℂ} (hz : unitCovector (D.toFun z) ∉ D.chordPoints)
    (hp : ∀ z' ∈ puncturedHalf D.puncture,
      unitCovector (D.toFun z') = unitCovector (D.toFun z) → z' = z) {O : Set ℂ} (hO : O ∈ 𝓝 z) :
    ∃ V ∈ 𝓝 (unitCovector (D.toFun z)), ∀ z' ∈ puncturedHalf D.puncture,
      unitCovector (D.toFun z') ∈ V → z' ∈ O := by
  by_contra! h
  have hbot : (comap (fun z => unitCovector (D.toFun z)) (𝓝 (unitCovector (D.toFun z))) ⊓
      𝓟 (puncturedHalf D.puncture \ O)).NeBot :=
    inf_principal_neBot_iff.2 fun U ⟨V, hV, hVU⟩ => by
      obtain ⟨z', h1, h2, h3⟩ := h V hV
      exact ⟨z', hVU h2, h1, h3⟩
  set l := @Ultrafilter.of _ _ hbot
  have hl := @Ultrafilter.of_le _ _ hbot
  have hl1 : Tendsto (fun z => unitCovector (D.toFun z)) l (𝓝 (unitCovector (D.toFun z))) :=
    tendsto_iff_comap.2 (hl.trans inf_le_left)
  have hl2 : ∀ᶠ z' in l, z' ∈ puncturedHalf D.puncture \ O :=
    le_principal_iff.1 (hl.trans inf_le_right)
  rcases D.exists_limit l (hl2.mono fun _ h => h.1) with ⟨z₁, h1, h2, h3⟩ | ⟨i, ⟨y, hy, h1⟩, -⟩ |
    ⟨-, ⟨y, hy, h1⟩, -⟩
  · have h4 := (continuousAt_unitCovector (D.fibre_ne_zero z₁ h1)).tendsto.comp h3
    have h5 := hp z₁ h1 (tendsto_nhds_unique h4 hl1)
    obtain ⟨w, hw, hw'⟩ := (hl2.and (h2 (h5 ▸ hO))).exists
    exact hw.2 hw'
  · exact hz (Or.inr (mem_iUnion.2 ⟨i, tendsto_nhds_unique h1 hl1 ▸ hy⟩))
  · exact hz (Or.inl (tendsto_nhds_unique h1 hl1 ▸ hy))

theorem continuousAt_unitCovector_comp {z : ℂ} (hz : 0 < z.im) :
    ContinuousAt (fun y => unitCovector (D.toFun y)) z :=
  (continuousAt_unitCovector (D.fibre_ne_zero z (D.mem_puncturedHalf hz))).comp
    (D.isHolomorphicOn.1.contDiffAt (isOpen_upper.mem_nhds hz)).continuousAt

/-- Points of a disc whose sizes have a limit other than zero have a limit in its domain. -/
theorem exists_limit_of_tendsto_norm {l : Ultrafilter ℂ}
    (hl : ∀ᶠ z in l, z ∈ puncturedHalf D.puncture) {r : ℝ} (hr : r ≠ 0)
    (h : Tendsto (fun z => ‖(D.toFun z).2‖) l (𝓝 r)) :
    ∃ z ∈ puncturedHalf D.puncture, ↑l ≤ 𝓝 z ∧ Tendsto D.toFun l (𝓝 (D.toFun z)) := by
  rcases D.exists_limit l hl with h1 | ⟨i, -, h1⟩ | ⟨-, -, h1⟩
  · exact h1
  · split_ifs at h1
    · exact absurd h1 (not_tendsto_atTop_of_tendsto_nhds h)
    · exact absurd (tendsto_nhds_unique h h1) hr
  · exact absurd h1 (not_tendsto_atTop_of_tendsto_nhds h)

theorem continuous_scaleFibre (c : ℝ) : Continuous (scaleFibre c) :=
  continuous_fst.prodMk (continuous_snd.const_smul c)

/-- The points of a disc that are over points of a compact set form a compact set. -/
theorem isCompact_partners {C : Set ℂ} (hC : IsCompact C) (hCu : C ⊆ {z | 0 < z.im}) {c : ℝ}
    (hc : 0 < c) : IsCompact {z' | z' ∈ puncturedHalf D.puncture ∧
      ∃ z ∈ C, D.toFun z' = scaleFibre c (D.toFun z)} := by
  refine isCompact_iff_ultrafilter_le_nhds.2 fun l hl => ?_
  rw [le_principal_iff] at hl
  choose! ψ hψ hψ' using fun z' (h : z' ∈ {z' | z' ∈ puncturedHalf D.puncture ∧
    ∃ z ∈ C, D.toFun z' = scaleFibre c (D.toFun z)}) => h.2
  obtain ⟨z₂, hz₂, hlim⟩ := hC.ultrafilter_le_nhds (l.map ψ)
    (le_principal_iff.2 (mem_map.2 (mem_of_superset hl fun z' hz' => hψ z' hz')))
  have h1 : Tendsto (fun z' => D.toFun (ψ z')) l (𝓝 (D.toFun z₂)) :=
    (D.isHolomorphicOn.1.contDiffAt
      (isOpen_upper.mem_nhds (hCu hz₂))).continuousAt.tendsto.comp hlim
  have h2 : Tendsto D.toFun l (𝓝 (scaleFibre c (D.toFun z₂))) :=
    (((continuous_scaleFibre c).tendsto _).comp h1).congr'
      (eventually_of_mem hl fun z' hz' => (hψ' z' hz').symm)
  have h0 : (scaleFibre c (D.toFun z₂)).2 ≠ 0 :=
    smul_ne_zero hc.ne' (D.fibre_ne_zero z₂ (D.mem_puncturedHalf (hCu hz₂)))
  have h5 : Tendsto (fun z => ‖(D.toFun z).2‖) l (𝓝 ‖(scaleFibre c (D.toFun z₂)).2‖) :=
    ((continuous_snd.tendsto _).comp h2).norm
  obtain ⟨z₁, hz₁, h3, h4⟩ := D.exists_limit_of_tendsto_norm (eventually_of_mem hl fun _ h => h.1)
    (norm_ne_zero_iff.2 h0) h5
  exact ⟨z₁, ⟨hz₁, z₂, hz₂, tendsto_nhds_unique h4 h2⟩, h3⟩

theorem unitCovector_mem_link {x : Phase} (hx : x ∈ conormalCone K ∪ fibreCone p) :
    unitCovector x ∈ unitConormal K ∪ unitFibre p := by
  have h : x.2 ≠ 0 → ‖‖x.2‖⁻¹ • x.2‖ = 1 := fun h0 => by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
  rcases hx with ⟨h0, s, h1, h2⟩ | ⟨h1, h0⟩
  · exact Or.inl ⟨s, h1, h h0, by rw [unitCovector, real_inner_smul_left, h2, mul_zero]⟩
  · exact Or.inr ⟨h1, h h0⟩

/-- A point with a unit covector off the link is no boundary point. -/
theorem im_pos_of_notMem {z : ℂ} (hz : z ∈ puncturedHalf D.puncture)
    (h : unitCovector (D.toFun z) ∉ unitConormal K ∪ unitFibre p) : 0 < z.im := by
  refine lt_of_le_of_ne hz.1 fun h0 => h (unitCovector_mem_link ?_)
  have h1 : z = (z.re : ℂ) := Complex.ext rfl h0.symm
  rw [h1]
  exact D.boundary z.re fun i hi => hz.2 i (by rw [h1, hi])

/-- There is a strip about some height that a disc maps far out off the link and near the chord. -/
theorem exists_strip {b C δ R : ℝ} (h : D.IsNearCylinder b C δ R) {V : Set Phase}
    (hV : V ∈ 𝓝ˢ D.top.segment) :
    ∃ h₀ r R' : ℝ, 0 < r ∧ r < h₀ ∧ h₀ + r < Real.pi ∧ R ≤ R' ∧
      ∀ w : ℂ, |w.im - h₀| < r → R' < w.re →
        unitCovector (D.toFun (Complex.exp w)) ∈ V \ (unitConormal K ∪ unitFibre p) := by
  obtain ⟨t, ht, hoff⟩ := exists_reebFlow_notMem K p D.top.norm_start D.top.length_pos
  set h₀ := t / D.top.length * Real.pi with hh₀
  have hT := D.top.length_pos
  have h1 : 0 < h₀ := mul_pos (div_pos ht.1 hT) Real.pi_pos
  have h2 : h₀ < Real.pi := mul_lt_of_lt_one_left Real.pi_pos ((div_lt_one hT).2 ht.2)
  set l : Filter ℂ := comap Complex.re atTop ⊓ comap Complex.im (𝓝 h₀)
  have hre : Tendsto Complex.re l atTop := tendsto_iff_comap.2 inf_le_left
  have him : Tendsto Complex.im l (𝓝 h₀) := tendsto_iff_comap.2 inf_le_right
  have h3 := h.tendsto_unitCovector hre ((him.eventually (Ioo_mem_nhds h1 h2)).mono fun w hw =>
    ⟨hw.1.le, hw.2.le⟩) him
  have h4 : h₀ / Real.pi * D.top.length = t := by
    rw [hh₀, mul_div_cancel_right₀ _ Real.pi_ne_zero, div_mul_cancel₀ _ hT.ne']
  rw [h4] at h3
  have h5 := h3.eventually (inter_mem (mem_nhdsSet_iff_forall.1 hV _
    ⟨t, Ioo_subset_Icc_self ht, rfl⟩) ((((isCompact_unitConormal K).isClosed.union
      (isClosed_unitFibre p)).isOpen_compl).mem_nhds hoff))
  obtain ⟨⟨a, ε⟩, ⟨-, hε⟩, h6⟩ := ((atTop_basis.comap Complex.re).inf
    (Metric.nhds_basis_ball.comap Complex.im)).eventually_iff.1 h5
  refine ⟨h₀, min (ε / 2) (min (h₀ / 2) ((Real.pi - h₀) / 2)), max R a, ?_, ?_, ?_, le_max_left _ _,
    fun w hw hwR => h6 ⟨((le_max_right R a).trans hwR.le : a ≤ w.re), ?_⟩⟩
  · exact lt_min (half_pos hε) (lt_min (half_pos h1) (half_pos (sub_pos.2 h2)))
  · exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self h1)
  · have := (min_le_right (ε / 2) _).trans (min_le_right (h₀ / 2) ((Real.pi - h₀) / 2))
    linarith
  · have := hw.trans_le (min_le_left _ _)
    simp only [mem_preimage, Metric.mem_ball, Real.dist_eq]
    linarith

/-- The points off the chords at which a disc is not tangent to the plane over the line of the Reeb
flow. -/
def freePoints : Set ℂ :=
  {z | 0 < z.im ∧ fderiv ℝ D.toFun z Complex.I ∉ reebPlane (D.toFun z) ∧
    unitCovector (D.toFun z) ∉ D.chordPoints}

section Tangency

variable {D} (hne : ∃ z ∈ puncturedHalf D.puncture,
  fderivWithin ℝ D.toFun upperHalf z Complex.I ∉ reebPlane (D.toFun z))

include hne

theorem isOpen_freePoints : IsOpen D.freePoints := by
  refine isOpen_iff_mem_nhds.2 fun z ⟨h1, h2, h3⟩ => ?_
  have h4 := D.eventually_notMem_reebPlane hne h1
  rw [eventually_nhdsWithin_iff] at h4
  filter_upwards [isOpen_upper.mem_nhds h1, h4,
    (D.continuousAt_unitCovector_comp h1).preimage_mem_nhds
      (D.isClosed_chordPoints.isOpen_compl.mem_nhds h3)] with y h5 h6 h7
  refine ⟨h5, ?_, h7⟩
  by_cases hy : y = z
  exacts [hy ▸ h2, h6 hy]

/-- Every open set contains an open set of points off finitely many lines of the Reeb flow. -/
theorem exists_isOpen_forall_ne {O : Set ℂ} (hO : IsOpen O) (hO0 : O.Nonempty)
    (hOu : O ⊆ {z | 0 < z.im}) {Y : Set Phase} (hY : Y.Finite) (hY1 : ∀ y ∈ Y, ‖y.2‖ = 1) :
    ∃ O' ⊆ O, IsOpen O' ∧ O'.Nonempty ∧
      ∀ y ∈ Y, ∀ z ∈ O', ∀ t, unitCovector (D.toFun z) ≠ reebFlow t y := by
  induction Y, hY using Set.Finite.induction_on with
  | empty => exact ⟨O, subset_rfl, hO, hO0, by simp⟩
  | @insert y Y _ _ ih =>
    obtain ⟨O', h1, h2, h3, h4⟩ := ih fun y' hy' => hY1 y' (mem_insert_of_mem _ hy')
    have hy := hY1 y (mem_insert _ _)
    obtain ⟨z, hz, hzy⟩ := D.exists_unitCovector_ne hne h2 h3 (h1.trans hOu) hy
    have h5 : IsClosed (range fun t => reebFlow t y) := by
      have h6 : (range fun t => reebFlow t y) =
          {x | x = reebFlow ⟪x.1 - y.1, y.2⟫ y} := by
        refine Subset.antisymm ?_ fun x hx => ⟨_, hx.symm⟩
        rintro _ ⟨t, rfl⟩
        simp [reebFlow, real_inner_smul_left, hy]
      rw [h6]
      exact isClosed_eq continuous_id (by unfold reebFlow; fun_prop)
    obtain ⟨U, hU, hUo, hzU⟩ := mem_nhds_iff.1 (inter_mem (h2.mem_nhds hz)
      ((D.continuousAt_unitCovector_comp (hOu (h1 hz))).preimage_mem_nhds
        (h5.isOpen_compl.mem_nhds fun ⟨t, ht⟩ => hzy t ht.symm)))
    refine ⟨U, fun x hx => h1 (hU hx).1, hUo, ⟨z, hzU⟩, fun y' hy' x hx t ht => ?_⟩
    rcases mem_insert_iff.1 hy' with rfl | hy'
    exacts [(hU hx).2 ⟨t, ht.symm⟩, h4 y' hy' x (hU hx).1 t ht]

/-- Every open set contains points off the chords at which the disc is not tangent to the plane over
the line of the Reeb flow. -/
theorem exists_mem_freePoints {O : Set ℂ} (hO : IsOpen O) (hO0 : O.Nonempty)
    (hOu : O ⊆ {z | 0 < z.im}) : (O ∩ D.freePoints).Nonempty := by
  obtain ⟨O', h1, h2, ⟨z, hz⟩, h4⟩ := exists_isOpen_forall_ne hne hO hO0 hOu
    (((finite_range fun i => (D.chord i).start)).insert D.top.start) (by
      rintro _ (rfl | ⟨i, rfl⟩)
      exacts [D.top.norm_start, (D.chord i).norm_start])
  obtain ⟨y, hy, hyO⟩ := ((D.eventually_notMem_reebPlane hne (hOu (h1 hz))).and
    (nhdsWithin_le_nhds (h2.mem_nhds hz))).exists
  refine ⟨y, h1 hyO, hOu (h1 hyO), hy, ?_⟩
  rintro (⟨t, -, ht⟩ | h)
  · exact h4 _ (mem_insert _ _) y hyO t ht.symm
  · obtain ⟨i, t, -, ht⟩ := mem_iUnion.1 h
    exact h4 _ (mem_insert_of_mem _ ⟨i, rfl⟩) y hyO t ht.symm

/-- Near a point that is far from the others all points are so. -/
theorem exists_isOpen_of_injective {z : ℂ} (hz : z ∈ D.freePoints)
    (hp : ∀ z' ∈ puncturedHalf D.puncture,
      unitCovector (D.toFun z') = unitCovector (D.toFun z) → z' = z) {M : Set ℂ} (hM : M ∈ 𝓝 z) :
    ∃ U ⊆ M, IsOpen U ∧ U.Nonempty ∧ U ⊆ {z | 0 < z.im} ∧ ∀ z ∈ U,
      fderiv ℝ D.toFun z Complex.I ∉ reebPlane (D.toFun z) ∧
      ∀ O ∈ 𝓝 z, ∃ V ∈ 𝓝 (D.toFun z), ∀ z' ∈ puncturedHalf D.puncture, ∀ c > 0,
        scaleFibre c (D.toFun z') ∈ V → z' ∈ O := by
  obtain ⟨N, hN, hinj⟩ := D.exists_injOn hz.1 hz.2.1
  obtain ⟨V, hV, hVN⟩ := D.exists_nhds_separated hz.2.2 hp hN
  obtain ⟨U', hU', hUo, hzU⟩ := mem_nhds_iff.1 (inter_mem (inter_mem (inter_mem hN
    ((isOpen_freePoints hne).mem_nhds hz)) ((D.continuousAt_unitCovector_comp hz.1) hV)) hM)
  have hU := fun y hy => (hU' (a := y) hy).1
  refine ⟨U', fun y hy => (hU' hy).2, hUo, ⟨z, hzU⟩, fun y hy => (hU y hy).1.2.1,
    fun y hy => ⟨(hU y hy).1.2.2.1, fun O hO => ?_⟩⟩
  obtain ⟨W, hW, hWO⟩ := D.exists_nhds_separated (hU y hy).1.2.2.2 (fun z' h1 h2 =>
    hinj (hVN z' h1 (h2 ▸ (hU y hy).2)) (hU y hy).1.1 h2) hO
  refine ⟨unitCovector ⁻¹' W, (continuousAt_unitCovector (D.fibre_ne_zero y
    (D.mem_puncturedHalf (hU y hy).1.2.1))) hW, fun z' h1 c hc h2 => hWO z' h1 ?_⟩
  rwa [mem_preimage, unitCovector_scaleFibre hc] at h2

/-- If far out all points are over others, all points of a strip are over others by one scaling. -/
theorem exists_repeat {M : Set ℂ} (hM : IsOpen M) (hM0 : M.Nonempty) (hMc : IsPreconnected M)
    (hMu : M ⊆ {z | 0 < z.im}) (himm : ∀ z ∈ M, fderiv ℝ D.toFun z ≠ 0)
    (hoff : ∀ z ∈ M, unitCovector (D.toFun z) ∉ unitConormal K ∪ unitFibre p)
    (hp : ∀ z ∈ M ∩ D.freePoints, ∃ z' ∈ puncturedHalf D.puncture,
      unitCovector (D.toFun z') = unitCovector (D.toFun z) ∧ z' ≠ z) :
    ∃ c > 0, ∀ z ∈ M, ∃ z' : ℂ, 0 < z'.im ∧ z' ≠ z ∧ D.toFun z' = scaleFibre c (D.toFun z) := by
  have h0 : ∀ z : ℂ, 0 < z.im → (D.toFun z).2 ≠ 0 := fun z hz =>
    D.fibre_ne_zero z (D.mem_puncturedHalf hz)
  obtain ⟨O', hO'O, hO', hO'0, c, hc, hrep⟩ := exists_repeat_with_one_scale D.cylindrical
    isOpen_upper D.isHolomorphicOn h0
    (fun z hz => (D.eventually_notMem_reebPlane hne hz).frequently.filter_mono nhdsWithin_le_nhds)
    (hM.inter (isOpen_freePoints hne)) (exists_mem_freePoints hne hM hM0 hMu)
    (fun z hz => hMu hz.1) fun z hz => by
      obtain ⟨z', h1, h2, h3⟩ := hp z hz
      have h4 := D.im_pos_of_notMem h1 (h2 ▸ hoff z hz.1)
      exact ⟨z', h4, h3, exists_eq_scaleFibre (h0 z' h4) (h0 z (hMu hz.1)) h2⟩
  have hg := D.cylindrical.isHolomorphicOn_scaleFibre hM (D.isHolomorphicOn.mono hMu)
    (fun z hz => h0 z (hMu hz)) hc
  refine ⟨c, hc, HolomorphicCurve.exists_repeat_of_isPreconnected (J := J) (X := {x | x.2 ≠ 0})
    (isOpen_ne.preimage continuous_snd) D.cylindrical.contDiffOn D.cylindrical.apply_apply
    isOpen_upper hM hMc D.isHolomorphicOn hg h0 (fun z hz h1 => ?_) (fun z hz => ?_)
    (fun C hCM hC => ?_) hO' hO'0 (fun z hz => (hO'O hz).1) hrep⟩
  · have h2 : HasFDerivAt (fun z => scaleFibre c (D.toFun z)) (0 : ℂ →L[ℝ] Phase) z :=
      h1 ▸ ((hg.1.contDiffAt (hM.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    have h3 := ((ContinuousLinearMap.id ℝ Space).prodMap
      (c⁻¹ • ContinuousLinearMap.id ℝ Space)).hasFDerivAt.comp z h2
    have h4 : (((ContinuousLinearMap.id ℝ Space).prodMap (c⁻¹ • ContinuousLinearMap.id ℝ Space)) ∘
        fun z => scaleFibre c (D.toFun z)) = D.toFun := by
      funext w
      simp [scaleFibre, smul_smul, inv_mul_cancel₀ hc.ne']
    rw [h4, ContinuousLinearMap.comp_zero] at h3
    exact himm z hz h3.fderiv
  · by_cases hc1 : c = 1
    · exact Or.inr (Eventually.of_forall fun y => by simp [hc1, scaleFibre])
    · refine Or.inl fun h1 => ?_
      have h2 : (D.toFun z).2 = c • (D.toFun z).2 := congrArg Prod.snd h1
      have h3 : (1 - c) • (D.toFun z).2 = 0 := by rw [sub_smul, one_smul, ← h2, sub_self]
      exact (smul_ne_zero (sub_ne_zero.2 (Ne.symm hc1)) (h0 z (hMu hz))) h3
  · refine ⟨{z' | z' ∈ puncturedHalf D.puncture ∧ ∃ z ∈ C, D.toFun z' = scaleFibre c (D.toFun z)},
      fun z' ⟨h1, z, hz, h2⟩ => ?_, D.isCompact_partners hC (hCM.trans hMu) hc,
      fun z hz z' hz' h1 => ⟨D.mem_puncturedHalf hz', z, hz, h1⟩⟩
    exact D.im_pos_of_notMem h1 (by rw [h2, unitCovector_scaleFibre hc]; exact hoff z (hCM hz))

end Tangency

/-- **Injectivity near the positive end.**  A disc that is not contained in a plane over a line of
the Reeb flow has an open set of points near the chord at infinity which no other point of the disc
comes near, translations in the symplectisation admitted. -/
theorem exists_isOpen_separated_of_mem_nhdsSet (D : LinkDisc K p J)
    (hD : D.IsDifferentialShape ∨ D.IsProductShape)
    (hne : ∃ z ∈ puncturedHalf D.puncture,
      fderivWithin ℝ D.toFun upperHalf z Complex.I ∉ reebPlane (D.toFun z)) {V : Set Phase}
    (hV : V ∈ 𝓝ˢ D.top.segment) :
    ∃ U ⊆ {z | unitCovector (D.toFun z) ∈ V}, IsOpen U ∧ U.Nonempty ∧ U ⊆ {z | 0 < z.im} ∧
      ∀ z ∈ U, fderiv ℝ D.toFun z Complex.I ∉ reebPlane (D.toFun z) ∧
        ∀ O ∈ 𝓝 z, ∃ V ∈ 𝓝 (D.toFun z), ∀ z' ∈ puncturedHalf D.puncture, ∀ c > 0,
          scaleFibre c (D.toFun z') ∈ V → z' ∈ O := by
  obtain ⟨b, C, δ, R, h⟩ := D.exists_isNearCylinder
  obtain ⟨h₀, r, R', hr, h1, h2, hR, hoff⟩ := D.exists_strip h hV
  have hstrip : ∀ {s a : ℝ}, 0 < s → s ≤ r →
      IsOpen (Complex.exp '' {w | |w.im - h₀| < s ∧ a < w.re}) ∧
      (Complex.exp '' {w | |w.im - h₀| < s ∧ a < w.re}).Nonempty ∧
      Complex.exp '' {w | |w.im - h₀| < s ∧ a < w.re} ⊆ {z | 0 < z.im} := by
    intro s a hs hsr
    refine ⟨Complex.isOpenMap_exp _ ((isOpen_lt (f := fun w : ℂ => |w.im - h₀|) (by fun_prop)
      continuous_const).inter (isOpen_lt continuous_const Complex.continuous_re)),
      ⟨_, ⟨a + 1, h₀⟩, ⟨by simpa using hs, lt_add_one a⟩, rfl⟩, ?_⟩
    rintro _ ⟨w, ⟨hw, -⟩, rfl⟩
    have := abs_lt.1 hw
    rw [mem_ofPred_eq, Complex.exp_im]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  obtain ⟨hM, hM0, hMu⟩ := hstrip (a := R') hr le_rfl
  set M : Set ℂ := Complex.exp '' {w | |w.im - h₀| < r ∧ R' < w.re}
  by_cases hcase : ∃ z ∈ M ∩ D.freePoints, ∀ z' ∈ puncturedHalf D.puncture,
      unitCovector (D.toFun z') = unitCovector (D.toFun z) → z' = z
  · obtain ⟨z, hz, hz'⟩ := hcase
    obtain ⟨U, hU, h3⟩ := exists_isOpen_of_injective hne hz.2 hz' (hM.mem_nhds hz.1)
    refine ⟨U, fun y hy => ?_, h3⟩
    obtain ⟨w, ⟨hw, hwR⟩, rfl⟩ := hU hy
    exact (hoff w hw hwR).1
  push Not at hcase
  have hMc : IsPreconnected M := by
    have h3 : {w : ℂ | |w.im - h₀| < r ∧ R' < w.re} =
        Complex.imLm ⁻¹' Metric.ball h₀ r ∩ Complex.reLm ⁻¹' Ioi R' := by
      ext w
      simp [Real.dist_eq]
    refine (Convex.isPreconnected ?_).image _ Complex.continuous_exp.continuousOn
    rw [h3]
    exact ((convex_ball h₀ r).linear_preimage _).inter ((convex_Ioi R').linear_preimage _)
  obtain ⟨c, hc, hp⟩ := exists_repeat hne hM hM0 hMc hMu
    (by
      rintro _ ⟨w, ⟨hw, hwR⟩, rfl⟩
      have := abs_lt.1 hw
      exact (h.mono hR).fderiv_ne_zero ⟨by linarith, by linarith⟩ hwR)
    (by
      rintro _ ⟨w, ⟨hw, hwR⟩, rfl⟩
      exact (hoff w hw hwR).2) hcase
  obtain ⟨R₃, hR₃⟩ := (h.mono hR).exists_eq_reebFlow hD hr h1 h2 hc fun w hw hwR =>
    hp _ ⟨w, ⟨hw, hwR⟩, rfl⟩
  obtain ⟨hN, hN0, hNu⟩ := hstrip (s := r / 4) (a := R₃) (by positivity) (by linarith)
  obtain ⟨_, ⟨w, ⟨hw, hwR⟩, rfl⟩, hz⟩ := D.exists_unitCovector_ne hne hN hN0 hNu D.top.norm_start
  obtain ⟨t, ht⟩ := hR₃ w hw hwR
  exact absurd ht (hz t)

/-- A disc that is not contained in a plane over a line of the Reeb flow has an open set of points
which no other point of the disc comes near. -/
theorem exists_isOpen_separated (D : LinkDisc K p J)
    (hD : D.IsDifferentialShape ∨ D.IsProductShape)
    (hne : ∃ z ∈ puncturedHalf D.puncture,
      fderivWithin ℝ D.toFun upperHalf z Complex.I ∉ reebPlane (D.toFun z)) :
    ∃ U : Set ℂ, IsOpen U ∧ U.Nonempty ∧ U ⊆ {z | 0 < z.im} ∧ ∀ z ∈ U,
      fderiv ℝ D.toFun z Complex.I ∉ reebPlane (D.toFun z) ∧
      ∀ O ∈ 𝓝 z, ∃ V ∈ 𝓝 (D.toFun z), ∀ z' ∈ puncturedHalf D.puncture, ∀ c > 0,
        scaleFibre c (D.toFun z') ∈ V → z' ∈ O :=
  (D.exists_isOpen_separated_of_mem_nhdsSet hD hne univ_mem).imp fun _ h => h.2

end LinkDisc

end KnotContact
