/-
An instanton that is not regular: the product connection on the round cylinder.
-/
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Canon.InstantonFloer.Webs.Cobordism
import Canon.Lemmas.InstantonFloer.Webs.CylinderModel
import Canon.Lemmas.InstantonFloer.Webs.FlatCylinder
import Canon.Lemmas.InstantonFloer.Webs.NoPerturbation

/-!
# The product connection on the round cylinder is an irregular instanton

The line times the round 3-sphere, marked everywhere and with no arc, is a cobordism from the
sphere to itself.  Its product connection is an instanton.  It is not regular: a function of time
with non-zero integral is no divergence of a 1-form that decays at both ends, by the divergence
theorem on growing boxes in a stereographic chart.
-/

noncomputable section

namespace GaugeAnalysis.WebIrregular

open scoped Manifold ContDiff Matrix Topology
open Set Filter MeasureTheory InstantonWeb
open InstantonWeb.FlatModel InstantonWeb.SphereModel InstantonWeb.CylinderModel

attribute [local instance] InstantonWeb.SphereModel.fact_four

/-! ### Product bundles and connections -/

section Product

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] (A : BifoldAtlas n I M ∅)

/-- The product bundle of a bifold without local groups. -/
def productBundle (hA : ∀ i, A.axes i = ∅) : BifoldBundle A where
  transition _ _ _ _ := 1
  isRotation _ _ _ _ _ _ _ := isRotation_one
  transition_self _ _ _ := rfl
  transition_comp _ _ _ _ _ _ _ _ _ _ _ := mul_one 1
  exists_extension _ _ _ _ _ := ⟨fun _ => 1, contDiffOn_const, fun _ _ _ => rfl⟩
  nontrivial_action i _ _ _ hs hne := absurd (mem_signGroup_empty.1 (hA i ▸ hs)) hne

/-- Its lift, with one piece for each chart. -/
def productLift (hA : ∀ i, A.axes i = ∅) :
    SpinLift (productBundle A hA) ((univ : Set M) \ (∅ ∪ ∅)) where
  pieces := range fun i => (i, A.domain i)
  isOpen_piece p hp := by
    obtain ⟨i, rfl⟩ := hp
    exact ⟨A.isOpen_domain i, fun x hx => ⟨⟨hx, (hA i).symm ▸ isFree_empty x⟩, by simp⟩⟩
  exists_piece m _ := by
    obtain ⟨i, x, hx, e⟩ := A.exists_chart m
    exact ⟨_, ⟨i, rfl⟩, x, hx, e⟩
  lift _ _ _ _ := 1
  liftsRotation _ _ _ _ _ _ _ _ _ := liftsRotation_one
  lift_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ := mul_one 1
  continuousOn_lift _ _ _ _ _ _ _ := continuousOn_const

/-- The product connection with its marking. -/
def productMarked (hA : ∀ i, A.axes i = ∅) : MarkedConnection A univ ∅ where
  bundle := productBundle A hA
  form := 0
  isConnection := by
    refine ⟨fun _ _ => contDiffOn_const, fun _ _ _ => rfl, fun _ _ _ => ?_,
      fun i j U ψ _ r _ _ μ => ?_⟩
    · show star (0 : End3) = -0
      rw [star_zero_end, neg_zero]
    · simp [productBundle, pderiv, smul_zero_end]
  spin := productLift A hA
  isMarking := ⟨rfl, fun _ hm => hm.1.1.elim⟩

/-- The product connection is flat. -/
theorem curvature_zero (i : A.Index) (x : Coord n) (μ ν : Fin n) :
    curvature (0 : FrameOneForm A) i x μ ν = 0 := by
  simp [curvature, pderiv]

end Product

/-- A vanishing 2-form has no self-dual part. -/
theorem selfDualPart_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {S : Set (ℝ × M)} {A : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod I) (ℝ × M) S}
    (g : BifoldMetric A) {β : FrameTwoForm A} (hβ : ∀ i z μ ν, β i z μ ν = 0) (i : A.Index)
    (z : Coord 4) (μ ν : Fin 4) : selfDualPart g β i z μ ν = 0 := by
  simp [selfDualPart, starFour, hβ, smul_zero_end]

/-! ### The round cylinder as a cobordism -/

/-- The charts of the round cylinder. -/
abbrev roundCharts : BifoldAtlas 4 lineModel (ℝ × Sphere3) ∅ :=
  cylinderAtlas ∅ signGroup_empty_eq (by simp)

theorem axes_roundCharts (i : roundCharts.Index) : roundCharts.axes i = ∅ := rfl

theorem axes_sphereCharts (b : sphereCharts.Index) : sphereCharts.axes b = ∅ := rfl

/-- A change of charts of the cylinder keeps time, is a change of charts of the sphere in space
and has a block Jacobian. -/
theorem lift_spec {i j : roundCharts.Index} {U : Set (Coord 4)} {ψ : Coord 4 → Coord 4}
    (hl : roundCharts.IsLift i j U ψ) {r : Coord 4} (hr : r ∈ U) :
    ψ r 0 = r 0 ∧ spaceProj (ψ r) = changeMap i.1 j.1 (spaceProj r) ∧
      jacobian ψ r = blockOne (jacobian (changeMap i.1 j.1) (spaceProj r)) ∧
      ∃ V, sphereCharts.IsLift i.1 j.1 V (changeMap i.1 j.1) ∧ spaceProj r ∈ V := by
  obtain ⟨hU, -, -, -, he⟩ := hl
  have eψ : ∀ q ∈ U, ψ q = cylinderChange i.1 j.1 q := fun q hq => by
    have h1 : (ψ q) 0 = q 0 := congrArg Prod.fst (he q hq)
    have h2 : signedPoint (standardSigns j.1) (spaceProj (ψ q)) =
      signedPoint (standardSigns i.1) (spaceProj q) := congrArg Prod.snd (he q hq)
    refine (splitTime.left_inv (ψ q)).symm.trans ?_
    change joinTime (ψ q 0) (spaceProj (ψ q)) = _
    rw [h1, cylinderChange, changeMap, ← h2, coords_signedPoint]
  have hh : (signedPoint (standardSigns i.1) (spaceProj r) : Four) ∈
      half (standardSigns j.1) := by
    rw [← show signedPoint (standardSigns j.1) (spaceProj (ψ r)) =
      signedPoint (standardSigns i.1) (spaceProj r) from congrArg Prod.snd (he r hr)]
    exact signedPoint_mem_half _ _
  have hV : IsOpen ((fun x => (signedPoint (standardSigns i.1) x : Four)) ⁻¹'
      half (standardSigns j.1)) := (isOpen_half _).preimage (contDiff_signedPoint _).continuous
  have hc : ContDiffOn ℝ ∞ (changeMap i.1 j.1)
      ((fun x => (signedPoint (standardSigns i.1) x : Four)) ⁻¹' half (standardSigns j.1)) :=
    (contDiffOn_coords _).comp (contDiff_signedPoint _).contDiffOn fun _ h => h
  refine ⟨congrArg Prod.fst (he r hr), ?_, ?_, _,
    ⟨hV, subset_univ _, fun _ _ => mem_univ _, hc, fun q hq => signedPoint_coords _ hq⟩, hh⟩
  · rw [eψ r hr]
    exact coord_ext fun _ => rfl
  · rw [← jacobian_cylinderChange i.1 j.1
      ((hc.contDiffAt (hV.mem_nhds hh)).differentiableAt (by simp))]
    have e : ψ =ᶠ[𝓝 r] cylinderChange i.1 j.1 := by
      filter_upwards [hU.mem_nhds hr] with q hq using eψ q hq
    simp only [jacobian, e.fderiv_eq]

theorem isOriented_roundCharts : roundCharts.IsOriented := fun i j U ψ hl r hr => by
  obtain ⟨-, -, e, V, hV, hrV⟩ := lift_spec hl hr
  rw [e, det_blockOne]
  exact isOriented_sphereCharts _ _ _ _ hV _ hrV

/-- No perturbation of an end, switched on in a collar of length one. -/
def roundEndPerturbation : EndPerturbation sphereCharts (univ : Set Sphere3) ∅ where
  cutoff s := Real.smoothTransition (2 * s - 1)
  bump _ := 0
  auxiliary := []
  contDiff := ⟨Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub
    contDiff_const), contDiff_const⟩
  cutoff_near := ⟨1 / 2, by norm_num, fun s h =>
    Real.smoothTransition.zero_of_nonpos (by linarith)⟩
  bump_near _ _ := rfl
  far s h := ⟨Real.smoothTransition.one_of_one_le (by linarith), rfl⟩

/-- The round cylinder is an end over each of its windows of time. -/
def roundEnd (o : Option Bool) : ProductEnd roundCylinder sphereMetric (window o) where
  index c := (c, o)
  axes_index _ := rfl
  domain_index _ := rfl
  chart_index c t _ x _ := by
    change ((timeCons t x) 0, signedPoint (standardSigns c) (spaceProj (timeCons t x))) = _
    rw [show spaceProj (timeCons t x) = x from coord_ext fun _ => rfl]
    rfl
  gram_index c t _ x _ := by
    change blockOne (roundGram (spaceProj (timeCons t x))) = _
    rw [show spaceProj (timeCons t x) = x from coord_ext fun _ => rfl]
    rfl

/-- The line times the round sphere as a cobordism from the sphere to itself. -/
def roundCobordism :
    CylinderCobordism sphereMetric ([] : Perturbation sphereCharts univ ∅) sphereMetric
      ([] : Perturbation sphereCharts univ ∅) (∅ : Set (ℝ × Sphere3)) univ ∅ where
  atlas := roundCharts
  isOriented := isOriented_roundCharts
  convex_domain i := FlatCylinder.convex_window i.2
  metric := roundCylinder
  left := roundEnd (some false)
  right := roundEnd (some true)
  marking_left _ _ := ⟨rfl, rfl⟩
  marking_right _ _ := ⟨rfl, rfl⟩
  leftCollar := 1
  rightCollar := 1
  collar_pos := ⟨one_pos, one_pos⟩
  leftPerturbation := roundEndPerturbation
  rightPerturbation := roundEndPerturbation

/-- The product connection with its two limits. -/
def productTriple : roundCobordism.Triple :=
  (productMarked roundCharts axes_roundCharts, productMarked sphereCharts axes_sphereCharts,
    productMarked sphereCharts axes_sphereCharts)

/-- A path that vanishes on an open set of times is exponentially small there. -/
theorem isExpSmall_of_eq_zero {u : ℝ → FramePair sphereCharts} {O T : Set ℝ} (hO : IsOpen O)
    (hT : T ⊆ O) (h : ∀ t ∈ O, ∀ i x, (u t).1 i x = 0 ∧ ∀ μ, (u t).2 i x μ = 0) :
    IsExpSmall T u := by
  refine ⟨1, one_pos, fun i C _ _ k => ⟨0, fun t ht x _ => ⟨?_, fun μ => ?_⟩⟩⟩
  · have e : (fun p : ℝ × Coord 3 => (u p.1).1 i p.2) =ᶠ[𝓝 (t, x)] fun _ => 0 := by
      filter_upwards [(hO.preimage continuous_fst).mem_nhds (hT ht)] with p hp using (h _ hp i _).1
    rw [(e.iteratedFDeriv ℝ k).eq_of_nhds]
    simp
  · have e : (fun p : ℝ × Coord 3 => (u p.1).2 i p.2 μ) =ᶠ[𝓝 (t, x)] fun _ => 0 := by
      filter_upwards [(hO.preimage continuous_fst).mem_nhds (hT ht)] with p hp using
        (h _ hp i _).2 μ
    rw [(e.iteratedFDeriv ℝ k).eq_of_nhds]
    simp

/-- Without perturbation the terms on the ends vanish. -/
theorem term_roundEndPerturbation {P : BifoldBundle sphereCharts}
    (L : SpinLift P ((univ : Set Sphere3) \ (∅ ∪ ∅))) (s : ℝ) (B : FrameOneForm sphereCharts)
    (i : sphereCharts.Index) (x : Coord 3) (μ : Fin 3) :
    roundEndPerturbation.term sphereMetric ([] : Perturbation sphereCharts univ ∅) L s B i x μ =
      0 := by
  simp only [EndPerturbation.term, gradient_nil_eq,
    show roundEndPerturbation.auxiliary = [] from rfl]
  show roundEndPerturbation.cutoff s • (0 : End3) + roundEndPerturbation.bump s • (0 : End3) = 0
  rw [smul_zero_end, smul_zero_end, add_zero]

/-- The product connection is an instanton on the round cylinder. -/
theorem isInstanton_productTriple : roundCobordism.IsInstanton productTriple := by
  have hcrit : (productMarked sphereCharts axes_sphereCharts).form ∈ criticalForms sphereMetric
      ([] : Perturbation sphereCharts univ ∅) (productMarked sphereCharts axes_sphereCharts).spin := by
    refine ⟨(productMarked sphereCharts axes_sphereCharts).isConnection, fun i x _ => funext
      fun μ => ?_⟩
    change (vectorField sphereMetric ([] : Perturbation sphereCharts univ ∅)
      (productMarked sphereCharts axes_sphereCharts).spin 0) i x μ = 0
    simp [vectorField, gradient_nil_eq, starTwo, curvature_zero, smul_zero_end]
  have hA : ∀ (o : Option Bool) (T' : Set ℝ), (roundEnd o).IsAsymptotic
      (productMarked roundCharts axes_roundCharts) (productMarked sphereCharts axes_sphereCharts)
        T' := fun o T' => by
    refine ⟨fun _ _ _ _ _ _ _ _ _ => rfl, ?_, fun _ _ _ _ _ _ _ _ _ _ _ => rfl,
      isExpSmall_of_eq_zero isOpen_univ (subset_univ _)
        fun t _ i x => ⟨sub_self 0, fun μ => sub_self 0⟩⟩
    rintro p ⟨b, rfl⟩
    exact ⟨(b, o), rfl⟩
  refine ⟨hcrit, hcrit, hA _ _, hA _ _, fun i z _ _ μ ν => ?_, fun i t _ x _ μ => ?_,
    fun i t _ x _ μ => ?_⟩
  · exact selfDualPart_eq_zero _ (curvature_zero _) i z μ ν
  all_goals
    change curvature (0 : FrameOneForm roundCharts) _ _ _ _ +
      starTwo sphereMetric (curvature (0 : FrameOneForm sphereCharts)) i x μ +
        roundEndPerturbation.term _ _ _ _ _ i x μ = 0
    simp [starTwo, curvature_zero, term_roundEndPerturbation, smul_zero_end]
    exact curvature_zero _ _ _ _ _

/-! ### The obstruction -/

open Classical in
/-- A bump in time times the generator, in every chart. -/
def timeObstruction : FrameZeroForm roundCharts :=
  fun i z => if z ∈ roundCharts.domain i then FlatCylinder.timeBump (z 0) • generator else 0

theorem isZeroForm_timeObstruction :
    (productBundle roundCharts axes_roundCharts).IsZeroForm timeObstruction := by
  refine ⟨fun i => ?_, fun i x hx => if_neg hx, fun i x => ?_, fun i j U ψ hl r hr _ => ?_⟩
  · exact (((FlatCylinder.contDiff_timeBump.comp (contDiff_piLp_apply (𝕜 := ℝ) (p := 2)
      (E := fun _ : Fin 4 => ℝ) (i := (0 : Fin 4)))).smul contDiff_const).contDiffOn).congr
      fun z hz => if_pos hz
  · unfold timeObstruction
    split
    · rw [star_smul, star_generator, star_trivial, smul_neg]
    · rw [star_zero_end, neg_zero]
  · change timeObstruction j (ψ r) * 1 = 1 * timeObstruction i r
    rw [mul_one, one_mul]
    unfold timeObstruction
    rw [if_pos (hl.2.1 hr), if_pos (hl.2.2.1 hr), (lift_spec hl hr).1]

theorem timeObstruction_mem :
    ((timeObstruction, 0) : FrameZeroForm roundCharts × FrameTwoForm roundCharts) ∈
      roundCobordism.obstructions productTriple := by
  refine ⟨isZeroForm_timeObstruction,
    ⟨fun _ _ _ => contDiffOn_const, fun _ _ _ => rfl, fun _ _ _ _ => ?_, fun _ _ _ _ => ?_,
      fun i j U ψ _ r _ _ μ ν => ?_⟩, fun i z _ μ ν => ?_, ?_, ?_⟩
  · show star (0 : End3) = -0
    rw [star_zero_end, neg_zero]
  · show (0 : End3) = -0
    rw [neg_zero]
  · change (∑ α, ∑ β, (jacobian ψ r α μ * jacobian ψ r β ν) • (0 : End3)) * 1 = 1 * (0 : End3)
    simp [smul_zero_end]
  · exact selfDualPart_eq_zero _ (fun _ _ _ _ => rfl) i z μ ν
  · refine isExpSmall_of_eq_zero (O := Iio 0) isOpen_Iio (fun t (ht : t ≤ -1) => by
      change t < 0
      linarith) fun t (ht : t < 0) i x => ⟨?_, fun _ => rfl⟩
    change timeObstruction _ (timeCons t x) = 0
    unfold timeObstruction
    split_ifs
    · rw [show timeCons t x 0 = t from rfl,
        FlatCylinder.timeBump_eq_zero (Or.inl (by linarith)), zero_smul_end]
    · rfl
  · refine isExpSmall_of_eq_zero (O := Ioi 1) isOpen_Ioi (fun t (ht : 2 ≤ t) => by
      change 1 < t
      linarith) fun t (ht : 1 < t) i x => ⟨?_, fun _ => rfl⟩
    change timeObstruction _ (timeCons t x) = 0
    unfold timeObstruction
    split_ifs
    · rw [show timeCons t x 0 = t from rfl,
        FlatCylinder.timeBump_eq_zero (Or.inr (by linarith)), zero_smul_end]
    · rfl

/-! ### Bounds for a variation -/

/-- The conformal factor `2 / (1 + |x|²)` of a stereographic chart. -/
def factor (x : Coord 3) : ℝ := 2 / (‖x‖ ^ 2 + 1)

theorem factor_pos (x : Coord 3) : 0 < factor x := by
  unfold factor
  positivity

theorem factor_le_two (x : Coord 3) : factor x ≤ 2 :=
  (div_le_iff₀ (by positivity)).2 (by nlinarith [sq_nonneg ‖x‖])

theorem roundGram_apply_self (x : Coord 3) (k : Fin 3) : roundGram x k k = factor x ^ 2 := by
  rw [roundGram, Matrix.diagonal_apply_eq, factor, div_pow]
  norm_num

/-- Every point of the sphere lies in the closed unit ball of one of the charts. -/
theorem exists_small_coord (x : Coord 3) : ∃ (b : Bool) (y : Coord 3), ‖y‖ ≤ 1 ∧
    signedPoint (standardSigns b) y = signedPoint (standardSigns true) x := by
  rcases le_or_gt ‖x‖ 1 with h | h
  · exact ⟨true, x, h, rfl⟩
  have hp : (signedPoint (standardSigns true) x : Four) ∈ half (standardSigns false) := by
    show ((standardSigns false 3 : ℤ) : ℝ) * (signedPoint (standardSigns true) x : Four) 3 < 1
    have h0 : (0 : ℝ) < (‖x‖ ^ 2 - 1) / (‖x‖ ^ 2 + 1) := div_pos (by nlinarith) (by positivity)
    simp only [signedPoint_apply]
    simp [standardSigns]
    linarith
  refine ⟨false, _, ?_, signedPoint_coords _ hp⟩
  suffices key : ∀ y : Coord 3,
      signedPoint (standardSigns false) y = signedPoint (standardSigns true) x → ‖y‖ ≤ 1 from
    key _ (signedPoint_coords _ hp)
  intro y hy
  have e := congrArg (fun p : Sphere3 => (p : Four) 3) hy
  simp only [signedPoint_apply] at e
  simp [standardSigns] at e
  have h0 : (0 : ℝ) < (‖x‖ ^ 2 - 1) / (‖x‖ ^ 2 + 1) := div_pos (by nlinarith) (by positivity)
  rw [← e, ← neg_div, lt_div_iff₀ (by positivity), zero_mul] at h0
  nlinarith [norm_nonneg y]

variable {u : FrameOneForm roundCharts}

/-- The time component does not depend on the chart, and the space components change by a
Jacobian of size at most the ratio of the conformal factors. -/
theorem compare (hu : (productBundle roundCharts axes_roundCharts).IsOneForm u)
    {i j : roundCharts.Index} {z z' : Coord 4} (hz : z ∈ roundCharts.domain i)
    (hz' : z' ∈ roundCharts.domain j) (h : roundCharts.chart i z = roundCharts.chart j z') :
    u j z' 0 = u i z 0 ∧ ∀ μ : Fin 3, ∃ c : Fin 3 → ℝ,
      (∀ k, |c k| * factor (spaceProj z') ≤ factor (spaceProj z)) ∧
        u i z μ.succ = ∑ k, c k • u j z' k.succ := by
  obtain ⟨U, ψ, hU, hzU, hUd, rfl, hm, hs, he⟩ := roundCharts.exists_lift i j z hz z' hz' h
  have hl : roundCharts.IsLift i j U ψ := ⟨hU, hUd, hm, hs, he⟩
  obtain ⟨-, ep, eJ, V, hV, hzV⟩ := lift_spec hl hzU
  have key := hu.2.2.2 i j U ψ hl z hzU (isFree_empty z)
  set J := jacobian (changeMap i.1 j.1) (spaceProj z)
  refine ⟨?_, fun μ => ⟨fun k => J k μ, fun k => ?_, ?_⟩⟩
  · have := key 0
    simp only [productBundle, mul_one, one_mul, eJ, Fin.sum_univ_succ (n := 3)] at this
    simpa [blockOne, zero_smul_end] using this
  · have hg := congrFun (congrFun (sphereMetric.gram_lift i.1 j.1 V _ hV _ hzV) μ) μ
    change (Jᵀ * roundGram (changeMap i.1 j.1 (spaceProj z)) * J) μ μ =
      roundGram (spaceProj z) μ μ at hg
    rw [← ep, roundGram_apply_self, Matrix.mul_apply] at hg
    have hd : ∀ l, (Jᵀ * roundGram (spaceProj (ψ z))) μ l * J l μ =
        (J l μ * factor (spaceProj (ψ z))) ^ 2 := fun l => by
      rw [Matrix.mul_apply, Finset.sum_eq_single l (fun m _ hm => by
          rw [show roundGram (spaceProj (ψ z)) m l = 0 from Matrix.diagonal_apply_ne _ hm,
            mul_zero]) (fun h => absurd (Finset.mem_univ _) h),
        roundGram_apply_self, Matrix.transpose_apply]
      ring
    simp only [hd] at hg
    have h1 : (J k μ * factor (spaceProj (ψ z))) ^ 2 ≤ factor (spaceProj z) ^ 2 :=
      hg ▸ Finset.single_le_sum (f := fun l => (J l μ * factor (spaceProj (ψ z))) ^ 2)
        (fun l _ => sq_nonneg _) (Finset.mem_univ k)
    have h2 := abs_le_of_sq_le_sq h1 (factor_pos _).le
    rwa [abs_mul, abs_of_pos (factor_pos _)] at h2
  · have := key μ.succ
    simp only [productBundle, mul_one, one_mul, eJ, Fin.sum_univ_succ (n := 3)] at this
    rw [← this]
    simp [blockOne, zero_smul_end, J]

/-- A variation is bounded on the unit balls at all times and decays there in time. -/
theorem exists_bound (hu : u ∈ roundCobordism.variations productTriple) :
    ∃ δ > 0, ∃ K ≥ 0, ∀ (b : Bool) (t : ℝ) (y : Coord 3), ‖y‖ ≤ 1 →
      (∀ μ : Fin 3, ‖u (b, none) (joinTime t y) μ.succ‖ ≤ K) ∧
        (2 ≤ |t| → ‖u (b, none) (joinTime t y) 0‖ ≤ K * Real.exp (-δ * |t|)) := by
  obtain ⟨hu1, ⟨δ₁, hδ₁, hl⟩, δ₂, hδ₂, hr⟩ := hu
  have hC := isCompact_closedBall (0 : Coord 3) 1
  choose cl hcl using fun b : Bool => hl b _ hC (subset_univ _) 0
  choose cr hcr using fun b : Bool => hr b _ hC (subset_univ _) 0
  simp only [norm_iteratedFDeriv_zero] at hcl hcr
  have hcont : ∀ b : Bool, ∀ μ : Fin 4, Continuous fun p : ℝ × Coord 3 =>
      u (b, none) (joinTime p.1 p.2) μ := fun b μ =>
    (contDiffOn_univ.1 ((hu1.1 (b, none) μ).mono fun z _ => ⟨trivial, trivial⟩)).continuous.comp
      splitTime.continuous_invFun
  choose cm hcm using fun (b : Bool) (μ : Fin 4) =>
    (((isCompact_Icc (a := (-2 : ℝ)) (b := 2)).prod hC).image (hcont b μ).norm).bddAbove
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂,
    ∑ b : Bool, (|cl b| + |cr b| + ∑ μ : Fin 4, |cm b μ|), by positivity, fun b t y hy => ?_⟩
  have hsum : |cl b| + |cr b| + ∑ μ : Fin 4, |cm b μ| ≤
      ∑ b : Bool, (|cl b| + |cr b| + ∑ μ : Fin 4, |cm b μ|) :=
    Finset.single_le_sum (f := fun b : Bool => |cl b| + |cr b| + ∑ μ : Fin 4, |cm b μ|)
      (fun b _ => by positivity) (Finset.mem_univ b)
  set K : ℝ := ∑ b : Bool, (|cl b| + |cr b| + ∑ μ : Fin 4, |cm b μ|)
  have hy' : y ∈ Metric.closedBall (0 : Coord 3) 1 := mem_closedBall_zero_iff.2 hy
  have ends : ∀ o : Bool, (joinTime t y : Coord 4) 0 ∈ window (some o) → ∀ μ : Fin 4,
      u (b, some o) (joinTime t y) μ = u (b, none) (joinTime t y) μ := fun o ht μ => by
    obtain ⟨h0, h1⟩ := compare hu1 (i := (b, none)) (j := (b, some o)) (z := joinTime t y)
      (z' := joinTime t y) ⟨trivial, trivial⟩ ⟨ht, trivial⟩ rfl
    cases μ using Fin.cases with
    | zero => exact h0
    | succ k =>
      have hid : roundCharts.IsLift (b, none) (b, some o)
          (roundCharts.domain (b, some o)) id :=
        ⟨roundCharts.isOpen_domain _, fun _ _ => ⟨trivial, trivial⟩, fun _ h => h, contDiffOn_id,
          fun _ _ => rfl⟩
      have := hu1.2.2.2 _ _ _ _ hid (joinTime t y) ⟨ht, trivial⟩ (isFree_empty _) k.succ
      simpa [productTriple, productMarked, productBundle, jacobian, fderiv_id, Pi.single_apply,
        zero_smul_end] using this
  rcases le_or_gt t (-2) with ht | ht
  · have hw : (joinTime t y : Coord 4) 0 ∈ window (some false) := by
      show t < 0
      linarith
    obtain ⟨h0, hk⟩ := hcl b t (show t ≤ -1 by linarith) y hy'
    have hexp : cl b * Real.exp (-δ₁ * |t|) ≤ K * Real.exp (-min δ₁ δ₂ * |t|) := by
      have hle : Real.exp (-δ₁ * |t|) ≤ Real.exp (-min δ₁ δ₂ * |t|) :=
        Real.exp_le_exp.2 (by nlinarith [min_le_left δ₁ δ₂, abs_nonneg t])
      have : cl b ≤ K := by
        linarith [le_abs_self (cl b), abs_nonneg (cr b),
          Finset.sum_nonneg fun (μ : Fin 4) (_ : μ ∈ Finset.univ) => abs_nonneg (cm b μ)]
      exact (mul_le_mul_of_nonneg_right this (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_left hle (by positivity))
    refine ⟨fun μ => ?_, fun _ => ?_⟩
    · rw [← ends false hw μ.succ]
      refine ((hk μ).trans hexp).trans (mul_le_of_le_one_right (by positivity) ?_)
      exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.2 (lt_min hδ₁ hδ₂).le) (abs_nonneg t))
    · rw [← ends false hw 0]
      exact h0.trans hexp
  rcases le_or_gt 2 t with ht' | ht'
  · have hw : (joinTime t y : Coord 4) 0 ∈ window (some true) := by
      show 1 < t
      linarith
    obtain ⟨h0, hk⟩ := hcr b t ht' y hy'
    have hexp : cr b * Real.exp (-δ₂ * |t|) ≤ K * Real.exp (-min δ₁ δ₂ * |t|) := by
      have hle : Real.exp (-δ₂ * |t|) ≤ Real.exp (-min δ₁ δ₂ * |t|) :=
        Real.exp_le_exp.2 (by nlinarith [min_le_right δ₁ δ₂, abs_nonneg t])
      have : cr b ≤ K := by
        linarith [le_abs_self (cr b), abs_nonneg (cl b),
          Finset.sum_nonneg fun (μ : Fin 4) (_ : μ ∈ Finset.univ) => abs_nonneg (cm b μ)]
      exact (mul_le_mul_of_nonneg_right this (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_left hle (by positivity))
    refine ⟨fun μ => ?_, fun _ => ?_⟩
    · rw [← ends true hw μ.succ]
      refine ((hk μ).trans hexp).trans (mul_le_of_le_one_right (by positivity) ?_)
      exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.2 (lt_min hδ₁ hδ₂).le) (abs_nonneg t))
    · rw [← ends true hw 0]
      exact h0.trans hexp
  refine ⟨fun μ => ?_, fun h => absurd (abs_lt.2 ⟨ht, ht'⟩) (not_lt.2 h)⟩
  refine (hcm b μ.succ ⟨(t, y), ⟨⟨ht.le, ht'.le⟩, hy'⟩, rfl⟩).trans ((le_abs_self _).trans ?_)
  linarith [Finset.single_le_sum (f := fun μ : Fin 4 => |cm b μ|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ μ.succ), abs_nonneg (cl b), abs_nonneg (cr b)]

/-! ### The divergence theorem -/

/-- A component of `so(3)`: one on the generator. -/
def readOff : End3 →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace.single 1 1))

theorem readOff_generator : readOff generator = 1 := by
  simp [readOff, generator, ofMatrix_apply]

/-- The chart over all times at the first pole. -/
abbrev mainChart : roundCharts.Index := (true, none)

/-- The Gram matrix of the cylinder is diagonal. -/
theorem gram_mainChart (z : Coord 4) : roundCylinder.gram mainChart z =
    Matrix.diagonal (Fin.cons 1 fun _ => factor (spaceProj z) ^ 2) := by
  change blockOne (roundGram (spaceProj z)) = _
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [blockOne, roundGram, Matrix.diagonal, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm,
      Fin.succ_inj, factor, div_pow]
  all_goals norm_num

theorem raised_mainChart (u : FrameOneForm roundCharts) (z : Coord 4) :
    raised roundCylinder u mainChart 0 z = factor (spaceProj z) ^ 3 • u mainChart z 0 ∧
      (∀ k : Fin 3, raised roundCylinder u mainChart k.succ z =
        factor (spaceProj z) • u mainChart z k.succ) ∧
      Real.sqrt (roundCylinder.gram mainChart z).det = factor (spaceProj z) ^ 3 := by
  have hq := factor_pos (spaceProj z)
  have hsqrt : Real.sqrt (roundCylinder.gram mainChart z).det = factor (spaceProj z) ^ 3 := by
    rw [gram_mainChart, Matrix.det_diagonal, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, one_mul]
    rw [← pow_mul, show 2 * 3 = 3 * 2 by rfl, pow_mul, Real.sqrt_sq (by positivity)]
  have hinv : (roundCylinder.gram mainChart z)⁻¹ = Matrix.diagonal
      (Fin.cons 1 fun _ => (factor (spaceProj z) ^ 2)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [gram_mainChart, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    cases i using Fin.cases <;> simp [hq.ne']
  refine ⟨?_, fun k => ?_, hsqrt⟩
  all_goals
    simp only [raised, hsqrt, hinv]
    rw [Finset.sum_eq_single (_ : Fin 4) (fun ν _ hν => by
        rw [Matrix.diagonal_apply_ne _ (Ne.symm hν), zero_smul_end])
      (fun h => absurd (Finset.mem_univ _) h), Matrix.diagonal_apply_eq, smul_smul]
  · simp
  · congr 1
    simp only [Fin.cons_succ]
    field_simp

/-- Coordinates of `ℝ⁴` as a point. -/
def toPoint : (Fin 4 → ℝ) →L[ℝ] Coord 4 :=
  ((EuclideanSpace.equiv (Fin 4) ℝ).symm : (Fin 4 → ℝ) →L[ℝ] Coord 4)

theorem toPoint_apply (y : Fin 4 → ℝ) (k : Fin 4) : toPoint y k = y k := rfl

/-- The component on the generator of the raised variation: the flux through a coordinate
plane. -/
def flux (u : FrameOneForm roundCharts) (μ : Fin 4) (z : Coord 4) : ℝ :=
  readOff (raised roundCylinder u mainChart μ z)

/-- The density of the obstruction in the main chart. -/
def density (z : Coord 4) : ℝ := factor (spaceProj z) ^ 3 * FlatCylinder.timeBump (z 0)

theorem contDiff_factor : ContDiff ℝ ∞ fun z : Coord 4 => factor (spaceProj z) :=
  contDiff_const.div ((spaceProj.contDiff.norm_sq ℝ).add contDiff_const) fun z => by positivity

theorem continuous_density : Continuous density :=
  (contDiff_factor.continuous.pow 3).mul
    (FlatCylinder.contDiff_timeBump.continuous.comp (PiLp.continuous_apply 2 _ 0))

theorem density_nonneg (z : Coord 4) : 0 ≤ density z :=
  mul_nonneg (pow_nonneg (factor_pos _).le 3)
    (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))

/-- The box of half side `R`. -/
def box (R : ℝ) : Set (Fin 4 → ℝ) := Icc (fun _ => -R) fun _ => R

theorem integrableOn_box (R : ℝ) : IntegrableOn (fun y => density (toPoint y)) (box R) :=
  (continuous_density.comp toPoint.continuous).integrableOn_Icc

/-- The obstruction has positive integral. -/
theorem integral_density_pos : 0 < ∫ y in box 1, density (toPoint y) := by
  have hc : Continuous fun y => density (toPoint y) :=
    continuous_density.comp toPoint.continuous
  rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun y => density_nonneg _)
    (integrableOn_box 1)]
  set y₀ : Fin 4 → ℝ := Function.update 0 0 (1 / 2)
  have hy₀ : density (toPoint y₀) ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero 3 (factor_pos _).ne') ?_
    simp only [toPoint_apply, y₀, Function.update_self, FlatCylinder.timeBump]
    rw [Real.smoothTransition.one_of_one_le (by norm_num),
      Real.smoothTransition.one_of_one_le (by norm_num)]
    norm_num
  have hopen : IsOpen (Function.support (fun y => density (toPoint y)) ∩
      Set.pi univ fun _ => Ioo (-1 : ℝ) 1) :=
    (isOpen_ne_fun hc continuous_const).inter (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo)
  refine lt_of_lt_of_le (hopen.measure_pos volume ⟨y₀, hy₀, fun k _ => ?_⟩)
    (measure_mono fun y hy => ⟨hy.1, fun k => (hy.2 k trivial).1.le,
      fun k => (hy.2 k trivial).2.le⟩)
  by_cases hk : k = 0
  · subst hk
    simp only [y₀, Function.update_self]
    norm_num
  · simp [y₀, Function.update_of_ne hk]

theorem contDiff_raised (hu : (productBundle roundCharts axes_roundCharts).IsOneForm u)
    (μ : Fin 4) : ContDiff ℝ ∞ (raised roundCylinder u mainChart μ) := by
  have hus : ∀ μ, ContDiff ℝ ∞ fun z => u mainChart z μ := fun μ =>
    contDiffOn_univ.1 ((hu.1 mainChart μ).mono fun z _ => ⟨trivial, trivial⟩)
  cases μ using Fin.cases with
  | zero =>
    rw [show raised roundCylinder u mainChart 0 =
        fun z => factor (spaceProj z) ^ 3 • u mainChart z 0 from
      funext fun z => (raised_mainChart u z).1]
    exact (contDiff_factor.pow 3).smul (hus 0)
  | succ k =>
    rw [show raised roundCylinder u mainChart k.succ =
        fun z => factor (spaceProj z) • u mainChart z k.succ from
      funext fun z => (raised_mainChart u z).2.1 k]
    exact contDiff_factor.smul (hus _)

/-- The divergence of the flux of a solution is minus the density. -/
theorem sum_pderiv_flux (hu : (productBundle roundCharts axes_roundCharts).IsOneForm u)
    (h : ∀ z, covAdjoint roundCylinder 0 u mainChart z = timeObstruction mainChart z)
    (z : Coord 4) : ∑ μ, pderiv μ (flux u μ) z = -density z := by
  have hp : ∀ μ, pderiv μ (flux u μ) z =
      readOff (pderiv μ (raised roundCylinder u mainChart μ) z) := fun μ =>
    DFunLike.congr_fun (readOff.hasFDerivAt.comp z
      ((contDiff_raised hu μ).differentiable (by simp) z).hasFDerivAt).fderiv _
  have e := h z
  unfold timeObstruction at e
  rw [if_pos (show z ∈ roundCharts.domain mainChart from ⟨trivial, trivial⟩)] at e
  simp only [covAdjoint, (raised_mainChart u z).2.2, Pi.zero_apply, zero_mul, mul_zero,
    sub_self, add_zero] at e
  have e' := congrArg readOff e
  simp only [map_neg, map_smul, map_sum, readOff_generator, smul_eq_mul, mul_one] at e'
  have hq := factor_pos (spaceProj z)
  rw [inv_mul_eq_div, ← neg_div, div_eq_iff (by positivity)] at e'
  simp only [hp, density]
  linarith

theorem norm_sum_three_le {c : Fin 3 → ℝ} {a : Fin 3 → End3} {A K : ℝ} (hA : 0 ≤ A)
    (hc : ∀ k, |c k| ≤ A) (ha : ∀ k, ‖a k‖ ≤ K) : ‖∑ k, c k • a k‖ ≤ A * (3 * K) := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (A * K) fun k _ => ?_).trans_eq ?_)
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hc k) (ha k) (norm_nonneg _) hA
  · simp
    ring

/-- On the faces of a large box the flux is small. -/
theorem abs_flux_le {δ K : ℝ} (hK0 : 0 ≤ K)
    (hu : (productBundle roundCharts axes_roundCharts).IsOneForm u)
    (hK : ∀ (b : Bool) (t : ℝ) (x : Coord 3), ‖x‖ ≤ 1 →
      (∀ μ : Fin 3, ‖u (b, none) (joinTime t x) μ.succ‖ ≤ K) ∧
        (2 ≤ |t| → ‖u (b, none) (joinTime t x) 0‖ ≤ K * Real.exp (-δ * |t|)))
    {R : ℝ} (hR : 2 ≤ R) (μ : Fin 4) {z : Coord 4} (hz : |z μ| = R) :
    |flux u μ z| ≤ ‖readOff‖ * (8 * K * Real.exp (-δ * R) + 12 * K / (R ^ 2 + 1) ^ 2) := by
  refine (readOff.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  obtain ⟨b, x', hx', hb⟩ := exists_small_coord (spaceProj z)
  have hs : spaceProj (joinTime (z 0) x') = x' := coord_ext fun _ => rfl
  obtain ⟨hc0, hc⟩ := compare hu (i := mainChart) (j := (b, none)) (z := z)
    (z' := joinTime (z 0) x') ⟨trivial, trivial⟩ ⟨trivial, trivial⟩ (by
      change (z 0, signedPoint _ (spaceProj z)) =
        (z 0, signedPoint _ (spaceProj (joinTime (z 0) x')))
      rw [hs, hb])
  have hq := factor_pos (spaceProj z)
  cases μ using Fin.cases with
  | zero =>
    have h0 := (hK b (z 0) x' hx').2 (hR.trans_eq hz.symm)
    rw [hz, hc0] at h0
    rw [(raised_mainChart u z).1, norm_smul, Real.norm_of_nonneg (by positivity)]
    have h3 : factor (spaceProj z) ^ 3 ≤ 8 :=
      (pow_le_pow_left₀ hq.le (factor_le_two _) 3).trans (by norm_num)
    calc factor (spaceProj z) ^ 3 * ‖u mainChart z 0‖
        ≤ 8 * (K * Real.exp (-δ * R)) := mul_le_mul h3 h0 (norm_nonneg _) (by norm_num)
      _ ≤ _ := by
        have : 0 ≤ 12 * K / (R ^ 2 + 1) ^ 2 := by positivity
        linarith
  | succ k =>
    obtain ⟨c, hcb, hck⟩ := hc k
    rw [hs] at hcb
    have hf : 1 ≤ factor x' :=
      (one_le_div (by positivity)).2 (by nlinarith [norm_nonneg x'])
    have hcc : ∀ l, |c l| ≤ factor (spaceProj z) := fun l =>
      (le_mul_of_one_le_right (abs_nonneg _) hf).trans (hcb l)
    have hu' : ‖u mainChart z k.succ‖ ≤ factor (spaceProj z) * (3 * K) := by
      rw [hck]
      exact norm_sum_three_le hq.le hcc (hK b (z 0) x' hx').1
    rw [(raised_mainChart u z).2.1, norm_smul, Real.norm_of_nonneg hq.le]
    have hn : R ^ 2 ≤ ‖spaceProj z‖ ^ 2 :=
      pow_le_pow_left₀ (by linarith) (hz.symm.trans_le
        ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (spaceProj z) k))) 2
    have hfac : factor (spaceProj z) ≤ 2 / (R ^ 2 + 1) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    calc factor (spaceProj z) * ‖u mainChart z k.succ‖
        ≤ factor (spaceProj z) * (factor (spaceProj z) * (3 * K)) :=
          mul_le_mul_of_nonneg_left hu' hq.le
      _ ≤ 2 / (R ^ 2 + 1) * (2 / (R ^ 2 + 1) * (3 * K)) :=
          mul_le_mul hfac (mul_le_mul_of_nonneg_right hfac (by positivity)) (by positivity)
            (by positivity)
      _ = 12 * K / (R ^ 2 + 1) ^ 2 := by field_simp; ring
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

/-- The integral of the density over a box is at most the flux through its faces. -/
theorem integral_density_le (hu : (productBundle roundCharts axes_roundCharts).IsOneForm u)
    (h : ∀ z, ∑ μ, pderiv μ (flux u μ) z = -density z) {R B : ℝ} (hR : 0 ≤ R)
    (hB : ∀ (μ : Fin 4) (z : Coord 4), |z μ| = R → |flux u μ z| ≤ B) :
    ∫ y in box R, density (toPoint y) ≤ 64 * R ^ 3 * B := by
  have hgd : ∀ μ y, HasFDerivAt (fun y => flux u μ (toPoint y))
      ((fderiv ℝ (flux u μ) (toPoint y)).comp toPoint) y := fun μ y =>
    ((readOff.contDiff.comp (contDiff_raised hu μ)).differentiable (by simp) _).hasFDerivAt.comp y
      toPoint.hasFDerivAt
  have hsum : (fun y => ∑ μ, ((fderiv ℝ (flux u μ) (toPoint y)).comp toPoint) (Pi.single μ 1)) =
      fun y => -density (toPoint y) := funext fun y => by
    refine Eq.trans (Finset.sum_congr rfl fun μ _ => ?_) (h (toPoint y))
    exact congrArg (fderiv ℝ (flux u μ) (toPoint y))
      (coord_ext fun k => by simp [toPoint_apply, Pi.single_apply])
  have div := integral_divergence_of_hasFDerivAt_off_countable' (fun _ : Fin 4 => -R)
    (fun _ => R) (fun _ => by linarith) (fun μ y => flux u μ (toPoint y))
    (fun μ y => (fderiv ℝ (flux u μ) (toPoint y)).comp toPoint) ∅ countable_empty
    (fun μ => fun y _ => (hgd μ y).continuousAt.continuousWithinAt) (fun y _ μ => hgd μ y)
    (by rw [hsum]; exact (continuous_density.comp toPoint.continuous).neg.integrableOn_Icc)
  rw [hsum, integral_neg] at div
  have face : ∀ (μ : Fin 4) (s : ℝ), |s| = R →
      |∫ y in Icc ((fun _ : Fin 4 => -R) ∘ μ.succAbove) ((fun _ : Fin 4 => R) ∘ μ.succAbove),
        flux u μ (toPoint (μ.insertNth s y))| ≤ B * (2 * R) ^ 3 := by
    intro μ s hs
    refine (norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top
      fun y _ => (Real.norm_eq_abs _).trans_le (hB μ (toPoint (μ.insertNth s y))
        (by rw [toPoint_apply, Fin.insertNth_apply_same, hs]))).trans_eq ?_
    rw [measureReal_def, Real.volume_Icc_pi]
    simp [ENNReal.toReal_pow, ENNReal.toReal_ofReal,
      show (0 : ℝ) ≤ R + R by linarith, two_mul]
  refine (le_abs_self _).trans ?_
  change |∫ y in Icc (fun _ : Fin 4 => -R) (fun _ => R), density (toPoint y)| ≤ _
  rw [← abs_neg, div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _
    (2 * (B * (2 * R) ^ 3)) fun μ _ => (abs_sub _ _).trans ?_).trans_eq ?_)
  · rw [two_mul]
    exact add_le_add (face μ R (abs_of_nonneg hR))
      (face μ (-R) (by rw [abs_neg, abs_of_nonneg hR]))
  · simp
    ring

/-- The product connection on the round cylinder is not regular: a bump in time is no divergence
of a decaying variation. -/
theorem not_isRegular_productTriple : ¬ roundCobordism.IsRegular productTriple := by
  intro hreg
  obtain ⟨u, hu, hsol⟩ := hreg _ timeObstruction_mem
  obtain ⟨δ, hδ, K, hK0, hK⟩ := exists_bound hu
  have heq := sum_pderiv_flux hu.1 fun z => hsol.1 mainChart z ⟨trivial, trivial⟩
  have hmain : ∀ R : ℝ, 2 ≤ R → ∫ y in box 1, density (toPoint y) ≤
      64 * R ^ 3 * (‖readOff‖ * (8 * K * Real.exp (-δ * R) + 12 * K / (R ^ 2 + 1) ^ 2)) :=
    fun R hR => (setIntegral_mono_set (integrableOn_box R)
      (Eventually.of_forall fun y => density_nonneg _)
      (Eventually.of_forall fun y hy => ⟨fun k => le_trans (by linarith) (hy.1 k),
        fun k => (hy.2 k).trans (by linarith)⟩)).trans
      (integral_density_le hu.1 heq (by linarith) fun μ z hz => abs_flux_le hK0 hu.1 hK hR μ hz)
  have h1 : Tendsto (fun R : ℝ => R ^ 3 * Real.exp (-δ * R)) atTop (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 3 δ hδ).congr fun R => by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h2 : Tendsto (fun R : ℝ => R ^ 3 / (R ^ 2 + 1) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' ((eventually_ge_atTop 0).mono fun R hR => by positivity)
      ((eventually_gt_atTop 0).mono fun R hR => ?_) tendsto_inv_atTop_zero
    rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hR]
    nlinarith [sq_nonneg R]
  have htend := ((h1.const_mul (512 * ‖readOff‖ * K)).add (h2.const_mul (768 * ‖readOff‖ * K)))
  rw [mul_zero, mul_zero, add_zero] at htend
  refine absurd (ge_of_tendsto htend ((eventually_ge_atTop 2).mono fun R hR =>
    (hmain R hR).trans_eq ?_)) (not_le.2 integral_density_pos)
  ring

/-- Some instanton is not regular. -/
theorem exists_isInstanton_not_isRegular : ∃ T : roundCobordism.Triple,
    roundCobordism.IsInstanton T ∧ ¬ roundCobordism.IsRegular T :=
  ⟨productTriple, isInstanton_productTriple, not_isRegular_productTriple⟩

end GaugeAnalysis.WebIrregular

end
