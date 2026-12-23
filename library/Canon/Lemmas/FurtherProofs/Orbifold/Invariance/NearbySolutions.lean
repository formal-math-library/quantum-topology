/-
Solutions near a solution over an orbifold and small zeros of the equation with gauge fixing.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Rebase
import Canon.Lemmas.FurtherProofs.Orbifold.Count.SliceMap
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.Pointwise
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.BoundedZeros
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.Equivariance
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.CurvatureBound
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.EndPairs
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.FamilySlice
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.SlowCutoff
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.Ends

/-!
# Solutions near a solution over orbifolds

Let the metrics of a family of equations differ on a compact set only, and let the estimates of the
terms be uniform for nearby parameters.  Then the solutions near a solution with a gap are, up to
gauge transformations, its sums with the small zeros of the equation with gauge fixing.

The metric which fixes the gauge is that of the first solution.  So the gauge is fixed twice: first
for the metric of the parameter of the second solution, which shows that it is close to the first
one in `L²_1`, and then for the metric of the first one.

## Main result

* `FurtherProofs.Orbifold.Problem.SolutionSpace.eventually_exists_isTranslate`: the theorem.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.InstantonKnot (ImaginaryForm toForm)
open FurtherProofs.PropertyP (FormSpace twistForm twistForm_apply)

noncomputable section

namespace FurtherProofs.Orbifold.Problem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ Φ : Type*}
  [NormedAddCommGroup Λ] [NormedAddCommGroup Φ] {P : Problem F.theory Λ Φ} {Q : Λ → Perturbation F}

omit [I.Boundaryless] in
/-- Variations of class `L²_1` as forms. -/
theorem eLpNorm_toForm_le {C : ℝ≥0} (hC : F.imaginaryForms.IsEmbedded C)
    {J : F.imaginaryForms.jets} {w : M → ImaginaryForm 4} (hw : F.imaginaryForms.IsJet J.1 w) :
    eLpNorm (fun x => toForm (w x)) 2 T.volume ≤ ‖J‖ₑ ∧
      eLpNorm (fun x => toForm (w x)) 4 T.volume ≤ C * ‖J‖ₑ := by
  have h (q : ℝ≥0∞) : eLpNorm (fun x => toForm (w x)) q T.volume =
      eLpNorm (F.imaginaryForms.jetValue J) q T.volume :=
    eLpNorm_congr_norm_ae (hw.fst_ae_eq.mono fun x hx => by
      rw [toForm.norm_map, ← hx]
      rfl)
  rw [h, h]
  exact ⟨(Lp.enorm_def _).symm.trans_le (enorm_le_iff_norm_le.2 (MetricBundle.norm_jetValue_le _)),
    hC J⟩

section Equation

variable (hQ : ∀ l, (Q l).toFun = P.term l)
include hQ

omit [NormedAddCommGroup Φ] in
/-- The equation is bounded by the equation with gauge fixing. -/
private theorem norm_equation_le {z y : Λ × (M → FormSpace)} (hA : F.IsConnection (z + y).2)
    (x : M) : ‖P.equation (z + y) x‖ ≤ ‖P.sliceEquation z y x‖ := by
  have h0 : P.equation (z + y) x 0 = 0 := by
    show (0 : ℍ[ℝ]) + P.term (z + y).1 (z + y).2 x 0 = 0
    rw [← hQ, (Q _).apply_zero x hA, add_zero]
  have h1 (i : Fin 3) : P.sliceEquation z y x i.succ = P.equation (z + y) x i.succ :=
    add_zero _
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [h0, norm_zero, zero_pow two_ne_zero]
    exact sq_nonneg _
  · rw [h1]

omit [NormedAddCommGroup Λ] [NormedAddCommGroup Φ] in
/-- Gauge transforms of solutions are solutions. -/
theorem equation_eq_zero [T2Space M] {l : Λ} {A B : M → FormSpace} (hA : F.IsConnection A)
    (h : F.IsGaugeEquivalent A B) (h0 : P.equation (l, A) = 0) : P.equation (l, B) = 0 := by
  obtain ⟨u, hu, rfl⟩ := h
  funext x
  have h1 := QuaternionBundle.equation_gaugeTransform (P.metric l)
    (QuaternionBundle.inv_mem_gaugeGroup hu) hA x
  simp only [inv_inv] at h1
  have h2 : P.term l (F.gaugeTransform u A) x = twistForm (fun y => (u y)⁻¹) x (P.term l A x) := by
    ext i : 1
    rw [← hQ, (Q l).toFun_gaugeTransform hA hu, twistForm_apply, inv_inv]
  show F.theory.equation (P.metric l) (F.gaugeTransform u A) x +
    P.term l (F.gaugeTransform u A) x = 0
  rw [h1, h2, ← map_add]
  exact (congrArg _ (congrFun h0 x)).trans (map_zero _)

end Equation

namespace IsSliceMap

variable {l₀ : Λ} {A : M → FormSpace}
  {Ψ : Λ × F.imaginaryForms.jets → Lp (ImaginaryForm 4) 2 T.volume × Φ}
  (hΨ : P.IsSliceMap (l₀, A) Ψ)
include hΨ

/-- The slice map vanishes at solutions with gauge fixing. -/
theorem apply_eq_zero {l : Λ} {J : F.imaginaryForms.jets} {w : M → ImaginaryForm 4}
    (hw : F.imaginaryForms.IsJet J.1 w) (h0 : P.equation (l₀ + l, A + fun x => toForm (w x)) = 0)
    (hc : P.condition (l₀ + l) (A + fun x => toForm (w x)) = 0)
    (hf : F.theory.fixing (P.metric l₀) A (fun x => toForm (w x)) = 0) : Ψ (l, J) = 0 := by
  obtain ⟨h1, h2⟩ := hΨ.apply_eq l hw
  refine Prod.ext (Lp.ext ?_) (h2.trans hc)
  filter_upwards [h1, Lp.coeFn_zero (ImaginaryForm 4) 2 T.volume] with x hx hx'
  refine toForm.injective (hx.trans ?_)
  refine (congrArg₂ (· + ·) (congrFun h0 x) (congrFun hf x)).trans ((add_zero 0).trans ?_)
  exact ((congrArg toForm hx').trans (map_zero toForm)).symm

/-- The slice map of a solution vanishes at zero. -/
theorem apply_zero (hz : P.IsSolution (l₀, A)) : Ψ 0 = 0 := by
  have h2 : (A + fun x => toForm ((0 : M → ImaginaryForm 4) x)) = A :=
    (congrArg (A + ·) (funext fun x => map_zero toForm)).trans (add_zero _)
  refine hΨ.apply_eq_zero (l := 0) (J := 0) (w := 0) .zero ?_ ?_ (funext fun x => ?_)
  · rw [add_zero, h2]
    exact hz.equation_eq_zero
  · rw [add_zero, h2]
    exact hz.condition_eq_zero
  · exact (congrFun (congrArg _ (funext fun x => map_zero toForm)) x).trans
      (QuaternionBundle.fixing_zero _ _ x)

/-- The values of the equation are bounded by those of the slice map. -/
theorem eLpNorm_equation_le (hQ : ∀ l, (Q l).toFun = P.term l) (hA : F.IsConnection A)
    (l : Λ) {J : F.imaginaryForms.jets} {w : M → ImaginaryForm 4}
    (hw : F.imaginaryForms.IsJet J.1 w) :
    eLpNorm (P.equation (l₀ + l, A + fun x => toForm (w x))) 2 T.volume ≤ ‖(Ψ (l, J)).1‖ₑ := by
  rw [Lp.enorm_def]
  refine eLpNorm_mono_ae ((hΨ.apply_eq l hw).1.mono fun x hx => ?_)
  have h4 := norm_equation_le hQ (z := (l₀, A)) (y := (l, fun x => toForm (w x)))
    (hA.add (QuaternionBundle.isConnection_toForm hw.isSmooth)) x
  exact h4.trans_eq ((congrArg norm hx).symm.trans (toForm.norm_map _))

end IsSliceMap

omit [NormedAddCommGroup Λ] in
/-- Perturbations with a common bound intertwine up to this bound. -/
theorem eventually_intertwinesUpTo {f : Filter Λ} {D : ℝ≥0}
    (hD : ∀ᶠ l in f, (Q l).majorant.bound ≤ D) : ∀ᶠ l in f, (Q l).IntertwinesUpTo D :=
  hD.mono fun l h A B u hA hB hu => ((Q l).intertwinesUpTo A B u hA hB hu).trans
    (mul_le_mul' (ENNReal.coe_le_coe.2 h) le_rfl)

variable [NormedSpace ℝ Λ] (hQ : ∀ l, (Q l).toFun = P.term l)
  (hG : MetricFrame.IsSmoothFamily P.metric) {K' : Set M} (hK' : IsCompact K')
  (h1 : ∀ l, ∀ x ∉ K', (P.metric l).toFun x = 1) {l₀ : Λ} {A : M → FormSpace} {C S D : ℝ≥0}
include hQ hG hK' h1

/-- Solutions near a solution are equivalent to its sums with small forms in the slice for the
metric of the first one. -/
private theorem exists_eventually_fixing_eq_zero [T2Space M] {χ : ℕ → M → ℝ} (hχ : T.IsSlowCutoff χ)
    (hA : F.IsConnection A) (h0 : P.equation (l₀, A) = 0) (hC : F.IsSliceBound A C)
    (hS : F.imaginaryForms.IsEmbedded S) (hD : ∀ᶠ l in 𝓝 l₀, (Q l).IntertwinesUpTo D) {τ : M → ℝ}
    (hτ : T.IsExhaustion τ) {Ψ : Λ × F.imaginaryForms.jets → Lp (ImaginaryForm 4) 2 T.volume × Φ}
    (hΨ : P.IsSliceMap (l₀, A) Ψ) (hΨ0 : Ψ 0 = 0) {η : ℝ≥0} (hη : 0 < η) :
    ∃ r : ℝ≥0, 0 < r ∧ ∀ᶠ l in 𝓝 l₀, ∀ B, F.IsConnection B → P.equation (l, B) = 0 →
      eLpNorm (B - A) 2 T.volume ≤ r → eLpNorm (B - A) 4 T.volume ≤ r →
        ∃ (J : F.imaginaryForms.jets) (w : M → ImaginaryForm 4), ‖J‖ ≤ η ∧
          F.imaginaryForms.IsJet J.1 w ∧ F.IsGaugeEquivalent B (A + fun x => toForm (w x)) ∧
            F.theory.fixing (P.metric l₀) A (fun x => toForm (w x)) = 0 := by
  have hΨ1 : Tendsto (fun p => ‖(Ψ p).1‖ₑ) (𝓝 0) (𝓝 0) := by
    have h2 : Continuous fun p => ‖(Ψ p).1‖ₑ := (continuous_fst.comp hΨ.continuous).enorm
    exact h2.tendsto' _ _ (by rw [hΨ0]; exact enorm_zero)
  -- the gauge for the metric of the first solution
  obtain ⟨r, hr, h2⟩ := exists_eventually_isGaugeEquivalent hG hK' h1 hχ hA l₀ hC hQ hD hτ hη
  have h2 := h2.self_of_nhds (by
    rw [h0]
    simp)
  have hr' : (0 : ℝ≥0∞) < r := by exact_mod_cast hr
  -- the gauge for the metric of the second solution
  obtain ⟨δ, hδ, h3⟩ : ∃ δ : ℝ≥0, 0 < δ ∧ ∀ J : F.imaginaryForms.jets, ‖J‖ ≤ δ →
      ‖(Ψ (0, J)).1‖ₑ ≤ r ∧ ‖J‖ₑ ≤ r ∧ S * ‖J‖ₑ ≤ r := by
    have h3 : Tendsto (fun J : F.imaginaryForms.jets => ((0 : Λ), J)) (𝓝 0) (𝓝 0) :=
      (Continuous.prodMk_right 0).tendsto 0
    have h4 : Tendsto (fun J : F.imaginaryForms.jets => ‖J‖ₑ) (𝓝 0) (𝓝 0) :=
      continuous_enorm.tendsto' _ _ enorm_zero
    have h5 := ENNReal.Tendsto.const_mul h4 (.inr (ENNReal.coe_ne_top (r := S)))
    rw [mul_zero] at h5
    obtain ⟨δ, hδ, h6⟩ := Metric.mem_nhds_iff.1 (((hΨ1.comp h3).eventually_le_const hr').and
      ((h4.eventually_le_const hr').and (h5.eventually_le_const hr')))
    refine ⟨⟨δ / 2, (half_pos hδ).le⟩, half_pos hδ, fun J hJ => h6 ?_⟩
    rw [mem_ball_zero_iff]
    exact (show ‖J‖ ≤ δ / 2 from hJ).trans_lt (half_lt_self hδ)
  obtain ⟨r₁, hr₁, h4⟩ := exists_eventually_isGaugeEquivalent hG hK' h1 hχ hA l₀ hC hQ hD hτ hδ
  have h5 : Tendsto (fun l => (l - l₀, (0 : F.imaginaryForms.jets))) (𝓝 l₀) (𝓝 0) := by
    have h5 : Continuous fun l : Λ => (l - l₀, (0 : F.imaginaryForms.jets)) := by fun_prop
    exact h5.tendsto' _ _ (by rw [sub_self]; rfl)
  have hr₁' : (0 : ℝ≥0∞) < r₁ := by exact_mod_cast hr₁
  refine ⟨r₁, hr₁, ?_⟩
  filter_upwards [h4, (hΨ1.comp h5).eventually_le_const hr₁'] with l h6 h7 B hB hB0 h8 h9
  have hA0 : eLpNorm (P.equation (l, A)) 2 T.volume ≤ r₁ := by
    have h10 := hΨ.eLpNorm_equation_le hQ hA (l - l₀) (J := 0) (w := 0) .zero
    have h11 : (A + fun x => toForm ((0 : M → ImaginaryForm 4) x)) = A :=
      (congrArg (A + ·) (funext fun x => map_zero toForm)).trans (add_zero A)
    rw [add_sub_cancel, h11] at h10
    exact h10.trans h7
  obtain ⟨J₁, w₁, hJ₁, hw₁, he₁, -⟩ := h6 hA0 B hB (by rw [hB0]; simp) h8 h9
  obtain ⟨h10, h11, h12⟩ := h3 J₁ hJ₁
  have h13 : (A + fun x => toForm (w₁ x)) - A = fun x => toForm (w₁ x) := add_sub_cancel_left _ _
  obtain ⟨h14, h15⟩ := eLpNorm_toForm_le hS hw₁
  obtain ⟨J₂, w₂, hJ₂, hw₂, he₂, hf₂⟩ := h2 _
    (hA.add (QuaternionBundle.isConnection_toForm hw₁.isSmooth))
    (by
      have h16 := (hΨ.eLpNorm_equation_le hQ hA 0 hw₁).trans h10
      rwa [add_zero] at h16)
    (by rw [h13]; exact h14.trans h11) (by rw [h13]; exact h15.trans h12)
  exact ⟨J₂, w₂, hJ₂, hw₂, he₁.trans he₂, hf₂⟩

namespace SolutionSpace

variable {K : Set (Λ × (M → FormSpace))} [P.IsInvariant K] {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} (W : F.Ends N ε)
include W

/-- **Solutions near a solution** with a gap are, up to gauge transformations, its sums with the
small zeros of the equation with gauge fixing. -/
theorem eventually_exists_isTranslate [T2Space M] [J.Boundaryless] (z : P.SolutionSpace K)
    (hC : F.HasGap z.field C) (hD : ∀ᶠ l in 𝓝 z.parameter, (Q l).IntertwinesUpTo D)
    {Ψ : Λ × F.imaginaryForms.jets → Lp (ImaginaryForm 4) 2 T.volume × Φ}
    (hΨ : P.IsSliceMap (z.parameter, z.field) Ψ) {U : Set (Λ × F.imaginaryForms.jets)}
    (hU : U ∈ 𝓝 0) : ∀ᶠ y in 𝓝 z, ∃ x ∈ U, Ψ x = 0 ∧ ∃ g : F.boundedGaugeGroup,
      F.theory.IsTranslate (z.parameter, z.field) x ((g • y).parameter, (g • y).field) := by
  have hA : F.theory.IsField z.field := z.isSolution.isField
  have h0 : P.equation (z.parameter, z.field) = 0 := z.isSolution.equation_eq_zero
  have hτ := W.isEndSystem
  obtain ⟨χ, hχ⟩ := hτ.exists_isSlowCutoff
  obtain ⟨S, hS⟩ := hτ.exists_isSobolevPiece_univ
  obtain ⟨R, hR⟩ := hτ.exists_isCurvatureBound fun k => (W.toEnd k).isSliceBundle_imaginaryForms
  have hS := F.imaginaryForms.isEmbedded hS
  have hL (x : M) : ‖F.theory.equation (P.metric z.parameter) z.field x‖ ≤
      (Q z.parameter).bound := by
    have h2 : F.theory.equation (P.metric z.parameter) z.field x =
        -(Q z.parameter).toFun z.field x := by
      rw [hQ]
      exact eq_neg_of_add_eq_zero_left (congrFun h0 x)
    rw [h2, norm_neg]
    exact NNReal.coe_le_coe.2 (enorm_le_coe.1 ((Q z.parameter).enorm_le x hA.1))
  obtain ⟨C', hC'⟩ := QuaternionBundle.exists_isSliceBound hK' (h1 z.parameter) hA hR hS hC hL
  obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨r, hr, h2⟩ := exists_eventually_fixing_eq_zero hQ hG hK' h1 hχ hA.1 h0 hC' hS hD
    hτ.isExhaustion hΨ (hΨ.apply_zero z.isSolution) (η := ⟨ρ / 2, (half_pos hρ).le⟩) (half_pos hρ)
  have hpar : Tendsto (fun y : P.SolutionSpace K => y.parameter) (𝓝 z) (𝓝 z.parameter) :=
    continuous_parameter.tendsto z
  filter_upwards [hpar.eventually h2, hpar.eventually (Metric.ball_mem_nhds z.parameter hρ),
    Metric.closedEBall_mem_nhds z (show (0 : ℝ≥0∞) < r by exact_mod_cast hr)] with y h3 h4 h5
  rw [Metric.mem_closedEBall, edist_eq, max_le_iff, max_le_iff] at h5
  have hy0 : P.equation (y.parameter, y.field) = 0 := y.isSolution.equation_eq_zero
  obtain ⟨J, w, hJ, hw, he, hf⟩ := h3 y.field y.isSolution.isField.1 hy0 h5.2.1 h5.2.2
  have hy0' := equation_eq_zero hQ y.isSolution.isField.1 he hy0
  have ha := QuaternionBundle.isConnection_toForm hw.isSmooth
  -- the transform is bounded
  have hfield : F.theory.IsField (z.field + fun x => toForm (w x)) := by
    have h6 : MemLp (fun x => toForm (w x)) 4 T.volume :=
      ⟨ha.1.stronglyMeasurable.aestronglyMeasurable, (eLpNorm_toForm_le hS hw).2.trans_lt
        (ENNReal.mul_lt_top ENNReal.coe_lt_top enorm_lt_top)⟩
    obtain ⟨b, hb⟩ := QuaternionBundle.exists_norm_le_of_equation (P := Q y.parameter) hτ
      (F' := fun k => (W.toEnd k).bundle.toMetricBundle) (fun k => (W.toEnd k).isIdentification)
      hK' (h1 z.parameter) hA ⟨_, hL⟩ ha h6 fun x hx => by
        rw [congrFun hf x, hQ, F.equation_congr (G' := P.metric y.parameter)
          ((hA.1.add ha).1.isSmoothAt x) ((h1 _ x hx).trans (h1 _ x hx).symm)]
        exact (add_zero _).trans (congrFun hy0' x)
    obtain ⟨b', hb'⟩ := hA.2
    exact ⟨hA.1.add ha, b' + b, fun x => norm_add_le_of_le (hb' x) (hb x)⟩
  set y' : P.SolutionSpace K := ⟨(y.parameter, z.field + fun x => toForm (w x)),
    IsInvariant.mem_solutions y.2 hfield he⟩
  obtain ⟨g, hg⟩ := exists_smul_eq_iff.2 (⟨rfl, he⟩ : y.parameter = y'.parameter ∧
    F.IsGaugeEquivalent y.field y'.field)
  have h6 : z.parameter + (y.parameter - z.parameter) = y.parameter := add_sub_cancel _ _
  refine ⟨(y.parameter - z.parameter, J), hρU ?_, hΨ.apply_eq_zero hw ?_ ?_ hf, g, w, hw, ?_⟩
  · rw [mem_ball_zero_iff, Prod.norm_mk, max_lt_iff]
    exact ⟨mem_ball_iff_norm.1 h4, (show ‖J‖ ≤ ρ / 2 from hJ).trans_lt (half_lt_self hρ)⟩
  · rw [h6, hy0']
  · rw [h6]
    exact y'.isSolution.condition_eq_zero
  · rw [hg]
    exact Prod.ext h6.symm rfl

end SolutionSpace

end FurtherProofs.Orbifold.Problem
