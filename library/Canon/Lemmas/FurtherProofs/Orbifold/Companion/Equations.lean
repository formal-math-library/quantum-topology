/-
Equations on bundles over a four-orbifold which are the same near a closed set.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Bundle
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.QuietEnds

/-!
# Equations on related bundles

Two bundles over a Riemannian four-orbifold are the same near a closed set, and a perturbation only
depends on the connection on this set.  If the curvatures of two connections correspond to each
other, then so do their energies, their charges and the left sides of their equations.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.HasSameCurvature F' F A' A x`: the curvatures at `x`
  correspond to each other.

## Main results

* `FurtherProofs.Orbifold.Perturbation.IsWithin.toFun_eq_of_gaugeTransform`: perturbations of
  transforms by sections which are only given near the set.
* `FurtherProofs.Orbifold.QuaternionBundle.IsRelative.norm_equation_eq_of_notMem`,
  `FurtherProofs.Orbifold.QuaternionBundle.IsRelative.norm_equation_eq`: the left sides.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold MeasureTheory Filter
open FarTopology.Excision.ParallelFrame (unit_mul_star)
open FurtherProofs.InstantonKnot.Official (conjugation)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T T' : MetricFrame I M 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {A A' : M → FormSpace} {x : M}

namespace QuaternionBundle

/-- An isometry of the quaternions takes the curvature of `A` at `x` to that of `A'`. -/
def HasSameCurvature (F' : QuaternionBundle T') (F : QuaternionBundle T) (A' A : M → FormSpace)
    (x : M) : Prop :=
  ∃ φ : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], ∀ i j, F'.curvature A' i j x = φ (F.curvature A i j x)

namespace HasSameCurvature

section

omit [I.Boundaryless]

/-- Connections which agree near `x`. -/
theorem of_eventuallyEq (h : A' =ᶠ[𝓝 x] A) : F.HasSameCurvature F A' A x :=
  ⟨.refl ℝ ℍ[ℝ], curvature_congr h⟩

theorem symm (h : F'.HasSameCurvature F A' A x) : F.HasSameCurvature F' A A' x :=
  h.imp' LinearIsometryEquiv.symm fun φ hφ i j => (φ.symm_apply_eq.2 (hφ i j)).symm

theorem trans (h : F'.HasSameCurvature F A' A x) {T'' : MetricFrame I M 4}
    {F'' : QuaternionBundle T''} {A'' : M → FormSpace} (h' : F.HasSameCurvature F'' A A'' x) :
    F'.HasSameCurvature F'' A' A'' x := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨ψ, hψ⟩ := h'
  exact ⟨ψ.trans φ, fun i j => (hφ i j).trans (congrArg φ (hψ i j))⟩

variable (h : F'.HasSameCurvature F A' A x)
include h

/-- The energies agree. -/
theorem energyDensity_eq : F'.energyDensity A' x = F.energyDensity A x := by
  obtain ⟨φ, hφ⟩ := h
  simp [energyDensity, hφ]

/-- The charges agree. -/
theorem chargeDensity_eq : F'.chargeDensity A' x = F.chargeDensity A x := by
  obtain ⟨φ, hφ⟩ := h
  simp [chargeDensity, hφ]

/-- The parts of the energy which count on the ends agree. -/
theorem endDensity_eq (τ : M → ℝ) : F'.endDensity τ A' x = F.endDensity τ A x := by
  obtain ⟨φ, hφ⟩ := h
  simp [endDensity, energyDensity, hφ]

end

/-- Transforms by unit sections. -/
theorem gaugeTransform {u : M → ℍ[ℝ]} (hA : F.forms.IsDiffAt A x) (hu : F.IsSmoothAt u x)
    (hu1 : ‖u x‖ = 1) : F.HasSameCurvature F (F.gaugeTransform u A) A x := by
  refine ⟨(conjugation (u x) hu1).symm, fun i j => ?_⟩
  rw [curvature_gaugeTransform hA hu (norm_ne_zero_iff.1 (hu1.trans_ne one_ne_zero)),
    inv_eq_of_mul_eq_one_right (unit_mul_star hu1).1]
  rfl

end HasSameCurvature

end QuaternionBundle

/-- Forms whose components have the same norms have the same norm. -/
private theorem norm_eq_of_forall {a b : FormSpace} (h : ∀ i, ‖a i‖ = ‖b i‖) : ‖a‖ = ‖b‖ := by
  simp [PiLp.norm_eq_of_L2, h]

/-- Equations of connections whose curvatures correspond to each other. -/
theorem QuaternionBundle.equation_eq_map {G : T.Stretch} {G' : T'.Stretch}
    (hG : G'.toFun x = G.toFun x) (hA : F.forms.IsSmoothAt A x) (hA' : F'.forms.IsSmoothAt A' x)
    (φ : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) (h : ∀ i j, F'.curvature A' i j x = φ (F.curvature A i j x))
    (i : Fin 4) : F'.theory.equation G' A' x i = φ (F.theory.equation G A x i) := by
  refine Fin.cases (map_zero φ).symm (fun i => ?_) i
  show (F'.stretch G').selfDualCurvature (G'.components A') i x =
    φ ((F.stretch G).selfDualCurvature (G.components A) i x)
  simp only [selfDualCurvature, PropertyP.selfDual, F.curvature_stretch G hA,
    F'.curvature_stretch G' hA', hG, PropertyP.rotated, h, map_add, map_sum, map_smul]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {C O : Set M} {P : Perturbation F} {f : M → ℍ[ℝ]}

/-- **Perturbations of transforms** by sections which are only given near `C`. -/
theorem Perturbation.IsWithin.toFun_eq_of_gaugeTransform (hP : P.IsWithin C) (hC : IsClosed C)
    (hO : IsOpen O) (hCO : C ⊆ O) (hf : ∀ y ∈ O, F.IsSmoothAt f y ∧ ‖f y‖ = 1)
    (hA : F.IsConnection A) (hA' : F.IsConnection A')
    (h : ∀ y ∈ C, A' y = F.gaugeTransform f A y) (x : M) (i : Fin 4) :
    P.toFun A' x i = (f x)⁻¹ * P.toFun A x i * f x := by
  by_cases hxC : x ∈ C
  swap
  · have h1 (B : M → FormSpace) : P.toFun B x = 0 := P.eq_zero fun h => hxC (hP.support_subset h)
    simp [h1]
  have h0 {y : M} (hy : y ∈ C) : f y ≠ 0 := norm_ne_zero_iff.1 (by simp [(hf y (hCO hy)).2])
  obtain ⟨χ, hχ, hχ0, hχ1, -⟩ := exists_isSmoothFunction_zero_one_nhds I hO.isClosed_compl hC
    (disjoint_compl_left_iff_subset.2 hCO)
  rw [eventually_nhdsSet_iff_forall] at hχ0 hχ1
  have hu : F.IsSmooth fun y => χ y • f y := MetricBundle.isSmooth_iff.2 fun y => by
    by_cases hy : y ∈ O
    · exact (hf y hy).1.smul (hχ.isSmoothFunctionAt y)
    · refine ((MetricBundle.isSmooth_zero (F := F.toMetricBundle)).isSmoothAt
        y).congr_of_eventuallyEq ((hχ0 y hy).mono fun z hz => ?_)
      simp only [hz, Pi.zero_apply, zero_smul]
  have h1 {y : M} (hy : y ∈ C) : (fun y => χ y • f y) =ᶠ[𝓝 y] f :=
    (hχ1 y hy).mono fun z hz => by simp only [hz, one_smul]
  have h2 := P.enorm_mul_sub_le x hA hA' hu
  have h3 : P.majorant.toFun (fun _ => 0) x = 0 := by
    simpa using congrFun (P.majorant.smul 0 (f := fun _ => 0) measurable_const) x
  rw [hP.eqOn (g := fun _ => 0) (fun y hy => ?_) hxC, h3, nonpos_iff_eq_zero, enorm_eq_zero,
    (h1 hxC).eq_of_nhds] at h2
  · have h4 := sub_eq_zero.1 (congrArg (fun a : FormSpace => a i) h2)
    rw [mul_assoc, ← h4, inv_mul_cancel_left₀ (h0 hxC)]
  · rw [enorm_eq_zero]
    ext i : 1
    show F.deriv i (fun y => χ y • f y) y + A y i * (χ y • f y) - (χ y • f y) * A' y i = 0
    rw [MetricBundle.deriv_congr_of_eventuallyEq (h1 hy), (h1 hy).eq_of_nhds, h y hy,
      QuaternionBundle.gaugeTransform_apply, mul_add, mul_assoc, mul_inv_cancel_left₀ (h0 hy),
      mul_inv_cancel_left₀ (h0 hy), add_comm, sub_self]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- **Connections over an open set** agree on a closed subset with connections. -/
theorem QuaternionBundle.exists_isConnection_eqOn (hC : IsClosed C) (hO : IsOpen O) (hCO : C ⊆ O)
    (hA : ∀ y ∈ O, F.forms.IsSmoothAt A y ∧ ∀ i, (A y i).re = 0) :
    ∃ B, F.IsConnection B ∧ EqOn B A C := by
  obtain ⟨χ, hχ, hχ0, hχ1, -⟩ := exists_isSmoothFunction_zero_one_nhds I hO.isClosed_compl hC
    (disjoint_compl_left_iff_subset.2 hCO)
  rw [eventually_nhdsSet_iff_forall] at hχ0 hχ1
  refine ⟨fun y => χ y • A y, ⟨MetricBundle.isSmooth_iff.2 fun y => ?_, fun y i => ?_⟩,
    fun y hy => by simp only [(hχ1 y hy).self_of_nhds, one_smul]⟩
  · by_cases hy : y ∈ O
    · exact (hA y hy).1.smul (hχ.isSmoothFunctionAt y)
    · refine ((MetricBundle.isSmooth_zero (F := F.forms)).isSmoothAt
        y).congr_of_eventuallyEq ((hχ0 y hy).mono fun z hz => ?_)
      simp only [hz, Pi.zero_apply, zero_smul]
  · by_cases hy : y ∈ O
    · simp [(hA y hy).2 i]
    · simp [(hχ0 y hy).self_of_nhds]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- **Connections and sections which are given near two disjoint closed sets.** -/
theorem QuaternionBundle.exists_isConnection_eventuallyEq {D₁ D₂ : Set M} (h₁ : IsClosed D₁)
    (h₂ : IsClosed D₂) (h : Disjoint D₁ D₂) {A₁ A₂ : M → FormSpace} (hA₁ : F.IsConnection A₁)
    (hA₂ : F.IsConnection A₂) (u₁ u₂ : M → ℍ[ℝ]) :
    ∃ (A : M → FormSpace) (u : M → ℍ[ℝ]), F.IsConnection A ∧
      (∀ x ∈ D₁, A =ᶠ[𝓝 x] A₁ ∧ u =ᶠ[𝓝 x] u₁) ∧ ∀ x ∈ D₂, A =ᶠ[𝓝 x] A₂ ∧ u =ᶠ[𝓝 x] u₂ := by
  obtain ⟨θ, hθ, hθ0, hθ1, -⟩ := exists_isSmoothFunction_zero_one_nhds I h₁ h₂ h
  rw [eventually_nhdsSet_iff_forall] at hθ0 hθ1
  exact ⟨A₁ + fun x => θ x • (A₂ - A₁) x, fun x => if θ x = 1 then u₂ x else u₁ x,
    hA₁.add ((hA₂.sub hA₁).smul hθ),
    fun x hx => eventually_and.1 ((hθ0 x hx).mono fun y hy => by simp [hy]),
    fun x hx => eventually_and.1 ((hθ1 x hx).mono fun y hy => by simp [hy])⟩

namespace QuaternionBundle.IsRelative

variable {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] (h : F'.IsRelative F C)
  (hC : IsClosed C) {P : Family F Λ} (hP : P.IsWithin C) {Z : Λ → (M → FormSpace) → Φ} (l : Λ)

/-- **The left sides of the equations** at a point off `C`. -/
theorem norm_equation_eq_of_notMem (hx : x ∉ C) (hA : F.forms.IsSmoothAt A x)
    (hA' : F'.forms.IsSmoothAt A' x) (hc : F'.HasSameCurvature F A' A x) :
    ‖((h.carryFamily hC hP).problem Z).equation (l, A') x‖ = ‖(P.problem Z).equation (l, A) x‖ := by
  show ‖F'.theory.equation _ A' x + (h.carryFamily hC hP).term l A' x‖ =
    ‖F.theory.equation (P.metric l) A x + P.term l A x‖
  rw [hP.term_eq_zero hx, (h.isWithin_carryFamily hC hP).term_eq_zero hx, add_zero, add_zero]
  obtain ⟨φ, hφ⟩ := hc
  refine norm_eq_of_forall fun i => ?_
  rw [equation_eq_map (F' := F') (G := P.metric l) rfl hA hA' (φ : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) hφ]
  exact φ.norm_map _

/-- **The left sides of the equations** if the connection `A'` is a transform of `A` near `C`. -/
theorem norm_equation_eq (hO : IsOpen O) (hCO : C ⊆ O)
    (hf : ∀ y ∈ O, F.IsSmoothAt f y ∧ ‖f y‖ = 1) (hA : F.IsConnection A) (hA' : F'.IsConnection A')
    (hAA : ∀ y ∈ C, A' y = F.gaugeTransform f A y) (hx : x ∈ O)
    (hc : ∀ i j, F'.curvature A' i j x = F.curvature (F.gaugeTransform f A) i j x) :
    ‖((h.carryFamily hC hP).problem Z).equation (l, A') x‖ = ‖(P.problem Z).equation (l, A) x‖ := by
  obtain ⟨B, hB, hBC⟩ := exists_isConnection_eqOn (A := F.gaugeTransform f A) hC hO hCO fun y hy =>
    hA.isSmoothAt_gaugeTransform (eventually_of_mem (hO.mem_nhds hy) hf)
  have h0 : f x ≠ 0 := norm_ne_zero_iff.1 (by simp [(hf x hx).2])
  set φ : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] := LinearMap.mulLeft ℝ (f x)⁻¹ ∘ₗ LinearMap.mulRight ℝ (f x)
  have hφ (q : ℍ[ℝ]) : (f x)⁻¹ * q * f x = φ q := mul_assoc _ _ _
  have h1 {Q : Perturbation F} (hQ : Q.IsWithin C) (i : Fin 4) :
      Q.toFun B x i = φ (Q.toFun A x i) :=
    (hQ.toFun_eq_of_gaugeTransform hC hO hCO hf hA hB (fun y hy => hBC hy) x i).trans (hφ _)
  have h2 (i : Fin 4) : P.term l B x i = φ (P.term l A x i) := by
    simp only [Family.term, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
      map_add, map_sum, map_smul, h1 hP.fixedTerm, h1 (hP.localTerm _)]
  show ‖F'.theory.equation _ A' x + (h.carryFamily hC hP).term l A' x‖ =
    ‖F.theory.equation (P.metric l) A x + P.term l A x‖
  rw [h.term_carryFamily hC hP hB hA' fun y hy => (hBC hy).trans (hAA y hy).symm]
  refine norm_eq_of_forall fun i => ?_
  rw [PiLp.add_apply, PiLp.add_apply, equation_eq_map (F' := F') (G := P.metric l) rfl
    (hA.1.isSmoothAt x) (hA'.1.isSmoothAt x) φ (fun i j => (hc i j).trans
      ((curvature_gaugeTransform (hA.1.isDiffAt x) (hf x hx).1 h0 i j).trans (hφ _))), h2,
    ← map_add, ← hφ, norm_mul, norm_mul, norm_inv, (hf x hx).2, inv_one, one_mul, mul_one]

end QuaternionBundle.IsRelative

end FurtherProofs.Orbifold
