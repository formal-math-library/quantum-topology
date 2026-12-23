/-
Ends on which solutions with little energy are close to finitely many models.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.Cut
import Canon.Lemmas.FurtherProofs.Orbifold.Framed.Perturbation
import Canon.Lemmas.FurtherProofs.Orbifold.Framed.Solution
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.Coclosed
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.Forms

/-!
# Quiet ends

The compactness of the solutions of the perturbed equation of anti-self-duality on a manifold with
ends uses the following facts about the ends only: where a solution has little energy, it is close
to one of finitely many models and can be cut off; connections which are close to the models have a
gap and a bounded transform; and solutions which are close to each other in a slice are close to
each other at all points far out.

The models are constant on the ends, but they need not be flat, because the perturbation does not
vanish there.  So the curvature along the slices is not counted in the energy of an end.  The
solutions may belong to different perturbations, for which the same estimates hold.

## Main definitions

* `FurtherProofs.Orbifold.Perturbation.equation`: the left side of the perturbed equation.
* `FurtherProofs.Orbifold.QuaternionBundle.endDensity τ`: the density of the energy.
* `FurtherProofs.Orbifold.QuaternionBundle.IsQuiet 𝓑 A U δ`: on the set `U` the connection
  `A` is close to one of the models.
* `FurtherProofs.Orbifold.Perturbation.HasQuietEnds P 𝓠 τ 𝓑`: the facts about the ends.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.energyDensity_le`: the self-dual curvature and the
  density of the energy on the ends bound the curvature.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace selfDualForm)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- The left side of the perturbed equation of anti-self-duality. -/
def Perturbation.equation (P : Perturbation F) (A : M → FormSpace) : M → FormSpace :=
  selfDualForm (F.selfDualCurvature A) + P.toFun A

omit [I.Boundaryless] in
/-- The solutions of the perturbed equation. -/
theorem Perturbation.isSolution_iff {P : Perturbation F} {A : M → FormSpace} :
    F.IsSolution P.toFun A ↔ F.IsConnection A ∧ P.equation A = 0 := by
  refine ⟨fun h => ⟨h.isConnection, funext fun x => ?_⟩, fun h => ⟨h.1, fun i x => ?_⟩⟩
  · ext i : 1
    refine Fin.cases ?_ (fun i => h.selfDualCurvature_add i x) i
    exact (zero_add _).trans (P.apply_zero x h.isConnection)
  · exact congrArg (fun a : FormSpace => a i.succ) (congrFun h.2 x)

/-- The norm of the left side does not change under gauge transformations. -/
theorem Perturbation.norm_equation_gaugeTransform [T2Space M]
    (P : Perturbation F) {A : M → FormSpace} (hA : F.IsConnection A) {u : M → ℍ[ℝ]}
    (hu : u ∈ F.gaugeGroup) (x : M) : ‖P.equation (F.gaugeTransform u A) x‖ = ‖P.equation A x‖ := by
  have h0 := QuaternionBundle.ne_zero_of_mem_gaugeGroup hu x
  have h1 (i : Fin 4) : P.equation (F.gaugeTransform u A) x i =
      (u x)⁻¹ * P.equation A x i * u x := by
    refine (congrArg (_ + ·) (P.toFun_gaugeTransform hA hu x i)).trans ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [equation, selfDualForm]
    · simp [equation, selfDualForm, QuaternionBundle.selfDualCurvature_gaugeTransform
        (hA.1.isDiffAt x) (hu.1.isSmoothAt x) h0, mul_add, add_mul]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  simp [PiLp.norm_sq_eq_of_L2, h1, hu.2 x]

namespace QuaternionBundle

section Density

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

variable (F) in
/-- The density of the energy, where only the curvature in the direction of the time counts on the
ends. -/
def endDensity (τ : M → ℝ) (A : M → FormSpace) (x : M) : ℝ≥0∞ :=
  ENNReal.ofReal (if 0 < τ x then ∑ i : Fin 3, ‖F.curvature A 0 i.succ x‖ ^ 2 else
    F.energyDensity A x)

variable {τ : M → ℝ}

omit [I.Boundaryless] in
variable (F τ) in
/-- The density belongs to a part of the energy. -/
theorem isEnergyPart_endDensity : F.IsEnergyPart (F.endDensity τ) where
  le A x := by
    refine ENNReal.ofReal_le_ofReal ?_
    split_ifs with h
    · exact Finset.sum_le_sum fun i _ => le_add_of_nonneg_right (sq_nonneg _)
    · exact le_rfl
  eq_of_curvature_eq hv h := by simp [endDensity, energyDensity, h, hv]

omit [I.Boundaryless] in
/-- **The self-dual curvature and the density of the energy bound the curvature.** -/
theorem energyDensity_le (τ : M → ℝ) (A : M → FormSpace) (x : M) :
    ENNReal.ofReal (F.energyDensity A x) ≤
      3 * F.endDensity τ A x + 2 * ENNReal.ofReal (∑ i, ‖F.selfDualCurvature A i x‖ ^ 2) := by
  have h0 : 0 ≤ F.energyDensity A x := F.energyDensity_nonneg A x
  have h1 (i : Fin 3) : ‖F.curvature A (i + 1).succ (i + 2).succ x‖ ^ 2 ≤
      2 * ‖F.curvature A 0 i.succ x‖ ^ 2 + 2 * ‖F.selfDualCurvature A i x‖ ^ 2 := by
    have h2 : F.curvature A (i + 1).succ (i + 2).succ x =
        F.selfDualCurvature A i x - F.curvature A 0 i.succ x := by
      rw [selfDualCurvature, PropertyP.selfDual, add_sub_cancel_left]
    have h3 := norm_sub_le (F.selfDualCurvature A i x) (F.curvature A 0 i.succ x)
    rw [← h2] at h3
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h3 2,
      sq_nonneg (‖F.selfDualCurvature A i x‖ - ‖F.curvature A 0 i.succ x‖)]
  have h2 : 0 ≤ ∑ i, ‖F.selfDualCurvature A i x‖ ^ 2 := by positivity
  rw [endDensity, ← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by split_ifs <;> positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  split_ifs with h
  · rw [energyDensity, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by linarith [h1 i]
  · linarith

end Density

variable (F) in
/-- On the set `U` the transform of `A` by a unit section is within `δ` of one of the models in
`𝓑`. -/
def IsQuiet (𝓑 : Set (M → FormSpace)) (A : M → FormSpace) (U : Set M) (δ : ℝ≥0) : Prop :=
  ∃ B ∈ 𝓑, ∃ w : M → ℍ[ℝ],
    (∀ x ∈ U, F.IsSmoothAt w x ∧ ‖w x‖ = 1 ∧ ‖F.gaugeTransform w A x - B x‖ ≤ δ) ∧
      ∀ p ∈ ({2, 4} : Set ℝ≥0∞),
        eLpNorm (fun x => F.gaugeTransform w A x - B x) p (T.volume.restrict U) ≤ δ

omit [I.Boundaryless] in
/-- Smaller sets and larger bounds. -/
theorem IsQuiet.mono {𝓑 : Set (M → FormSpace)} {A : M → FormSpace} {U U' : Set M} {δ δ' : ℝ≥0}
    (h : F.IsQuiet 𝓑 A U δ) (hU : U' ⊆ U) (hδ : δ ≤ δ') : F.IsQuiet 𝓑 A U' δ' := by
  obtain ⟨B, hB, w, h1, h2⟩ := h
  exact ⟨B, hB, w, fun x hx => ⟨(h1 x (hU hx)).1, (h1 x (hU hx)).2.1, (h1 x (hU hx)).2.2.trans hδ⟩,
    fun p hp => ((eLpNorm_mono_measure _ (Measure.restrict_mono hU le_rfl)).trans (h2 p hp)).trans
      (ENNReal.coe_le_coe.2 hδ)⟩

end QuaternionBundle

/-- The facts about the ends, where the time `τ` is positive, which compactness uses.  The limits
solve the equation for the perturbation `P`, the solutions in the family that for one in `𝓠`. -/
structure Perturbation.HasQuietEnds (P : Perturbation F) (𝓠 : Set (Perturbation F)) (τ : M → ℝ)
    (𝓑 : Set (M → FormSpace)) : Prop where
  finite : 𝓑.Finite
  isConnection : ∀ B ∈ 𝓑, F.IsConnection B
  exists_norm_le : ∀ B ∈ 𝓑, ∃ K : ℝ, ∀ x, ‖B x‖ ≤ K
  /-- Far out the perturbations only depend on the class of the connection there. -/
  exists_toFun_eq (R : ℝ) : ∃ R' : ℝ, ∀ Q ∈ 𝓠, ∀ (A A' : M → FormSpace) (u : M → ℍ[ℝ]),
    F.IsConnection A → F.IsConnection A' →
    (∀ x, R < τ x → (F.IsSmoothAt u x ∧ ‖u x‖ = 1) ∧ A' x = F.gaugeTransform u A x) →
    ∀ x, R' < τ x → ∀ i, Q.toFun A' x i = (u x)⁻¹ * Q.toFun A x i * u x
  /-- The perturbations agree with `P` on connections which are close to the models. -/
  exists_toFun_eq_of_isQuiet : ∃ δ : ℝ≥0, 0 < δ ∧ ∃ r : ℝ, ∀ Q ∈ 𝓠, ∀ (A : M → FormSpace) (t : ℝ),
    F.IsConnection A → r ≤ t → F.IsQuiet 𝓑 A {x | t < τ x} δ →
      ∀ x, t + r < τ x → Q.toFun A x = P.toFun A x
  /-- Solutions with little energy on the ends are close to the models after some time. -/
  exists_isQuiet : ∃ ε : ℝ≥0, 0 < ε ∧ ∀ δ : ℝ≥0, 0 < δ → ∃ r : ℝ,
    ∀ Q ∈ 𝓠, ∀ (A : M → FormSpace) (t : ℝ), F.IsConnection A → r ≤ t →
      (∀ x, t - r < τ x → Q.equation A x = 0) →
      ∫⁻ x in {x | t - r < τ x}, F.endDensity τ A x ∂T.volume ≤ ε →
      F.IsQuiet 𝓑 A {x | t < τ x} δ
  /-- Solutions with little energy between two times are cut off at the second one, and are close to
  the models in between. -/
  exists_isCut : ∃ ε : ℝ≥0, 0 < ε ∧ ∃ r : ℝ≥0 → ℝ, ∀ η : ℝ≥0, 0 < η →
    ∀ Q ∈ 𝓠, ∀ (A : M → FormSpace) (t c : ℝ), F.IsConnection A → 0 ≤ t → t + r η ≤ c →
      (∀ x, t < τ x → τ x < c + r η → Q.equation A x = 0) →
      ∫⁻ x in {x | t < τ x ∧ τ x < c + r η}, F.endDensity τ A x ∂T.volume ≤ ε →
      ∃ A' : M → FormSpace, F.IsCut (F.endDensity τ) P.equation A A' {x | c ≤ τ x} η ∧
        (∀ δ, η ≤ δ → F.IsQuiet 𝓑 A' {x | t + r δ < τ x} δ) ∧
        ∃ R, ∀ x, R < τ x → P.equation A' x = 0
  /-- Connections which are close to the models have a gap. -/
  exists_hasGap : ∃ δ : ℝ≥0, 0 < δ ∧ ∀ t : ℝ, ∃ C : ℝ≥0, ∀ A : M → FormSpace, F.IsConnection A →
    F.IsQuiet 𝓑 A {x | t < τ x} δ → F.HasGap A C
  /-- Connections which are close to the models have bounded transforms. -/
  exists_bounded : ∃ δ : ℝ≥0, 0 < δ ∧ ∀ (A : M → FormSpace) (t : ℝ), F.IsConnection A →
    F.IsQuiet 𝓑 A {x | t < τ x} δ → ∃ g ∈ F.gaugeGroup, ∃ K : ℝ, ∀ x, ‖F.gaugeTransform g A x‖ ≤ K
  /-- Small solutions of the equation in a slice tend to zero far out. -/
  tendsto_zero (A a : M → FormSpace) : F.IsConnection A → (∃ K : ℝ, ∀ x, ‖A x‖ ≤ K) →
    (∃ R, ∀ x, R < τ x → P.equation A x = 0) → F.IsConnection a → MemLp a 2 T.volume →
    MemLp a 4 T.volume → P.equation (A + a) = 0 → F.IsCoclosed A a →
    Tendsto a (cocompact M) (𝓝 0)

end FurtherProofs.Orbifold
