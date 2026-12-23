/-
The linearised equations which are conjugated with weights on an end.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Held.Compact
import Canon.Lemmas.FurtherProofs.PropertyP.Held.Constrained
import Canon.Lemmas.FurtherProofs.PropertyP.Held.Weight

/-!
# Linearised equations and weights

Let the perturbation be a term of the slices on an end.  Then the derivative of the perturbation
commutes with functions of the time, so the weight `exp (-δ τ)` conjugates the linearised equation
with its sum with a term of order zero.  All linearised equations in a class of connections differ
by compact operators.

## Main definition

* `FurtherProofs.PropertyP.Perturbation.IsTermOver P τ`: perturbations which depend on the slices
  of `τ`.

## Main results

* `FurtherProofs.PropertyP.sliceDeriv_mem_weightedOperators`: the linearised equation at a form.
* `FurtherProofs.PropertyP.sliceDeriv_add_mem_weightedOperators`: at another connection.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {τ : M → ℝ} {P : Perturbation (I := I) e q}
  {A a : Fin 4 → M → ℍ[ℝ]}

/-- Far out the perturbation depends on the slices of the function `τ`, and at every other point its
derivative depends on a slice or vanishes. -/
structure Perturbation.IsTermOver (P : Perturbation (I := I) e q) (τ : M → ℝ) : Prop where
  exists_isLocalOver : ∃ r : ℝ, P.IsLocalOver fun x => max r (τ x)
  isLocalOver_or (x : M) : (∃ π : M → ℝ, P.IsLocalOver π ∧ ∀ y, π y = π x → τ y = τ x) ∨
    ∀ {A a : Fin 4 → M → ℍ[ℝ]} (i : Fin 3), IsConnection I q A → IsConnection I q a →
      P.deriv A a i x = 0

/-- **Functions of the time** commute with the derivative of the perturbation. -/
theorem Perturbation.IsTermOver.deriv_smul (hP : P.IsTermOver τ) (hA : IsConnection I q A)
    (ha : IsConnection I q a) {φ : ℝ → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ fun y => φ (τ y))
    (hτG : ∀ (g : G) (y : M), τ (g • y) = τ y) (i : Fin 3) (x : M) :
    P.deriv A (fun k y => φ (τ y) • a k y) i x = φ (τ x) • P.deriv A a i x := by
  have hφG : ∀ (g : G) y, φ (τ (g • y)) = φ (τ y) := fun g y => by rw [hτG]
  rcases hP.isLocalOver_or x with ⟨π, hπ, h⟩ | h
  · exact hπ.deriv_smul hA ha hφ hφG (fun y hy => by rw [h y hy]) i
  · rw [h i hA (ha.fun_smul hφ hφG), h i hA ha, smul_zero]

/-- Terms of the slices of `τ` where this function is positive. -/
theorem Perturbation.IsLocalOver.isTermOver (hP : P.IsLocalOver fun x => max 0 (τ x))
    (h0 : ∀ {A a : Fin 4 → M → ℍ[ℝ]} {x : M} (i : Fin 3), IsConnection I q A →
      IsConnection I q a → τ x ≤ 0 → P.deriv A a i x = 0) : P.IsTermOver τ where
  exists_isLocalOver := ⟨0, hP⟩
  isLocalOver_or x := (le_or_gt (τ x) 0).symm.imp (fun hx => ⟨_, hP, fun y hy => by
    rw [max_eq_right hx.le] at hy
    exact (max_eq_iff.1 hy).elim (fun h => absurd h.1 hx.ne) And.left⟩) fun hx _ _ i hA ha =>
      h0 i hA ha hx

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G]
  {he : IsLocalFrameOn I E ∞ e univ} {C : ℝ≥0} (ht : IsTwist e q) (hA : IsConnection I q A)
  (hm : MemLp (deformationPotential he A) ∞ (frameVolume e)) (hC : IsEmbedded he q C)
  (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)) (hP : P.IsTermOver τ)
  (hτ : IsExhaustion e τ) (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x) {δ : ℝ} (hδ : 0 ≤ δ)

include hP

/-- **The linearised equation at a form of class `L²_1`** is conjugated with the weight. -/
theorem sliceDeriv_mem_weightedOperators (J : TwistedJets (twistForm q) imaginaryForms he) :
    sliceDeriv P ht hA hm hC hd J ∈ weightedOperators (sliceDeriv P ht hA hm hC hd 0)
      (expJets ht he hτ hτG hδ) (expLp q hτ hτG hδ)
      (weightTerm ht he hτ hτG (-δ) ∘L twistedValue (twistForm q) imaginaryForms he) :=
  ⟨sliceDeriv_sub_mem_approximable ht hA hC hd hm hP.exists_isLocalOver.choose_spec hτ hτG J 0,
    sliceDeriv_expJets ht hA hm hC hd hτ hτG hδ (fun i x hA ha =>
      hP.deriv_smul hA ha (φ := fun t => Real.exp (-(δ * t)))
        (hτ.isBoundedCutoff_exp hδ).contMDiff hτG i x) J⟩

/-- **The linearised equation at another connection** is conjugated with the weight. -/
theorem sliceDeriv_add_mem_weightedOperators
    {J : TwistedJets (twistForm q) imaginaryForms he} {w : M → FormSpace} (hw : IsSmoothJet J w)
    (hm' : MemLp (deformationPotential he (A + components w)) ∞ (frameVolume e)) :
    sliceDeriv P ht (hA.add hw.isConnection) hm' hC hd 0 ∈
      weightedOperators (sliceDeriv P ht hA hm hC hd 0)
        (expJets ht he hτ hτG hδ) (expLp q hτ hτG hδ)
        (weightTerm ht he hτ hτG (-δ) ∘L twistedValue (twistForm q) imaginaryForms he) := by
  refine ⟨?_, (sliceDeriv_mem_weightedOperators ht (hA.add hw.isConnection) hm' hC hd hP hτ hτG hδ
    0).2⟩
  have h0 : (bracketMap hC ht : TwistedJets (twistForm q) imaginaryForms he →L[ℝ] _).flip 0 = 0 :=
    map_zero _
  rw [sliceDeriv, sliceDeriv, deformationOperator_add ht hA hC hw hm hm',
    perturbationDeriv_add ht hA hC hd hw, map_zero, h0, add_zero, smul_zero, add_zero,
    add_zero, add_assoc, add_sub_add_left_eq_sub, add_sub_assoc]
  exact add_mem (bracketMap_mem_approximable hτ ht hC J).1
    (perturbationDeriv_sub_mem_approximable ht hA hC hd hP.exists_isLocalOver.choose_spec hτ hτG J)

end FurtherProofs.PropertyP
