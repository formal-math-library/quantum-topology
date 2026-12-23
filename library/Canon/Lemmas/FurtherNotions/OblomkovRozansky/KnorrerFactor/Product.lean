import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Knorrer.Value
import Canon.Lemmas.StatementNotions.OblomkovRozansky.StrictKoszul

/-!
# Factorizations of the form of the values of the Knörrer functor

Up to corrections the values of the Knörrer functor are products of an exterior algebra, with a
Koszul differential, and of the pullback of a factorization on the reduced space.  The push-forward
from the upper space has values of the same form.  Both parts of the differential are operators on
the value.

## Main definitions

* `FurtherNotions.OblomkovRozansky.IsKoszulProduct`: a factorization has this form.
* `FurtherNotions.OblomkovRozansky.pairOf`, `FurtherNotions.OblomkovRozansky.baseOf`: the two parts of its
  differential.
-/

noncomputable section

open Matrix MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky FurtherTheory
open scoped TensorProduct

namespace FurtherNotions.OblomkovRozansky

variable {n : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {Z : BorelSpace G R₀ n 2}
  {F₀ : Z.Point → ℂ} {E : MixedFactorization Z F₀}
  {P : MixedFactorization (configurationSpace n 2) (potential n)}
  (gens : ExteriorAlgebra ℂ (Root n 1 → ℂ) ⊗[ℂ] E.carrier ≃ₗ[ℂ] P.carrier)

/-- Up to corrections the factorization is the product of the pullback of `E` with an exterior
algebra, where the columns of the Koszul differential are `Y₁ - Ad_{g₁⁻¹ g₂} Y₂` and
`Ad_{g₁}⁻¹ X`. -/
structure IsKoszulProduct [UpperPart Z] : Prop where
  diff_gens : ∀ z ω w, P.diff ∅ z (gens (ω ⊗ₜ w)) = gens (exteriorPair (knorrerColumns z) ω ⊗ₜ w +
    CliffordAlgebra.involute ω ⊗ₜ E.diff ∅ (UpperPart.part z) w)
  sign_gens : ∀ ω w, P.sign (gens (ω ⊗ₜ w)) = gens (CliffordAlgebra.involute ω ⊗ₜ E.sign w)
  rep_gens : ∀ h ω w, P.rep h (gens (ω ⊗ₜ w)) = gens (ExteriorAlgebra.map (LinearMap.mulLeft ℂ
    fun a => (((normalWeight a h)⁻¹ : ℂˣ) : ℂ)) ω ⊗ₜ E.rep (UpperPart.hom Z h) w)

/-- The Koszul differential with given columns. -/
def pairOf : (Root n 1 → ℂ) × (Root n 1 → ℂ) →ₗ[ℂ] Module.End ℂ P.carrier :=
  gens.conj.toLinearMap ∘ₗ LinearMap.rTensorHom E.carrier ∘ₗ exteriorPair

/-- The differential of the pullback. -/
def baseOf (x : Z.Point) : Module.End ℂ P.carrier :=
  gens.conj (TensorProduct.map CliffordAlgebra.involute.toLinearMap (E.diff ∅ x))

variable {gens}

/-- On a product of vectors the Koszul differential acts through the exterior algebra. -/
theorem pairOf_gens (u : (Root n 1 → ℂ) × (Root n 1 → ℂ)) (ω : ExteriorAlgebra ℂ (Root n 1 → ℂ))
    (w : E.carrier) : pairOf gens u (gens (ω ⊗ₜ w)) = gens (exteriorPair u ω ⊗ₜ w) := by
  simp [pairOf, LinearEquiv.conj_apply]

/-- On a product of vectors the differential of the pullback acts through `E`, with the grade
involution of the exterior algebra. -/
theorem baseOf_gens (x : Z.Point) (ω : ExteriorAlgebra ℂ (Root n 1 → ℂ))
    (w : E.carrier) :
    baseOf gens x (gens (ω ⊗ₜ w)) = gens (CliffordAlgebra.involute ω ⊗ₜ E.diff ∅ x w) := by
  simp [baseOf, LinearEquiv.conj_apply]

/-- Operators are equal once they are on products. -/
theorem ext_gens {f g : Module.End ℂ P.carrier} (h : ∀ ω w, f (gens (ω ⊗ₜ w)) = g (gens (ω ⊗ₜ w))) :
    f = g := by
  have e : f ∘ₗ gens.toLinearMap = g ∘ₗ gens.toLinearMap := TensorProduct.ext' h
  exact LinearMap.ext fun v => by simpa using LinearMap.congr_fun e (gens.symm v)

variable (gens) in
/-- The square of the Koszul differential is the sum of the products of the entries of its two
columns. -/
theorem pairOf_mul_pairOf (u : (Root n 1 → ℂ) × (Root n 1 → ℂ)) :
    pairOf gens u * pairOf gens u = (∑ a, u.1 a * u.2 a) • 1 :=
  ext_gens (gens := gens) fun ω w => by
    rw [Module.End.mul_apply, pairOf_gens, pairOf_gens, exteriorPair_exteriorPair,
      ← TensorProduct.smul_tmul', map_smul]
    rfl

/-- The action of a pair on the exterior algebra anticommutes with the grade involution. -/
theorem involute_exteriorPair (u : (Root n 1 → ℂ) × (Root n 1 → ℂ))
    (ω : ExteriorAlgebra ℂ (Root n 1 → ℂ)) : CliffordAlgebra.involute (exteriorPair u ω) =
      -exteriorPair u (CliffordAlgebra.involute ω) := by
  rw [exteriorPair_apply, exteriorPair_apply, map_add, map_mul, involute_contractLeft,
    show CliffordAlgebra.involute (ExteriorAlgebra.ι ℂ u.1) = -ExteriorAlgebra.ι ℂ u.1 from
      CliffordAlgebra.involute_ι _, neg_mul, neg_add]

/-- If the generators of the exterior algebra are multiplied by units, the first column of a pair is
multiplied by these units and the second one by their inverses. -/
theorem map_exteriorPair (c : Root n 1 → ℂˣ) (u : (Root n 1 → ℂ) × (Root n 1 → ℂ))
    (ω : ExteriorAlgebra ℂ (Root n 1 → ℂ)) :
    ExteriorAlgebra.map (LinearMap.mulLeft ℂ fun a => (c a : ℂ)) (exteriorPair u ω) =
      exteriorPair (fun a => c a * u.1 a, fun a => ((c a)⁻¹ : ℂˣ) * u.2 a)
        (ExteriorAlgebra.map (LinearMap.mulLeft ℂ fun a => (c a : ℂ)) ω) := by
  rw [exteriorPair_apply, exteriorPair_apply, map_add, map_mul, ExteriorAlgebra.map_apply_ι,
    contractLeft_map]
  congr 4
  ext a
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    LinearMap.mulLeft_apply, Pi.mul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun b _ => by rw [mul_mul_mul_comm, Units.inv_mul, one_mul]

variable (gens) in
/-- The differential of the pullback anticommutes with the Koszul differential. -/
theorem baseOf_mul_pairOf (x : Z.Point) (u : (Root n 1 → ℂ) × (Root n 1 → ℂ)) :
    baseOf gens x * pairOf gens u = -(pairOf gens u * baseOf gens x) :=
  ext_gens (gens := gens) fun ω w => by
    simp [pairOf_gens, baseOf_gens, involute_exteriorPair, TensorProduct.neg_tmul]

namespace IsKoszulProduct

variable [UpperPart Z] (h : IsKoszulProduct gens)
include h

/-- The differential, without corrections, is the sum of the Koszul differential and of that of the
pullback. -/
theorem diff_eq (z : ConfigPoint n 2) :
    P.diff ∅ z = pairOf gens (knorrerColumns z) + baseOf gens (UpperPart.part z) :=
  ext_gens (gens := gens) fun ω w => by
    rw [LinearMap.add_apply, pairOf_gens, baseOf_gens, ← map_add]
    exact h.diff_gens z ω w

/-- The parity anticommutes with the Koszul differential. -/
theorem sign_mul_pairOf (u : (Root n 1 → ℂ) × (Root n 1 → ℂ)) :
    P.sign * pairOf gens u = -(pairOf gens u * P.sign) :=
  ext_gens (gens := gens) fun ω w => by
    simp [pairOf_gens, h.sign_gens, involute_exteriorPair, TensorProduct.neg_tmul]

/-- An element of the group turns the Koszul differential into the one whose first column is
multiplied by the inverse weights of the entries and whose second column is multiplied by the
weights. -/
theorem rep_mul_pairOf {g : EquivGroup (GL (Fin n) ℂ) n 2} {c : Root n 1 → ℂˣ}
    (hc : ∀ a, (normalWeight a g)⁻¹ = c a) (u : (Root n 1 → ℂ) × (Root n 1 → ℂ)) :
    P.rep g * pairOf gens u =
      pairOf gens (fun a => c a * u.1 a, fun a => ((c a)⁻¹ : ℂˣ) * u.2 a) * P.rep g :=
  ext_gens (gens := gens) fun ω w => by
    simp only [Module.End.mul_apply, pairOf_gens, h.rep_gens, map_exteriorPair, hc]

end IsKoszulProduct

end FurtherNotions.OblomkovRozansky
