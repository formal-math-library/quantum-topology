/-
The Lie algebra of a reductive group acts on the functions on a power of the group by conjugation.
-/
import Canon.Lemmas.FurtherTheorems.PuncturedSurface.FramedRing
import Canon.Lemmas.FurtherTheorems.PuncturedSurface.Minors
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.DerivationAction

/-!
# The conjugation action on the functions on a power of a reductive group

The Lie algebra `𝔤` of a connected reductive group `G` acts on `O(G)` by the derivative of
`(h f) x = f (h⁻¹ x h)`.  A derivation of `O(G)` gives one of `O(G ^ (2 g))`, which is the given one
on every factor, so that `𝔤` acts on `O(G ^ (2 g))` as well.

## Main definitions and results

* `FurtherNotions.ClassicalPattern.framedDerivation`: a derivation of `O(G)` on every factor.
* `FurtherNotions.ClassicalPattern.conjugation`: the action of `𝔤` on `O(G)`.
-/

open TensorProduct QuantumGroup QuantumGroup.ReductiveDatum.envelopingAlgebra AffineGroup
open ChainFactorization ChainFactorization.ClassicalCharacterVariety ShortProofs.GoodLocus
open FurtherTheorems.PuncturedSurface

noncomputable section

namespace FurtherNotions.ClassicalPattern

section Derivation

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] {g : ℕ}

/-- Derivations of the functions on `G ^ (2 g)` agree if they agree on the functions of every
factor. -/
theorem derivation_ext {D D' : Derivation ℂ (FramedRing H g) (FramedRing H g)}
    (h : ∀ i f, D ((universalPoint H g i).hom f) = D' ((universalPoint H g i).hom f)) : D = D' :=
  Derivation.ext_of_adjoin_eq_top (⋃ i, Set.range (universalPoint H g i).hom)
    (framedRing_eq_top fun i f => Algebra.subset_adjoin (Set.mem_iUnion.2 ⟨i, f, rfl⟩))
    fun x hx => by
      obtain ⟨i, f, rfl⟩ := Set.mem_iUnion.1 hx
      exact h i f

/-- A tautological point deformed to first order along a derivation of `O(G)`. -/
def deformedPoint (d : Derivation ℂ H H) (i : Loops g) :
    Points ℂ H (TrivSqZeroExt (FramedRing H g) (FramedRing H g)) :=
  Points.of <| AlgHom.ofLinearMap
    ((TrivSqZeroExt.inlAlgHom ℂ _ _).toLinearMap ∘ₗ (universalPoint H g i).hom.toLinearMap +
      (TrivSqZeroExt.inrHom (FramedRing H g) (FramedRing H g)).restrictScalars ℂ ∘ₗ
        (universalPoint H g i).hom.toLinearMap ∘ₗ d.toLinearMap)
    (TrivSqZeroExt.ext (by simp) (by simp))
    fun x y => TrivSqZeroExt.ext (by simp) (by simp [mul_comm])

theorem fst_framedLift_deformedPoint (d : Derivation ℂ H H) (f : FramedRing H g) :
    (framedLift (deformedPoint d) f).fst = f := by
  refine DFunLike.congr_fun (PiTensorProduct.algHom_ext fun i => AlgHom.ext fun x => ?_ :
    (TrivSqZeroExt.fstHom ℂ _ _).comp (framedLift (deformedPoint d)) = AlgHom.id ℂ _) f
  have h := congrArg (fun P => (P.hom x).fst) (map_framedLift_universalPoint (deformedPoint d) i)
  refine h.trans ?_
  simp [deformedPoint, universalPoint]

/-- A derivation of `O(G)` on every factor of `O(G ^ (2 g))`. -/
def framedDerivation (d : Derivation ℂ H H) : Derivation ℂ (FramedRing H g) (FramedRing H g) :=
  Derivation.mk'
    ((TrivSqZeroExt.sndHom (FramedRing H g) (FramedRing H g)).restrictScalars ℂ ∘ₗ
      (framedLift (deformedPoint d)).toLinearMap)
    fun a b => by simp [fst_framedLift_deformedPoint, mul_comm]

theorem framedDerivation_universalPoint (d : Derivation ℂ H H) (i : Loops g) (f : H) :
    framedDerivation d ((universalPoint H g i).hom f) = (universalPoint H g i).hom (d f) := by
  have h := congrArg (fun P => (P.hom f).snd) (map_framedLift_universalPoint (deformedPoint d) i)
  refine h.trans ?_
  simp [deformedPoint]

variable (H g) in
/-- The derivations of `O(G)` act on `O(G ^ (2 g))`. -/
def framedDerivationHom :
    Derivation ℂ H H →ₗ⁅ℂ⁆ Derivation ℂ (FramedRing H g) (FramedRing H g) where
  toFun := framedDerivation
  map_add' d d' := derivation_ext fun i f => by simp [framedDerivation_universalPoint]
  map_smul' c d := derivation_ext fun i f => by simp [framedDerivation_universalPoint]
  map_lie' {d d'} := derivation_ext fun i f => by
    simp [framedDerivation_universalPoint, Derivation.commutator_apply]

end Derivation

-- the module structures of `O(G)` agree only after unfolding its ring structure
set_option backward.isDefEq.respectTransparency false

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ)

/-- The functional of a function moved by conjugation. -/
theorem functional_conjugation (x : G.lieAlgebra ℂ) (f : ClassicalFunctions G)
    (a : G.envelopingAlgebra ℂ) :
    functional G ((rightDerivation x - leftDerivation x) f) a =
      functional G f (a * ι G ℂ x - ι G ℂ x * a) := by
  rw [Derivation.sub_apply, map_sub, LinearMap.sub_apply, map_sub]
  congr 1
  · exact functional_translate G _ a f
  · refine (functional_regularCoeff _ f a).trans ?_
    rw [evalAt_apply, functional_translate]

/-- The action of the Lie algebra on the functions on `G` by conjugation: the derivative of
`(h f) x = f (h⁻¹ x h)`. -/
def conjugation :
    G.lieAlgebra ℂ →ₗ⁅ℂ⁆ Derivation ℂ (ClassicalFunctions G) (ClassicalFunctions G) where
  toFun x := rightDerivation x - leftDerivation x
  map_add' x y := Derivation.ext fun f => functional_injective G <| LinearMap.ext fun a => by
    rw [Derivation.add_apply, map_add, LinearMap.add_apply, functional_conjugation,
      functional_conjugation, functional_conjugation, ← map_add]
    congr 1
    rw [← ιLinear_apply, map_add, ιLinear_apply, ιLinear_apply]
    noncomm_ring
  map_smul' c x := Derivation.ext fun f => functional_injective G <| LinearMap.ext fun a => by
    rw [Derivation.smul_apply, map_smul, LinearMap.smul_apply, functional_conjugation,
      functional_conjugation, ← map_smul]
    congr 1
    rw [← ιLinear_apply, map_smul, ιLinear_apply, smul_sub, mul_smul_comm, smul_mul_assoc]
    rfl
  map_lie' {x y} := Derivation.ext fun f => functional_injective G <| LinearMap.ext fun a => by
    rw [Derivation.commutator_apply, map_sub, LinearMap.sub_apply, functional_conjugation,
      functional_conjugation, functional_conjugation, functional_conjugation,
      functional_conjugation, ← map_sub, ι_lie]
    congr 1
    noncomm_ring

end FurtherNotions.ClassicalPattern

end
