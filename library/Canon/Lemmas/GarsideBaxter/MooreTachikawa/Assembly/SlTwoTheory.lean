/-
The values of the Moore–Tachikawa field theory of `SL₂`.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Variety
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Assembly.Theory
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Assembly.ThreeHoles
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Holonomic.Nondegenerate
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlTwo.PantsSlice
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlTwo.Trinion
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SpecialLinearIntegral
import Mathlib.RingTheory.KrullDimension.Polynomial

/-!
# The values of the field theory of `SL₂`

The field theory of the trinion of `SL₂` takes values in holomorphic symplectic varieties and
sends both discs to `G` times the slice and the sphere with three incoming circles to
`ℂ² ⊗ ℂ² ⊗ ℂ²`.

## Main results

* `GarsideBaxter.MooreTachikawa.Trinion.isPantsValue`: the value of the sphere with three holes.
* `GarsideBaxter.MooreTachikawa.Trinion.exists_theory_values`: the values for a trinion.
* `GarsideBaxter.MooreTachikawa.exists_theory_values_specialLinear_two`: the values.
* `GarsideBaxter.MooreTachikawa.pants_casimir_eq`: the three moment maps of `ℂ² ⊗ ℂ² ⊗ ℂ²` have
  the same quadratic invariant.
-/

noncomputable section

open CategoryTheory BordismB ComplexAlgebraicGroup

namespace GarsideBaxter.MooreTachikawa

open SlTwo

/-- The member of the family of a trinion for three legs and genus zero is its pants. -/
theorem Trinion.family_value_pants {G : ComplexAlgebraicGroup} [Algebra.Smooth ℂ G.functions]
    (D : Trinion G) {μ : G.functions →ₗ[ℂ] ℂ} (hμ : RightComodule.IsNormalizedIntegral μ) :
    ((D.family hμ).value (Fin 3) 0).Isomorphic D.pants := by
  refine (Trinion.isHandled_family hμ (Fin 3) 0).unique hμ (Trinion.IsChain.isHandled ?_ (n := 3))
  refine ⟨Equiv.refl _, ?_⟩
  rw [Trinion.chain]
  exact reindex_refl _

/-- The field theory of a trinion sends the sphere with three incoming circles to its pants. -/
theorem Trinion.isPantsValue {G : ComplexAlgebraicGroup} [Algebra.Smooth ℂ G.functions]
    (D : Trinion G) {μ : G.functions →ₗ[ℂ] ℂ} (hμ : RightComodule.IsNormalizedIntegral μ)
    {Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) → HamiltonianAlgebra
      fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G}
    (hZ : ∀ {M N : ClosedOrientedManifold 1} (V : BordismB M N),
      (D.family hμ).IsBordismValue V (Z (Hom.mk V))) :
    HamiltonianAlgebra.IsPantsValue Z D.pants := by
  obtain ⟨V, hV, hVf, hg⟩ := exists_rep_threeIncoming
  have h := (GluingFamily.IsSurfaceValue.isomorphic (hZ V)
    (GluingFamily.isBordismValue_of_unique (F := D.family hμ) hg threeCircles))
  have h' := isomorphic_of_iso_reindex (isomorphic_of_twist (D.family hμ).involution h)
  rw [hVf] at h'
  refine isomorphic_trans (isomorphic_symm (D.family_value_pants hμ))
    (isomorphic_trans (isomorphic_symm (twist_of_eq_false _ _ fun i ↦ ?_)) h')
  fin_cases i <;> rfl

/-- A trinion with trivial involution gives a field theory with values in holomorphic symplectic
varieties that respects duality: every bordism goes to its value, both discs to the cap and the
three-holed sphere to the pants. -/
theorem Trinion.exists_theory_values {G : ComplexAlgebraicGroup} [Algebra.Smooth ℂ G.functions]
    (D : Trinion G) (hθ : D.involution = GroupInvolution.refl _) {μ : G.functions →ₗ[ℂ] ℂ}
    (hμ : RightComodule.IsNormalizedIntegral μ) :
    ∃ Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) → HamiltonianAlgebra
        fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G,
      HamiltonianAlgebra.IsReducedFieldTheory Z True ∧
      (∀ {M N : ClosedOrientedManifold 1} (f : M ⟶ N),
        (Z f).poisson.IsHolomorphicSymplecticVariety) ∧
      (∀ {M N : ClosedOrientedManifold 1} (V : BordismB M N),
        (D.family hμ).IsBordismValue V (Z (Hom.mk V))) ∧
      HamiltonianAlgebra.IsCapValue Z D.cap ∧
      D.cap.IsIsomorphicAlong (Z (Hom.mk disc)) discBoundary ∧
      HamiltonianAlgebra.IsPantsValue Z D.pants := by
  obtain ⟨Z, hZ, hfin, hcover, hval, hcap, hdisc⟩ :=
    (D.family hμ).exists_isReducedFieldTheory_values hμ (D.family_value_cotangent hμ)
  refine ⟨Z, hZ.of_imp fun _ ↦ hθ, fun f ↦ ?_, hval, isCapValue_iff.2
    (isomorphic_trans (isomorphic_symm (D.family_value_cap hμ)) (isCapValue_iff.1 hcap)),
    isomorphic_trans ?_ hdisc, D.isPantsValue hμ hval⟩
  · obtain ⟨hft, hred⟩ := hfin f
    exact ((hcover f).isHolonomic hμ).isHolomorphicSymplecticVariety
  · refine isomorphic_trans (isomorphic_symm (D.family_value_cap hμ)) (isomorphic_symm ?_)
    show (twist D.involution _ _).Isomorphic _
    rw [hθ]
    exact twist_refl _ _

/-- There is a field theory of `SL₂` with values in holomorphic symplectic varieties, both discs
going to `G` times the slice and the three-holed sphere to `ℂ² ⊗ ℂ² ⊗ ℂ²`. -/
theorem exists_theory_values_specialLinear_two :
    ∃ (Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) →
        HamiltonianAlgebra fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦
          specialLinear 2)
      (U : HamiltonianAlgebra fun _ : Unit ↦ specialLinear 2)
      (W : HamiltonianAlgebra fun _ : Fin 3 ↦ specialLinear 2),
      HamiltonianAlgebra.IsReducedFieldTheory Z True ∧
      (∀ {M N : ClosedOrientedManifold 1} (f : M ⟶ N),
        (Z f).poisson.IsHolomorphicSymplecticVariety) ∧
      HamiltonianAlgebra.IsSliceBundle (Set.range fun t : ℂ ↦ traceDual !![0, 1; t, 0]) U ∧
      HamiltonianAlgebra.IsCapValue Z U ∧ U.IsIsomorphicAlong (Z (Hom.mk disc)) discBoundary ∧
      HamiltonianAlgebra.IsPantsValue Z W ∧ W.Isomorphic pants := by
  have := _root_.SlTwo.smooth_functions
  obtain ⟨μ, hμ⟩ := exists_isNormalizedIntegral_specialLinearGroup 2
  obtain ⟨D, hθ, hD, hP⟩ := exists_trinion_specialLinear_pants
  obtain ⟨Z, hZ, hS, -, hcap, hdisc, hpants⟩ := D.exists_theory_values hθ hμ
  exact ⟨Z, D.cap, D.pants, hZ, hS, hD, hcap, hdisc, hpants, hP⟩

/-- The quadratic invariant of a moment map of `ℂ² ⊗ ℂ² ⊗ ℂ²` is the same for the three legs:
Cayley's hyperdeterminant. -/
theorem pants_casimir_eq (χ : pants.carrier →ₐ[ℂ] ℂ) (r : Fin 3) :
    χ ((pants.action r).comoment _root_.SlTwo.tangentH) ^ 2 +
        4 * (χ ((pants.action r).comoment _root_.SlTwo.tangentE) *
          χ ((pants.action r).comoment _root_.SlTwo.tangentF)) =
      χ ((pants.action 2).comoment _root_.SlTwo.tangentH) ^ 2 +
        4 * (χ ((pants.action 2).comoment _root_.SlTwo.tangentE) *
          χ ((pants.action 2).comoment _root_.SlTwo.tangentF)) := by
  simp only [apply_pants_comoment, _root_.SlTwo.mat_h, _root_.SlTwo.mat_e, _root_.SlTwo.mat_f]
  generalize (fun u ↦ χ (pantsVar u)) = x
  fin_cases r <;>
    simp [momentValue, legMap, legForm, planeForm, sum_legs, update_zero_eq, update_one_eq,
      update_two_eq, Fin.prod_univ_three, Fin.sum_univ_two] <;>
    ring

/-- The trinion of `SL₂` has dimension eight. -/
theorem ringKrullDim_pants : ringKrullDim pants.carrier = 8 := by
  show ringKrullDim (MvPolynomial (Fin 3 → Fin 2) ℂ) = 8
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
    Nat.card_eq_fintype_card]
  simp

end GarsideBaxter.MooreTachikawa

end
