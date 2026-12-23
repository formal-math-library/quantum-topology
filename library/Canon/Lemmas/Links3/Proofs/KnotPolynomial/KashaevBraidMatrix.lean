import Canon.Bridge.Proofs.KnotPolynomial.Kashaev
import Canon.Lemmas.BraidGroup.SigmaWord
import Canon.Lemmas.Coxeter.ArtinTits
import Canon.Lemmas.Coxeter.HeckeBraid
import Canon.Lemmas.Links3.Proofs.CableFormula.BraidAction
import Canon.Lemmas.Links3.Proofs.KnotPolynomial.KashaevYangBaxter

/-!
# The matrix of a braid word in Kashaev's R-matrix

Kashaev's invariant is computed from a matrix `Canon.Kashaev.braidMatrix N w` of a braid word `w`.
It is the matrix of the braid of `w` in the official representation of the braid group that
Kashaev's R-matrix defines on a tensor power of `ℂ^N`.

## Main definitions

* `Published3.Links.KashaevBraidMatrix.rEquiv`: Kashaev's R-matrix as an automorphism.

## Main results

* `Published3.Links.KashaevBraidMatrix.braidWordHom_rEquiv`: it satisfies the braid relations.
* `Published3.Links.KashaevBraidMatrix.braidMatrix_eq_toMatrix`: the matrix of a word.
-/

noncomputable section

open TensorProduct

namespace Published3.Links.KashaevBraidMatrix

open BraidAction (labelBasis)
open Canon.QHolonomicity.WeightModule (localMatrix)

/-- The pure tensors of two basis vectors of `ℂ^N`. -/
abbrev pairBasis (N : ℕ) : Module.Basis (Fin N × Fin N) ℂ ((Fin N → ℂ) ⊗[ℂ] (Fin N → ℂ)) :=
  (Pi.basisFun ℂ (Fin N)).tensorProduct (Pi.basisFun ℂ (Fin N))

/-- The matrix of an automorphism of the tensor square at two neighbouring places. -/
theorem toMatrix_braidGeneratorAction {N : ℕ}
    (c : (Fin N → ℂ) ⊗[ℂ] (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ) ⊗[ℂ] (Fin N → ℂ)) {n : ℕ} (i : Fin n) :
    LinearMap.toMatrix (labelBasis ℂ (Fin N) (n + 1)) (labelBasis ℂ (Fin N) (n + 1))
        (QuantumGroup.braidGeneratorAction c (n + 1) i).toLinearMap =
      localMatrix (LinearMap.toMatrix (pairBasis N) (pairBasis N) c.toLinearMap) i := by
  rw [labelBasis, BraidAction.toMatrix_braidGeneratorAction]
  rfl

variable (N : ℕ) [NeZero N]

/-- Kashaev's R-matrix as an automorphism of the tensor square of `ℂ^N`. -/
def rEquiv : (Fin N → ℂ) ⊗[ℂ] (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ) ⊗[ℂ] (Fin N → ℂ) :=
  Matrix.toLinearEquiv (pairBasis N) (Kashaev.rMatrix N) KashaevYangBaxter.isUnit_det_rMatrix

/-- The matrix of the automorphism. -/
theorem toMatrix_rEquiv :
    LinearMap.toMatrix (pairBasis N) (pairBasis N) (rEquiv N).toLinearMap = Kashaev.rMatrix N :=
  LinearMap.toMatrix_toLin _ _ _

/-- The matrix of the inverse automorphism. -/
theorem toMatrix_rEquiv_symm :
    LinearMap.toMatrix (pairBasis N) (pairBasis N) (rEquiv N).symm.toLinearMap =
      (Kashaev.rMatrix N)⁻¹ :=
  LinearMap.toMatrix_toLin _ _ _

/-- **The braid relations** hold for Kashaev's R-matrix. -/
theorem braidWordHom_rEquiv (m : ℕ) : ∀ r ∈ (CoxeterMatrix.A (m - 1)).braidRelationsSet,
    QuantumGroup.braidWordHom (rEquiv N) m r = 1 := by
  rcases m with _ | n
  · rintro _ ⟨⟨i, -⟩, -⟩
    exact i.elim0
  let b := labelBasis ℂ (Fin N) (n + 1)
  have hinj : ∀ f g : (⨂[ℂ]^(n + 1) (Fin N → ℂ)) ≃ₗ[ℂ] ⨂[ℂ]^(n + 1) (Fin N → ℂ),
      LinearMap.toMatrix b b f.toLinearMap = LinearMap.toMatrix b b g.toLinearMap → f = g :=
    fun f g h => LinearEquiv.toLinearMap_injective ((LinearMap.toMatrix b b).injective h)
  have hmul : ∀ f g : (⨂[ℂ]^(n + 1) (Fin N → ℂ)) ≃ₗ[ℂ] ⨂[ℂ]^(n + 1) (Fin N → ℂ),
      LinearMap.toMatrix b b (f * g).toLinearMap =
        LinearMap.toMatrix b b f.toLinearMap * LinearMap.toMatrix b b g.toLinearMap :=
    fun f g => LinearMap.toMatrix_mul b _ _
  have hgen : ∀ i : Fin n, LinearMap.toMatrix b b
      (QuantumGroup.braidGeneratorAction (rEquiv N) (n + 1) i).toLinearMap =
        localMatrix (Canon.Kashaev.rMatrix N) i := fun i => by
    rw [toMatrix_braidGeneratorAction, toMatrix_rEquiv, Kashaev.rMatrix_eq_rMatrix]
  refine fun r hr => CoxeterMatrix.BraidRelationsHold.freeGroupLift_eq_one _
    ((CoxeterMatrix.braidWord_prod_eq_typeA_iff n _).2 ⟨fun i j h => hinj _ _ ?_,
      fun i j h => hinj _ _ ?_⟩) hr
  · rw [hmul, hmul, hmul, hmul, hgen, hgen, KashaevYangBaxter.localMatrix_rMatrix_braid h]
  · rw [hmul, hmul, hgen, hgen, Canon.Kashaev.localMatrix_comm _ _ (Or.inl h)]

/-- **The matrix of a braid word.** Kashaev's matrix of a word is the matrix of its braid in the
representation of the braid group defined by his R-matrix. -/
theorem braidMatrix_eq_toMatrix {n : ℕ} (w : List (Fin n × Bool)) :
    Canon.Kashaev.braidMatrix N (n := n) w =
      LinearMap.toMatrix (labelBasis ℂ (Fin N) (n + 1)) (labelBasis ℂ (Fin N) (n + 1))
        (QuantumGroup.braidGroupRepresentation (rEquiv N) (n + 1)
          (braidWordHom_rEquiv N (n + 1)) (BraidGroup.ofWord (n + 1) w)).toLinearMap := by
  induction w with
  | nil => exact (LinearMap.toMatrix_one _).symm
  | cons a w ih =>
    obtain ⟨i, e⟩ := a
    have hgen : QuantumGroup.braidGroupRepresentation (rEquiv N) (n + 1)
        (braidWordHom_rEquiv N (n + 1)) (BraidGroup.sigma i) =
          QuantumGroup.braidGeneratorAction (rEquiv N) (n + 1) i :=
      PresentedGroup.toGroup.of _
    rw [BraidGroup.SigmaWord.ofWord_cons, map_mul]
    refine (congrArg₂ (· * ·) ?_ ih).trans (LinearMap.toMatrix_mul _ _ _).symm
    cases e
    · rw [if_neg Bool.false_ne_true, map_inv, hgen, BraidAction.braidGeneratorAction_inv]
      exact ((toMatrix_braidGeneratorAction _ i).trans
        (congrArg (localMatrix · i) (toMatrix_rEquiv_symm N))).symm
    · rw [if_pos rfl, hgen]
      exact ((toMatrix_braidGeneratorAction _ i).trans
        (congrArg (localMatrix · i) (toMatrix_rEquiv N))).symm

end Published3.Links.KashaevBraidMatrix
