/-
Krammer's representation of the Birman–Wenzl–Murakami algebra in proofs, compared with the official
one.
-/
import Canon.BMW.Braid
import Canon.Lemmas.BMW.KrammerModule
import Canon.Lemmas.Braid.Garside
import Canon.Published2.BMW.Krammer
import Mathlib.Algebra.Ring.Action.ConjAct

/-!
# Krammer's representation in proofs

The proofs about the algebra of Birman and Wenzl use the matrices of Bigelow, and they state the
relations between the parameters without inverses.  The official version has the matrices and the
relations of Krammer and Zinno.  There the parameter `t` has the other sign, and the strands are
counted from the other end, as after a conjugation with the half twist.

## Main results

* `Published2.Links.BMW.krammerParams_iff`: the parameters.
* `Published2.Links.BMW.krammerMatrix_eq`: the representation by matrices.
* `Published2.Links.BMW.krammerAction_apply`: the action on vectors.
-/

namespace Published2.Links.BMW

open scoped Matrix

variable {R : Type*} [CommRing R] {κ t q l m : Rˣ}

/-- Units satisfy the relations `BMWAlgebraB.KrammerParams` exactly when they satisfy the official
ones, `Published2.BMW.KrammerParameters`, with `-t` for `t`. -/
theorem krammerParams_iff :
    BMWAlgebraB.KrammerParams κ t q l m ↔ Published2.BMW.KrammerParameters κ q (-t) l m := by
  have hκ : (κ : R) * ((κ⁻¹ : Rˣ) : R) = 1 := κ.mul_inv
  have hl : (l : R) * ((l⁻¹ : Rˣ) : R) = 1 := l.mul_inv
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨Units.ext ?_, ?_, Units.ext ?_⟩ <;> push_cast <;> grind
  · rintro ⟨h1, h2, h3⟩
    have h1 : (q : R) = -((κ⁻¹ : Rˣ) : R) ^ 2 := by simpa using congrArg Units.val h1
    have h3 : ((l⁻¹ : Rˣ) : R) = -(κ * t * q ^ 2) := by simpa using congrArg Units.val h3
    refine ⟨?_, ?_, ?_⟩ <;> grind

/-- The half twist in the algebra. -/
noncomputable def halfTwist (l m : Rˣ) (n : ℕ) : (BMWAlgebraB R l m n)ˣ :=
  BMWAlgebraB.ofBraid l m n (Braid.garside n)

/-- Conjugation with the half twist counts the crossings from the other end. -/
theorem halfTwist_inv_mul_g_mul (l m : Rˣ) {n : ℕ} (i : Fin (n - 1)) :
    (halfTwist l m n)⁻¹ * BMWAlgebraB.g l m i * halfTwist l m n = BMWAlgebraB.g l m i.rev := by
  have hg : ∀ i, BMWAlgebraB.ofBraid l m n (.σ i) = BMWAlgebraB.g l m i :=
    fun i => Braid.BraidGroup.lift_σ ..
  rw [← hg, ← hg, halfTwist, ← map_inv, ← map_mul, ← map_mul, mul_assoc, Braid.σ_mul_garside,
    inv_mul_cancel_left]

/-- The matrices `BMWAlgebraB.krammerMatrix` of the elements of the algebra agree with those of the
official representation `Published2.BMW.krammerRep`, for all parameters and all numbers of strands,
when the strands are counted from the other end: the element is conjugated with the half twist, and
the pairs `(j, k)` of the basis are reversed. -/
theorem krammerMatrix_eq (h : BMWAlgebraB.KrammerParams κ t q l m) (n : ℕ)
    (a : BMWAlgebraB R l m n) :
    BMWAlgebraB.krammerMatrix h n a =
      (Published2.BMW.krammerRep (krammerParams_iff.1 h) n
        ((halfTwist l m n)⁻¹.val * a * (halfTwist l m n).val)).submatrix
          (Published2.BMW.revPair n) (Published2.BMW.revPair n) := by
  let c : BMWAlgebraB R l m n →ₐ[R] BMWAlgebraB R l m n :=
    MulSemiringAction.toAlgHom R _ (ConjAct.toConjAct (halfTwist l m n)⁻¹)
  let φ := (Matrix.reindexAlgEquiv R R (Published2.BMW.revPair n)).toAlgHom
  refine DFunLike.congr_fun (BMWAlgebraB.algHom_ext_g l m
    (f' := φ.comp ((Published2.BMW.krammerRep (krammerParams_iff.1 h) n).comp c)) fun i => ?_) a
  have hc : c (BMWAlgebraB.g l m i) = BMWAlgebraB.g l m i.rev :=
    congrArg Units.val (halfTwist_inv_mul_g_mul l m i)
  have hg : Published2.BMW.krammerRep (krammerParams_iff.1 h) n (BMWAlgebraB.g l m i.rev) =
      φ ((κ : R) • LawrenceKrammer.genMatrix (q : R) (-(-t : Rˣ) : Rˣ) n i.rev.rev) :=
    congrArg φ (BMWAlgebraB.liftCrossings_g ..)
  rw [BMWAlgebraB.krammerMatrix_g, AlgHom.comp_apply, AlgHom.comp_apply, hc, hg, neg_neg,
    Fin.rev_rev]
  have hr : ∀ x, Published2.BMW.revPair n (Published2.BMW.revPair n x) = x :=
    (Published2.BMW.revPair n).symm_apply_apply
  ext x y
  show _ = ((κ : R) • LawrenceKrammer.genMatrix (q : R) t n i)
    (Published2.BMW.revPair n (Published2.BMW.revPair n x))
    (Published2.BMW.revPair n (Published2.BMW.revPair n y))
  rw [hr, hr]

/-- The action `BMWAlgebraB.krammerAction` of the algebra on vectors agrees with the multiplication
by the matrices of the official representation `Published2.BMW.krammerRep`, for all elements and
vectors, when the strands are counted from the other end. -/
theorem krammerAction_apply (h : BMWAlgebraB.KrammerParams κ t q l m) (n : ℕ)
    (a : BMWAlgebraB R l m n) (x : {p : Fin n × Fin n // p.1 < p.2} → R) :
    BMWAlgebraB.krammerAction h n a x =
      (Published2.BMW.krammerRep (krammerParams_iff.1 h) n
        ((halfTwist l m n)⁻¹.val * a * (halfTwist l m n).val)).submatrix
          (Published2.BMW.revPair n) (Published2.BMW.revPair n) *ᵥ x := by
  rw [← krammerMatrix_eq]
  rfl

end Published2.Links.BMW
