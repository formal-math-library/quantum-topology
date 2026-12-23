import Canon.HigherFusion.FusionTwo.Classification.Parity
import Canon.Lemmas.LieSuper.Ladder.GlModel

/-!
# The parity operator on the matrices of supertrace zero

The matrices of supertrace zero over a super vector space form a super vector space.  The proofs
use its parity operator `LieSuper.GlTensor.parS`, which multiplies the entry of a matrix at
`(i, j)` by `(-1)^(|i| + |j|)`.  The official parity is the automorphism `HigherFusion.parity` of
the category of super vector spaces, whose objects are given by homogeneous bases.

## Main results

* `exists_homogeneous_basis`: the matrices of supertrace zero have a homogeneous basis.
* `toMatrix_parS`: in every homogeneous basis the matrix of `parS` is the parity automorphism.
-/

open LieSuper.GlTensor TensorCat

noncomputable section

namespace Published3.Links.Parity

variable {K : Type*} [Field K] {I : Type*} [Fintype I] (p : I → ZMod 2)

/-- The matrices of supertrace zero that are homogeneous of degree `i`. -/
def part (i : ZMod 2) : Submodule K (kerStr K p) :=
  (Matrix.parityPart p i).comap (kerStr K p).subtype

variable {p}

/-- The parity operator multiplies a homogeneous matrix of degree `i` by `(-1)^i`. -/
theorem parS_of_mem {i : ZMod 2} {x : kerStr K p} (hx : x ∈ part p i) :
    parS p x = (VecG.zsign K i : K) • x := by
  refine Subtype.ext (Matrix.ext fun a b => ?_)
  change LieSuper.sign K (p a + p b) * (x : Matrix I I K) a b =
    (VecG.zsign K i : K) * (x : Matrix I I K) a b
  by_cases h : p a + p b = i
  · rw [h]
    rcases ZMod.two_eq_zero_or_one i with rfl | rfl <;>
      simp [VecG.zsign, LieSuper.sign, ZMod.val_one]
  · rw [show (x : Matrix I I K) a b = 0 from hx a b h, mul_zero, mul_zero]

/-- The matrices of supertrace zero are the direct sum of the even and the odd ones. -/
theorem isCompl_part [DecidableEq I] : IsCompl (part (K := K) p 0) (part p 1) := by
  refine ⟨Submodule.disjoint_def.2 fun x h0 h1 => Subtype.ext
    (Submodule.disjoint_def.1 (Matrix.isCompl_parityPart (R := K) p).disjoint x h0 h1),
    codisjoint_iff.2 (Submodule.eq_top_iff'.2 fun x => Submodule.mem_sup.2
      ⟨x - oddS p x, fun a b h => ?_, oddS p x, ?_, sub_add_cancel _ _⟩)⟩
  · have h1 : p a + p b = 1 := (ZMod.two_eq_zero_or_one _).resolve_left h
    change (x : Matrix I I K) a b - (if p a + p b = 1 then (x : Matrix I I K) a b else 0) = 0
    rw [if_pos h1, sub_self]
  · exact LieSuperalgebraB.parityComponent_mem p 1 (x : Matrix I I K)

/-- A finite-dimensional vector space that is the direct sum of an even and an odd part has a
homogeneous basis. -/
theorem exists_basis_of_isCompl {W : Type*} [AddCommGroup W] [Module K W] [Module.Finite K W]
    {S : ZMod 2 → Submodule K W} (hS : IsCompl (S 0) (S 1)) :
    ∃ (X : (SuperVec K).1) (b : Module.Basis X.ι K W), ∀ i, b i ∈ S (X.deg i).toAdd := by
  have h : DirectSum.IsInternal S :=
    (DirectSum.isInternal_submodule_iff_isCompl _ (i := 0) (j := 1) (by decide)
      (by ext k; rcases ZMod.two_eq_zero_or_one k with rfl | rfl <;> simp)).2 hS
  exact ⟨VecG.Obj.of K _ (Σ i, Fin (Module.finrank K (S i))) fun a => Multiplicative.ofAdd a.1,
    h.collectedBasis fun i => Module.finBasis K (S i), fun a => h.collectedBasis_mem _ a⟩

/-- The matrices of supertrace zero over a super vector space have a homogeneous basis: they are
the space of an object of the category of super vector spaces. -/
theorem exists_homogeneous_basis [DecidableEq I] (p : I → ZMod 2) :
    ∃ (X : (SuperVec K).1) (b : Module.Basis X.ι K (kerStr K p)),
      ∀ i, b i ∈ part p (X.deg i).toAdd :=
  exists_basis_of_isCompl (W := kerStr K p) (S := part p) isCompl_part

/-- **The parities agree**: in a homogeneous basis of the matrices of supertrace zero, the matrix
of the parity operator is the parity automorphism of the super vector space with this basis. -/
theorem toMatrix_parS (X : (SuperVec K).1) (b : Module.Basis X.ι K (kerStr K p))
    (hb : ∀ i, b i ∈ part p (X.deg i).toAdd) :
    LinearMap.toMatrix b b (parS p) =
      (VecG.mat ((HigherFusion.parity K).toIdInvolution.app X)).transpose := by
  ext i j
  rw [LinearMap.toMatrix_apply, parS_of_mem (hb j), map_smul, Module.Basis.repr_self,
    Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rfl

end Published3.Links.Parity
