import Canon.Algebra.Module.GradedModule.FilteredVectorSpace
import Canon.Algebra.Module.GradedModule.GradedCompletion.Operations
import Canon.Lemmas.RingTheory.GradedCompletion
import Canon.Other.Proofs.FiniteType.DegreeCompletion

/-!
# The degree completion of a graded algebra

The completion of a graded algebra is written down three times.  `Canon.gradedCompletion` and
`GradedCompletion` are the subalgebra of the power series whose coefficient of index `n` lies in
the piece of degree `n`, and `DirectSum.GradedCompletion` is the product of the pieces.  The first
two are equal, and their terms and their filtrations by the degree agree.  Over a field they are
isomorphic to the third, and the isomorphism carries the homogeneous elements of the completion to
the images of the homogeneous elements of the algebra.

## Main results

* `Published.Links.DegreeCompletion.gradedCompletion_eq`: the two subalgebras are equal.
* `Published.Links.DegreeCompletion.component_equiv`: their terms agree.
* `Published.Links.DegreeCompletion.map_degreeGE`: their filtrations by the degree agree.
* `Published.Links.DegreeCompletion.toPieces_comp_of`: the two inclusions of a graded algebra in its
  completion agree.
-/

open DirectSum

namespace Published.Links.DegreeCompletion

section Semiring

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
variable (𝒜 : ℕ → Submodule R A) [SetLike.GradedMonoid 𝒜]

/-- The completions `Canon.gradedCompletion` and `GradedCompletion` of a graded algebra are the same
subalgebra of its power series. -/
theorem gradedCompletion_eq : Canon.gradedCompletion 𝒜 = GradedCompletion 𝒜 :=
  rfl

/-- The identity map between the completions `Canon.gradedCompletion` and `GradedCompletion` of a
graded algebra, as an isomorphism of algebras. -/
noncomputable def equiv : Canon.gradedCompletion 𝒜 ≃ₐ[R] GradedCompletion 𝒜 :=
  Subalgebra.equivOfEq _ _ (gradedCompletion_eq 𝒜)

@[simp]
theorem coe_equiv (x : Canon.gradedCompletion 𝒜) : (equiv 𝒜 x : PowerSeries A) = x :=
  rfl

/-- **Homogeneous terms agree.** The term of degree `n` of an element of the completion is the same
for `Canon.GradedCompletion.component` and for `GradedCompletion.component`. -/
theorem component_equiv (n : ℕ) (x : Canon.gradedCompletion 𝒜) :
    GradedCompletion.component 𝒜 n (equiv 𝒜 x) = Canon.GradedCompletion.component n x :=
  rfl

/-- An element of the completion has no term of degree below `n` in the sense of
`Canon.GradedCompletion.degreeGE` exactly when it has none in the sense of
`GradedCompletion.degreeGE`. -/
theorem equiv_mem_degreeGE_iff (n : ℕ) (x : Canon.gradedCompletion 𝒜) :
    equiv 𝒜 x ∈ GradedCompletion.degreeGE 𝒜 n ↔ x ∈ Canon.GradedCompletion.degreeGE n := by
  rw [GradedCompletion.mem_degreeGE, Canon.GradedCompletion.mem_degreeGE]
  rfl

/-- **Filtrations by the degree agree.** The submodule `Canon.GradedCompletion.degreeGE n` of the
series that start in degree `n` or higher is `GradedCompletion.degreeGE 𝒜 n`. -/
theorem map_degreeGE (n : ℕ) :
    (Canon.GradedCompletion.degreeGE n).map (equiv 𝒜).toLinearMap =
      GradedCompletion.degreeGE 𝒜 n := by
  ext y
  refine ⟨?_, fun hy => ⟨(equiv 𝒜).symm y, ?_, (equiv 𝒜).apply_symm_apply y⟩⟩
  · rintro ⟨x, hx, rfl⟩
    exact (equiv_mem_degreeGE_iff 𝒜 n x).mpr hx
  · exact (equiv_mem_degreeGE_iff 𝒜 n _).mp (by rwa [AlgEquiv.apply_symm_apply])

end Semiring

section Field

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]
variable (𝒜 : ℕ → Submodule K A)

/-- Over a field, the completion `Canon.gradedCompletion` of a graded algebra is isomorphic to the
product `DirectSum.GradedCompletion` of its pieces: an element goes to the sequence of its terms. -/
noncomputable def toPieces [SetLike.GradedMonoid 𝒜] :
    Canon.gradedCompletion 𝒜 ≃ₗ[K] DirectSum.GradedCompletion 𝒜 where
  toFun x n := ⟨Canon.GradedCompletion.component n x, Canon.GradedCompletion.component_mem n x⟩
  map_add' x y := funext fun _ => Subtype.ext (map_add _ x y)
  map_smul' c x := funext fun _ => Subtype.ext (map_smul _ c x)
  invFun a := Canon.GradedCompletion.mk (fun n => a n) fun n => (a n).2
  left_inv _ := Canon.GradedCompletion.ext fun n => Canon.GradedCompletion.component_mk _ _ n
  right_inv _ := funext fun n => Subtype.ext (Canon.GradedCompletion.component_mk _ _ n)

@[simp]
theorem coe_toPieces [SetLike.GradedMonoid 𝒜] (x : Canon.gradedCompletion 𝒜) (n : ℕ) :
    (toPieces 𝒜 x n : A) = Canon.GradedCompletion.component n x :=
  rfl

/-- The isomorphism with the product of the pieces carries the product of the completion to the
product `DirectSum.GradedCompletion.mul`. -/
theorem toPieces_mul [SetLike.GradedMonoid 𝒜] (x y : Canon.gradedCompletion 𝒜) :
    toPieces 𝒜 (x * y) = DirectSum.GradedCompletion.mul 𝒜 (toPieces 𝒜 x) (toPieces 𝒜 y) :=
  funext fun n => Subtype.ext (Canon.GradedCompletion.component_mul n x y)

/-- **Homogeneous elements agree.** For `a` in the piece of degree `n`, the element
`Canon.GradedCompletion.of n a` of the completion is the image `DirectSum.GradedCompletion.of 𝒜 a`
of `a`. -/
theorem toPieces_of [GradedAlgebra 𝒜] (n : ℕ) (a : 𝒜 n) :
    toPieces 𝒜 (Canon.GradedCompletion.of n a) = DirectSum.GradedCompletion.of 𝒜 (a : A) := by
  funext k
  refine Subtype.ext ?_
  rw [coe_toPieces, Canon.GradedCompletion.component_of]
  change _ = (decompose 𝒜 (a : A) k : A)
  rcases eq_or_ne k n with rfl | hk
  · rw [if_pos rfl, decompose_of_mem_same 𝒜 a.2]
  · rw [if_neg hk, decompose_of_mem_ne 𝒜 a.2 hk.symm]

/-- **The two inclusions of a graded algebra in its completion agree.** The maps
`Canon.GradedCompletion.of n` on the pieces add up to a linear map on the whole algebra, and this
is `DirectSum.GradedCompletion.of`. -/
theorem toPieces_comp_of [GradedAlgebra 𝒜] :
    (toPieces 𝒜).toLinearMap ∘ₗ
        toModule K ℕ (Canon.gradedCompletion 𝒜) (fun n => Canon.GradedCompletion.of n) ∘ₗ
          (decomposeLinearEquiv 𝒜).toLinearMap =
      DirectSum.GradedCompletion.of 𝒜 := by
  refine LinearMap.ext fun a => ?_
  induction a using Decomposition.inductionOn 𝒜 with
  | zero => simp only [map_zero]
  | @homogeneous n a =>
    have h : decomposeLinearEquiv 𝒜 (a : A) = lof K ℕ (fun i => 𝒜 i) n a := decompose_coe 𝒜 a
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe, h,
      toModule_lof, toPieces_of]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

end Field

end Published.Links.DegreeCompletion
