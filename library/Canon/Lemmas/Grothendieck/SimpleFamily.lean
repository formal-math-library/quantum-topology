/-
The Grothendieck ring of a fusion category in the basis of a family of simple representatives.
-/
import Canon.Lemmas.Grothendieck.SimpleClassBasis
import Canon.Lemmas.Semisimple.FamilyEquivalence
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.Lemmas.TensorCat.SimpleClassSum

/-!
# The Grothendieck ring in the basis of a family of representatives of the simple objects

Let `T : ι → C` be a finite family of simple objects of a fusion category over an algebraically
closed field, pairwise non-isomorphic, such that every simple object is isomorphic to a member.

* `TensorCat.GrothendieckRing.mk_eq_sum_finrank_smul_of_family`: the class of an object `X` is
  the sum of the classes `[T i]` with the multiplicities `dim Hom(T i, X)`.
* `TensorCat.GrothendieckRing.linearIndependent_mk_of_family`: the classes `[T i]` are linearly
  independent.
* `TensorCat.GrothendieckRing.nonempty_iso_of_mk_eq_of_isFusion`: two objects of a fusion
  category with the same class in the Grothendieck ring are isomorphic.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory Module

universe w v u

namespace GrothendieckRing

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C]

section Family

variable {ι : Type*} [Fintype ι] (T : ι → C) [∀ i, Simple (T i)]

include k in
/-- In a fusion category over an algebraically closed field, with a finite family `T` of
representatives of the simple objects, the class of an object `X` in the Grothendieck ring is
the sum of the classes `[T i]` with the multiplicities `dim Hom(T i, X)`. -/
theorem mk_eq_sum_finrank_smul_of_family (hinj : ∀ i j, Nonempty (T i ≅ T j) → i = j)
    (hsurj : ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ T i)) (X : C) :
    (mk X : GrothendieckRing C) = ∑ i, (finrank k (T i ⟶ X) : ℤ) • mk (T i) := by
  let e := SimpleClass.equivOfComplete T hinj hsurj
  let : Fintype (SimpleClass C) := Fintype.ofEquiv ι e
  rw [mk_eq_sum_finrank_smul k X, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨φ⟩ := SimpleClass.nonempty_out_mk_iso (T i)
  exact congrArg₂ _ (congrArg _ (Linear.homCongr k φ (Iso.refl X)).finrank_eq) (mk_eq_of_iso φ)

omit [IsAlgClosed k] [Fintype ι] in
include k in
/-- In a fusion category, the classes of the members of a family of pairwise non-isomorphic
simple objects are linearly independent in the Grothendieck ring. -/
theorem linearIndependent_mk_of_family (hinj : ∀ i j, Nonempty (T i ≅ T j) → i = j) :
    LinearIndependent ℤ fun i => (mk (T i) : GrothendieckRing C) := by
  have hf : Function.Injective fun i => SimpleClass.mk (T i) := fun i j hij =>
    hinj i j ((SimpleClass.mk_eq_mk_iff (T i) (T j)).mp hij)
  have hfun : (fun i => (mk (T i) : GrothendieckRing C)) =
      (fun a : SimpleClass C => (mk a.out : GrothendieckRing C)) ∘ fun i => SimpleClass.mk (T i) :=
    funext fun i => (mk_eq_of_iso (SimpleClass.nonempty_out_mk_iso (T i)).some).symm
  rw [hfun]
  exact (linearIndependent_mk_out k (C := C)).comp _ hf

end Family

include k in
/-- In a fusion category over an algebraically closed field, two objects with the same class in
the Grothendieck ring are isomorphic: every simple object occurs in them with the same
multiplicity. -/
theorem nonempty_iso_of_mk_eq_of_isFusion {A B : C} (h : (mk A : GrothendieckRing C) = mk B) :
    Nonempty (A ≅ B) := by
  have := IsLocallyFinite.hasKernels k C
  obtain ⟨dA⟩ := IsSemisimpleObject.nonempty_decomposition (exists_bicone_simple k A)
  obtain ⟨dB⟩ := IsSemisimpleObject.nonempty_decomposition (exists_bicone_simple k B)
  refine dA.nonempty_iso_of_finrank_hom_eq (k := k) dB SimpleClass.homOrthogonal_out
    (fun a f => IsLocallyFinite.exists_eq_smul_id_of_simple k a.out inferInstance f)
    SimpleClass.id_out_ne_zero fun a => ?_
  obtain ⟨m, hm⟩ := exists_addMonoidHom_finrank_hom k (C := C) a.out
  have h1 := congrArg m h
  rw [hm, hm] at h1
  exact_mod_cast h1

end GrothendieckRing

end TensorCat
