import Canon.Lemmas.Grothendieck.Fusion
import Canon.Lemmas.TensorCat.FusionSubcategory
import Canon.Lemmas.TensorCat.FusionSystem

/-!
# The Grothendieck ring of a fusion category in the basis of the simple objects

In a fusion category over an algebraically closed field the class of an object in the
Grothendieck ring is the sum of the classes of the simple objects, each with the multiplicity
`dim Hom(a, X)`; so the product of the classes of two simple objects is the sum of the classes
of the simple objects with the fusion multiplicities as coefficients.
-/

namespace TensorCat

namespace GrothendieckRing

open CategoryTheory MonoidalCategory

universe w v u

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C] [Fintype (SimpleClass C)]

/-- In a fusion category over an algebraically closed field, the class of an object `X` in the
Grothendieck ring is the sum of the classes of the simple objects `a` with the multiplicities
`dim Hom(a, X)`. -/
theorem mk_eq_sum_finrank_smul (X : C) :
    (mk X : GrothendieckRing C) =
      ∑ a : SimpleClass C, (Module.finrank k (a.out ⟶ X) : ℤ) • mk a.out := by
  classical
  have hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X :=
    fun X hX f => IsLocallyFinite.exists_eq_smul_id_of_simple k X hX f
  obtain ⟨b, hb⟩ := exists_basis_simpleClass k (C := C)
  have hrepr : ∀ (x : GrothendieckRing C) (c : SimpleClass C) (m : GrothendieckRing C →+ ℤ),
      (∀ Y : C, m (mk Y) = (Module.finrank k (c.out ⟶ Y) : ℤ)) → m x = b.repr x c := by
    intro x c m hm
    conv_lhs => rw [← b.sum_repr x]
    rw [map_sum, Finset.sum_eq_single c]
    · rw [map_zsmul, hb, hm, SimpleClass.finrank_hom_out k hsplit, if_pos rfl]
      simp
    · intro a _ hac
      rw [map_zsmul, hb, hm, SimpleClass.finrank_hom_out k hsplit, if_neg (Ne.symm hac)]
      simp
    · intro h
      exact absurd (Finset.mem_univ _) h
  conv_lhs => rw [← b.sum_repr (mk X)]
  refine Finset.sum_congr rfl fun a _ => ?_
  obtain ⟨m, hm⟩ := exists_addMonoidHom_finrank_hom k (C := C) a.out
  rw [← hrepr (mk X) a m hm, hm, hb]

/-- In a fusion category over an algebraically closed field, the product of the classes of two
simple objects in the Grothendieck ring is the sum of the classes of the simple objects with
the fusion multiplicities as coefficients. -/
theorem mk_out_mul_mk_out (a b : SimpleClass C) :
    (mk a.out * mk b.out : GrothendieckRing C) =
      ∑ c : SimpleClass C, (fusionCoeff k a.out b.out c.out : ℤ) • mk c.out := by
  rw [← mk_tensor, mk_eq_sum_finrank_smul k]
  rfl

end GrothendieckRing

end TensorCat
