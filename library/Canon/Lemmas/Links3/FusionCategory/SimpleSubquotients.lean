import Canon.Published3.Category.SimpleSubquotients
import Canon.TensorCat.Subcategory
import Canon.Lemmas.TensorCat.FusionSubcategory
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.Lemmas.TensorCat.Subcategory

/-!
# Simple subquotients in a fusion category

In a fusion category the simple subquotients of an object are the simple objects with a nonzero
morphism to it. Let `S` be a set of classes of simple objects that contains the class of the unit
object and all classes that occur in the products of two classes of `S`. Then the objects whose
simple subquotients belong to `S` form a fusion subcategory.
-/

universe w v u

namespace Published3

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat Module

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

include k in
/-- In a semisimple category a simple object is a subquotient of `X` if and only if it has a nonzero
morphism to `X`. -/
theorem simpleSubquotientsIn_iff [IsLocallyFinite k C] [IsSemisimple C] {S : Set (SimpleClass C)}
    {X : C} : simpleSubquotientsIn S X ↔
      ∀ (Z : C) [Simple Z] (f : Z ⟶ X), f ≠ 0 → SimpleClass.mk Z ∈ S := by
  let := IsLocallyFinite.toAbelian k C
  constructor
  · intro h Z _ f hf
    exact h Z Z f (𝟙 Z) (mono_of_nonzero_from_simple hf) inferInstance
  · intro h B Z _ i p hi hp
    obtain ⟨g, hg⟩ := SemisimpleAbelian.exists_regular_of_isSemisimple k p
    have h1 : g ≫ p = 𝟙 Z := by
      rw [← cancel_epi p, hg, Category.comp_id]
    refine h Z (g ≫ i) fun h0 => id_nonzero Z ?_
    rw [← h1, zero_of_comp_mono i h0, zero_comp]

/-- Let `S` contain the class of the unit object and all classes that occur in the products of two
classes of `S`. Then the objects whose simple subquotients belong to `S` form a fusion
subcategory. -/
theorem isFusionSubcategory_simpleSubquotientsIn [MonoidalCategory C] [IsFusion k C]
    {S : Set (SimpleClass C)} (hone : SimpleClass.unit k C ∈ S)
    (hmul : ∀ a b c : SimpleClass C, a ∈ S → b ∈ S → fusionCoeff k a.out b.out c.out ≠ 0 → c ∈ S) :
    IsFusionSubcategory k (simpleSubquotientsIn S) where
  prop_unit := by
    let := IsLocallyFinite.toAbelian k C
    rw [simpleSubquotientsIn_iff k]
    intro Z _ f hf
    have := IsFusion.simple_unit k C
    have := isIso_of_hom_simple hf
    rwa [(SimpleClass.mk_eq_mk_iff Z (𝟙_ C)).2 ⟨asIso f⟩]
  prop_tensor X Y hX hY := by
    let := IsLocallyFinite.toAbelian k C
    have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
    rw [simpleSubquotientsIn_iff k] at hX hY ⊢
    intro Z _ f hf
    obtain ⟨D⟩ := nonempty_decomposition_out k X
    obtain ⟨E⟩ := nonempty_decomposition_out k Y
    have h1 : ∃ i j, f ≫ (D.π i ⊗ₘ E.π j) ≠ 0 := by
      by_contra! h
      refine hf ?_
      rw [← Category.comp_id f, ← id_tensorHom_id, ← D.total, ← E.total, sum_tensor]
      simp only [tensor_sum, Preadditive.comp_sum]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      rw [← tensorHom_comp_tensorHom, ← Category.assoc, h, zero_comp]
    obtain ⟨i, j, hij⟩ := h1
    have hi : SimpleClass.mk (D.idx i).out ∈ S := hX _ (D.ι i) fun h => id_nonzero (D.idx i).out (by
      rw [← D.ι_π i, h, zero_comp])
    have hj : SimpleClass.mk (E.idx j).out ∈ S := hY _ (E.ι j) fun h => id_nonzero (E.idx j).out (by
      rw [← E.ι_π j, h, zero_comp])
    rw [SimpleClass.mk_out] at hi hj
    refine hmul _ _ _ hi hj ?_
    obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso Z
    have := IsLocallyFinite.finite_hom (k := k) (SimpleClass.mk Z).out
      ((D.idx i).out ⊗ (E.idx j).out)
    refine (Module.finrank_pos_iff_exists_ne_zero.2 ⟨e.hom ≫ f ≫ (D.π i ⊗ₘ E.π j), ?_⟩).ne'
    rwa [Ne, Preadditive.IsIso.comp_left_eq_zero]
  of_retract {X Y} r hY B Z _ i p hi hp := by
    have : Mono r.i := inferInstance
    exact hY B Z (i ≫ r.i) p (mono_comp i r.i) hp
  prop_biprod {X Y} b hb hX hY := by
    rw [simpleSubquotientsIn_iff k] at hX hY ⊢
    intro Z _ f hf
    by_contra hZ
    have h1 : f ≫ b.fst = 0 := by_contra fun h => hZ (hX Z _ h)
    have h2 : f ≫ b.snd = 0 := by_contra fun h => hZ (hY Z _ h)
    exact hf (BinaryFan.IsLimit.hom_ext hb.isLimit (by simpa using h1) (by simpa using h2))

end Published3
