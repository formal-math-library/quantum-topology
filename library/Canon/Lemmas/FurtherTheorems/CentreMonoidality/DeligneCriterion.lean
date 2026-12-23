/-
Recognising a Deligne product of semisimple categories.
-/
import Canon.Lemmas.DeligneProduct.Simples
import Canon.Lemmas.TensorCat.FusionMultiplicity
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.ImageRetracts

/-!
# Recognising a Deligne product

* `FurtherTheorems.CentreMonoidality.isDeligneProduct_of_isImageRetract`: over an algebraically closed
  field, a functor of two variables between semisimple locally finite categories exhibits its target
  as the Deligne product when the morphisms between its values are tensors of morphisms and every
  object is a direct summand of a finite sum of values.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TensorProduct TensorCat CategoryTheory.Semisimple

universe w v u₁ u₃

namespace FurtherTheorems.CentreMonoidality

variable {k : Type w} [Field k] [IsAlgClosed k]

/-- The endomorphisms of a simple object form a line. -/
theorem finrank_end_of_simple {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
    [IsLocallyFinite k C] (X : C) [Simple X] : Module.finrank k (X ⟶ X) = 1 := by
  refine finrank_eq_one (𝟙 X) (id_nonzero X) fun f => ?_
  obtain ⟨c, hc⟩ := IsLocallyFinite.exists_eq_smul_id_of_simple k X inferInstance f
  exact ⟨c, hc.symm⟩

variable {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₁} [Category.{v} D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] {T : C × D ⥤ E}
  (hom : ∀ (X X' : C) (Y Y' : D),
    ∃ e : ((X ⟶ X') ⊗[k] (Y ⟶ Y')) ≃ₗ[k] (T.obj (X, Y) ⟶ T.obj (X', Y')),
      ∀ (f : X ⟶ X') (g : Y ⟶ Y'), e (f ⊗ₜ[k] g) = T.map (Prod.mkHom f g))

omit [IsAlgClosed k] in
include hom in
/-- Sums of morphisms in both variables. -/
theorem map_sum_sum {X X' : C} {Y Y' : D} {I J : Type*} [Fintype I] [Fintype J]
    (f : I → (X ⟶ X')) (g : J → (Y ⟶ Y')) :
    T.map (Prod.mkHom (∑ i, f i) (∑ j, g j)) = ∑ i, ∑ j, T.map (Prod.mkHom (f i) (g j)) := by
  obtain ⟨e, he⟩ := hom X X' Y Y'
  simp only [← he, TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum]
  exact Finset.sum_comm

variable [IsLocallyFinite k C] [IsSemisimple C] [IsLocallyFinite k D] [IsSemisimple D]
  [IsLocallyFinite k E] [IsSemisimple E]

include hom in
/-- A simple direct summand of a value `T (X, Y)` is a value at two simple objects. -/
theorem exists_iso_obj_of_simple {S : E} [Simple S] {X : C} {Y : D} (i : S ⟶ T.obj (X, Y))
    (r : T.obj (X, Y) ⟶ S) (hir : i ≫ r ≠ 0) :
    ∃ (X' : C) (Y' : D), Nonempty (S ≅ T.obj (X', Y')) := by
  obtain ⟨_, h⟩ := IsLocallyFinite.abelian (k := k) (C := E)
  subst h
  obtain ⟨d⟩ := TensorCat.nonempty_decomposition_out k X
  obtain ⟨d'⟩ := TensorCat.nonempty_decomposition_out k Y
  have hid : 𝟙 (T.obj (X, Y)) = ∑ j, ∑ l, T.map (Prod.mkHom (d.π j) (d'.π l)) ≫
      T.map (Prod.mkHom (d.ι j) (d'.ι l)) := by
    have h := map_sum_sum hom (fun j => d.π j ≫ d.ι j) (fun l => d'.π l ≫ d'.ι l)
    rw [d.total, d'.total] at h
    refine (T.map_id (X, Y)).symm.trans (h.trans ?_)
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
      T.map_comp (Prod.mkHom (d.π j) (d'.π l)) (Prod.mkHom (d.ι j) (d'.ι l))
  obtain ⟨j, l, hjl⟩ : ∃ j l, i ≫ T.map (Prod.mkHom (d.π j) (d'.π l)) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hir
    rw [← Category.id_comp r, hid]
    simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
    exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun l _ => by
      rw [← Category.assoc, hall, zero_comp]
  have : Simple (T.obj ((d.idx j).out, (d'.idx l).out)) := by
    refine simple_of_finrank_end_eq_one k _ ?_
    obtain ⟨e, -⟩ := hom (d.idx j).out (d.idx j).out (d'.idx l).out (d'.idx l).out
    rw [← e.finrank_eq, Module.finrank_tensorProduct, finrank_end_of_simple,
      finrank_end_of_simple]
  exact ⟨_, _, ⟨@asIso _ _ _ _ _ (isIso_of_hom_simple hjl)⟩⟩

include hom in
/-- A functor of two variables whose morphism spaces are tensor products and whose values generate
exhibits its target as a Deligne product. -/
theorem isDeligneProduct_of_isImageRetract (gen : ∀ p, IsImageRetract T p) :
    IsDeligneProduct k T := by
  have := IsLocallyFinite.hasFiniteBiproducts k E
  refine ⟨this, hom, fun Z => ?_⟩
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k Z
  have key : ∀ a, ∃ (X : C) (Y : D), Nonempty (S a ≅ T.obj (X, Y)) := fun a => by
    have := hS a
    obtain ⟨l, m, n, i, r, h⟩ := gen (S a)
    obtain ⟨c, hc⟩ : ∃ c, i c ≫ r c ≠ 0 := by
      by_contra hall
      push Not at hall
      exact id_nonzero (S a) (by rw [← h, Finset.sum_eq_zero fun c _ => hall c])
    exact exists_iso_obj_of_simple hom (i c) (r c) hc
  choose X Y φ using key
  refine ⟨n, X, Y, biproduct.bicone _, ⟨biproduct.isBilimit _⟩, ⟨?_ ≪≫ e.symm⟩⟩
  exact biproduct.mapIso (fun a => (φ a).some.symm) ≪≫ (biproduct.uniqueUpToIso _ hb).symm

end FurtherTheorems.CentreMonoidality
