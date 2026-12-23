/-
The gluing maps of the diagram on the decompositions of an interval at two cuts.
-/
import Canon.Lemmas.StatementNotions.AInfinityTensorProduct.OneCut

/-!
# Forgetting one of two cuts

## Main results

* `FurtherNotions.AInfinityTensorProduct.exists_iso_forget`: the values at two cuts and at each of them,
  with the maps that forget a cut.
-/

open CategoryTheory Limits MonoidalCategory PLBlob.CutDiagram

universe v u

noncomputable section

namespace FurtherNotions.AInfinityTensorProduct

variable {C Obj : Type} [LinearOrder C] {V : Type u} [Category.{v} V] [MonoidalCategory V]
  {H : ∀ u v : C × Obj, u.1 < v.1 → V} {E S : C × Obj → V}
  (c : ∀ (u v w : C × Obj) (h : u.1 < v.1) (h' : v.1 < w.1),
    H u v h ⊗ H v w h' ⟶ H u w (h.trans h'))
  (e : ∀ (u v : C × Obj) (h : u.1 < v.1), H u v h ⊗ E v ⟶ E u)
  (s : ∀ (u v : C × Obj) (h : u.1 < v.1), S u ⊗ H u v h ⟶ S v)
  [∀ x : Finset C, HasCoproductsOfShape (x → Obj) V]

/-- The sum over the labels of one cut. -/
theorem exists_iso_singleton [HasCoproductsOfShape Obj V] (t : C) :
    ∃ i : ∐ summand H E S {t} ≅ ∐ fun x => S (t, x) ⊗ E (t, x), ∀ x,
      Sigma.ι (fun x => S (t, x) ⊗ E (t, x)) x ≫ i.inv =
        incl H E S (labelled_singleton t fun _ => x) (List.pairwise_singleton _ _) := by
  let f : (({t} : Finset C) → Obj) ≃ Obj :=
    { toFun β := β ⟨t, Finset.mem_singleton_self t⟩
      invFun x _ := x
      left_inv β := funext fun q => congrArg β (Subtype.ext (Finset.mem_singleton.1 q.2).symm)
      right_inv _ := rfl }
  refine ⟨Sigma.whiskerEquiv f fun β => eqToIso (pieces_congr (labelled_singleton t β) _
    (List.pairwise_singleton _ _)).symm, fun x => ?_⟩
  refine (Sigma.ι_comp_map' _ _ x).trans ?_
  simp only [f, Equiv.symm, Equiv.coe_fn_mk, eqToHom_refl, Category.id_comp]
  rfl

/-- The sum over the labels of two cuts. -/
theorem exists_iso_pair [HasCoproductsOfShape (Obj × Obj) V] {a b : C} (h : a < b) :
    ∃ i : ∐ summand H E S {a, b} ≅
        ∐ fun x : Obj × Obj => S (a, x.1) ⊗ H (a, x.1) (b, x.2) h ⊗ E (b, x.2), ∀ x,
      Sigma.ι (fun x : Obj × Obj => S (a, x.1) ⊗ H (a, x.1) (b, x.2) h ⊗ E (b, x.2)) x ≫ i.inv =
        incl H E S (β := fun q => if q.1 = a then x.1 else x.2) (l := [(a, x.1), (b, x.2)])
          ((labelled_pair h _).trans (by simp [h.ne'])) (List.pairwise_pair.2 h) := by
  let f : (({a, b} : Finset C) → Obj) ≃ Obj × Obj :=
    { toFun β := (β ⟨a, by simp⟩, β ⟨b, by simp⟩)
      invFun x q := if q.1 = a then x.1 else x.2
      left_inv β := by
        ext ⟨q, hq⟩
        obtain rfl | hq' := Finset.mem_insert.1 hq
        · simp
        · obtain rfl := Finset.mem_singleton.1 hq'
          simp [h.ne']
      right_inv x := by simp [h.ne'] }
  have hf (β) := (pieces_congr (H := H) (E := E) (S := S) (labelled_pair h β)
    (pairwise_labelled _ β) (List.pairwise_pair.2 h)).symm
  refine ⟨Sigma.whiskerEquiv f fun β => eqToIso (hf β), fun x => ?_⟩
  refine (Sigma.ι_comp_map' _ _ x).trans ?_
  exact congrArg (· ≫ Sigma.ι (summand H E S {a, b}) (f.symm x)) (eqToHom_trans _ (hf (f.symm x)))

omit [MonoidalCategory V] in
theorem comp_iso_eq {P P' W X Y Z : V} {j : P ⟶ X} {m : X ⟶ Y} {g : P ⟶ P'} {j' : P' ⟶ Y}
    (h : j ≫ m = g ≫ j') {i : X ≅ W} {k : P ⟶ W} (hk : k ≫ i.inv = j) {i' : Y ≅ Z} {k' : P' ⟶ Z}
    (hk' : k' ≫ i'.inv = j') : k ≫ i.inv ≫ m ≫ i'.hom = g ≫ k' := by
  subst hk hk'
  rw [← Category.assoc, ← Category.assoc, h]
  simp

/-- **Forgetting one of two cuts** is the action on the values. -/
theorem exists_iso_forget [HasCoproductsOfShape Obj V] [HasCoproductsOfShape (Obj × Obj) V]
    {a b : C} (h : a < b) :
    ∃ (i : ∐ summand H E S {a, b} ≅
        ∐ fun x : Obj × Obj => S (a, x.1) ⊗ H (a, x.1) (b, x.2) h ⊗ E (b, x.2))
      (i₁ : ∐ summand H E S {a} ≅ ∐ fun x => S (a, x) ⊗ E (a, x))
      (i₂ : ∐ summand H E S {b} ≅ ∐ fun x => S (b, x) ⊗ E (b, x)), ∀ x : Obj × Obj,
      Sigma.ι _ x ≫ i.inv ≫
          sumGlue c e s (y := {a}) (by simp) (Finset.singleton_nonempty a) ≫ i₁.hom =
        _ ◁ e (a, x.1) (b, x.2) h ≫ Sigma.ι (fun x => S (a, x) ⊗ E (a, x)) x.1 ∧
      Sigma.ι _ x ≫ i.inv ≫
          sumGlue c e s (y := {b}) (by simp) (Finset.singleton_nonempty b) ≫ i₂.hom =
        (α_ _ _ _).inv ≫ s (a, x.1) (b, x.2) h ▷ _ ≫
          Sigma.ι (fun x => S (b, x) ⊗ E (b, x)) x.2 := by
  obtain ⟨i, hi⟩ := exists_iso_pair (H := H) (E := E) (S := S) h
  obtain ⟨i₁, h₁⟩ := exists_iso_singleton (H := H) (E := E) (S := S) a
  obtain ⟨i₂, h₂⟩ := exists_iso_singleton (H := H) (E := E) (S := S) b
  refine ⟨i, i₁, i₂, fun x => ⟨?_, ?_⟩⟩
  · refine (comp_iso_eq (incl_sumGlue c e s _ _ _ _ (β' := fun _ => x.1) (fun t => ?_)
      (labelled_singleton a _) (by simp) (List.cons_ne_nil _ _)) (hi x) (h₁ x.1)).trans
        (congrArg (· ≫ _) (glue_right c e s h _ _))
    simp [Finset.mem_singleton.1 t.2]
  · refine (comp_iso_eq (incl_sumGlue c e s _ _ _ _ (β' := fun _ => x.2) (fun t => ?_)
      (labelled_singleton b _) (by simp) (List.cons_ne_nil _ _)) (hi x) (h₂ x.2)).trans
        ((congrArg (· ≫ _) (glue_left c e s h _ _)).trans (Category.assoc _ _ _))
    simp [Finset.mem_singleton.1 t.2, h.ne']

end FurtherNotions.AInfinityTensorProduct

end
