/-
Maps of the diagrams on the cuts of intervals.
-/
import Canon.Lemmas.FurtherNotions.HomotopyColimit.Functoriality
import Canon.Lemmas.StatementNotions.AInfinityTensorProduct.OneCut

/-!
# Moving cuts

Let the cuts of one interval be moved to cuts of another one, and let the values on the pieces be
mapped such that gluing is respected.  Then the diagrams on the finite sets of cuts are mapped.

## Main definitions

* `FurtherNotions.CutDiagram.piecesMove`: the map of the tensor products over all pieces.
* `FurtherNotions.CutDiagram.sumMove`: the map of the sums over all labels.
-/

open CategoryTheory Limits MonoidalCategory PLBlob.CutDiagram

universe v u

noncomputable section

namespace FurtherNotions.CutDiagram

section Tensor

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] {X X' Y Y' Z Z' R R' U U' : V}

theorem whiskerLeft_comp_tensorHom {f : R ⟶ U} {f' : R' ⟶ U'} {r : R ⟶ R'} {r' : U ⟶ U'}
    (x : X ⟶ X') (h : f ≫ r' = r ≫ f') : X ◁ f ≫ (x ⊗ₘ r') = (x ⊗ₘ r) ≫ X' ◁ f' := by
  rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h,
    Category.id_comp, Category.comp_id]

theorem glue_comp_tensorHom {c : X ⊗ Y ⟶ Z} {c' : X' ⊗ Y' ⟶ Z'} {x : X ⟶ X'} {y : Y ⟶ Y'}
    {z : Z ⟶ Z'} (r : R ⟶ R') (h : c ≫ z = (x ⊗ₘ y) ≫ c') :
    ((α_ X Y R).inv ≫ c ▷ R) ≫ (z ⊗ₘ r) =
      (x ⊗ₘ y ⊗ₘ r) ≫ (α_ X' Y' R').inv ≫ c' ▷ R' := by
  rw [associator_inv_naturality_assoc, Category.assoc, ← tensorHom_id, ← tensorHom_id,
    tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h, Category.id_comp, Category.comp_id]

end Tensor

variable {C C' Obj : Type} [LinearOrder C] [LinearOrder C'] (f : C ↪o C')

/-- The image of a labelled cut. -/
abbrev move (u : C × Obj) : C' × Obj := (f u.1, u.2)

theorem pairwise_move {l : List (C × Obj)} (h : l.Pairwise (·.1 < ·.1)) :
    (l.map (move f)).Pairwise (·.1 < ·.1) :=
  List.pairwise_map.2 (h.imp fun h => f.lt_iff_lt.2 h)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]
  {H : ∀ u v : C × Obj, u.1 < v.1 → V} {E S : C × Obj → V}
  {H' : ∀ u v : C' × Obj, u.1 < v.1 → V} {E' S' : C' × Obj → V}
  (c : ∀ (u v w : C × Obj) (h : u.1 < v.1) (h' : v.1 < w.1),
    H u v h ⊗ H v w h' ⟶ H u w (h.trans h'))
  (e : ∀ (u v : C × Obj) (h : u.1 < v.1), H u v h ⊗ E v ⟶ E u)
  (s : ∀ (u v : C × Obj) (h : u.1 < v.1), S u ⊗ H u v h ⟶ S v)
  (c' : ∀ (u v w : C' × Obj) (h : u.1 < v.1) (h' : v.1 < w.1),
    H' u v h ⊗ H' v w h' ⟶ H' u w (h.trans h'))
  (e' : ∀ (u v : C' × Obj) (h : u.1 < v.1), H' u v h ⊗ E' v ⟶ E' u)
  (s' : ∀ (u v : C' × Obj) (h : u.1 < v.1), S' u ⊗ H' u v h ⟶ S' v)
  (a : ∀ (u v : C × Obj) (h : u.1 < v.1), H u v h ⟶ H' (move f u) (move f v) (f.lt_iff_lt.2 h))
  (b : ∀ u, E u ⟶ E' (move f u)) (d : ∀ u, S u ⟶ S' (move f u))

/-- The map of the tensor products over the pieces above a cut. -/
def upperMove : ∀ (u : C × Obj) (l : List (C × Obj)) (h : (u :: l).Pairwise (·.1 < ·.1)),
    upper H E u l h ⟶ upper H' E' (move f u) (l.map (move f)) (pairwise_move f h)
  | u, [], _ => b u
  | u, v :: l, h => a u v _ ⊗ₘ upperMove v l (List.pairwise_cons.1 h).2

section

variable (hc : ∀ (u v w : C × Obj) (h : u.1 < v.1) (h' : v.1 < w.1), c u v w h h' ≫ a u w _ =
    (a u v h ⊗ₘ a v w h') ≫ c' (move f u) (move f v) (move f w) _ _)
  (he : ∀ (u v : C × Obj) (h : u.1 < v.1), e u v h ≫ b u =
    (a u v h ⊗ₘ b v) ≫ e' (move f u) (move f v) _)

include hc he in
theorem forget_upperMove (u v : C × Obj) (huv : u.1 < v.1) : ∀ (l : List (C × Obj))
    (hv : (v :: l).Pairwise (·.1 < ·.1)) (hu : (u :: l).Pairwise (·.1 < ·.1)),
    forget c e u v huv l hv hu ≫ upperMove f a b u l hu =
      (a u v huv ⊗ₘ upperMove f a b v l hv) ≫
        forget c' e' (move f u) (move f v) (f.lt_iff_lt.2 huv) (l.map (move f))
          (pairwise_move f hv) (pairwise_move f hu)
  | [], _, _ => he u v huv
  | k :: _, _, _ => glue_comp_tensorHom _ (hc u v k _ _)

include hc he in
set_option backward.isDefEq.respectTransparency false in
theorem upperMap_upperMove : ∀ (u : C × Obj) (l l' : List (C × Obj))
    (h : (u :: l).Pairwise (·.1 < ·.1)) (hl : l'.Sublist l),
    upperMap c e u l l' h hl ≫ upperMove f a b u l' (h.sublist (hl.cons_cons u)) =
      upperMove f a b u l h ≫ upperMap c' e' (move f u) (l.map (move f)) (l'.map (move f))
        (pairwise_move f h) (hl.map _)
  | u, [], l', h, hl => by
    cases List.sublist_nil.1 hl
    rw [upperMap_refl, Category.id_comp]
    exact ((congrArg (_ ≫ ·) (upperMap_refl c' e' (move f u) [] _)).trans
      (Category.comp_id _)).symm
  | u, v :: l, _ :: l', h, .cons_cons _ hl => by
    rw [upperMap_keep c e u v l l' h hl]
    refine .trans ?_ (congrArg (_ ≫ ·) (upperMap_keep c' e' (move f u) (move f v) (l.map (move f))
      (l'.map (move f)) (pairwise_move f h) (hl.map _)).symm)
    exact whiskerLeft_comp_tensorHom _ (upperMap_upperMove v l l' _ hl)
  | u, v :: l, l', h, .cons _ hl => by
    rw [upperMap_drop c e u v l l' h hl]
    refine .trans ?_ (congrArg (_ ≫ ·) (upperMap_drop c' e' (move f u) (move f v) (l.map (move f))
      (l'.map (move f)) (pairwise_move f h) (hl.map _)).symm)
    rw [Category.assoc, forget_upperMove f c e c' e' a b hc he]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (whiskerLeft_comp_tensorHom _
      (upperMap_upperMove v l l' _ hl))).trans (Category.assoc _ _ _))

/-- The **map of the tensor products over all pieces**. -/
def piecesMove : ∀ (l : List (C × Obj)) (h : l.Pairwise (·.1 < ·.1)),
    pieces H E S l h ⟶ pieces H' E' S' (l.map (move f)) (pairwise_move f h)
  | [], _ => 𝟙 _
  | u :: l, h => d u ⊗ₘ upperMove f a b u l h

variable (hs : ∀ (u v : C × Obj) (h : u.1 < v.1), s u v h ≫ d v =
    (d u ⊗ₘ a u v h) ≫ s' (move f u) (move f v) _)

include hc he hs in
set_option backward.isDefEq.respectTransparency false in
theorem glue_piecesMove (l l' : List (C × Obj)) (h : l.Pairwise (·.1 < ·.1)) (hl : l'.Sublist l)
    (hne : l' ≠ []) :
    glue c e s l l' h hl hne ≫ piecesMove f a b d l' (h.sublist hl) =
      piecesMove f a b d l h ≫ glue c' e' s' (l.map (move f)) (l'.map (move f))
        (pairwise_move f h) (hl.map _) (by simpa) := by
  match l, l', hl with
  | [], _, hl => exact absurd (List.sublist_nil.1 hl) hne
  | _, [], _ => exact absurd rfl hne
  | u :: l, _ :: m, .cons_cons _ hf =>
    rw [glue_keep c e s u l m h hf]
    refine .trans ?_ (congrArg (_ ≫ ·) (glue_keep c' e' s' (move f u) (l.map (move f))
      (m.map (move f)) (pairwise_move f h) (hf.map _)).symm)
    exact whiskerLeft_comp_tensorHom _ (upperMap_upperMove f c e c' e' a b hc he u l m h hf)
  | u :: l, v :: m, .cons _ hf =>
    rw [glue_drop c e s u v l m h hf]
    refine .trans ?_ (congrArg (_ ≫ ·) (glue_drop c' e' s' (move f u) (move f v) (l.map (move f))
      (m.map (move f)) (pairwise_move f h) (hf.map _)).symm)
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) (glue_comp_tensorHom _ (hs u v _))).trans ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (whiskerLeft_comp_tensorHom _
      (upperMap_upperMove f c e c' e' a b hc he u l (v :: m) h hf))).trans (Category.assoc _ _ _))

end

/-- The labels of the moved cuts. -/
def labelMove {x : Finset C} (β : x → Obj) : x.map f.toEmbedding → Obj :=
  β ∘ (x.equivMap f.toEmbedding).symm

theorem labelled_move {x : Finset C} (β : x → Obj) :
    labelled (x.map f.toEmbedding) (labelMove f β) = (labelled x β).map (move f) := by
  have h : (labelled (x.map f.toEmbedding) (labelMove f β)).Sublist
      ((labelled x β).map (move f)) := by
    refine List.sublist_of_subperm_of_pairwise (r := fun a b => a.1 < b.1)
      (List.subperm_of_subset ((pairwise_labelled _ _).imp fun h e => h.ne (congrArg Prod.fst e))
        fun p hp => ?_) (pairwise_labelled _ _) (pairwise_move f (pairwise_labelled _ _))
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hp
    obtain ⟨t, rfl⟩ := (x.equivMap f.toEmbedding).surjective t
    refine List.mem_map.2 ⟨(t.1, β t), List.mem_map.2 ⟨t, by simp, rfl⟩, ?_⟩
    simp [labelMove, move]
  exact h.eq_of_length (by simp [labelled])

/-- Moving nonempty finite sets of cuts. -/
def cutsMove : {x : Finset C // x.Nonempty}ᵒᵈ →o {x : Finset C' // x.Nonempty}ᵒᵈ where
  toFun x := .toDual ⟨x.ofDual.1.map f.toEmbedding, x.ofDual.2.map⟩
  monotone' _ _ h := Finset.map_subset_map.2 h

variable [∀ x : Finset C, HasCoproductsOfShape (x → Obj) V]
  [∀ x : Finset C', HasCoproductsOfShape (x → Obj) V]

/-- The **map of the sums over all labels**. -/
def sumMove (x : Finset C) :
    ∐ summand H E S x ⟶ ∐ summand H' E' S' (x.map f.toEmbedding) :=
  Sigma.desc fun β => piecesMove f a b d _ (pairwise_labelled x β) ≫
    incl H' E' S' (labelled_move f β) (pairwise_move f (pairwise_labelled x β))

theorem ι_sumMove {x : Finset C} (β : x → Obj) :
    Sigma.ι (summand H E S x) β ≫ sumMove f a b d x =
      piecesMove f a b d _ (pairwise_labelled x β) ≫
        incl H' E' S' (labelled_move f β) (pairwise_move f (pairwise_labelled x β)) :=
  Sigma.ι_desc _ _

section

variable (hc : ∀ (u v w : C × Obj) (h : u.1 < v.1) (h' : v.1 < w.1), c u v w h h' ≫ a u w _ =
    (a u v h ⊗ₘ a v w h') ≫ c' (move f u) (move f v) (move f w) _ _)
  (he : ∀ (u v : C × Obj) (h : u.1 < v.1), e u v h ≫ b u =
    (a u v h ⊗ₘ b v) ≫ e' (move f u) (move f v) _)
  (hs : ∀ (u v : C × Obj) (h : u.1 < v.1), s u v h ≫ d v =
    (d u ⊗ₘ a u v h) ≫ s' (move f u) (move f v) _)

include hc he hs in
theorem sumGlue_sumMove {x y : Finset C} (h : y ⊆ x) (hy : y.Nonempty) :
    sumGlue c e s h hy ≫ sumMove f a b d y =
      sumMove f a b d x ≫ sumGlue c' e' s' (Finset.map_subset_map.2 h) hy.map :=
  Sigma.hom_ext _ _ fun β => by
    have hβ (t : y.map f.toEmbedding) : labelMove f (fun t : y => β ⟨t, h t.2⟩) t =
        labelMove f β ⟨t, Finset.map_subset_map.2 h t.2⟩ := by
      obtain ⟨t, rfl⟩ := (y.equivMap f.toEmbedding).surjective t
      have ht : (⟨((y.equivMap f.toEmbedding) t).1, Finset.map_subset_map.2 h
          ((y.equivMap f.toEmbedding) t).2⟩ : x.map f.toEmbedding) =
            x.equivMap f.toEmbedding ⟨t, h t.2⟩ := rfl
      rw [ht]
      simp [labelMove]
    rw [← Category.assoc, ι_sumGlue, Category.assoc, ι_sumMove, ← Category.assoc (Sigma.ι _ β),
      ι_sumMove, Category.assoc, incl_sumGlue c' e' s' (labelled_move f β) _
        (Finset.map_subset_map.2 h) hy.map hβ (labelled_move f _)
        ((labelled_sublist h β).map _) (by simpa using labelled_ne_nil hy _)]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (glue_piecesMove f c e s c' e' s'
      a b d hc he hs _ _ _ _ _)).trans (Category.assoc _ _ _))

/-- The **map of the diagrams** on the nonempty finite sets of cuts. -/
def diagramMove (hcc hee hss) (hcc' hee' hss') : diagram c e s hcc hee hss ⟶
    (cutsMove f).monotone.functor ⋙ diagram c' e' s' hcc' hee' hss' where
  app x := sumMove f a b d x.ofDual.1
  naturality _ y g := sumGlue_sumMove f c e s c' e' s' a b d hc he hs g.le y.ofDual.2

end

end FurtherNotions.CutDiagram

end
