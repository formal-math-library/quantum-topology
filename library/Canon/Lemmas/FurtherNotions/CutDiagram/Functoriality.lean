/-
Moving cuts is functorial.
-/
import Canon.Lemmas.FurtherNotions.CutDiagram.Moving

/-!
# Moving cuts twice

The maps of the homotopy colimits that are given by moving cuts are functorial.

## Main results

* `FurtherNotions.CutDiagram.sumMove_refl`, `FurtherNotions.CutDiagram.sumMove_trans`.
-/

open CategoryTheory Limits MonoidalCategory PLBlob.CutDiagram

universe v u

noncomputable section

namespace FurtherNotions.CutDiagram

variable {C C' C'' Obj : Type} [LinearOrder C] [LinearOrder C'] [LinearOrder C'']
  {V : Type u} [Category.{v} V] [MonoidalCategory V]

theorem tensorHom_comp_eqToHom {X X' Y Y' Z : V} (x : X ⟶ X') (y : Y ⟶ Y') (e : Y' = Z)
    (e' : X' ⊗ Y' = X' ⊗ Z) : (x ⊗ₘ y) ≫ eqToHom e' = x ⊗ₘ (y ≫ eqToHom e) := by
  subst e
  simp

variable {H : ∀ u v : C × Obj, u.1 < v.1 → V} {E S : C × Obj → V}
  {H' : ∀ u v : C' × Obj, u.1 < v.1 → V} {E' S' : C' × Obj → V}
  {H'' : ∀ u v : C'' × Obj, u.1 < v.1 → V} {E'' S'' : C'' × Obj → V}

theorem upper_congr {u : C × Obj} {l l' : List (C × Obj)} (e : l = l')
    (h : (u :: l).Pairwise (·.1 < ·.1)) (h' : (u :: l').Pairwise (·.1 < ·.1)) :
    upper H E u l h = upper H E u l' h' := by
  subst e
  rfl

variable (f : C ↪o C') (g : C' ↪o C'')
  (a : ∀ (u v : C × Obj) (h : u.1 < v.1), H u v h ⟶ H' (move f u) (move f v) (f.lt_iff_lt.2 h))
  (b : ∀ u, E u ⟶ E' (move f u)) (d : ∀ u, S u ⟶ S' (move f u))
  (a' : ∀ (u v : C' × Obj) (h : u.1 < v.1),
    H' u v h ⟶ H'' (move g u) (move g v) (g.lt_iff_lt.2 h))
  (b' : ∀ u, E' u ⟶ E'' (move g u)) (d' : ∀ u, S' u ⟶ S'' (move g u))

theorem map_move (l : List (C × Obj)) :
    l.map (move (f.trans g)) = (l.map (move f)).map (move g) := by
  rw [List.map_map]
  rfl

theorem upperMove_trans : ∀ (u : C × Obj) (l : List (C × Obj))
    (h : (u :: l).Pairwise (·.1 < ·.1)),
    upperMove (f.trans g) (fun u v h => a u v h ≫ a' (move f u) (move f v) (f.lt_iff_lt.2 h))
        (fun u => b u ≫ b' (move f u)) u l h ≫
          eqToHom (upper_congr (u := move g (move f u)) (map_move f g l) _ _) =
      upperMove f a b u l h ≫ upperMove g a' b' (move f u) (l.map (move f)) (pairwise_move f h)
  | u, [], _ => Category.comp_id _
  | u, v :: l, h => by
    refine (tensorHom_comp_eqToHom _ _ (upper_congr (map_move f g l) _ _) _).trans ?_
    refine (congrArg _ (upperMove_trans v l _)).trans ?_
    exact (tensorHom_comp_tensorHom _ _ _ _).symm

theorem piecesMove_trans : ∀ (l : List (C × Obj)) (h : l.Pairwise (·.1 < ·.1)),
    piecesMove (f.trans g) (fun u v h => a u v h ≫ a' (move f u) (move f v) (f.lt_iff_lt.2 h))
        (fun u => b u ≫ b' (move f u)) (fun u => d u ≫ d' (move f u)) l h ≫
          eqToHom (pieces_congr (map_move f g l) _ _) =
      piecesMove f a b d l h ≫ piecesMove g a' b' d' (l.map (move f)) (pairwise_move f h)
  | [], _ => rfl
  | u :: l, h => by
    refine (tensorHom_comp_eqToHom _ _ (upper_congr (map_move f g l) _ _) _).trans ?_
    refine (congrArg _ (upperMove_trans f g a b a' b' u l _)).trans ?_
    exact (tensorHom_comp_tensorHom _ _ _ _).symm

theorem upperMove_refl : ∀ (u : C × Obj) (l : List (C × Obj)) (h : (u :: l).Pairwise (·.1 < ·.1)),
    upperMove (H' := H) (E' := E) (RelEmbedding.refl _) (fun _ _ _ => 𝟙 _) (fun _ => 𝟙 _) u l h ≫
      eqToHom (upper_congr (u := u) (List.map_id l) _ _) = 𝟙 _
  | u, [], _ => Category.comp_id _
  | u, v :: l, h => by
    refine (tensorHom_comp_eqToHom _ _ (upper_congr (List.map_id l) _ _) _).trans ?_
    refine (congrArg _ (upperMove_refl v l _)).trans ?_
    exact id_tensorHom_id _ _

theorem piecesMove_refl : ∀ (l : List (C × Obj)) (h : l.Pairwise (·.1 < ·.1)),
    piecesMove (H' := H) (E' := E) (S' := S) (RelEmbedding.refl _) (fun _ _ _ => 𝟙 _)
      (fun _ => 𝟙 _) (fun _ => 𝟙 _) l h ≫ eqToHom (pieces_congr (List.map_id l) _ _) = 𝟙 _
  | [], _ => Category.comp_id _
  | u :: l, h => by
    refine (tensorHom_comp_eqToHom _ _ (upper_congr (List.map_id l) _ _) _).trans ?_
    refine (congrArg _ (upperMove_refl u l _)).trans ?_
    exact id_tensorHom_id _ _

theorem cutsMove_refl : cutsMove (RelEmbedding.refl (· ≤ · : C → C → Prop)) = OrderHom.id :=
  OrderHom.ext _ _ (funext fun x => congrArg OrderDual.toDual
    (Subtype.ext (Finset.map_refl (s := x.ofDual.1))))

theorem cutsMove_trans : cutsMove (f.trans g) = (cutsMove g).comp (cutsMove f) :=
  OrderHom.ext _ _ (funext fun x => congrArg OrderDual.toDual
    (Subtype.ext (Finset.map_map f.toEmbedding g.toEmbedding x.ofDual.1).symm))

theorem labelled_injective {x : Finset C} {β β' : x → Obj} (h : labelled x β = labelled x β') :
    β = β' := by
  funext t
  have ht : (t.1, β t) ∈ labelled x β := List.mem_map.2 ⟨t, by simp, rfl⟩
  obtain ⟨t', -, ht'⟩ := List.mem_map.1 (h ▸ ht)
  obtain rfl : t' = t := Subtype.ext congr(($ht').1)
  exact congr(($ht').2).symm

variable [∀ x : Finset C, HasCoproductsOfShape (x → Obj) V]

theorem incl_congr {x x' : Finset C} (hx : x = x') {β : x → Obj} {β' : x' → Obj}
    {l l' : List (C × Obj)} (e : l = l') (hl : labelled x β = l) (hl' : labelled x' β' = l')
    (h : l.Pairwise (·.1 < ·.1)) (h' : l'.Pairwise (·.1 < ·.1)) :
    incl H E S hl h ≫ eqToHom (by rw [hx]) =
      eqToHom (pieces_congr e h h') ≫ incl H E S hl' h' := by
  subst hx e
  obtain rfl := labelled_injective (hl.trans hl'.symm)
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]

/-- The map of the sums on the pieces of labelled cuts. -/
theorem incl_sumMove [∀ x : Finset C', HasCoproductsOfShape (x → Obj) V] {x : Finset C}
    {β : x → Obj} {l : List (C × Obj)} (hl : labelled x β = l) (h : l.Pairwise (·.1 < ·.1)) :
    incl H E S hl h ≫ sumMove f a b d x = piecesMove f a b d l h ≫
      incl H' E' S' ((labelled_move f β).trans (congrArg _ hl)) (pairwise_move f h) := by
  subst hl
  rw [incl, eqToHom_refl, Category.id_comp]
  exact ι_sumMove f a b d β

variable {f a b d} in
theorem sumMove_congr [∀ x : Finset C', HasCoproductsOfShape (x → Obj) V]
    {a₁ : ∀ (u v : C × Obj) (h : u.1 < v.1),
      H u v h ⟶ H' (move f u) (move f v) (f.lt_iff_lt.2 h)}
    {b₁ : ∀ u, E u ⟶ E' (move f u)} {d₁ : ∀ u, S u ⟶ S' (move f u)}
    (ha : ∀ u v h, a u v h = a₁ u v h) (hb : ∀ u, b u = b₁ u) (hd : ∀ u, d u = d₁ u)
    (x : Finset C) : sumMove f a b d x = sumMove f a₁ b₁ d₁ x := by
  obtain rfl : a = a₁ := by
    funext u v h
    exact ha u v h
  obtain rfl := funext hb
  obtain rfl := funext hd
  rfl

theorem sumMove_refl (x : Finset C) :
    sumMove (H := H) (E := E) (S := S) (H' := H) (E' := E) (S' := S) (RelEmbedding.refl _)
      (fun _ _ _ => 𝟙 _) (fun _ => 𝟙 _) (fun _ => 𝟙 _) x ≫
        eqToHom (congrArg (fun y => ∐ summand H E S y) Finset.map_refl) = 𝟙 _ :=
  Sigma.hom_ext _ _ fun β => by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (ι_sumMove _ _ _ _ β)).trans ?_)
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) (incl_congr (H := H) (E := E) (S := S) Finset.map_refl
      (List.map_id (labelled x β)) _ rfl _ (pairwise_labelled x β))).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (piecesMove_refl _ _)).trans ?_)
    exact (Category.id_comp _).trans ((Category.id_comp _).trans (Category.comp_id _).symm)

theorem sumMove_trans [∀ x : Finset C', HasCoproductsOfShape (x → Obj) V]
    [∀ x : Finset C'', HasCoproductsOfShape (x → Obj) V] (x : Finset C) :
    sumMove (f.trans g) (fun u v h => a u v h ≫ a' (move f u) (move f v) (f.lt_iff_lt.2 h))
        (fun u => b u ≫ b' (move f u)) (fun u => d u ≫ d' (move f u)) x ≫
          eqToHom (congrArg (fun y => ∐ summand H'' E'' S'' y)
            (Finset.map_map f.toEmbedding g.toEmbedding x).symm) =
      sumMove f a b d x ≫ sumMove g a' b' d' (x.map f.toEmbedding) :=
  Sigma.hom_ext _ _ fun β => by
    rw [← Category.assoc, ι_sumMove, Category.assoc, ← Category.assoc (Sigma.ι _ β), ι_sumMove,
      Category.assoc, incl_sumMove]
    refine (congrArg (_ ≫ ·) (incl_congr (H := H'') (E := E'') (S := S'')
      (Finset.map_map f.toEmbedding g.toEmbedding x).symm (map_move f g (labelled x β)) _
        ((labelled_move g _).trans (congrArg _ (labelled_move f β))) _
        (pairwise_move g (pairwise_move f (pairwise_labelled x β))))).trans ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (piecesMove_trans f g a b d a' b' d' _ _)).trans (Category.assoc _ _ _))

end FurtherNotions.CutDiagram

end
