import Canon.HigherCat.SegalSpace
import Canon.Lemmas.HigherCat.CoherentExhaust

/-!
# Simplices with labels on their edges

Let `X 0, …, X (m - 1)` be diagrams of sets. The simplices of `Δ[m]` with an element of `X i` for
each edge `i` of `Δ[m]` that they run over are a diagram of sets in two variables. The maps into
an object `[m](T₁, …, Tₘ)` of Joyal's category `Θ` are of this form.

## Main definitions

* `HigherCat.labelledSimplices X`: the diagram.
* `HigherCat.labelledSimplices.part a b R`: the simplices between the vertices `a` and `b` with
  labels in the subdiagrams `R i`.
-/

open CategoryTheory Simplicial Opposite

universe u

namespace HigherCat

variable {E : Type} [SmallCategory E] {m : ℕ}

/-- A simplex of `Δ[m]` with an element of `X i` for each edge `i` that it runs over. -/
structure LabelledSimplex (X : Fin m → E ⥤ Type u) (p : SimplexCategoryᵒᵖ × E) : Type u where
  /-- The simplex. -/
  simplex : p.1.unop ⟶ ⦋m⦌
  /-- The elements. -/
  label (i : Fin m) : (simplex.toOrderHom 0 : ℕ) ≤ i →
    (i : ℕ) < simplex.toOrderHom (Fin.last _) → (X i).obj p.2

namespace LabelledSimplex

variable {X : Fin m → E ⥤ Type u} {p : SimplexCategoryᵒᵖ × E}

theorem ext' {x y : LabelledSimplex X p} (h : x.simplex = y.simplex)
    (h' : ∀ i a b a' b', x.label i a b = y.label i a' b') : x = y := by
  obtain ⟨s, l⟩ := x
  obtain ⟨s', l'⟩ := y
  dsimp only at h
  subst h
  exact congrArg _ (funext fun i => funext fun a => funext fun b => h' i a b a b)

end LabelledSimplex

/-- The simplices of `Δ[m]` with labels in `X`, as a diagram of sets. -/
def labelledSimplices (X : Fin m → E ⥤ Type u) : SimplexCategoryᵒᵖ × E ⥤ Type u where
  obj := LabelledSimplex X
  map f := ↾fun x =>
    { simplex := f.1.unop ≫ x.simplex
      label := fun i h h' => (X i).map f.2 (x.label i
        ((Fin.val_fin_le.2 (x.simplex.toOrderHom.monotone (Fin.zero_le _))).trans h)
        (h'.trans_le (Fin.val_fin_le.2 (x.simplex.toOrderHom.monotone (Fin.le_last _))))) }
  map_id p := ConcreteCategory.hom_ext _ _ fun x =>
    LabelledSimplex.ext' (Category.id_comp x.simplex) fun i _ _ _ _ =>
      Functor.map_id_apply (X i) p.2 _
  map_comp f g := ConcreteCategory.hom_ext _ _ fun x =>
    LabelledSimplex.ext' (Category.assoc g.1.unop f.1.unop x.simplex) fun i _ _ _ _ =>
      Functor.map_comp_apply (X i) f.2 g.2 _

namespace labelledSimplices

variable {X : Fin m → E ⥤ Type u}

/-- The simplices between the vertices `a` and `b` with labels in the subdiagrams `R i`. -/
def part (a b : ℕ) (R : ∀ i, Subfunctor (X i)) : Subfunctor (labelledSimplices X) where
  obj p := {x | a ≤ (x.simplex.toOrderHom 0 : ℕ) ∧
    (x.simplex.toOrderHom (Fin.last _) : ℕ) ≤ b ∧ ∀ i h h', x.label i h h' ∈ (R i).obj p.2}
  map f x hx := ⟨hx.1.trans (Fin.val_fin_le.2 (x.simplex.toOrderHom.monotone (Fin.zero_le _))),
    (Fin.val_fin_le.2 (x.simplex.toOrderHom.monotone (Fin.le_last _))).trans hx.2.1,
    fun i _ _ => (R i).map f.2 (hx.2.2 i _ _)⟩

variable {R R' : ∀ i, Subfunctor (X i)} {p : SimplexCategoryᵒᵖ × E}

/-- The first and the last vertex of a simplex. -/
def ends (x : (labelledSimplices X).obj p) : ℕ × ℕ :=
  (LabelledSimplex.simplex x |>.toOrderHom 0, LabelledSimplex.simplex x |>.toOrderHom (Fin.last _))

/-- The labels of a simplex lie in `R`. -/
def HasLabels (R : ∀ i, Subfunctor (X i)) (x : (labelledSimplices X).obj p) : Prop :=
  ∀ i h h', LabelledSimplex.label x i h h' ∈ (R i).obj p.2

theorem ends_le (x : (labelledSimplices X).obj p) : (ends x).1 ≤ (ends x).2 :=
  Fin.val_fin_le.2 ((LabelledSimplex.simplex x).toOrderHom.monotone (Fin.zero_le _))

theorem mem_part {a b : ℕ} {x : (labelledSimplices X).obj p} :
    x ∈ (part a b R).obj p ↔ a ≤ (ends x).1 ∧ (ends x).2 ≤ b ∧ HasLabels R x :=
  Iff.rfl

theorem hasLabels_inf {x : (labelledSimplices X).obj p} :
    HasLabels (fun i => R i ⊓ R' i) x ↔ HasLabels R x ∧ HasLabels R' x :=
  ⟨fun h => ⟨fun i a b => (h i a b).1, fun i a b => (h i a b).2⟩, fun h i a b =>
    ⟨h.1 i a b, h.2 i a b⟩⟩

end labelledSimplices

end HigherCat
