import Canon.RepresentationTheory.Categorification.KLR.Diagram

/-!
# Values of diagrams

A functor from Khovanov–Lauda diagrams to a `k`-algebra extends linearly to the combinations of
diagrams, and the extension is multiplicative.  In particular a scalar for each elementary piece
gives every diagram the product over its pieces as a value.

* `KLR.linearValue`: the linear extension of a functor to an algebra.
* `KLR.pieceProduct`: the product of the scalars of the pieces of a diagram.
* `KLR.diagramValue`: its linear extension.
-/

noncomputable section

open CategoryTheory

namespace KLR

variable {I : Type*} {k : Type*} [CommRing k]

section Algebra

variable {A : Type*} [Ring A] [Algebra k A] (F : DiagramCategory I ⥤ SingleObj A)

/-- The linear extension to combinations of diagrams of a functor to an algebra. -/
def linearValue {w w' : Word I} :
    (Free.of k (DiagramCategory.mk w) ⟶ Free.of k (DiagramCategory.mk w')) →ₗ[k] A :=
  Finsupp.linearCombination k fun x => (F.map x : A)

/-- The value of a multiple of one diagram. -/
theorem linearValue_single {w w' : Word I} (x : DiagramCategory.mk w ⟶ DiagramCategory.mk w')
    (c : k) :
    linearValue F (Finsupp.single x c :
      Free.of k (DiagramCategory.mk w) ⟶ Free.of k (DiagramCategory.mk w')) = c • (F.map x : A) :=
  Finsupp.linearCombination_single k c x

/-- Stacked combinations of diagrams have the product of their values. -/
theorem linearValue_comp {w w' w'' : Word I}
    (a : Free.of k (DiagramCategory.mk w) ⟶ Free.of k (DiagramCategory.mk w'))
    (b : Free.of k (DiagramCategory.mk w') ⟶ Free.of k (DiagramCategory.mk w'')) :
    linearValue F (a ≫ b) = linearValue F b * linearValue F a := by
  induction a using Finsupp.induction_linear with
  | zero => erw [Limits.zero_comp, map_zero, mul_zero]
  | add y z hy hz => erw [Preadditive.add_comp, map_add, map_add, hy, hz, mul_add]
  | single x c =>
    induction b using Finsupp.induction_linear with
    | zero => erw [Limits.comp_zero, map_zero, zero_mul]
    | add y z hy hz => erw [Preadditive.comp_add, map_add, map_add, hy, hz, add_mul]
    | single y d =>
      erw [Free.single_comp_single, linearValue_single, linearValue_single, linearValue_single,
        CategoryTheory.Functor.map_comp, smul_mul_smul_comm, mul_comm]
      rfl

/-- The value of a combination of diagrams with strands beside it. -/
theorem linearValue_whisker (l r : Word I) (G : Word I → Word I) (hG : ∀ w, G w = l ++ w ++ r)
    {w w' : Word I} (a : Free.of k (DiagramCategory.mk w) ⟶ Free.of k (DiagramCategory.mk w')) :
    linearValue F (Free.mapHom (whisker l r G hG).map a :
      Free.of k (DiagramCategory.mk (G w)) ⟶ Free.of k (DiagramCategory.mk (G w'))) =
        linearValue (whisker l r G hG ⋙ F) a := by
  induction a using Finsupp.induction_linear with
  | zero => erw [Free.mapHom_zero, map_zero]
  | add y z hy hz => erw [Free.mapHom_add, map_add, map_add, hy, hz]
  | single x c => erw [Free.mapHom_single, linearValue_single, linearValue_single]; rfl

end Algebra

/-- The product of the scalars of the pieces of a diagram, as a functor. -/
def pieceProductFunctor (φ : Generator I → k) : DiagramCategory I ⥤ SingleObj k :=
  CategoryTheory.Quotient.lift _ (Paths.lift
    { obj := fun _ => SingleObj.star _
      map := fun {_ _} s => φ s.gen })
    (by
      intro x y p' q' hpq
      induction hpq with
      | refl => rfl
      | symm _ ih => exact ih.symm
      | trans _ _ ih ih' => exact ih.trans ih'
      | comp _ _ ih ih' => rw [Functor.map_comp, Functor.map_comp, ih, ih']
      | exchange l m r g h a b c d ha hb hc hd =>
        change φ b.gen * (φ a.gen * 1) = φ d.gen * (φ c.gen * 1)
        rw [ha.2.1, hb.2.1, hc.2.1, hd.2.1, mul_one, mul_one, mul_comm])

/-- The product of the scalars of the pieces of a diagram. -/
def pieceProduct (φ : Generator I → k) {w w' : Word I}
    (x : DiagramCategory.mk w ⟶ DiagramCategory.mk w') : k :=
  (pieceProductFunctor φ).map x

variable (φ : Generator I → k)

/-- The product over the pieces of two stacked diagrams. -/
theorem pieceProduct_comp {w w' w'' : Word I} (x : DiagramCategory.mk w ⟶ DiagramCategory.mk w')
    (y : DiagramCategory.mk w' ⟶ DiagramCategory.mk w'') :
    pieceProduct φ (x ≫ y) = pieceProduct φ x * pieceProduct φ y := by
  rw [pieceProduct, CategoryTheory.Functor.map_comp]
  exact mul_comm _ _

/-- An identity has no piece. -/
theorem pieceProduct_id (w : Word I) : pieceProduct φ (𝟙 (DiagramCategory.mk w)) = 1 := by
  rw [pieceProduct, CategoryTheory.Functor.map_id]
  rfl

/-- A slice has one piece. -/
theorem pieceProduct_hom {w w' : Word I} (s : Slice w w') : pieceProduct φ s.hom = φ s.gen := by
  change φ s.gen * 1 = φ s.gen
  rw [mul_one]

/-- Strands beside a diagram do not change its pieces. -/
theorem pieceProduct_whisker (l r : Word I) (F : Word I → Word I) (hF : ∀ w, F w = l ++ w ++ r)
    {w w' : Word I} (x : DiagramCategory.mk w ⟶ DiagramCategory.mk w') :
    pieceProduct φ (w := F w) (w' := F w') ((whisker l r F hF).map x) = pieceProduct φ x := by
  refine DiagramCategory.induction (P := fun {v v'} y =>
    pieceProduct φ (w := F v) (w' := F v') ((whisker l r F hF).map y) = pieceProduct φ y)
    (fun v => ?_) (fun y t hy => ?_) x
  · exact ((congrArg (pieceProduct φ (w := F v) (w' := F v))
      ((whisker l r F hF).map_id (DiagramCategory.mk v))).trans (pieceProduct_id φ (F v))).trans
        (pieceProduct_id φ v).symm
  · refine ((congrArg (pieceProduct φ (w := F _) (w' := F _))
      (((whisker l r F hF).map_comp y t.hom).trans
        (congrArg (_ ≫ ·) (whisker_map_slice l r F hF t)))).trans
          (pieceProduct_comp φ (w := F _) (w' := F _) (w'' := F _) _ _)).trans ?_
    exact ((congrArg₂ (· * ·) hy (pieceProduct_hom φ _)).trans
      (congrArg (pieceProduct φ y * ·) (pieceProduct_hom φ t).symm)).trans
        (pieceProduct_comp φ _ _).symm

/-- The value of a combination of diagrams, each diagram having the product of the scalars of its
pieces. -/
def diagramValue {w w' : Word I} :
    (Free.of k (DiagramCategory.mk w) ⟶ Free.of k (DiagramCategory.mk w')) →ₗ[k] k :=
  linearValue (pieceProductFunctor φ)

/-- The value of a multiple of one diagram. -/
theorem diagramValue_single {w w' : Word I}
    (x : DiagramCategory.mk w ⟶ DiagramCategory.mk w') (c : k) :
    diagramValue φ (Finsupp.single x c :
      Free.of k (DiagramCategory.mk w) ⟶ Free.of k (DiagramCategory.mk w')) =
        c * pieceProduct φ x :=
  linearValue_single _ x c

/-- The value is multiplicative. -/
theorem diagramValue_comp {w w' w'' : Word I}
    (a : Free.of k (DiagramCategory.mk w) ⟶ Free.of k (DiagramCategory.mk w'))
    (b : Free.of k (DiagramCategory.mk w') ⟶ Free.of k (DiagramCategory.mk w'')) :
    diagramValue φ (a ≫ b) = diagramValue φ a * diagramValue φ b :=
  (linearValue_comp _ a b).trans (mul_comm _ _)

/-- Strands beside a combination of diagrams do not change its value. -/
theorem diagramValue_whisker (l r : Word I) (F : Word I → Word I) (hF : ∀ w, F w = l ++ w ++ r)
    {w w' : Word I} (a : Free.of k (DiagramCategory.mk w) ⟶ Free.of k (DiagramCategory.mk w')) :
    diagramValue φ (Free.mapHom (whisker l r F hF).map a :
      Free.of k (DiagramCategory.mk (F w)) ⟶ Free.of k (DiagramCategory.mk (F w'))) =
        diagramValue φ a := by
  refine (linearValue_whisker _ l r F hF a).trans ?_
  exact congrArg (fun f => Finsupp.linearCombination k f a)
    (funext fun x => pieceProduct_whisker φ l r F hF x)

end KLR
