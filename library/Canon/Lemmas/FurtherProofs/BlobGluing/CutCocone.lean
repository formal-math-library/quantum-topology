/-
Cocones on diagrams on finite sets of cuts.
-/
import Canon.StatementNotions.AInfinityTensorProduct

/-!
# Cocones on diagrams of cuts

Maps from the tensor products of the pieces below and above a single cut, which agree on the two
ways of moving a piece across a cut, give a cocone on the diagram on all finite sets of cuts.

## Main definitions

* `FurtherProofs.BlobGluing.total`: the map on the pieces of labelled cuts.
* `FurtherProofs.BlobGluing.cutCocone`: the cocone.
* `FurtherProofs.BlobGluing.decompositionCocone`: the cocone for two modules over a disk-like A∞
  `1`-category.
-/

open CategoryTheory Limits MonoidalCategory PLBlob PLBlob.CutDiagram

noncomputable section

namespace FurtherProofs.BlobGluing

universe v u w

variable {C Obj : Type} [LinearOrder C] {V : Type u} [Category.{v} V] [MonoidalCategory V]
  {H : ∀ u v : C × Obj, u.1 < v.1 → V} {E S : C × Obj → V}
  (c : ∀ (u v w : C × Obj) (h : u.1 < v.1) (h' : v.1 < w.1),
    H u v h ⊗ H v w h' ⟶ H u w (h.trans h'))
  (e : ∀ (u v : C × Obj) (h : u.1 < v.1), H u v h ⊗ E v ⟶ E u)
  (s : ∀ (u v : C × Obj) (h : u.1 < v.1), S u ⊗ H u v h ⟶ S v)
  {T : V} (t : ∀ u : C × Obj, S u ⊗ E u ⟶ T)

/-- The map on the pieces of labelled cuts: all pieces above the first cut are glued. -/
def total : ∀ (l : List (C × Obj)) (h : l.Pairwise (·.1 < ·.1)), l ≠ [] → (pieces H E S l h ⟶ T)
  | [], _, hne => absurd rfl hne
  | u :: l, h, _ => _ ◁ upperMap c e u l [] h (List.nil_sublist l) ≫ t u

variable (hc : ∀ (u v w x : C × Obj) (h : u.1 < v.1) (h' : v.1 < w.1) (h'' : w.1 < x.1),
    c u v w h h' ▷ _ ≫ c u w x (h.trans h') h'' =
      (α_ _ _ _).hom ≫ _ ◁ c v w x h' h'' ≫ c u v x h (h'.trans h''))
  (he : ∀ (u v w : C × Obj) (h : u.1 < v.1) (h' : v.1 < w.1),
    c u v w h h' ▷ _ ≫ e u w (h.trans h') = (α_ _ _ _).hom ≫ _ ◁ e v w h' ≫ e u v h)
  (hs : ∀ (u v w : C × Obj) (h : u.1 < v.1) (h' : v.1 < w.1),
    s u v h ▷ _ ≫ s v w h' = (α_ _ _ _).hom ≫ _ ◁ c u v w h h' ≫ s u w (h.trans h'))
  (ht : ∀ (u v : C × Obj) (h : u.1 < v.1),
    s u v h ▷ _ ≫ t v = (α_ _ _ _).hom ≫ _ ◁ e u v h ≫ t u)

include hc he ht in
set_option backward.isDefEq.respectTransparency false in
/-- The maps on the pieces are compatible with forgetting cuts. -/
theorem glue_total (l l' : List (C × Obj)) (h : l.Pairwise (·.1 < ·.1)) (hl : l'.Sublist l)
    (hne : l' ≠ []) (hne' : l ≠ []) :
    glue c e s l l' h hl hne ≫ total c e t l' (h.sublist hl) hne = total c e t l h hne' := by
  match l, l', hl with
  | [], _, _ => exact absurd rfl hne'
  | _, [], _ => exact absurd rfl hne
  | u :: l, _ :: m, .cons_cons _ hf =>
    rw [glue_keep c e s u l m h hf]
    change _ ◁ _ ≫ _ ◁ _ ≫ _ = _ ◁ _ ≫ _
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, upperMap_comp c e hc he u l m []]
  | u :: l, v :: m, .cons _ hf =>
    rw [glue_drop c e s u v l m h hf]
    change (_ ◁ _ ≫ (α_ _ _ _).inv ≫ _ ▷ _) ≫ _ ◁ _ ≫ _ = _ ◁ _ ≫ _
    rw [← upperMap_comp c e hc he u l (v :: m) [] h hf (List.nil_sublist _),
      upperMap_drop c e u v m [] _ (List.nil_sublist m), MonoidalCategory.whiskerLeft_comp_assoc,
      Category.assoc]
    exact congrArg (_ ≫ ·) (glue_glue (s u v _) (upperMap c e v m [] _ (List.nil_sublist m)) (t v)
      (e u v _) (t u) (ht u v _).symm)

variable [∀ x : Finset C, HasCoproductsOfShape (x → Obj) V]

/-- The map on the sum over all labels of the cuts `x`. -/
def totalSum (x : Finset C) (hx : x.Nonempty) : ∐ summand H E S x ⟶ T :=
  Sigma.desc fun β => total c e t _ (pairwise_labelled x β) (labelled_ne_nil hx β)

theorem ι_totalSum (x : Finset C) (hx : x.Nonempty) (β : x → Obj) :
    Sigma.ι (summand H E S x) β ≫ totalSum c e t x hx =
      total c e t _ (pairwise_labelled x β) (labelled_ne_nil hx β) :=
  Sigma.ι_desc _ _

include hc he ht in
theorem sumGlue_totalSum {x y : Finset C} (h : y ⊆ x) (hy : y.Nonempty) :
    sumGlue c e s h hy ≫ totalSum c e t y hy = totalSum c e t x (hy.mono h) :=
  Sigma.hom_ext _ _ fun β => by
    rw [← Category.assoc, ι_sumGlue, Category.assoc, ι_totalSum, ι_totalSum]
    exact glue_total c e s t hc he ht _ _ _ _ _ _

/-- The **cocone** of maps from the tensor products of the pieces below and above single cuts. -/
def cutCocone : Cocone (diagram c e s hc he hs) where
  pt := T
  ι :=
    { app := fun x => totalSum c e t x.ofDual.1 x.ofDual.2
      naturality := fun _ y f => (sumGlue_totalSum c e s t hc he ht f.le y.ofDual.2).trans
        (Category.comp_id _).symm }

/-- Maps from the values of two modules on the parts of the unit interval below and above a cut give
a **cocone** on the decompositions of the interval. -/
def decompositionCocone {K : Type w} [CommRing K] {Obj : Type}
    {hom : Obj → Obj → OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ} {A : AInfinityCategory hom}
    {right left : Obj → OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ} (M : A.RightModule right)
    (N : A.LeftModule left) {T : ChainComplex (ModuleCat.{w} K) ℕ}
    (t : ∀ u : Set.Ioo (0 : ℝ) 1 × Obj,
      (right u.2).obj (.mk u.1.2.1) ⊗ (left u.2).obj (.mk u.1.2.2) ⟶ T)
    (ht : ∀ (u v : Set.Ioo (0 : ℝ) 1 × Obj) (h : u.1 < v.1),
      M.act u.2 v.2 u.1.2.1 h ▷ _ ≫ t v = (α_ _ _ _).hom ≫ _ ◁ N.act u.2 v.2 h v.1.2.2 ≫ t u) :
    Cocone (AInfinityCategory.decompositionDiagram M N) :=
  cutCocone _ _ _ t _ _ _ ht

end FurtherProofs.BlobGluing

end
