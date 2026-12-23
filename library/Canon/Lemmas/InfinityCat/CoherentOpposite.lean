import Canon.Lemmas.InfinityCat.CoherentRelative
import Mathlib.CategoryTheory.Enriched.Opposite
import Mathlib.Order.Basic

/-!
# Coherent diagrams in the opposite simplicial category

Reversing the order of a linear order `J` turns coherent diagrams and partial diagrams in a
simplicial category `C` indexed by `J` into those in the opposite simplicial category indexed by
the opposite order.

## Main definitions

* `CoherentNerve.Chains.rev`, `CoherentNerve.Chains.unrev`: reversal of chains of paths.
* `CoherentNerve.HornDiagram.opposite`, `CoherentNerve.Diagram.opposite`,
  `CoherentNerve.Diagram.unopposite`: reversal of diagrams.
* `CoherentNerve.oppositeFunctor G`: a simplicial functor between the opposite categories.
-/

universe w v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite EnrichedCategory
  OrderDual

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- A composite in the opposite simplicial category is the reversed composite. -/
theorem sComp_op {X Y Z : C} {d : SimplexCategoryᵒᵖ} (x : (sHom Y Z).obj d)
    (y : (sHom X Y).obj d) :
    sComp (C := Cᵒᵖ) (X := op Z) (Y := op Y) (Z := op X) x y = sComp y x :=
  rfl

/-- The constant simplex at an opposite morphism is the constant simplex at the morphism. -/
theorem constSimplex_op {X Y : C} (f : X ⟶ Y) (d : SimplexCategoryᵒᵖ) :
    constSimplex f.op d = constSimplex f d :=
  rfl

/-- The simplicial functor between the opposite categories. -/
noncomputable def oppositeFunctor {D : Type w} [Category.{v} D] [SimplicialCategory D]
    (G : EnrichedFunctor SSet.{v} C D) : EnrichedFunctor SSet.{v} Cᵒᵖ Dᵒᵖ where
  obj X := op (G.obj X.unop)
  map X Y := G.map Y.unop X.unop
  map_id X := G.map_id X.unop
  map_comp X Y Z := by
    ext d ⟨a, b⟩
    exact congrArg (fun φ : (sHom Z.unop Y.unop ⊗ sHom Y.unop X.unop : SSet.{v}) ⟶
        sHom (G.obj Z.unop) (G.obj X.unop) => φ.app d
          (show (sHom Z.unop Y.unop ⊗ sHom Y.unop X.unop : SSet.{v}).obj d from (b, a)))
      (G.map_comp Z.unop Y.unop X.unop)

variable {J : Type v} [LinearOrder J]

namespace Chains

/-- A path from `a` to `b`, read in the opposite order. -/
def revPathFunctor (a b : J) :
    (SimplicialThickening.mk a ⟶ SimplicialThickening.mk b) ⥤
      (SimplicialThickening.mk (toDual b) ⟶ SimplicialThickening.mk (toDual a)) where
  obj I :=
    { I := ofDual ⁻¹' I.I
      left := I.right
      right := I.left
      left_le := fun k hk => I.le_right _ hk
      le_right := fun k hk => I.left_le _ hk }
  map f := ⟨⟨⟨fun _ hx => f.1.1.1 hx⟩⟩⟩

/-- A path of the opposite order from `a` to `b`, read in the order itself. -/
def unrevPathFunctor (a b : Jᵒᵈ) :
    (SimplicialThickening.mk a ⟶ SimplicialThickening.mk b) ⥤
      (SimplicialThickening.mk (ofDual b) ⟶ SimplicialThickening.mk (ofDual a)) where
  obj I :=
    { I := toDual ⁻¹' I.I
      left := I.right
      right := I.left
      left_le := fun k hk => I.le_right _ hk
      le_right := fun k hk => I.left_le _ hk }
  map f := ⟨⟨⟨fun _ hx => f.1.1.1 hx⟩⟩⟩

/-- A chain of paths, read in the opposite order. -/
def rev {a b : J} {d : SimplexCategoryᵒᵖ} (s : (Chains a b).obj d) :
    (Chains (toDual b) (toDual a)).obj d :=
  s ⋙ revPathFunctor a b

/-- A chain of paths of the opposite order, read in the order itself. -/
def unrev {a b : Jᵒᵈ} {d : SimplexCategoryᵒᵖ} (s : (Chains a b).obj d) :
    (Chains (ofDual b) (ofDual a)).obj d :=
  s ⋙ unrevPathFunctor a b

/-- Reading a reversed chain in the order itself gives the chain back. -/
theorem unrev_rev {a b : J} {d : SimplexCategoryᵒᵖ} (s : (Chains a b).obj d) :
    unrev (rev s) = s :=
  ext fun _ => rfl

/-- The reversal of a composite is the composite of the reversals. -/
theorem rev_comp {a c b : J} {d : SimplexCategoryᵒᵖ} (s : (Chains a c).obj d)
    (t : (Chains c b).obj d) : rev (comp s t) = comp (rev t) (rev s) :=
  ext fun _ => Set.union_comm _ _

/-- The reading of a composite in the order itself is the composite of the readings. -/
theorem unrev_comp {a c b : Jᵒᵈ} {d : SimplexCategoryᵒᵖ} (s : (Chains a c).obj d)
    (t : (Chains c b).obj d) : unrev (comp s t) = comp (unrev t) (unrev s) :=
  ext fun _ => Set.union_comm _ _

/-- The reversal of an identity chain is the identity chain. -/
theorem rev_id (a : J) (d : SimplexCategoryᵒᵖ) : rev (id a d) = id (toDual a) d :=
  ext fun _ => rfl

/-- The reading of an identity chain in the order itself is the identity chain. -/
theorem unrev_id (a : Jᵒᵈ) (d : SimplexCategoryᵒᵖ) : unrev (id a d) = id (ofDual a) d :=
  ext fun _ => rfl

/-- The reversal of a path without intermediate vertex is one. -/
theorem rev_edge {a b : J} (h : a ≤ b) (d : SimplexCategoryᵒᵖ) :
    rev (edge a b h d) = edge (toDual b) (toDual a) h d :=
  ext fun _ => Set.pair_comm _ _

/-- The reading of a path without intermediate vertex is one. -/
theorem unrev_edge {a b : Jᵒᵈ} (h : a ≤ b) (d : SimplexCategoryᵒᵖ) :
    unrev (edge a b h d) = edge (ofDual b) (ofDual a) h d :=
  ext fun _ => Set.pair_comm _ _

end Chains

/-- A partial diagram, read as a partial diagram in the opposite category on the opposite
order. -/
noncomputable def HornDiagram.opposite {w : J} {obj : J → C} (P : HornDiagram w obj) :
    HornDiagram (C := Cᵒᵖ) (toDual w) (fun a : Jᵒᵈ => op (obj (ofDual a))) where
  app a b d s c hc h := P.app (ofDual b) (ofDual a) d (Chains.unrev s) (ofDual c) hc h
  app_congr _ _ _ _ _ _ hc hc' h h' := P.app_congr _ _ _ _ _ _ hc hc' h h'
  app_map _ _ _ _ θ s c hc h := P.app_map _ _ θ (Chains.unrev s) _ hc h
  app_id a d c hc h := by
    refine (P.app_congr' (Chains.unrev_id a d) _ _ hc hc _ ?_).trans (P.app_id _ _ _ hc ?_)
    all_goals rwa [← Chains.unrev_id]
  app_comp _ _ _ _ s t c hc hs ht hst := by
    refine (P.app_congr' (Chains.unrev_comp s t) _ _ hc hc _ ?_).trans
      (P.app_comp _ _ _ _ (Chains.unrev t) (Chains.unrev s) _ hc ht hs ?_)
    all_goals rwa [← Chains.unrev_comp]

/-- A coherent diagram, read as one in the opposite category on the opposite order. -/
noncomputable def Diagram.opposite {obj : J → C} (T : Diagram obj) :
    Diagram (C := Cᵒᵖ) (fun a : Jᵒᵈ => op (obj (ofDual a))) where
  app a b d s := T.app (ofDual b) (ofDual a) d (Chains.unrev s)
  app_map _ _ _ _ θ s := T.app_map _ _ θ (Chains.unrev s)
  app_id a d := (congrArg (T.app _ _ d) (Chains.unrev_id a d)).trans (T.app_id _ d)
  app_comp _ _ _ d s t := (congrArg (T.app _ _ d) (Chains.unrev_comp s t)).trans
    (T.app_comp _ _ _ d (Chains.unrev t) (Chains.unrev s))

/-- A coherent diagram in the opposite category on the opposite order, read as one in the
category itself. -/
noncomputable def Diagram.unopposite {obj : J → C}
    (F : Diagram (C := Cᵒᵖ) (fun a : Jᵒᵈ => op (obj (ofDual a)))) : Diagram obj where
  app a b d s := F.app (toDual b) (toDual a) d (Chains.rev s)
  app_map _ _ _ _ θ s := F.app_map _ _ θ (Chains.rev s)
  app_id a d := (congrArg (F.app _ _ d) (Chains.rev_id a d)).trans (F.app_id _ d)
  app_comp _ _ _ d s t := (congrArg (F.app _ _ d) (Chains.rev_comp s t)).trans
    (F.app_comp _ _ _ d (Chains.rev t) (Chains.rev s))

/-- The diagram read back from an extension of the reversed partial diagram extends the partial
diagram. -/
theorem Diagram.Extends.unopposite {w : J} {obj : J → C} {P : HornDiagram w obj}
    {F : Diagram (C := Cᵒᵖ) (fun a : Jᵒᵈ => op (obj (ofDual a)))}
    (hF : F.Extends P.opposite) : F.unopposite.Extends P := fun a b d s c hc h =>
  (hF (toDual b) (toDual a) d (Chains.rev s) (toDual c) hc h).trans
    (P.app_congr' (Chains.unrev_rev s) _ _ hc hc _ _)

end CoherentNerve
