import Canon.Lemmas.ComplementaryLemmas.InftyCat.RetractSegal
import Canon.Lemmas.HigherCat.Contractible
import Canon.Lemmas.HigherCat.IteratedSpans.Labels

/-!
# The objects of the iterated spans

A grid of iterated spans with no steps and one label is a single space.  So the space of objects of
`HigherCat.spans n S` is the ∞-groupoid of the diagrams of spaces with contractible values at the
objects in `S`, presented by the natural weak equivalences of these diagrams.

## Main definitions

* `HigherCat.IsSpanObject S`: the diagrams of spaces with contractible values at the objects in `S`.
* `HigherCat.spanObjects S`: such a diagram as a grid with no steps and one label.
* `HigherCat.spanObjectsToCore n S`: the map from the nerve of their natural weak equivalences to
  the space of objects.

## Main results

* `HigherCat.isWeakEquivalence_spanObjectsToCore`: this map is a weak equivalence.
-/

open CategoryTheory Simplicial Opposite Limits CartesianMonoidalCategory Supplements
open FurtherProofs.MultifusionClassification (isWeakEquivalence_nerveMap_of_zigzag)

namespace HigherCat

noncomputable section

variable {n : ℕ} {R : Type} [SmallCategory R]

/-! ### Shapes without steps -/

namespace SpanShape

instance (i : Fin n) : Subsingleton (NonemptyInterval (Fin ((zeroIndex n i).len + 1))) :=
  ⟨fun _ _ => NonemptyInterval.ext (Subsingleton.elim (α := Fin 1 × Fin 1) _ _)⟩

/-- Shapes in a grid with no steps agree if their labels do. -/
theorem ext_zeroIndex {m : ℕ} {x y : SpanShape m (zeroIndex n)} (h : x.labels = y.labels) : x = y :=
  SpanShape.ext (funext fun _ => Subsingleton.elim _ _) h

/-- The label `1` is the only one. -/
theorem subset_singleton {k : Fin n → SimplexCategory} (x : SpanShape 1 k) : x.labels ⊆ {1} :=
  fun a ha => by
    fin_cases a
    · exact absurd ha x.zero_notMem
    · rfl

/-- The shape with no steps and one label. -/
def one : SpanShape 1 (zeroIndex n) := ⟨fun _ => NonemptyInterval.pure 0, {1}, by simp⟩

theorem one_le {x : SpanShape 1 (zeroIndex n)} (h : 1 ∈ x.labels) : one ≤ x :=
  ⟨fun _ => (Subsingleton.elim _ _).le, Set.singleton_subset_iff.2 h⟩

end SpanShape

open SpanShape

/-- All maps between contractible spaces are weak equivalences. -/
theorem isWeakEquivalence_of_toUnit {X Y : SSet.{0}} (f : X ⟶ Y) (hX : IsWeakEquivalence (toUnit X))
    (hY : IsWeakEquivalence (toUnit Y)) : IsWeakEquivalence f :=
  .of_comp_right hY (by rwa [toUnit_unique (f ≫ toUnit Y) (toUnit X)])

/-- A diagram of spaces on the shapes with no steps and at most one label is a span family if its
value without labels is contractible. -/
theorem isSpanFamily_of_zeroIndex {F : (SpanShape 1 (zeroIndex n))ᵒᵖ ⥤ SSet.{0}}
    (hF : ∀ x, SSet.KanComplex (F.obj x))
    (h : ∀ x, 1 ∉ x.unop.labels → IsWeakEquivalence (toUnit (F.obj x))) : IsSpanFamily F := by
  have hid {x : SpanShape 1 (zeroIndex n)} (hx : x ≤ x) : F.map (homOfLE hx).op = 𝟙 _ :=
    F.map_id _
  have hw {x y : SpanShape 1 (zeroIndex n)} (hyx : y ≤ x) (hl : y.labels = x.labels) :
      IsWeakEquivalence (F.map (homOfLE hyx).op) := by
    obtain rfl := ext_zeroIndex hl
    exact hid hyx ▸ isWeakEquivalence_id _
  refine ⟨hF, fun {i x y z w} c hy hz hwy hwz => ?_, fun {i x y} hyx _ _ hl => hw hyx hl,
    fun {ι} _ x U hU => ?_⟩
  · obtain rfl := ext_zeroIndex c.labels.1
    obtain rfl := ext_zeroIndex c.labels.2.1
    obtain rfl := ext_zeroIndex c.labels.2.2
    rw [hid]
    exact isHomotopyPullback_id_left _
  · by_cases hx : 1 ∈ x.labels
    · obtain ⟨j, hj, hj'⟩ := hU 1 hx
      refine .of_comp_right (isWeakEquivalence_pi_π j fun i hi => h _ fun h₁ => hi (hj' i h₁.2)) ?_
      rw [Pi.lift_π]
      exact hw _ (Set.inter_eq_left.2 (x.subset_singleton.trans (Set.singleton_subset_iff.2 hj)))
    · exact isWeakEquivalence_of_toUnit _ (h _ hx)
        (isWeakEquivalence_toUnit_pi fun j => h _ fun h₁ => hx h₁.1)

/-! ### A diagram of spaces as a grid -/

/-- The diagram on the shapes with no steps and at most one label whose values at the label are
given: its values without labels are points. -/
def ofLabel (G : R ⥤ SSet.{0}) : (SpanShape 1 (zeroIndex n))ᵒᵖ × R ⥤ SSet.{0} where
  obj a :=
    { obj d := PLift (1 ∈ a.1.unop.labels) → (G.obj a.2).obj d
      map f := ↾fun u h => (G.obj a.2).map f (u h) }
  map f := { app d := ↾fun u h => (G.map f.2).app d (u ⟨(leOfHom f.1.unop).2 h.down⟩) }

namespace ofLabel

/-- The maps of these diagrams. -/
def map {G H : R ⥤ SSet.{0}} (g : G ⟶ H) : ofLabel (n := n) G ⟶ ofLabel H where
  app a :=
    { app d := ↾fun u h => (g.app a.2).app d (u h)
      naturality _ _ f := by
        ext u
        exact funext fun h => NatTrans.naturality_apply (g.app a.2) f (u h) }
  naturality a b f := by
    ext d u
    exact funext fun h => ConcreteCategory.congr_hom (NatTrans.congr_app (g.naturality f.2) d) (u _)

variable {G : R ⥤ SSet.{0}} {a : (SpanShape 1 (zeroIndex n))ᵒᵖ × R}

/-- The value at the label. -/
def iso (h : 1 ∈ a.1.unop.labels) : (ofLabel G).obj a ≅ G.obj a.2 where
  hom := { app d := ↾fun u => u ⟨h⟩ }
  inv := { app d := ↾fun v _ => v }

/-- The value without labels. -/
theorem nonempty_isTerminal (h : 1 ∉ a.1.unop.labels) :
    Nonempty (IsTerminal ((ofLabel G).obj a)) :=
  ⟨IsTerminal.ofUniqueHom
    (fun _ =>
      { app _ := ↾fun _ h' => absurd h'.down h
        naturality _ _ _ := by
          ext
          exact funext fun h' => absurd h'.down h })
    fun _ _ => by
      ext
      exact funext fun h' => absurd h'.down h⟩

theorem isWeakEquivalence_toUnit (h : 1 ∉ a.1.unop.labels) :
    IsWeakEquivalence (toUnit ((ofLabel G).obj a)) := by
  obtain ⟨ht⟩ := nonempty_isTerminal (G := G) h
  have : IsIso (toUnit ((ofLabel G).obj a)) := ⟨ht.from _, ht.hom_ext _ _, toUnit_unique _ _⟩
  exact isWeakEquivalence_of_isIso _

theorem kanComplex (hG : ∀ r, SSet.KanComplex (G.obj r)) : SSet.KanComplex ((ofLabel G).obj a) := by
  by_cases h : 1 ∈ a.1.unop.labels
  · exact ComplementaryLemmas.InftyCat.kanComplex_of_retract (iso h).retract (hG _)
  · exact kanComplex_of_isTerminal (nonempty_isTerminal h).some

end ofLabel

variable (S : Set R)

/-- The diagrams of spaces with contractible values at the objects in `S`. -/
def IsSpanObject : ObjectProperty (R ⥤ SSet.{0}) := fun G =>
  (∀ r, SSet.KanComplex (G.obj r)) ∧ ∀ r ∈ S, IsWeakEquivalence (toUnit (G.obj r))

/-- A diagram of spaces as a grid of iterated spans with no steps and one label. -/
def spanObjects : EquivalenceCategory (IsSpanObject S) ⥤
    EquivalenceCategory (IsSpanDiagram S 1 (zeroIndex n)) where
  obj G := ⟨ofLabel G.diagram, fun _ => isSpanFamily_of_zeroIndex
    (fun _ => ofLabel.kanComplex G.property.1) fun _ h => ofLabel.isWeakEquivalence_toUnit h,
    fun r hr x => by
      by_cases h : 1 ∈ x.unop.labels
      · exact (isWeakEquivalence_toUnit_iff (isWeakEquivalence_of_isIso
          (ofLabel.iso (a := (x, r)) h).hom)).2 (G.property.2 r hr)
      · exact ofLabel.isWeakEquivalence_toUnit h⟩
  map g := ⟨ofLabel.map g.1, fun a => by
    by_cases h : 1 ∈ a.1.unop.labels
    · exact .of_comp_right (g := (ofLabel.iso h).hom) (isWeakEquivalence_of_isIso _)
        ((isWeakEquivalence_of_isIso (ofLabel.iso h).hom).comp (g.2 a.2))
    · exact isWeakEquivalence_of_toUnit _ (ofLabel.isWeakEquivalence_toUnit h)
        (ofLabel.isWeakEquivalence_toUnit h)⟩

/-- The value at the label of a grid of iterated spans with no steps and one label. -/
def spanAtLabel : EquivalenceCategory (IsSpanDiagram S 1 (zeroIndex n)) ⥤
    EquivalenceCategory (IsSpanObject S) :=
  EquivalenceCategory.restrict (Prod.sectR (op one) R) fun _ hF =>
    ⟨fun r => (hF.1 r).kanComplex _, fun r hr => hF.2 r hr _⟩

variable {S}

/-- A grid with no steps and one label maps to the one given by its value at the label. -/
def toOfLabel (F : (SpanShape 1 (zeroIndex n))ᵒᵖ × R ⥤ SSet.{0}) :
    F ⟶ ofLabel (Prod.sectR (op one) R ⋙ F) where
  app a :=
    { app d := ↾fun w h => (F.map (Prod.mkHom (homOfLE (one_le h.down)).op (𝟙 a.2))).app d w
      naturality _ _ f := by
        ext w
        exact funext fun h => NatTrans.naturality_apply (F.map _) f w }
  naturality a b f := by
    ext d w
    refine funext fun h => ?_
    have key : f ≫ Prod.mkHom (homOfLE (one_le h.down)).op (𝟙 b.2) =
        Prod.mkHom (homOfLE (one_le ((leOfHom f.1.unop).2 h.down))).op (𝟙 a.2) ≫
          (Prod.sectR (op one) R).map f.2 :=
      Prod.hom_ext (Subsingleton.elim _ _) ((Category.comp_id _).trans (Category.id_comp _).symm)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      ((F.map_comp _ _).symm.trans ((congrArg F.map key).trans (F.map_comp _ _))) d) w

theorem isWeakEquivalence_toOfLabel {F : (SpanShape 1 (zeroIndex n))ᵒᵖ × R ⥤ SSet.{0}}
    (hF : ∀ r, IsSpanFamily (Prod.sectL _ r ⋙ F)) (a : (SpanShape 1 (zeroIndex n))ᵒᵖ × R) :
    IsWeakEquivalence ((toOfLabel F).app a) := by
  obtain ⟨x, r⟩ := a
  by_cases h : 1 ∈ x.unop.labels
  · obtain rfl : x = op one :=
      congrArg op (ext_zeroIndex (x.unop.subset_singleton.antisymm (one_le h).2))
    have h₁ : IsWeakEquivalence (F.map (𝟙 (op one, r))) := F.map_id _ ▸ isWeakEquivalence_id _
    exact .of_comp_right (g := (ofLabel.iso h).hom) (isWeakEquivalence_of_isIso _) h₁
  · exact isWeakEquivalence_of_toUnit _ ((hF r).isWeakEquivalence_toUnit (x := x.unop)
      (Set.eq_empty_of_forall_notMem fun a ha => h (x.unop.subset_singleton ha ▸ ha)))
        (ofLabel.isWeakEquivalence_toUnit h)

/-- The diagrams of spaces with contractible values at the objects in `S` are the grids of iterated
spans with no steps and one label, up to natural weak equivalence. -/
theorem isWeakEquivalence_nerveMap_spanObjects :
    IsWeakEquivalence (nerveMap (spanObjects (n := n) S)) :=
  isWeakEquivalence_nerveMap_of_zigzag _ (spanAtLabel S)
    (.of_hom
      { app G := ⟨{ app r := (ofLabel.iso (by exact rfl)).hom }, fun _ =>
          isWeakEquivalence_of_isIso (ofLabel.iso (by exact rfl)).hom⟩ })
    (.of_inv
      { app F := ⟨toOfLabel F.diagram, isWeakEquivalence_toOfLabel F.property.1⟩
        naturality F H f := by
          refine Subtype.ext (NatTrans.ext (funext fun a => ?_))
          ext d w
          exact funext fun h => (ConcreteCategory.congr_hom
            (NatTrans.congr_app (f.1.naturality _) d) w).symm })

variable (n S) in
/-- The diagrams of spaces with contractible values at the objects in `S`, as objects of the
iterated spans. -/
def spanObjectsToCore :
    nerve (EquivalenceCategory (IsSpanObject S)) ⟶ ((spans n S).obj (1 : ℕ)).core :=
  nerveMap (spanObjects S) ≫ kanReplacementUnit.app _

/-- **The objects of the iterated spans** are the diagrams of spaces with contractible values at the
objects in `S`. -/
theorem isWeakEquivalence_spanObjectsToCore : IsWeakEquivalence (spanObjectsToCore n S) :=
  isWeakEquivalence_nerveMap_spanObjects.comp (isWeakEquivalence_kanReplacementUnit_app _)

end

end HigherCat
