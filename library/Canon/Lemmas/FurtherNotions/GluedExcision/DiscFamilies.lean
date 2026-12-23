import Canon.FactorizationHomology.IntervalOperad
import Canon.Lemmas.InfinityCat.OperadicNerveSingle

/-!
# Families of objects over the disc-like subsets of an interval

Let `C` be a topological category with underlying sets and maps `U`.  A functor from the
disc-like open subsets of `J` to `C` that sends inclusions to injective maps, and the inclusions
of disjoint subsets to maps with disjoint images, extends to the finite families of such subsets.

## Main definitions

* `FurtherNotions.GluedExcision.KeepsDisjoint U G`: the condition on the functor `G`.
* `FurtherNotions.GluedExcision.onFamilies G hG`: the functor on finite families.

## Main results

* `FurtherNotions.GluedExcision.onFamilies_comp_indexFunctor`: it keeps the index sets.
-/

universe u

open CategoryTheory Set InfinityCat FactorizationHomology

noncomputable section

namespace FurtherNotions.GluedExcision

open IntervalOp (Disc)
open OperadicNerve.Fam (Component compComponent)

variable {C : Type (u + 1)} [Category.{u} C] {J : Set ℝ}

/-- The functor `G` on the disc-like open subsets of `J` sends inclusions to injective maps, and
the inclusions of two disjoint subsets in a third one to maps with disjoint images. -/
structure KeepsDisjoint (U : C ⥤ Type u) (G : Disc.{u} J ⥤ C) : Prop where
  injective : ∀ {A B : Disc.{u} J} (a : A ⟶ B), Function.Injective (U.map (G.map a))
  disjoint : ∀ {A A' B : Disc.{u} J} (a : A ⟶ B) (a' : A' ⟶ B),
    Disjoint A.down.1 A'.down.1 → Disjoint (range (U.map (G.map a))) (range (U.map (G.map a')))

/-- A member of a family of disc-like open subsets. -/
def member (X : IntervalOp.Fam.{u} J) (i : Fin X.card) : Disc.{u} J :=
  ⟨X.down.2 i⟩

/-- The inclusion of a member of a family in the member that it is sent to. -/
def memberIncl {X Y : IntervalOp.Fam.{u} J} (f : X ⟶ Y) {i : Fin X.card} {j : Fin Y.card}
    (h : f.down.1 i = some j) : member X i ⟶ member Y j :=
  ⟨⟨f.down.2.2 i j h⟩⟩

variable [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {U : C ⥤ Type u}
  {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2} (G : Disc.{u} J ⥤ C)

variable (U hC) in
/-- The family of the values of `G` on the members of a family. -/
abbrev onMembers (X : IntervalOp.Fam.{u} J) : OperadicNerve.Fam U hC :=
  ⟨X.card, fun i => G.obj (member X i)⟩

/-- What a morphism of families does with the value of `G` on a member: it is discarded with the
member, or sent along the inclusion of the member. -/
def onComponent {X Y : IntervalOp.Fam.{u} J} (f : X ⟶ Y) (i : Fin X.card) :
    Component (onMembers U hC G X) (onMembers U hC G Y) i :=
  (f.down.1 i).pelim (Sum.inl PUnit.unit) fun j h => Sum.inr ⟨j, G.map (memberIncl f h)⟩

theorem onComponent_of_eq_none {X Y : IntervalOp.Fam.{u} J} (f : X ⟶ Y) {i : Fin X.card}
    (h : f.down.1 i = none) :
    onComponent (U := U) (hC := hC) G f i = Sum.inl PUnit.unit := by
  have key : ∀ (o : Option (Fin Y.card)) (F : ∀ j, o = some j →
      Component (onMembers U hC G X) (onMembers U hC G Y) i),
      o = none → o.pelim (Sum.inl PUnit.unit) F = Sum.inl PUnit.unit := by
    rintro o F rfl
    rfl
  exact key _ _ h

theorem onComponent_of_eq_some {X Y : IntervalOp.Fam.{u} J} (f : X ⟶ Y) {i : Fin X.card}
    {j : Fin Y.card} (h : f.down.1 i = some j) :
    onComponent (U := U) (hC := hC) G f i = Sum.inr ⟨j, G.map (memberIncl f h)⟩ := by
  have key : ∀ (o : Option (Fin Y.card)) (F : ∀ j, o = some j →
      Component (onMembers U hC G X) (onMembers U hC G Y) i) (h : o = some j),
      o.pelim (Sum.inl PUnit.unit) F = F j h := by
    rintro o F rfl
    rfl
  exact key _ _ h

theorem onComponent_eq_inr_iff {X Y : IntervalOp.Fam.{u} J} (f : X ⟶ Y) {i : Fin X.card}
    {j : Fin Y.card} (g : (onMembers U hC G X).2 i ⟶ (onMembers U hC G Y).2 j) :
    onComponent (U := U) (hC := hC) G f i = Sum.inr ⟨j, g⟩ ↔
      ∃ h : f.down.1 i = some j, g = G.map (memberIncl f h) := by
  constructor
  · intro hg
    by_cases hi : f.down.1 i = none
    · exact absurd ((onComponent_of_eq_none G f hi).symm.trans hg) (by simp)
    · obtain ⟨j', hj'⟩ := Option.ne_none_iff_exists'.1 hi
      obtain ⟨rfl, h⟩ := Sigma.mk.inj
        (Sum.inr.inj ((onComponent_of_eq_some G f hj').symm.trans hg))
      exact ⟨hj', (eq_of_heq h).symm⟩
  · rintro ⟨h, rfl⟩
    exact onComponent_of_eq_some G f h

variable {G} (hG : KeepsDisjoint U G)

include hG in
theorem isHom_onComponent {X Y : IntervalOp.Fam.{u} J} (f : X ⟶ Y) :
    OperadicNerve.Fam.IsHom (X := onMembers U hC G X) (Y := onMembers U hC G Y)
      (onComponent G f) := by
  refine ⟨fun i j g hg => ?_, fun i i' j g g' hii' hg hg' => ?_⟩
  · obtain ⟨h, rfl⟩ := (onComponent_eq_inr_iff G f g).1 hg
    exact hG.injective _
  · obtain ⟨h, rfl⟩ := (onComponent_eq_inr_iff G f g).1 hg
    obtain ⟨h', rfl⟩ := (onComponent_eq_inr_iff G f g').1 hg'
    exact hG.disjoint _ _ (f.down.2.1 i i' j h h' hii')

/-- The extension to finite families of a functor on the disc-like open subsets of `J`: it sends a
family to the family of the values on its members, and a morphism, which discards some members and
includes the others in members of the target, to the morphism that does so with the values. -/
def onFamilies : IntervalOp.Fam.{u} J ⥤ OperadicNerve.Fam U hC where
  obj := onMembers U hC G
  map f := ⟨onComponent G f, isHom_onComponent hG f⟩
  map_id X := Subtype.ext <| funext fun i =>
    (onComponent_of_eq_some G (𝟙 X) (j := i) rfl).trans
      (congrArg (fun g => Sum.inr (Sigma.mk i g)) (G.map_id _))
  map_comp {X Y Z} f g := Subtype.ext <| funext fun i => by
    change onComponent G (f ≫ g) i = compComponent (onComponent G f i) (onComponent G g)
    rcases hi : f.down.1 i with _ | j
    · rw [onComponent_of_eq_none G f hi, onComponent_of_eq_none G (f ≫ g)
        (show (f.down.1 i).bind g.down.1 = none by rw [hi]; rfl)]
      rfl
    rw [onComponent_of_eq_some G f hi]
    rcases hj : g.down.1 j with _ | m
    · rw [onComponent_of_eq_none G (f ≫ g)
        (show (f.down.1 i).bind g.down.1 = none by rw [hi]; exact hj)]
      simp [compComponent, onComponent_of_eq_none G g hj]
    · rw [onComponent_of_eq_some G (f ≫ g) (j := m)
        (show (f.down.1 i).bind g.down.1 = some m by rw [hi]; exact hj)]
      simp only [compComponent, Sum.elim_inr, onComponent_of_eq_some G g hj, Sum.map_inr,
        Sigma.map, id_eq, ← G.map_comp]
      rfl

/-- The extension to families keeps the maps of index sets. -/
theorem index_onFamilies {X Y : IntervalOp.Fam.{u} J} (f : X ⟶ Y) :
    OperadicNerve.Fam.Hom.index ((onFamilies (hC := hC) hG).map f) = f.down.1 := by
  funext i
  change Sum.elim _ _ (onComponent G f i) = _
  rcases hi : f.down.1 i with _ | j
  · rw [onComponent_of_eq_none G f hi]
    rfl
  · rw [onComponent_of_eq_some G f hi]
    rfl

/-- The extension to families keeps the index sets. -/
theorem onFamilies_comp_indexFunctor :
    onFamilies (hC := hC) hG ⋙ OperadicNerve.Fam.indexFunctor U hC = IntervalOp.Fam.index.{u} J :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ f => heq_of_eq (index_onFamilies hG f)

end FurtherNotions.GluedExcision
