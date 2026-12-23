import Canon.InfinityCat.SiftedColimitPreservation
import Canon.Lemmas.FurtherNotions.InfinityTests.FiniteCoproducts
import Canon.Lemmas.FurtherNotions.InfinityTests.SimplicialShape
import Canon.Lemmas.SatakeTheory.IndCompletion.CompactExamples
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

/-!
# Maps out of a finite group preserve filtered colimits and not geometric realisations

A functor that preserves sifted colimits preserves the colimits of simplicial objects.  A group is
the colimit of the simplicial group of tuples in a group over it with one image, so if maps out of
a group preserve such colimits then every surjection onto the group has a section.  Maps out of a
finite group preserve filtered colimits, but a finite group with a section to a free one is
trivial.

* `InfinityCat.PreservesSiftedColimits.preservesColimitsOfShape_deltaN`
* `InfinityCat.GroupTuples.exists_section_of_preservesColimitsOfShape`
* `InfinityCat.preservesFilteredColimits_and_not_preservesSiftedColimits`
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits

namespace InfinityCat

/-- A functor of categories that preserves sifted colimits preserves the colimits of simplicial
objects. -/
theorem PreservesSiftedColimits.preservesColimitsOfShape_deltaN {D D' : Type (u + 1)}
    [Category.{0} D] [Category.{0} D'] {G : D ⥤ D'}
    (hG : PreservesSiftedColimits.{u} (nerveMap G)) :
    Limits.PreservesColimitsOfShape (DeltaN.{u + 1} 1)ᵒᵖ G :=
  (preservesColimitsOfShape_nerve_nerveMap_iff G).1
    ((forall_mapsToColimit_nerve_iff_preservesColimitsOfShape.{0, u + 1} (nerveMap G)).1
      (hG (NDelta.{u + 1} 1) small_nDelta_one isSifted_nDelta_one))

namespace GroupTuples

variable {A G : Type} [Group A] [Group G] (q : A →* G)

/-- The tuples of elements of `A` with one image in `G`. -/
def tuples (n : SimplexCategory) : Subgroup (Fin (n.len + 1) → A) where
  carrier := {a | ∀ i j, q (a i) = q (a j)}
  mul_mem' ha hb i j := by simp only [Pi.mul_apply, map_mul, ha i j, hb i j]
  one_mem' i j := rfl
  inv_mem' ha i j := by simp only [Pi.inv_apply, map_inv, ha i j]

/-- The simplicial group of the tuples of elements of `A` with one image in `G`. -/
def simplicialGroup : (DeltaN.{1} 1)ᵒᵖ ⥤ GrpCat.{0} where
  obj X := GrpCat.of (tuples q (X.unop.shape 0))
  map {X Y} f := GrpCat.ofHom
    { toFun := fun a => ⟨fun i => a.1 ((f.unop 0).toOrderHom i), fun i j => a.2 _ _⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }

/-- The cocone on the simplicial group of tuples whose legs take the common image. -/
def cocone : Cocone (simplicialGroup q) where
  pt := GrpCat.of G
  ι :=
    { app := fun X => GrpCat.ofHom
        { toFun := fun a => q (a.1 0)
          map_one' := map_one q
          map_mul' := fun _ _ => map_mul q _ _ }
      naturality := fun X Y f => by
        ext a
        exact a.2 _ _ }

/-- The object `[n]`. -/
abbrev simplexObject (n : ℕ) : (DeltaN.{1} 1)ᵒᵖ := op (DeltaN.of fun _ => ⦋n⦌)

/-- The tuples with one entry. -/
def singleTuple : A →* (simplicialGroup q).obj (simplexObject 0) where
  toFun a := ⟨fun _ => a, fun _ _ => rfl⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- A cocone on the simplicial group of tuples takes one value on elements with one image. -/
theorem ι_singleTuple_eq (s : Cocone (simplicialGroup q)) {a b : A} (h : q a = q b) :
    (s.ι.app (simplexObject 0)).hom (singleTuple q a) =
      (s.ι.app (simplexObject 0)).hom (singleTuple q b) := by
  have hab (i : Fin 2) : q (![a, b] i) = q a := by
    fin_cases i
    exacts [rfl, h.symm]
  let ab : (simplicialGroup q).obj (simplexObject 1) :=
    ⟨![a, b], fun i j => (hab i).trans (hab j).symm⟩
  let d (i : Fin 2) : simplexObject 1 ⟶ simplexObject 0 :=
    Quiver.Hom.op fun _ => SimplexCategory.δ i
  have h0 : (simplicialGroup q).map (d 0) ab = singleTuple q b := Subtype.ext (funext fun i => by
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    rfl)
  have h1 : (simplicialGroup q).map (d 1) ab = singleTuple q a := Subtype.ext (funext fun i => by
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    rfl)
  have e0 := ConcreteCategory.congr_hom (s.w (d 0)) ab
  have e1 := ConcreteCategory.congr_hom (s.w (d 1)) ab
  rw [ConcreteCategory.comp_apply, h0] at e0
  rw [ConcreteCategory.comp_apply, h1] at e1
  exact e1.trans e0.symm

/-- If `q` is surjective, `G` is the colimit of the simplicial group of tuples. -/
theorem nonempty_isColimit_cocone (hq : Function.Surjective q) :
    Nonempty (IsColimit (cocone q)) := by
  let f (s : Cocone (simplicialGroup q)) : A →* s.pt :=
    (s.ι.app (simplexObject 0)).hom.comp (singleTuple q)
  let l (s : Cocone (simplicialGroup q)) : G →* s.pt := q.liftOfSurjective hq ⟨f s, fun a ha => by
    have h := ι_singleTuple_eq q s (a := a) (b := 1) (by rw [map_one]; exact ha)
    exact h.trans (map_one (f s))⟩
  have hl (s) (a : A) : l s (q a) = f s a := q.liftOfRightInverse_comp_apply _ _ _ a
  refine ⟨{ desc := fun s => GrpCat.ofHom (l s), fac := fun s X => ?_, uniq := fun s m hm => ?_ }⟩
  · ext a
    let v : X ⟶ simplexObject 0 :=
      Quiver.Hom.op fun i => SimplexCategory.const ⦋0⦌ (X.unop.shape i) 0
    have hv : (simplicialGroup q).map v a = singleTuple q (a.1 0) :=
      Subtype.ext (funext fun _ => rfl)
    have e := ConcreteCategory.congr_hom (s.w v) a
    rw [ConcreteCategory.comp_apply, hv] at e
    exact (hl s (a.1 0)).trans e
  · ext g
    obtain ⟨a, rfl⟩ := hq g
    exact (ConcreteCategory.congr_hom (hm (simplexObject 0)) (singleTuple q a)).trans
      (hl s a).symm

/-- If the maps out of `G` preserve the colimits of simplicial objects, every surjection onto `G`
has a section. -/
theorem exists_section_of_preservesColimitsOfShape (hq : Function.Surjective q)
    [Limits.PreservesColimitsOfShape (DeltaN.{1} 1)ᵒᵖ (coyoneda.obj (op (GrpCat.of G)))] :
    ∃ s : G →* A, ∀ g, q (s g) = g := by
  obtain ⟨hc⟩ := nonempty_isColimit_cocone q hq
  obtain ⟨X, s, hs⟩ := Types.jointly_surjective _
    (isColimitOfPreserves (coyoneda.obj (op (GrpCat.of G))) hc) (𝟙 (GrpCat.of G))
  let s' : GrpCat.of G ⟶ (simplicialGroup q).obj X := s
  have hs' : s' ≫ (cocone q).ι.app X = 𝟙 (GrpCat.of G) := hs
  exact ⟨((Pi.evalMonoidHom (fun _ => A) 0).comp (Subgroup.subtype _)).comp s'.hom,
    fun g => ConcreteCategory.congr_hom hs' g⟩

end GroupTuples

/-- **Maps out of a nontrivial finite group** preserve filtered colimits, but not all sifted ones:
they do not preserve geometric realisations. -/
theorem preservesFilteredColimits_and_not_preservesSiftedColimits (G : Type) [Group G] [Finite G]
    [Nontrivial G] :
    PreservesFilteredColimits.{0} (nerveMap (coyoneda.obj (op (GrpCat.of G)))) ∧
      ¬ PreservesSiftedColimits.{0} (nerveMap (coyoneda.obj (op (GrpCat.of G)))) := by
  refine ⟨(SatakeTheory.IndCompletion.preservesFilteredColimits_nerveMap_coyoneda_grpCat_iff
    (GrpCat.of G)).2 (inferInstanceAs (Group.IsFinitelyPresented G)), fun h => ?_⟩
  have := h.preservesColimitsOfShape_deltaN
  obtain ⟨s, hs⟩ := GroupTuples.exists_section_of_preservesColimitsOfShape
    (FreeGroup.lift (id : G → G)) fun g => ⟨FreeGroup.of g, FreeGroup.lift_apply_of⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have h1 : s g = 1 := (pow_eq_one_iff_left (orderOf_pos g).ne').1 (by
    rw [← map_pow, pow_orderOf_eq_one, map_one])
  exact hg ((hs g).symm.trans (by rw [h1, map_one]))

end InfinityCat
