import Canon.Lemmas.SatakeTheory.IndCompletion.FilteredColimitsNerve
import Canon.Lemmas.SSet.CoconeSpaceMap
import Canon.Lemmas.SSet.NerveOppositeCategory
import Mathlib.CategoryTheory.Limits.Preserves.Opposites

/-!
# Small colimits and limits preserved by the nerve of a functor

A functor between categories preserves small colimits exactly when its nerve does.  The colimit of
a diagram `K ⟶ nerve D` of any shape `K` is the colimit of the functor that the diagram induces on
the homotopy category of `K`, which is as small as `K`.  The statement for limits follows, as the
nerve of the opposite category is the opposite of the nerve.

## Main results

* `Quiver.small_path`: in a small quiver the paths between two vertices form a small set.
* `InfinityCat.essentiallySmall_homotopyCategory`: the homotopy category of a small simplicial set
  is essentially small.
* `InfinityCat.preservesSmallColimits_nerveMap_iff`: the comparison with the preservation of
  colimits in category theory.
* `InfinityCat.preservesSmallColimits_opFunctor_map_nerveMap_iff`: the comparison for limits.
-/

universe w v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

/-- In a quiver with a small set of vertices and small sets of arrows, the paths between two
vertices form a small set. -/
theorem Quiver.small_path {V : Type u} [Quiver.{v} V] [Small.{w} V]
    [∀ a b : V, Small.{w} (a ⟶ b)] (a b : V) : Small.{w} (Quiver.Path a b) := by
  have key : ∀ (n : ℕ) (b : V), Small.{w} {p : Quiver.Path a b // p.length = n} := by
    intro n
    induction n with
    | zero =>
      intro b
      have : Subsingleton {p : Quiver.Path a b // p.length = 0} := by
        constructor
        rintro ⟨p, hp⟩ ⟨q, hq⟩
        obtain rfl := Quiver.Path.eq_of_length_zero p hp
        exact Subtype.ext ((Quiver.Path.eq_nil_of_length_zero p hp).trans
          (Quiver.Path.eq_nil_of_length_zero q hq).symm)
      infer_instance
    | succ n ih =>
      intro b
      have := ih
      refine small_of_surjective (α := Σ c, {p : Quiver.Path a c // p.length = n} × (c ⟶ b))
        (f := fun x => ⟨x.2.1.1.cons x.2.2, congrArg Nat.succ x.2.1.2⟩) ?_
      rintro ⟨p, hp⟩
      cases p with
      | nil => exact absurd hp (Nat.succ_ne_zero n).symm
      | cons q e => exact ⟨⟨_, ⟨q, Nat.succ_injective hp⟩, e⟩, rfl⟩
  have := fun n => key n b
  exact small_of_surjective (α := Σ n, {p : Quiver.Path a b // p.length = n})
    (f := fun x => x.2.1) fun p => ⟨⟨p.length, p, rfl⟩, rfl⟩

namespace InfinityCat

/-- The homotopy category of a small simplicial set is essentially small. -/
theorem essentiallySmall_homotopyCategory (K : SSet.{u}) [Small.{w} (K _⦋0⦌)]
    [Small.{w} (K _⦋1⦌)] : EssentiallySmall.{w} ((truncation 2).obj K).HomotopyCategory := by
  have : Small.{w} ((truncation 2).obj K).HomotopyCategory :=
    small_of_surjective (α := K _⦋0⦌) (f := fun x : K _⦋0⦌ => Truncated.HomotopyCategory.mk x)
      Truncated.HomotopyCategory.mk_surjective
  have : LocallySmall.{w} ((truncation 2).obj K).HomotopyCategory := by
    constructor
    intro X Y
    obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
    obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective Y
    let V := OneTruncation₂ ((truncation 2).obj K)
    have : Small.{w} V := inferInstanceAs (Small.{w} (K _⦋0⦌))
    have (a b : V) : Small.{w} (a ⟶ b) :=
      small_of_injective (β := K _⦋1⦌) (f := fun e : a ⟶ b => e.edge) fun _ _ h =>
        OneTruncation₂.hom_ext h
    have := Quiver.small_path.{w} (V := V) x y
    exact small_of_surjective (α := Quiver.Path (V := V) x y)
      (f := fun e => (Truncated.HomotopyCategory.quotientFunctor _).map
        ((Cat.FreeRefl.quotientFunctor V).map e))
      (((Truncated.HomotopyCategory.quotientFunctor _).map_surjective).comp
        ((Cat.FreeRefl.quotientFunctor V).map_surjective))
  exact essentiallySmall_of_small_of_locallySmall _

variable {D D' : Type (max u v)} [Category.{v} D] [Category.{v} D']

open SatakeTheory.IndCompletion in
/-- The nerve of a functor that preserves small colimits preserves them. -/
theorem preservesSmallColimits_nerveMap (F : D ⥤ D') [PreservesColimitsOfSize.{w, w} F] :
    PreservesSmallColimits.{w} (nerveMap F) := by
  intro K hK p c hcol
  have : EssentiallySmall.{w} ((truncation 2).obj K).HomotopyCategory :=
    essentiallySmall_homotopyCategory K
  have : Limits.PreservesColimitsOfShape ((truncation 2).obj K).HomotopyCategory F :=
    preservesColimitsOfShape_of_equiv (equivSmallModel.{w} _).symm F
  rw [mapsToColimit_iff, isColimitCocone_nerve_iff_infinityCat, coconeCylinder_coconeSpaceMap,
    coconeApex_coconeSpaceMap]
  refine (preservesColimitsOfShape_nerveMap_of_legs (K := K) F ?_ :
    PreservesColimitsOfShape K (nerveMap F)) _ _ ((isColimitCocone_nerve_iff_infinityCat c).1 hcol)
  intro q a α hα hu
  obtain ⟨h⟩ := (nonempty_isColimit_familyCocone_iff q α hα).2 hu
  intro b β hβ
  obtain ⟨f, hf, hf'⟩ := (isColimitOfPreserves F h).existsUnique
    { pt := b
      ι := Truncated.HomotopyCategory.mkNatTrans (fun k => β k) fun _ y e =>
        ((congrArg (fun g => F.map g ≫ β y) (homotopyFunctor_map q (Edge.ofTruncated e))).trans
          (hβ (Edge.ofTruncated e))).trans (Category.comp_id _).symm }
  refine ⟨f, fun k => hf (Truncated.HomotopyCategory.mk k), fun g hg => hf' g fun X => ?_⟩
  obtain ⟨k, rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
  exact hg k

/-- A functor whose nerve preserves small colimits preserves the colimits indexed by small
categories. -/
theorem preservesColimitsOfShape_of_nerveMap {F : D ⥤ D'}
    (h : PreservesSmallColimits.{w} (nerveMap F)) (J : Type (max u v)) [Category.{v} J]
    [Small.{w} J] [LocallySmall.{w} J] : Limits.PreservesColimitsOfShape J F := by
  rw [← preservesColimitsOfShape_nerve_nerveMap_iff]
  intro q x hq
  obtain ⟨c, hc, rfl⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ q) q x rfl hq.1
  have h1 := (mapsToColimit_iff (nerveMap F) c).1 (h _ (fun n =>
    small_nerve_obj_of_locallySmall _ n) _ c ((isColimitCocone_nerve_iff_infinityCat c).2
      (by rwa [hc])))
  rwa [isColimitCocone_nerve_iff_infinityCat, coconeCylinder_coconeSpaceMap,
    coconeApex_coconeSpaceMap, hc] at h1

attribute [local instance] uliftCategory in
/-- **A functor between categories preserves small colimits exactly when its nerve does.** -/
theorem preservesSmallColimits_nerveMap_iff (F : D ⥤ D') :
    PreservesSmallColimits.{v} (nerveMap F) ↔ PreservesColimits F :=
  ⟨fun h => ⟨fun {J} _ => by
    have := preservesColimitsOfShape_of_nerveMap h (ULift.{u} J)
    exact preservesColimitsOfShape_of_equiv ULift.equivalence.symm F⟩,
    fun _ => preservesSmallColimits_nerveMap F⟩

/-- **A functor between categories preserves small limits exactly when the opposite of its nerve
preserves small colimits.** -/
theorem preservesSmallColimits_opFunctor_map_nerveMap_iff (F : D ⥤ D') :
    PreservesSmallColimits.{v} (opFunctor.map (nerveMap F)) ↔ PreservesLimits F := by
  have hF : nerveMap F.op ≫ (nerveOppositeIso D').hom =
      (nerveOppositeIso D).hom ≫ opFunctor.map (nerveMap F) := rfl
  refine Iff.trans ⟨fun h K hK p c hc => ?_, fun h K hK p c hc => ?_⟩
    ((preservesSmallColimits_nerveMap_iff F.op).trans
      ⟨fun _ => preservesLimits_of_op F, fun _ => preservesColimits_op F⟩)
  · rw [← (Iso.comp_inv_eq _).2 hF.symm]
    exact ((mapsToColimit_of_isIso _ hc).comp (h K hK _)).comp fun _ => mapsToColimit_of_isIso _
  · rw [← (Iso.inv_comp_eq _).2 hF]
    exact (mapsToColimit_of_isIso _ hc).comp fun _ hc' =>
      (h K hK _ _ hc').comp fun _ => mapsToColimit_of_isIso _

end InfinityCat
