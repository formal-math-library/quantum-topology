import Canon.Lemmas.InfinityCat.FlagFamiliesMonoidal
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.NerveColimit

/-!
# Colimits of simplicial objects of flagged sets

A diagram of flagged sets with an object `j₀` that receives a morphism from every object has a
colimit: the type of the points at `j₀` on which all morphisms act alike, with the flag of `j₀`.
So the underlying infinity-category of the flagged sets with one tensor product has the
colimits of all simplicial objects.

## Main results

* `InfinityCat.FlagType.hasColimitsOfShape_of_forall_hom`: these colimits of diagrams.
* `InfinityCat.FlagFam.hasColimitsOfShape_deltaUnderlying`: the colimits of simplicial objects.
-/

open CategoryTheory SSet Simplicial Opposite Limits

namespace InfinityCat

namespace FlagType

variable {J : Type 1} [Category.{0} J] (F : J ⥤ FlagType) {j₀ : J}

/-- The action of a morphism to `j₀` on a point at `j₀`. -/
def act {j : J} (f : j ⟶ j₀) :
    Squash (F.obj j₀).flag (F.obj j₀).mem → Squash (F.obj j₀).flag (F.obj j).mem :=
  Squash.bind (fun h => h) (F.map f).map

/-- The action of a composite is the composite of the actions. -/
theorem act_comp {j j' : J} (f : j ⟶ j') (g : j' ⟶ j₀) (x : Squash (F.obj j₀).flag (F.obj j₀).mem) :
    Squash.bind (fun h => h)
      (fun b => Squash.cast (F.map g).flag_iff.2 ((F.map f).map b)) (act F g x) =
        act F (f ≫ g) x := by
  induction x using Quot.ind with
  | mk a =>
    change _ = (F.map (f ≫ g)).map a
    rw [F.map_comp]
    rfl

variable (hj₀ : ∀ j, j ⟶ j₀)

/-- The type of the points at `j₀` on which all morphisms from one object act alike, with the
flag of `j₀`. -/
def limitObj (j₀ : J) : FlagType :=
  ⟨(F.obj j₀).flag, {x : Squash (F.obj j₀).flag (F.obj j₀).mem //
    ∀ ⦃j : J⦄ (f g : j ⟶ j₀), act F f x = act F g x}⟩

/-- The cocone of a diagram on the points on which all morphisms act alike. -/
def limitCocone : Cocone F where
  pt := limitObj F j₀
  ι :=
    { app := fun j =>
        show F.obj j ⟶ limitObj F j₀ from ⟨(F.map (hj₀ j)).flag_iff, fun x => act F (hj₀ j) x.1⟩
      naturality := fun j j' f => hom_ext fun x => by
        exact (act_comp F f (hj₀ j') x.1).trans ((x.2 _ _).trans
          (Squash.cast_self (fun h => h) _).symm) }

/-- The cocone on the points on which all morphisms act alike is a colimit cocone. -/
def isColimitLimitCocone : IsColimit (limitCocone F hj₀) where
  desc s :=
    show limitObj F j₀ ⟶ s.pt from
    ⟨(s.ι.app j₀).flag_iff, fun y => Squash.mk
      ⟨Squash.cast (s.ι.app j₀).flag_iff.1 ((s.ι.app j₀).map y), fun j f g => by
        have h : ∀ f : j ⟶ j₀, act F f (Squash.cast (s.ι.app j₀).flag_iff.1 ((s.ι.app j₀).map y)) =
            Squash.cast (fun h => (F.map f).flag_iff.2 ((s.ι.app j).flag_iff.1 h))
              ((s.ι.app j).map y) := fun f => by
          have h' : (F.map f ≫ s.ι.app j₀).map y = (s.ι.app j).map y := by rw [s.w f]
          rw [← h']
          rw [comp_map]
          generalize (s.ι.app j₀).map y = q
          induction q using Quot.ind with
          | mk b =>
            exact (Squash.cast_cast_self ((s.ι.app j₀).flag_iff).2
              (fun h => (F.map f).flag_iff.2 ((s.ι.app j).flag_iff.1 h)) _).symm
        rw [h f, h g]⟩⟩
  fac s j := hom_ext fun y => by
    have h' : (F.map (hj₀ j) ≫ s.ι.app j₀).map y = (s.ι.app j).map y := by rw [s.w (hj₀ j)]
    refine ((comp_map _ _ y).trans (Eq.trans ?_ (comp_map _ _ y).symm)).trans h'
    change Squash.cast (s.ι.app j₀).flag_iff.2
      (act F (hj₀ j) (Squash.cast (s.ι.app j₀).flag_iff.1 ((s.ι.app j₀).map y))) = _
    generalize (s.ι.app j₀).map y = q
    induction q using Quot.ind with
    | mk b => rfl
  uniq s m hm := hom_ext fun y => by
    obtain ⟨⟨x, hx'⟩, hx⟩ := Squash.exists_eq_mk (m.map y)
    refine hx.trans (congrArg Squash.mk (Subtype.ext ?_))
    change x = Squash.cast (s.ι.app j₀).flag_iff.1 ((s.ι.app j₀).map y)
    rw [← hm j₀, comp_map, hx]
    change x = Squash.cast (s.ι.app j₀).flag_iff.1
      (Squash.cast (s.ι.app j₀).flag_iff.2 (act F (hj₀ j₀) x))
    rw [hx' (hj₀ j₀) (𝟙 j₀)]
    refine Eq.trans ?_ (Squash.cast_cast_self (s.ι.app j₀).flag_iff.2
      (s.ι.app j₀).flag_iff.1 _).symm
    induction x using Quot.ind with
    | mk a =>
      change _ = (F.map (𝟙 j₀)).map a
      rw [F.map_id]
      rfl

/-- The category of flagged sets has the colimits of the diagrams with an object that receives
a morphism from every object. -/
theorem hasColimitsOfShape_of_forall_hom (hj₀ : ∀ j, j ⟶ j₀) :
    Limits.HasColimitsOfShape J FlagType :=
  ⟨fun G => ⟨⟨_, isColimitLimitCocone G hj₀⟩⟩⟩

end FlagType

namespace FlagFam

/-- The morphism to `[0]` in the opposite of `Δ` given by the least element. -/
def toZero (X : (DeltaN.{1} 1)ᵒᵖ) : X ⟶ op (DeltaN.of.{1} fun _ : Fin 1 => ⦋0⦌) :=
  (show DeltaN.of.{1} (fun _ : Fin 1 => ⦋0⦌) ⟶ X.unop from
    fun _ => SimplexCategory.mkHom ⟨fun _ => 0, monotone_const⟩).op

/-- The category of flagged sets has the colimits of simplicial objects. -/
theorem hasColimitsOfShape_flagType :
    Limits.HasColimitsOfShape (DeltaN.{1} 1)ᵒᵖ FlagType :=
  FlagType.hasColimitsOfShape_of_forall_hom toZero

/-- The underlying infinity-category of the flagged sets with one tensor product has the
colimits of simplicial objects. -/
theorem hasColimitsOfShape_deltaUnderlying :
    HasColimitsOfShape (NDelta.{1} 1) (deltaUnderlying 1 deltaProj : SSet.{1}) := by
  obtain ⟨e, -⟩ := exists_deltaUnderlying_iso_of_isPullback_cut isPullback_deltaProj
  exact HasColimitsOfShape.of_iso (underlyingIso ≪≫ e.symm)
    (hasColimitsOfShape_nerve_nerve_iff.2 hasColimitsOfShape_flagType)

end FlagFam

end InfinityCat
