import Canon.Lemmas.HigherCat.HomotopyColimitInvariance
import Canon.Lemmas.HigherCat.PartContraction
import Canon.Lemmas.SimplicialPresheaf.CechSimplices
import Canon.Lemmas.SSet.CodiscreteMaps

/-!
# Homotopy colimits of Čech nerves

The Čech nerve of a family of maps to `V` maps to the sieve that the family generates, as a
presheaf of discrete simplicial sets; over every object its fibres are codiscrete on the lifts
of a map, so this is an objectwise weak equivalence. The homotopy colimit of a presheaf of sets
is the nerve of its category of elements, so the homotopy colimit inverts the augmentation of
the Čech nerve as soon as the category of elements of the sieve has a contractible nerve.

## Main results

* `HigherCat.cechNerve.isWeakEquivalence_toSieve_app`.
* `HigherCat.cechNerve.isWeakEquivalence_homotopyColimit_map_augmentation`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open CategoryTheory.Presheaf (cechNerve cechNerveAugmentation)
open CategoryTheory.Presheaf.cechNerve

noncomputable section

namespace HigherCat

/-- A nonempty codiscrete simplicial set contracts to a point. -/
theorem contractsToPoint_codisc {T : Type u} (t : T) : ContractsToPoint (SSet.codisc T) :=
  ⟨SSet.codisc.pt t, HomotopyClass.mk_eq_of_homotopy (SSet.codisc.homotopy _ _)⟩

/-- The homotopy colimit of a presheaf of sets, made discrete, is the nerve of its category of
elements. -/
def homotopyColimit.discreteIso {J : Type u} [SmallCategory J] (F : J ⥤ Type u) :
    (homotopyColimit J).obj (F ⋙ discrete) ≅ nerve F.Elements :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl

namespace cechNerve

variable {C : Type u} [SmallCategory C] {I : Type u} {U : I → C} {V : C} (f : ∀ i, U i ⟶ V)
  (T : Sieve V) (hT : ∀ ⦃W : C⦄ (g : W ⟶ V), T g ↔ ∃ i h, h ≫ f i = g)

include hT in
/-- The augmentation of the Čech nerve takes its values in the sieve of the family. -/
theorem augmentation_mem {W : C} {m : ℕ} (x : ((cechNerve f).obj (op W)).obj (op ⦋m⦌)) :
    T (((cechNerveAugmentation f).app (op W)).app (op ⦋m⦌) x : W ⟶ V) := by
  obtain ⟨p, rfl⟩ := (simplex_bijective f W m).2 x
  rw [cechNerveAugmentation_simplex f p 0]
  exact (hT _).2 ⟨_, _, rfl⟩

/-- The map from the Čech nerve to the sieve of the family. -/
def toSieve : cechNerve f ⟶ T.functor ⋙ discrete where
  app W :=
    { app := fun k => ↾fun x => (⟨((cechNerveAugmentation f).app W).app k x,
        augmentation_mem f T hT (W := W.unop) (m := k.unop.len) x⟩ : T.functor.obj W)
      naturality := fun k l θ => by
        ext x
        refine Subtype.ext ?_
        exact NatTrans.naturality_apply (F := (cechNerve f).obj W)
          ((cechNerveAugmentation f).app W) θ x }
  naturality W W' g := by
    ext k x
    exact Subtype.ext (congrArg (fun ψ : (cechNerve f).obj W ⟶ _ => ψ.app k x)
      ((cechNerveAugmentation f).naturality g))

/-- The lifts of a map to the sources of the family. -/
abbrev Lifts {W : C} (g : W ⟶ V) : Type u :=
  {p : Σ i, (W ⟶ U i) // p.2 ≫ f p.1 = g}

/-- A fibre of the map to the sieve is codiscrete on the lifts. -/
def fibreOfLifts {W : C} (g : T.functor.obj (op W)) :
    SSet.codisc (Lifts f g.1) ⟶
      (SSet.DiscreteBase.fibre ((toSieve f T hT).app (op W)) g : SSet.{u}) where
  app k := ↾fun q =>
    ⟨simplex f (m := k.unop.len) ⟨fun j => (q j).1, fun a b => (q a).2.trans (q b).2.symm⟩,
      Subtype.ext ((cechNerveAugmentation_simplex f _ 0).trans (q 0).2)⟩
  naturality k l θ := by
    ext q
    refine Subtype.ext (simplex_ext f fun j => ?_)
    refine (vertex_simplex f (m := l.unop.len) _ j).trans ?_
    refine Eq.trans ?_ (CategoryTheory.Presheaf.cechNerve.vertex_map f θ.unop _ j).symm
    exact (vertex_simplex f (m := k.unop.len)
      ⟨fun a => (q a).1, fun a b => (q a).2.trans (q b).2.symm⟩ (θ.unop.toOrderHom j)).symm

/-- A fibre of the map to the sieve contracts to a point. -/
theorem contractsToPoint_fibre {W : C} (g : T.functor.obj (op W)) :
    ContractsToPoint (SSet.DiscreteBase.fibre ((toSieve f T hT).app (op W)) g : SSet.{u}) := by
  obtain ⟨i, h, e⟩ := (hT g.1).1 g.2
  have : ∀ k, IsIso ((fibreOfLifts f T hT g).app k) := fun k => by
    rw [isIso_iff_bijective]
    refine ⟨fun q q' e' => funext fun j => Subtype.ext ?_, fun x => ?_⟩
    · exact congrFun (congrArg Subtype.val
        ((simplex_bijective f W k.unop.len).1 (congrArg Subtype.val e'))) j
    · obtain ⟨x, hx⟩ := x
      obtain ⟨p, rfl⟩ := (simplex_bijective f W k.unop.len).2 x
      exact ⟨fun j => ⟨p.1 j, (cechNerveAugmentation_simplex f p j).symm.trans
        (congrArg Subtype.val hx)⟩, rfl⟩
  have : IsIso (fibreOfLifts f T hT g) := NatIso.isIso_of_isIso_app _
  exact (contractsToPoint_codisc (⟨⟨i, h⟩, e⟩ : Lifts f g.1)).of_retract
    (inv (fibreOfLifts f T hT g)) (fibreOfLifts f T hT g) (IsIso.inv_hom_id _)

/-- The map from the Čech nerve to the sieve is a weak equivalence over every object. -/
theorem isWeakEquivalence_toSieve_app (W : Cᵒᵖ) :
    IsWeakEquivalence ((toSieve f T hT).app W) :=
  isWeakEquivalence_of_contractsToPoint_fibres _ fun g => contractsToPoint_fibre f T hT g

include hT in
/-- **The homotopy colimit inverts the augmentation of a Čech nerve** whose sieve has a category
of elements with a weakly contractible nerve. -/
theorem isWeakEquivalence_homotopyColimit_map_augmentation
    (h : IsWeakEquivalence (toUnit (nerve T.functor.Elements))) :
    IsWeakEquivalence ((homotopyColimit Cᵒᵖ).map (cechNerveAugmentation f)) := by
  have hy : IsWeakEquivalence (toUnit ((homotopyColimit Cᵒᵖ).obj
      (yoneda.obj V ⋙ discrete))) := by
    have hI : IsInitial (C := (yoneda.obj V).Elements) ⟨op V, 𝟙 V⟩ :=
      IsInitial.ofUniqueHom (fun e => ⟨(e.2 : e.1.unop ⟶ V).op, Category.comp_id _⟩)
        fun e m => Subtype.ext (Quiver.Hom.unop_inj ((Category.comp_id _).symm.trans m.2))
    rw [← toUnit_unique ((homotopyColimit.discreteIso (yoneda.obj V)).hom ≫ toUnit _) (toUnit _)]
    exact (isWeakEquivalence_of_isIso _).comp
      (contractsToPoint_nerve_of_isInitial hI).isWeakEquivalence_toUnit
  refine IsWeakEquivalence.of_comp_right hy ?_
  refine (congrArg IsWeakEquivalence (toUnit_unique _ ((homotopyColimit Cᵒᵖ).map (toSieve f T hT) ≫
    (homotopyColimit.discreteIso T.functor).hom ≫ toUnit _))).mpr ?_
  exact (isWeakEquivalence_homotopyColimit_map _ fun W =>
    isWeakEquivalence_toSieve_app f T hT W).comp ((isWeakEquivalence_of_isIso _).comp h)

end cechNerve

end HigherCat
