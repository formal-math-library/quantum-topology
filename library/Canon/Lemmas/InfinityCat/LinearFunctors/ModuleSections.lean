import Canon.Lemmas.InfinityCat.KanExtension.LegsDescent
import Canon.Lemmas.InfinityCat.LinearFunctors.Detected
import Canon.Lemmas.InfinityCat.LinearFunctors.Selections
import Canon.Lemmas.InfinityCat.LinearFunctors.Segal
import Mathlib.CategoryTheory.Adjunction.Comma

/-!
# Left-tensored ∞-categories are detected by `γ`

Let `p` be a left-tensored ∞-category, as a family of ∞-categories over the operad `LM^⊗` of left
modules.  Its value at an object `x` is the limit of its values at the `γ d`, over the arrows from
`x` to them, where `γ` is the functor from `Δᵒᵖ × [1]` to `LM^⊗`.

The arrows that select points form a coreflective part of the arrows from `x` to the `γ d`, and the
coCartesian sections over it are right Kan extended from the selections of single points, by the
Segal condition.  The same holds for all arrows out of `x` that select points, one of which is the
identity (compare Lurie, *Higher algebra*, Propositions 4.1.2.11 and 4.2.2.9).

## Main results

* `InfinityCat.LeftModuleApproximation.descends_toSelections`
* `InfinityCat.isDetectedAt_lmGamma`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat.KanExtension (AreLegs SplitFibre)

attribute [local instance] uliftCategory

noncomputable section

namespace InfinityCat.LeftModuleApproximation

variable {x : ULift.{u} LM}

/-- A selection maps to each of its points. -/
def leg (y : Selections x) (i : Fin y.obj.right.down.n) :
    y ⟶ (toSelections x).obj (point (points y i)) :=
  (nonempty_hom_iff.2 ((range_points_point _).trans_le
    (Set.singleton_subset_iff.2 ⟨i, rfl⟩))).some

/-- Every morphism from a selection to one of a single point is the leg of this point. -/
theorem areLegs (y : Selections x) : AreLegs IsSingle (leg y) where
  mem i := isSingle_point _
  existsUnique {z} hz f := by
    obtain ⟨k, hk⟩ := hz.exists_range_points
    obtain ⟨i, rfl⟩ := Set.singleton_subset_iff.1 (hk.symm.trans_le (nonempty_hom_iff.1 ⟨f⟩))
    obtain ⟨g⟩ := nonempty_hom_iff.2 (hk.trans (range_points_point _).symm).le
    refine ⟨⟨i, g⟩, Subsingleton.elim _ _, ?_⟩
    rintro ⟨j, g'⟩ -
    have h := nonempty_hom_iff.1 ⟨g'⟩
    rw [hk, range_points_point] at h
    obtain rfl := injective_points y (Set.singleton_subset_singleton.1 h)
    exact congrArg (Sigma.mk i) (Subsingleton.elim _ _)

/-- The leg of a point has this point as its fibre. -/
theorem fibre_leg (y : Selections x) (i j) :
    (ULift.downFunctor.map (leg y i).hom.right).toAss.fibre j = [i] := by
  obtain ⟨k, hk, h⟩ := exists_fibre_eq (fibre_hom y) (fibre_hom _) (Under.w (leg y i).hom) j
  obtain rfl : k = i := injective_points y (h.trans (points_point _ j))
  exact hk

/-- The morphisms that select points form a coreflective part of the morphisms to the values of
`γ`. -/
instance isLeftAdjoint_ι : (ObjectProperty.ι fun y : StructuredArrow x lmGamma.{u} =>
    SelectsPoints y.hom).IsLeftAdjoint := by
  let ι := ObjectProperty.ι fun y : StructuredArrow x lmGamma.{u} => SelectsPoints y.hom
  have (y : StructuredArrow x lmGamma.{u}) : HasTerminal (CostructuredArrow ι y) := by
    let u : x.down ⟶ lcutGammaFunctor.obj y.right.down := y.hom
    let m : ValueSelections x := ⟨StructuredArrow.mk (Y := ULift.up (middle u))
      (show x.down ⟶ lcutGammaFunctor.obj (middle u) from inert u), letter u, fun _ => rfl⟩
    let c : ι.obj m ⟶ y := StructuredArrow.homMk (collect u) (inert_comp_collect u)
    have h (z : CostructuredArrow ι y) : ∃! f : z.left ⟶ m, ι.map f ≫ c = z.hom := by
      obtain ⟨l, hl⟩ := z.left.property
      obtain ⟨f, ⟨hf, hf'⟩, hu⟩ := existsUnique_lift hl z.hom.right (StructuredArrow.w z.hom)
      refine ⟨ObjectProperty.homMk (StructuredArrow.homMk f hf), StructuredArrow.hom_ext _ _ hf',
        fun k hk => ObjectProperty.hom_ext _ (StructuredArrow.hom_ext _ _ ?_)⟩
      exact hu k.hom.right ⟨StructuredArrow.w k.hom, congrArg (fun f => f.right) hk⟩
    exact IsTerminal.hasTerminal (X := CostructuredArrow.mk c) (IsTerminal.ofUniqueHom
      (fun z => CostructuredArrow.homMk (h z).choose (h z).choose_spec.1) fun z f =>
        CostructuredArrow.hom_ext _ _ ((h z).choose_spec.2 f.left (CostructuredArrow.w f)))
  exact isLeftAdjoint_of_costructuredArrowTerminals ι

variable (x) in
/-- The target of a selection. -/
abbrev target : Selections x ⥤ ULift.{u} LM := ObjectProperty.ι _ ⋙ Under.forget x

variable {N : SSet.{u}} {p : N ⟶ lmNerve.{u}} (hp : SSet.IsLeftTensored p)

include hp

/-- The legs of a selection split the fibre over its target. -/
theorem splitFibre (y : Selections x) :
    SplitFibre (p ≫ lmNerveIso.hom) (nerveMap (target x)) (leg y) :=
  SplitFibre.of_map (w := 𝟙 _) (exists_isEquivalence_pi_lift hp
    (fun i => (target x).map (leg y i)) (fun _ => single_n _) (fibre_leg y))

/-- CoCartesian sections over the selections are determined on those in values of `γ`. -/
theorem descends_toSelections (hq : IsCoCartesianFibration (p ≫ lmNerveIso.hom)) :
    MarkedPair.Descends (p ≫ lmNerveIso.hom) (nerveMap (target x)) (nerveMap (toSelections x)) :=
  KanExtension.descends_of_legs (R := IsSingle) (e := fun y _ i => point (points y i))
    (g := fun y _ => leg y) hq (fun y _ => areLegs y) (fun y _ => splitFibre hp y)
    isIso_of_isSingle bijective_map exists_iso

end InfinityCat.LeftModuleApproximation

namespace InfinityCat

open LeftModuleApproximation

/-- **A left-tensored ∞-category is detected by `γ`**: its fibre over an object of `LM^⊗` is the
limit of the fibres over the values of `γ`. -/
theorem isDetectedAt_lmGamma {N : SSet.{u}} {p : N ⟶ lmNerve.{u}} (hp : SSet.IsLeftTensored p)
    (x : ULift.{u} LM) : IsDetectedAt lmGamma (p ≫ lmNerveIso.hom) x := by
  have hq : IsCoCartesianFibration (p ≫ lmNerveIso.hom) :=
    ComplementaryLemmas.TensorFunctor.isCoCartesianFibration (isOMonoidal hp)
  have : SSet.Quasicategory (Δ[0] : SSet.{u}) := HomInitial.quasicategory_point.{u}
  have h₁ : MarkedPair.Descends (p ≫ lmNerveIso.hom) (nerveMap (Under.forget x))
      (nerveMap (ObjectProperty.ι fun y : Under x => SelectsPoints y.hom)) := by
    let i : Selections x := ⟨Under.mk (𝟙 x), id, fun _ => rfl⟩
    have hi : IsInitial i := IsInitial.ofUniqueHom
      (fun y => ObjectProperty.homMk (Under.homMk y.obj.hom (Category.id_comp _)))
      fun _ _ => Subsingleton.elim _ _
    exact KanExtension.descends_of_isInitial hq hi Under.mkIdInitial _
  have h₂ : MarkedPair.Descends (p ≫ lmNerveIso.hom)
      (nerveMap (StructuredArrow.toUnder x lmGamma) ≫ nerveMap (Under.forget x))
      (nerveMap (ObjectProperty.ι fun y : StructuredArrow x lmGamma.{u} => SelectsPoints y.hom)) :=
    KanExtension.descends_of_adjunction hq (Adjunction.ofIsLeftAdjoint _) _
  have h₃ : MarkedPair.Descends (p ≫ lmNerveIso.hom)
      (nerveMap (ObjectProperty.ι _) ≫ nerveMap (Under.forget x)) (nerveMap (toSelections x)) :=
    descends_toSelections hp hq
  have h₄ := h₁.comp h₃
  have e : nerveMap (toSelections x) ≫ nerveMap (ObjectProperty.ι _) =
      nerveMap (ObjectProperty.ι _) ≫ nerveMap (StructuredArrow.toUnder x lmGamma) := rfl
  rw [e] at h₄
  have h₅ := h₂.of_comp_right h₄
  refine isEquivalence_coCartesianSectionsRestrict_of_descends hq _ _ fun t => ?_
  obtain rfl : stdSimplex.obj₀Equiv.symm 0 = t :=
    stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
  rwa [MarkedPair.baseAt_fst]

end InfinityCat
