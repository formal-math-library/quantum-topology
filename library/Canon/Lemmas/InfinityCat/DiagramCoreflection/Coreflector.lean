import Canon.Lemmas.InfinityCat.AdjunctionComposition
import Canon.Lemmas.InfinityCat.CoreKanComplex
import Canon.Lemmas.InfinityCat.DiagramCoreflection.Extension
import Canon.Lemmas.InfinityCat.HoAdjunctionRecognition
import Canon.Lemmas.InfinityCat.Presentable.FullInclusionAdjoint
import Canon.Lemmas.InfinityCat.RelativeAdjoint.FinalUnique
import Canon.Lemmas.InfinityCat.Stable.BiCartesianCriterion
import Canon.Lemmas.InfinityCat.Stable.ExactAdjoint
import Canon.Lemmas.InfinityCat.Stable.StableEquivalence

/-!
# The coreflector onto a full subcategory

If every object has a coreflection onto `P`, the inclusion of the full subcategory on `P` has a
right adjoint.  A natural transformation from a functor with values in `P` whose components are
coreflections exhibits this functor as the composite of its target with the right adjoint.  So a
square in the full subcategory is a pullback as soon as such a transformation leads from it to a
pullback square.

## Main results

* `InfinityCat.IsCoreflector`, `InfinityCat.exists_isCoreflector`: the right adjoint.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- The end of a coreflection is the object that it is a coreflection of. -/
theorem overObjects.arrow_end {C : SSet.{u}} {P : Set (C _⦋0⦌)} {x : C _⦋0⦌}
    (e : (overObjects (fullSubcomplex C P).ι x) _⦋0⦌) :
    (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫
      overObjects.homotopy (SSet.yonedaEquiv.symm e)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
        x := by
  have h₁ := congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ C =>
    φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
      (overObjects.ι₁_homotopy (SSet.yonedaEquiv.symm e))
  refine Eq.trans ?_ (h₁.trans (SSet.const_app_vertex _ _))
  refine congrArg ((overObjects.homotopy (SSet.yonedaEquiv.symm e)).app (op ⦋0⦌))
    (Prod.ext (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _)
      (SSet.stdSimplex.ext _ _ fun _ => rfl))

/-- The coreflections define a right adjoint, which is computed by every transformation whose
components are coreflections. -/
theorem exists_adjunction_of_coreflections {D : SSet.QCat.{u}} {P : Set (D.obj _⦋0⦌)}
    (h : ∀ x : D.obj _⦋0⦌, ∃ η : (Δ[1] : SSet.{u}) ⟶ D.obj, IsCoreflectionArrow P η ∧
      η.app _ (stdSimplex.obj₀Equiv.symm 1) = x) :
    ∃ R : D ⟶ fullQCat D P, Nonempty (Adjunction (fullQCatι D P) R) ∧
      ∀ {A : SSet.{u}} (a : A ⟶ (fullQCat D P).obj) (θ : A ⊗ Δ[1] ⟶ D.obj),
        ι₀ ≫ θ = a ≫ (fullQCatι D P).hom →
        (∀ k, IsCoreflectionArrow P (lift (SSet.const k) (𝟙 _) ≫ θ)) →
        AreNaturallyEquivalent a (ι₁ ≫ θ ≫ R.hom) := by
  have : Quasicategory D.obj := D.property
  obtain ⟨s, hsπ, hfin⟩ := arrowsFrom.exists_section (F := (fullQCatι D P).hom) fun x => by
    obtain ⟨η, ⟨x', e, he, rfl⟩, hx⟩ := h x
    obtain rfl : x' = x := (overObjects.arrow_end e).symm.trans hx
    exact ⟨e, he⟩
  refine ⟨ObjectProperty.homMk (s ≫ arrowsFrom.base _),
    nonempty_adjunction_of_section hsπ hfin rfl, fun {A} a θ hθ₀ hθ => ?_⟩
  let f : A ⟶ arrowsFrom (fullQCatι D P).hom := arrowsFrom.mk a θ hθ₀
  have hf : arrowsFrom.homotopy f = θ := arrowsFrom.homotopy_mk _ _ _
  obtain ⟨W, hW₀, hW₁, hWπ⟩ := arrowsFrom.exists_prism_to_section hsπ hfin f
  refine ⟨W ≫ arrowsFrom.base _, ?_, ?_, fun k => ?_⟩
  · rw [← Category.assoc, hW₀, arrowsFrom.mk_base]
  · rw [← Category.assoc, hW₁, ← arrowsFrom.ι₁_homotopy, hf]
    simp only [Category.assoc]
    rfl
  · have hfk : IsFinalOver (arrowsFrom.π (fullQCatι D P).hom) (f.app _ k) :=
      IsCoreflectionArrow.isFinalOver _ ((congrArg (IsCoreflectionArrow P)
        ((arrowsFrom.arrow_app f k).trans (congrArg (_ ≫ ·) hf))).mpr (hθ k))
    let e : Edge (f.app (op ⦋0⦌) k) (((f ≫ arrowsFrom.π _) ≫ s).app (op ⦋0⦌) k) :=
      Edge.mk (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ W))
        ((δ_one_component W k).trans (by rw [hW₀])) ((δ_zero_component W k).trans (by rw [hW₁]))
    exact isInvertibleEdge_of_edge_eq (f := e.map (arrowsFrom.base _)) rfl
      ((hfk.isInvertibleEdge (hfin _) e (app_component_eq hWπ k)).map (arrowsFrom.base _))

/-- A square naturally equivalent to a pullback square is one. -/
theorem AreNaturallyEquivalent.isPullbackSquare {B : SSet.{u}} [Quasicategory B]
    {z z' : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ B} (e : AreNaturallyEquivalent z z')
    (h : IsPullbackSquare ((unitSquareTriangle 0 1).map z') ((unitSquareTriangle 1 0).map z')) :
    IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) := by
  obtain ⟨a, ha⟩ := e.exists_invertible_edge
  exact isPullbackSquare_of_invertible (a.ofEq rfl rfl) ha h

/-- A right adjoint inverts the morphisms that induce bijections on the maps from the values of its
left adjoint. -/
theorem isIso_map_iff_bijective_comp {A B : Type*} [Category* A] [Category* B] {L : A ⥤ B}
    {R : B ⥤ A} (a : L ⊣ R) {x y : B} (f : x ⟶ y) :
    IsIso (R.map f) ↔ ∀ w, Function.Bijective fun g : L.obj w ⟶ x => g ≫ f := by
  rw [isIso_iff_yoneda_map_bijective]
  refine forall_congr' fun w => ?_
  rw [← Function.Bijective.of_comp_iff _ (a.homEquiv w x).bijective,
    ← Function.Bijective.of_comp_iff' (a.homEquiv w y).bijective]
  exact iff_of_eq (congrArg Function.Bijective
    (funext fun g => (a.homEquiv_naturality_right g f).symm))

variable {C : SSet.{u}} {P : Set (C _⦋0⦌)}

/-- The map `R` is a *coreflector* onto the full subcategory on `P`: it is the identity there,
preserves pullback squares, inverts the edges that induce bijections on the maps from objects of
`P`, and is computed by every transformation whose components are coreflections. -/
structure IsCoreflector (R : C ⟶ (fullSubcomplex C P : SSet.{u})) : Prop where
  /-- it is the identity on the full subcategory -/
  areNaturallyEquivalent_id : AreNaturallyEquivalent (𝟙 _) ((fullSubcomplex C P).ι ≫ R)
  /-- it preserves pullback squares -/
  isPullbackSquare_comp (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) →
      IsPullbackSquare ((unitSquareTriangle 0 1).map (z ≫ R))
        ((unitSquareTriangle 1 0).map (z ≫ R))
  /-- it inverts the edges that induce bijections on the maps from objects of `P` -/
  isInvertibleEdge_map_iff {x y : C _⦋0⦌} (e : Edge x y) : IsInvertibleEdge (e.map R) ↔
    ∀ w ∈ P, Function.Bijective fun g : hoObj w ⟶ hoObj x =>
      g ≫ (Truncated.HomotopyCategory.homMk e.toTruncated : hoObj x ⟶ hoObj y)
  /-- it is computed by coreflections -/
  areNaturallyEquivalent_of_coreflection {A : SSet.{u}} (a : A ⟶ (fullSubcomplex C P : SSet.{u}))
    (θ : A ⊗ Δ[1] ⟶ C) : ι₀ ≫ θ = a ≫ (fullSubcomplex C P).ι →
      (∀ k, IsCoreflectionArrow P (lift (SSet.const k) (𝟙 _) ≫ θ)) →
        AreNaturallyEquivalent a (ι₁ ≫ θ ≫ R)

/-- **Coreflections of all objects form a coreflector.** -/
theorem exists_isCoreflector [Quasicategory C] (h : ∀ x : C _⦋0⦌, ∃ η : (Δ[1] : SSet.{u}) ⟶ C,
    IsCoreflectionArrow P η ∧ η.app _ (stdSimplex.obj₀Equiv.symm 1) = x) :
    ∃ R : C ⟶ (fullSubcomplex C P : SSet.{u}), IsCoreflector R := by
  let D : SSet.QCat.{u} := ⟨C, inferInstance⟩
  obtain ⟨R, ⟨adj⟩, hR⟩ := exists_adjunction_of_coreflections (D := D) h
  refine ⟨R.hom, ⟨adj.unit, adj.ι₀_unit, adj.ι₁_unit,
    adj.isInvertibleTransformation_unit_iff_fullyFaithful.2 fullyFaithful_functor_fullQCatι⟩,
    fun z hz => adj.isPullbackSquare_comp z hz, fun {x y} e => ?_, hR⟩
  have : Quasicategory (fullSubcomplex C P : SSet.{u}) := quasicategory_fullSubcomplex P
  have h := isIso_map_iff_bijective_comp adj.homotopyCategoryAdjunction
    (Truncated.HomotopyCategory.homMk e.toTruncated : hoObj x ⟶ hoObj y)
  rw [CoreKan.isInvertibleEdge_iff_isIso]
  refine (iff_of_eq (congrArg _ (Truncated.mapHomotopyCategory_homMk _ _).symm)).trans
    (h.trans ⟨fun h w hw => h (hoObj ⟨w, (vertex_mem_fullSubcomplex_iff _).2 hw⟩), fun h w => ?_⟩)
  obtain ⟨w, rfl⟩ := Truncated.HomotopyCategory.mk_surjective w
  exact h _ ((vertex_mem_fullSubcomplex_iff _).1 w.2)

end InfinityCat
