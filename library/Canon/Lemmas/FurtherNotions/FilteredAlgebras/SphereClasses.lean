import Canon.DerivedGeometry.ComponentsInvariant
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ProductHomotopyCategory
import Canon.Lemmas.HigherCat.MonoWeakEquivalence
import Canon.Lemmas.InfinityCat.CompactObjects.Components

/-!
# Classes of maps from spheres to filtered colimits

A map from a compact space to a filtered colimit of spaces comes from a stage.  So if all maps from
a sphere to the stages are homotopic to constant ones, the same holds for the colimit.  This says
that evaluation at the base point is injective on homotopy classes of maps from the sphere, in other
words that all homotopy groups in the dimension of the sphere vanish.

## Main results

* `FurtherNotions.injective_evaluateClass_iff`: constant classes and base points.
* `FurtherNotions.exists_classOf_eq_const_of_isColimitCocone`: constant classes in the colimit.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet
  InfinityCat DerivedGeometry
open InfinityCat.SpacesProduct (edgeOfHom exists_edgeOfHom_eq exists_vertexOf_eq
  homotopyHom_edgeOfHom_comp)

noncomputable section

namespace FurtherNotions

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

/-- Evaluation of classes at a vertex is injective exactly when all classes are constant. -/
theorem injective_evaluateClass_iff {S X : SSet.{u}} (v : S _⦋0⦌) :
    Function.Injective (evaluateClass v (X := X)) ↔
      ∀ g : S ⟶ X, ∃ x, classOf S g = classOf S (SSet.const x) := by
  have h : ∀ x, classOf S (SSet.const x) = constantClass S (π₀.mk (X := X) x) := fun _ => rfl
  have h' : ∀ x, evaluateClass v (classOf S (SSet.const x)) = π₀.mk (X := X) x := fun x =>
    (evaluateClass_classOf v _).trans (congrArg π₀.mk (SSet.const_app_vertex x v))
  refine ⟨fun hi g => ⟨g.app _ v, hi ((evaluateClass_classOf v g).trans (h' _).symm)⟩,
    fun hg c c' hc => ?_⟩
  obtain ⟨g, rfl⟩ := classOf_surjective S c
  obtain ⟨g', rfl⟩ := classOf_surjective S c'
  obtain ⟨x, hx⟩ := hg g
  obtain ⟨x', hx'⟩ := hg g'
  rw [hx, hx', h', h'] at hc
  rw [hx, hx', h, h, hc]

variable {K : SSet.{u + 1}} [∀ n, Small.{u} (K.obj n)]

/-- **Classes of maps from a sphere to a filtered colimit of spaces are constant if those to the
stages are.** -/
theorem exists_classOf_eq_const_of_isColimitCocone
    (hK : SSet.IsCardinalFiltered.{u} Cardinal.aleph0 K)
    {h : K ⊗ Δ[1] ⟶ infinityCategoryOfSpaces.{u}} {X : InfinityCat.Kan.{u}}
    (hh : InfinityCat.IsColimitCocone h (CoherentNerve.vertexOf X)) {S : SSet.{u}}
    {R : InfinityCat.Kan.{u}} {i : S ⟶ R.obj} (hi : anodyneExtensions i)
    (hR : SSet.IsCardinalCompact.{u} Cardinal.aleph0
      (CoherentNerve.vertexOf R : infinityCategoryOfSpaces.{u} _⦋0⦌))
    (hS : ∀ (k : K _⦋0⦌) (Y : InfinityCat.Kan.{u}), CoherentNerve.vertexOf Y = (ι₀ ≫ h).app _ k →
      ∀ g : S ⟶ Y.obj, ∃ y, classOf S g = classOf S (SSet.const y))
    (g : S ⟶ X.obj) : ∃ x, classOf S g = classOf S (SSet.const x) := by
  have := X.property
  obtain ⟨f, hf⟩ := (HigherCat.IsWeakEquivalence.of_anodyneExtensions hi X.obj).2 (.mk g)
  induction f using Quot.ind with | mk f => ?_
  obtain ⟨H⟩ := HigherCat.nonempty_homotopy_of_mk_eq hf
  rw [← classOf_eq_of_homotopy S H]
  obtain ⟨c, hc, hcX⟩ :=
    exists_coconeCylinder_eq (p := ι₀ ≫ h) h (CoherentNerve.vertexOf X) rfl hh.1
  rw [← hc, ← hcX] at hh
  obtain ⟨k₀⟩ := hK.nonempty_vertex le_rfl
  let F := edgeOfHom (ObjectProperty.homMk f : R ⟶ X)
  obtain ⟨k, α, hα⟩ := hR.exists_coconeLeg_factor hK hh.sset k₀ (homotopyHom (F.ofEq rfl hcX.symm))
  obtain ⟨a, rfl⟩ := TwoCells.exists_homMk_eq α
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff _ _ _).2 hα
  obtain ⟨Y, hY⟩ := exists_vertexOf_eq ((ι₀ ≫ h).app _ k)
  obtain ⟨b, hb⟩ := exists_edgeOfHom_eq (a.ofEq rfl hY.symm)
  obtain ⟨l, hl⟩ := exists_edgeOfHom_eq ((coconeLeg c k).ofEq hY.symm hcX)
  obtain ⟨H⟩ := (homotopyHom_edgeOfHom_eq_iff (b ≫ l) _).1
    ((homotopyHom_edgeOfHom_comp b l).symm.trans ((TwoCells.nonempty_compStruct_iff _ _ F).1
      ⟨s.ofEq (congrArg SSet.Edge.edge hb).symm (congrArg SSet.Edge.edge hl).symm rfl⟩))
  obtain ⟨y, hy⟩ := hS k Y hY (i ≫ b.hom)
  refine ⟨l.hom.app _ y, (classOf_comp_eq_of_homotopy S i H).symm.trans ?_⟩
  refine ((classMap_classOf S l.hom (i ≫ b.hom)).symm.trans (congrArg _ hy)).trans ?_
  exact (classMap_classOf S l.hom _).trans (congrArg (classOf S) (SSet.const_comp y l.hom))

end FurtherNotions

end
