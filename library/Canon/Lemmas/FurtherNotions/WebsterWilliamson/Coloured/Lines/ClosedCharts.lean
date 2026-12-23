import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Lines.LargestQuotients
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Weights.SmoothBaseChange
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.ChartCohomology

/-!
# The cohomology of charts with support in a closed substack

The extensions of the free sheaf of a chart are the cohomology of the chart, and those of its
restriction to a closed substack are the cohomology with support there. It does not depend on the
quotient stack over which the chart is considered.

## Main results

* `FurtherNotions.WebsterWilliamson.bijective_restrictExt_of_isOpenQuotient`
-/

universe w w'

open CategoryTheory Opposite Abelian Limits

noncomputable section

namespace StatementNotions.EtaleCohomology

variable {A : Type*} [Category* A] [Abelian A]

/-- Every object has a resolution by injective objects. -/
theorem exists_rightResolution [EnoughInjectives A] (M : A) :
    ∃ K : RightResolution M, ∀ n, Injective (K.X n) := by
  let I := InjectiveResolution.of M
  exact ⟨{
    X n := I.cocomplex.X n
    d n := I.cocomplex.d n (n + 1)
    ι := I.ι.f 0
    ι_d := I.ι_f_zero_comp_complex_d
    d_d n := I.cocomplex.d_comp_d _ _ _
    mono_ι := inferInstanceAs (Mono (I.ι.f 0))
    exact_ι := I.exact₀
    exact_d := I.exact_succ }, I.injective⟩

variable [HasExt.{w} A] [EnoughInjectives A] {B : Type*} [Category* B] [Abelian B] [HasExt.{w'} B]
  {U : A ⥤ B} [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U] {P : A} {P' : B}
  {i : P' ⟶ U.obj P}

/-- An exact functor keeps the extensions by `P`, if it keeps the maps from `P` and if the images of
injective objects have no higher extensions. -/
theorem bijective_restrictExt_of_injective
    (h : ∀ M, Function.Bijective fun f : P ⟶ M ↦ i ≫ U.map f)
    (h' : ∀ (I : A) [Injective I] (n : ℕ) (x : Ext P' (U.obj I) (n + 1)), x = 0) (M : A) (n : ℕ) :
    Function.Bijective (restrictExt U i M n) := by
  obtain ⟨K, _⟩ := exists_rightResolution M
  exact K.bijective_restrictExt (fun m ↦ h _) (fun m n x ↦ x.eq_zero_of_injective)
    (fun m n ↦ h' _ n) n

end StatementNotions.EtaleCohomology

namespace FurtherNotions.WebsterWilliamson

open _root_.WebsterWilliamson QuotientStack Chart Charts StatementNotions.EtaleCohomology
open _root_.StatementNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {φ : Map S T} (hφ : φ.IsSmooth) {R : Type} [CommRing R] {U : OpenPart T}
  {X Y : Sheaf (etaleTopology T F) (ModuleCat.{0} R)} {s : X ⟶ Y}
  (hs : IsOpenQuotient (openSubstack_of_hom F U) s)
  {X₀ Y₀ : Sheaf (etaleTopology S F) (ModuleCat.{0} R)} {s₀ : X₀ ⟶ Y₀}
  (hs₀ : IsOpenQuotient (openSubstack_of_hom F (openPreimage φ U)) s₀)
  {i : X₀ ⟶ (inverseImage hφ R).obj X} {j : Y₀ ⟶ (inverseImage hφ R).obj Y}
  (hj : s₀ ≫ j = i ≫ (inverseImage hφ R).map s)

include hs hs₀ hj

/-- If a smooth inverse image keeps the maps from a sheaf, then it keeps those from its restriction
to a closed substack. -/
theorem bijective_comp_map_of_isOpenQuotient
    (h : ∀ N, Function.Bijective fun f : X ⟶ N ↦ i ≫ (inverseImage hφ R).map f)
    (N : Sheaf (etaleTopology T F) (ModuleCat.{0} R)) :
    Function.Bijective fun f : Y ⟶ N ↦ j ≫ (inverseImage hφ R).map f := by
  have := hs.epi
  have := hs₀.epi
  have key (f : Y ⟶ N) : s₀ ≫ j ≫ (inverseImage hφ R).map f =
      i ≫ (inverseImage hφ R).map (s ≫ f) := by
    rw [reassoc_of% hj, Functor.map_comp]
  refine ⟨fun f g hfg ↦ (cancel_epi s).1 ((h N).1 ?_), fun g ↦ ?_⟩
  · exact (key f).symm.trans ((congrArg (s₀ ≫ ·) hfg).trans (key g))
  · obtain ⟨f, hf : i ≫ (inverseImage hφ R).map f = s₀ ≫ g⟩ := (h N).2 (s₀ ≫ g)
    let η := (restrictionAdjunction F R U).unit.app N
    have h₁ : f ≫ η = 0 := (h _).1 <| by
      dsimp only
      rw [Functor.map_comp, reassoc_of% hf, eq_zero_of_isZero_inverseImage hφ
        (isZero_restriction_of_isOpenQuotient hs₀) (g ≫ (inverseImage hφ R).map η), comp_zero,
        Functor.map_zero, comp_zero]
    have h₂ : (restriction F R U).map f = 0 :=
      ((restrictionAdjunction F R U).homEquiv _ _).injective <| by
        rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_zero, comp_zero]
        exact ((restrictionAdjunction F R U).unit.naturality f).symm.trans h₁
    obtain ⟨f', rfl⟩ := exists_comp_eq_of_isOpenQuotient hs h₂
    exact ⟨f', (cancel_epi s₀).1 ((key f').trans hf)⟩

variable [HasExt.{w} (Sheaf (etaleTopology T F) (ModuleCat.{0} R))]
  [HasExt.{w'} (Sheaf (etaleTopology S F) (ModuleCat.{0} R))]

/-- **Smooth base change for the cohomology of charts with support**: the extensions of a sheaf by
the restriction of a free sheaf to a closed substack. -/
theorem bijective_restrictExt_of_isOpenQuotient {p : Chart S F} (e : freeSheaf R p ≅ X₀)
    (h : ∀ N, Function.Bijective fun f : X ⟶ N ↦ i ≫ (inverseImage hφ R).map f)
    (N : Sheaf (etaleTopology T F) (ModuleCat.{0} R)) (n : ℕ) :
    Function.Bijective (restrictExt (inverseImage hφ R) j N n) := by
  refine bijective_restrictExt_of_injective (bijective_comp_map_of_isOpenQuotient hφ hs hs₀ hj h)
    (fun I _ n x ↦ ?_) N n
  obtain ⟨e', -⟩ := (isOpenQuotient_cokernel_π (openPreimage φ U) (freeSheaf R p)).exists_iso
    (hs₀.iso_comp e.hom)
  have h₁ := (isFlabby_inverseImage hφ I).extAcyclic (openPreimage φ U) (.mk p) n
    ((Ext.mk₀ e'.hom).comp x (zero_add _))
  rw [← Ext.mk₀_id_comp x, ← e'.inv_hom_id, ← Ext.mk₀_comp_mk₀_assoc, h₁, Ext.comp_zero]

end FurtherNotions.WebsterWilliamson
