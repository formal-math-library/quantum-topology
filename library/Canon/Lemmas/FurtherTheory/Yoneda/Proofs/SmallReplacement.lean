import Canon.AlgebraicTopology.Quasicategory.PresheafCategory
import Canon.Lemmas.InfinityCat.CatTransfer.Formulas
import Canon.Lemmas.InfinityCat.InnerFactorisation
import Canon.Lemmas.InfinityCat.LocalizationExistence
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence
import Canon.Lemmas.SSet.JoyalHorn.Dual
import Canon.Lemmas.SSet.UliftWeakEquivalence
import Canon.Models.CoherentNerve.KanNerve

/-!
# Small quasicategories under small simplicial sets

Inner anodyne maps stay inner anodyne under reversal and in a larger universe, and restriction
along one is an equivalence of infinity-categories of maps into a quasicategory.  A simplicial set
with small sets of simplices has an inner anodyne map into a small quasicategory, so statements
about functors out of small infinity-categories pass to all small simplicial sets.

## Main results

* `FurtherTheory.innerAnodyneExtensions_op`
* `FurtherTheory.innerAnodyneExtensions_ulift`
* `FurtherTheory.isEquivalence_pre_of_innerAnodyne`
* `FurtherTheory.exists_small_innerAnodyne_quasicategory`
-/

universe v u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  Limits MorphismProperty SSet

namespace FurtherTheory

/-- An inner horn inclusion stays inner anodyne in a larger universe. -/
theorem innerAnodyneExtensions_ulift_of_horn {A B : SSet.{u}} {i : A ⟶ B}
    (hi : innerHornInclusions i) : innerAnodyneExtensions (SSet.uliftFunctor.{v}.map i) := by
  obtain ⟨_, h₀, hn⟩ := hi
  exact (innerAnodyneExtensions.arrow_mk_iso_iff (Ulift.hornArrowIso.{v} _)).2
    (innerAnodyneExtensions.horn_ι h₀ hn)

/-- Inner anodyne maps stay inner anodyne in a larger universe. -/
theorem innerAnodyneExtensions_ulift {A B : SSet.{u}} {i : A ⟶ B}
    (hi : innerAnodyneExtensions i) : innerAnodyneExtensions (SSet.uliftFunctor.{v}.map i) := by
  suffices h : (coproducts.{u} innerHornInclusions.{u}).pushouts ≤
      innerAnodyneExtensions.inverseImage SSet.uliftFunctor.{v, u} by
    rw [innerAnodyneExtensions_eq_retracts_transfiniteCompositionsOfShape] at hi
    obtain ⟨A', B', g, r, hg⟩ := hi
    refine MorphismProperty.of_retract (r.map SSet.uliftFunctor.{v, u}) ?_
    obtain ⟨hg⟩ := transfiniteCompositionsOfShape_monotone ℕ h _ hg
    have : PreservesWellOrderContinuousOfShape ℕ SSet.uliftFunctor.{v, u} :=
      ⟨fun _ _ ↦ inferInstance⟩
    exact transfiniteCompositionsOfShape_le _ _ _ hg.map.mem
  rintro X Y g ⟨_, _, g', a, b, hg', sq⟩
  refine MorphismProperty.of_isPushout (P := innerAnodyneExtensions)
    (sq.map SSet.uliftFunctor.{v, u}) ?_
  rw [coproducts_iff] at hg'
  obtain ⟨J, ⟨X₁, X₂, c₁, c₂, h₁, h₂, f, hf⟩⟩ := hg'
  refine colimitsOfShape_le _ (colimitsOfShape.mk' (X₁ ⋙ SSet.uliftFunctor.{v, u})
    (X₂ ⋙ SSet.uliftFunctor.{v, u}) _ _ (isColimitOfPreserves _ h₁) (isColimitOfPreserves _ h₂)
    (Functor.whiskerRight f _) (fun j ↦ innerAnodyneExtensions_ulift_of_horn (hf j)) _ fun j ↦ ?_)
  simp only [Functor.mapCocone_ι_app, Functor.whiskerRight_app, ← Functor.map_comp,
    IsColimit.fac, NatTrans.comp_app]

/-- Reversing keeps inner anodyne maps inner anodyne. -/
theorem innerAnodyneExtensions_op {A B : SSet.{u}} {i : A ⟶ B}
    (hi : innerAnodyneExtensions i) : innerAnodyneExtensions (opFunctor.map i) := by
  intro X Y p hp
  have : InnerFibration p := ⟨hp⟩
  have := hi _ (@mem_innerFibrations _ _ (opFunctor.map p) JoyalHorn.innerFibration_op)
  refine ⟨fun {a b} sq => ?_⟩
  have sq' : CommSq (opFunctorCompOpFunctorIso.inv.app A ≫ opFunctor.map a) i (opFunctor.map p)
      (opFunctorCompOpFunctorIso.inv.app B ≫ opFunctor.map b) := by
    refine ⟨?_⟩
    rw [Category.assoc, ← Functor.map_comp, sq.w, Functor.map_comp]
    rfl
  refine ⟨⟨{ l := opFunctor.map sq'.lift ≫ opFunctorCompOpFunctorIso.hom.app X
             fac_left := ?_
             fac_right := ?_ }⟩⟩
  · rw [← Category.assoc, ← Functor.map_comp, sq'.fac_left]
    ext d x
    rfl
  · ext d x
    exact congrArg (fun φ => φ.app d x) sq'.fac_right

/-- Restriction along an inner anodyne map is an equivalence of the infinity-categories of maps
into a quasicategory. -/
theorem isEquivalence_pre_of_innerAnodyne {A B : SSet.{u}} {i : A ⟶ B}
    (hi : innerAnodyneExtensions i) (Q : SSet.{u}) [Quasicategory Q] :
    InfinityCat.IsEquivalence ((pre i).app Q) := by
  refine InfinityCat.isEquivalence_of_trivialFibration _ fun n => ⟨fun {f g} sq => ?_⟩
  obtain ⟨w, h₁, h₂⟩ :=
    InfinityCat.LocalizationExistence.liftsInverting_of_innerAnodyne (fun _ ↦ False) i hi Q n f g
      sq.w fun _ _ h ↦ h.elim
  exact ⟨⟨⟨w, h₁, h₂⟩⟩⟩

/-- **Small quasicategories under small simplicial sets.**  A simplicial set with small sets of
simplices has an inner anodyne map into a quasicategory with small sets of simplices. -/
theorem exists_small_innerAnodyne_quasicategory (S : SSet.{w + 1})
    (hS : ∀ n, Small.{w} (S.obj n)) :
    ∃ (C : SSet.{w + 1}) (i : S ⟶ C), Quasicategory C ∧ (∀ n, Small.{w} (C.obj n)) ∧
      innerAnodyneExtensions i := by
  obtain ⟨S₀, ⟨e⟩⟩ := SSet.Ulift.exists_iso.{w + 1, w} S
  let φ := MorphismProperty.factorizationData innerHornInclusions.{w}.rlp.llp
    innerHornInclusions.{w}.rlp (terminal.from S₀)
  have : InnerFibration φ.p := ⟨φ.hp⟩
  have : Quasicategory φ.Z :=
    (quasicategory_iff_of_isTerminal φ.p terminalIsTerminal).2 this
  refine ⟨SSet.uliftFunctor.{w + 1}.obj φ.Z, e.inv ≫ SSet.uliftFunctor.{w + 1}.map φ.i,
    inferInstance, fun n => (SSet.Ulift.small_obj_iff.{w, w + 1, w} φ.Z n).2 inferInstance, ?_⟩
  exact innerAnodyneExtensions.comp_mem _ _ (innerAnodyneExtensions.of_isIso e.inv)
    (innerAnodyneExtensions_ulift φ.hi)

/-- Restriction of presheaves along an inner anodyne map is an equivalence. -/
theorem isEquivalence_restrictPresheaves_of_innerAnodyne {S C : SSet.{w + 1}} {i : S ⟶ C}
    (hi : innerAnodyneExtensions i) :
    InfinityCat.IsEquivalence ((pre (opFunctor.map i)).app kanComplexNerve.{w}) :=
  have : kanComplexNerve.{w}.Quasicategory := quasicategory_kanComplexNerve
  isEquivalence_pre_of_innerAnodyne (innerAnodyneExtensions_op hi) _

end FurtherTheory
