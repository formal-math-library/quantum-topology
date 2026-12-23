import Canon.Lemmas.FurtherNotions.TheorySpaces.DeltaSpan
import Canon.Lemmas.FurtherNotions.TheorySpaces.SpanClasses
import Canon.Lemmas.StableHomotopy.SpherePinch

/-!
# The theory with reflection structure of a class of maps of spans

The theory with reflection structure of a class of maps from a span to that of a target is its part
on the bulk, smashed with `S^{σ-1}`. For the tautological class on the span of the sphere spectrum it
does not factor through zero.

## Main results

* `FurtherNotions.TheorySpaces.mapπ₀_fst_deltaClassesEquiv`
* `FurtherNotions.TheorySpaces.exists_fst_ne_zero`
-/

open CategoryTheory CartesianMonoidalCategory Opposite GSpectrum HigherCat

noncomputable section

namespace FurtherNotions.TheorySpaces

open ReflectionComparison (hoDelta)

/-- The theory with reflection structure of a class of maps of spans. -/
theorem mapπ₀_fst_deltaClassesEquiv {A : SequentialSpectrum.{0}} {D : PositivitySpan signLoopFunctor}
    (u : PositivitySpan.Classes (borelWeakEquivalences ℤˣ) SequentialSpectrum.weakEquivalences D
      (SymmetryType.Stabilization.targetSpan A)) :
    SSet.mapπ₀ (((spanTheories A).obj (op D)).hom ≫ fst _ _)
        (spanClassesEquiv _ A (deltaClassesEquiv D A u)) =
      equivariantClassesEquiv _ _ (hoDelta.map (PositivitySpan.toBulk u)) :=
  (congrArg (fun k => SSet.mapπ₀ k _) (lift_fst (hoPullback.fst _ _) (hoPullback.snd _ _))).trans
    ((mapπ₀_fst_spanClassesEquiv A _).trans (congrArg (equivariantClassesEquiv _ _)
      (toBulk_deltaClassesEquiv u)))

/-- The zero map takes all equivariant maps to one component. -/
theorem mapπ₀_map_zero_eq {X Z W : GSpectrum.{0} ℤˣ} (s t : SSet.π₀ (equivariantMaps X Z)) :
    SSet.mapπ₀ (equivariantMaps.map (𝟙 X) (0 : Z ⟶ W)) s =
      SSet.mapπ₀ (equivariantMaps.map (𝟙 X) (0 : Z ⟶ W)) t := by
  obtain ⟨F, rfl⟩ := (equivariantClassesEquiv _ _).surjective s
  obtain ⟨G, rfl⟩ := (equivariantClassesEquiv _ _).surjective t
  have h (F : BorelHomotopyClasses X Z) : F ≫ (toBorelHomotopyCategory ℤˣ).map (0 : Z ⟶ W) = 0 :=
    (congrArg (F ≫ ·) (Functor.map_zero _ _ _)).trans Limits.comp_zero
  exact (equivariantClassesEquiv_map (𝟙 X) 0 F).symm.trans ((congrArg (fun u =>
    equivariantClassesEquiv X W (_ ≫ u)) ((h F).trans (h G).symm)).trans
      (equivariantClassesEquiv_map (𝟙 X) 0 G))

/-- Smashing with `S^{σ-1}` takes zero to zero. -/
theorem deltaTwistFunctor_map_zero (X Y : GSpectrum.{0} ℤˣ) :
    deltaTwistFunctor.map (0 : X ⟶ Y) = 0 := by
  have h (n : ℕ) (z) : SequentialSpectrum.Hom.app (SequentialSpectrum.suspensionMap
      (0 : X.toSequentialSpectrum ⟶ Y.toSequentialSpectrum)) n z =
        Y.toSequentialSpectrum.suspension.base n := by
    induction z using Quot.ind with
    | _ p => exact Quot.sound ⟨Or.inl rfl, Or.inl rfl⟩
  exact GSpectrum.hom_ext (SequentialSpectrum.hom_ext fun n _ => Path.ext (funext fun _ => h n _))

/-- **There is a theory whose theory with reflection structure does not factor through zero.** -/
theorem exists_fst_ne_zero : ∃ (A : SequentialSpectrum.{0}) (D : PositivitySpan signLoopFunctor)
    (x : SSet.π₀ ((spanTheories A).obj (op D)).left),
      ∀ (Z : GSpectrum.{0} ℤˣ) (s : SSet.π₀ (equivariantMaps (deltaTwistFunctor.obj D.bulk) Z)),
        SSet.mapπ₀ (equivariantMaps.map (𝟙 _) (0 : Z ⟶ barStarTwist A)) s ≠
          SSet.mapπ₀ (((spanTheories A).obj (op D)).hom ≫ fst _ _) x := by
  let S := SequentialSpectrum.sphereSpectrum.{0}
  let D := SymmetryType.Stabilization.targetSpan S
  let Q := toBorelHomotopyCategory ℤˣ
  let f := (targetEval S).bulk
  obtain ⟨z, hz⟩ := ((targetEval_mem S).1 0).2
    (S.loopUnit.homotopyGroupMap 0 SequentialSpectrum.sphereUnit)
  refine ⟨S, D, spanClassesEquiv _ S (deltaClassesEquiv D S (𝟙 _)), fun Z s h =>
    SequentialSpectrum.sphereUnit_ne_one ((S.weakEquivalences_loopUnit 0).1
      (hz.symm.trans (Eq.trans ?_ (map_one _).symm)))⟩
  obtain ⟨F, rfl⟩ := (equivariantClassesEquiv _ _).surjective s
  have e := (equivariantClassesEquiv _ _).injective
    ((equivariantClassesEquiv_map (𝟙 _) 0 F).trans (h.trans (mapπ₀_fst_deltaClassesEquiv _)))
  have h₀ : Q.map (𝟙 _) ≫ F ≫ Q.map 0 = 𝟙 (Q.obj (barStarTwist S)) := e.trans
    ((congrArg hoDelta.map (CategoryTheory.Functor.map_id (Localization.Construction.lift _ _)
      _)).trans (hoDelta.map_id _))
  have h₁ : Q.map f = Q.map 0 := by
    refine (Category.id_comp _).symm.trans ((congrArg (· ≫ Q.map f) h₀.symm).trans ?_)
    rw [Q.map_zero, Q.map_zero, Limits.comp_zero, Limits.comp_zero]
    exact Limits.zero_comp
  exact (DFunLike.congr_fun (homotopyGroupMap_eq_of_map_eq h₁ 0) z).trans
    (SequentialSpectrum.homotopyGroupMap_zero_apply 0 z)

end FurtherNotions.TheorySpaces
