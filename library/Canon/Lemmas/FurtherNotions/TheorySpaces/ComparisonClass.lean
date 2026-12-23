/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.StableHomotopy.ReflectionComparison
import Canon.Lemmas.CategoryTheory.PositivitySpanSquares
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.LevelwiseEquivalence
import Canon.Lemmas.Supplements.TheorySpaces.ComparisonParts
import Canon.Lemmas.FurtherNotions.TheorySpaces.StableClass
import Canon.Lemmas.FurtherNotions.TheorySpaces.TheoryClass

/-!
# The classes that correspond to stable classes

The map from the space of stable theories to that of reflection positive theories takes each
component to one component.  The theory with reflection structure of the image of a stable class `u`
is the composite of the second map `Σⁿ MTH_n^β → MTH^γ` of the sequence (8.1) with the twist of `u`,
its positive theory the restriction of `u` to `Σ^{n-1} MTH_{n-1}`.

See more: Freed, Hopkins, *Reflection positivity and invertible topological phases*, Section 8.

## Main results

* `SymmetryType.Stabilization.ReflectionLift.existsUnique_isComparisonClass`: each stable class has
  exactly one image.
* `SymmetryType.Stabilization.ReflectionLift.reflectionPart_of_isComparisonClass`: its theory with
  reflection structure.
* `SymmetryType.Stabilization.ReflectionLift.positivePart_of_isComparisonClass`: its positive
  theory.
-/

noncomputable section

open CategoryTheory HigherCat CobordismProgram Supplements FurtherNotions.TheorySpaces

namespace SymmetryType.Stabilization.ReflectionLift

open FurtherTheory.FusionLoops.HigherCat (mapπ₀_eq_of_homotopyClass_mk_eq)
open FurtherNotions.ReflectionComparison (hoGamma hoDelta gammaTwistToSignLoop_naturality)

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  {T : S.Stabilization}

/-- **Each stable class corresponds to exactly one reflection positive class.** -/
theorem existsUnique_isComparisonClass
    (u : SequentialSpectrum.HomotopyClasses T.madsenTillmann (theoryTarget m andersonDual)) :
    ∃! x : SSet.π₀ (reflectionPositiveTheories T), IsComparisonClass u x := by
  obtain ⟨f, hf⟩ := Quot.exists_rep (comparison T)
  refine ⟨_, ⟨f, hf, rfl⟩, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  exact congrFun (mapπ₀_eq_of_homotopyClass_mk_eq (hg.trans hf.symm)) _

variable {A : SequentialSpectrum.{0}}

/-- On the stable span a class of maps of spans to that of a target has as its bulk part the twist
of its stable class, read along the equivalence `MTH^β ≅ MTH^γ`. -/
theorem toBulk_stableClassesEquiv_symm (u : SequentialSpectrum.HomotopyClasses T.madsenTillmann A) :
    (GSpectrum.toBorelHomotopyCategory ℤˣ).map (T.toEquivariantMadsenTillmann 0) ≫
        PositivitySpan.toBulk ((T.reflectionLift.stableClassesEquiv A).symm u) =
      (toStableSpan T).1.2 ≫
        hoGamma.map ((Action.trivialHomotopyFunctor ℤˣ).map u) := by
  let L := T.reflectionLift
  let Q := GSpectrum.toBorelHomotopyCategory ℤˣ
  let P := SequentialSpectrum.toHomotopyCategory
  let Ω := GSpectrum.hoSignLoop
  let y := (L.stableClassesEquiv A).symm u
  let G := hoGamma.map ((Action.trivialHomotopyFunctor ℤˣ).map u)
  let i := Localization.Construction.wIso L.stableSpan.incl L.borelWeakEquivalences_stableSpan_incl
  let s := Localization.Construction.wIso (stableTwistToShift T)
    borelWeakEquivalences_stableTwistToShift
  obtain ⟨b, h₁, h₂⟩ := PositivitySpan.exists_boundary (F := GSpectrum.signLoopFunctor)
    (WC := GSpectrum.borelWeakEquivalences ℤˣ) (WD := SequentialSpectrum.weakEquivalences)
    (fun _ _ f hf => (GSpectrum.borelWeakEquivalences ℤˣ).Q_inverts
      (GSpectrum.signLoopFunctor.map f)
      ((SequentialSpectrum.weakEquivalences_loopMap_iff f).2 hf)) y
  have hy : SequentialSpectrum.hoSuspension.map u =
      P.map T.madsenTillmannShift ≫ PositivitySpan.toPositive y :=
    (congrArg SequentialSpectrum.hoSuspension.map
      ((L.stableClassesEquiv A).apply_symm_apply u)).symm.trans
        (hoSuspension_map_stableClassesEquiv L y)
  have hs : s.hom = Q.map (gammaTwistToSignLoop T.madsenTillmann) ≫
      Ω.map (P.map T.madsenTillmannShift) :=
    (Q.map_comp _ _).trans (congrArg (Q.map (gammaTwistToSignLoop T.madsenTillmann) ≫ ·)
      ((Category.id_comp _).trans rfl).symm)
  have hA : IsIso (Q.map (gammaTwistToSignLoop A)) :=
    MorphismProperty.Q_inverts _ _ (borelWeakEquivalences_gammaTwistToSignLoop A)
  have hb : b = Q.map L.stableSpan.proj ≫ s.inv ≫ G := by
    refine (cancel_mono (Q.map (gammaTwistToSignLoop A))).1 (Eq.trans h₂ ?_)
    have h₃ : G ≫ Q.map (gammaTwistToSignLoop A) = s.hom ≫ Ω.map (PositivitySpan.toPositive y) := by
      refine (gammaTwistToSignLoop_naturality u).trans ((congrArg (_ ≫ ·) ((congrArg Ω.map hy).trans
        (Ω.map_comp _ _))).trans ((Category.assoc _ _ _).symm.trans ?_))
      exact congrArg (· ≫ Ω.map (PositivitySpan.toPositive y)) hs.symm
    refine Eq.symm ((Category.assoc _ _ _).trans (congrArg (Q.map L.stableSpan.proj ≫ ·)
      ((Category.assoc _ _ _).trans ((congrArg (s.inv ≫ ·) h₃).trans ?_))))
    exact s.inv_hom_id_assoc _
  have hi : i.hom ≫ PositivitySpan.toBulk y = b :=
    h₁.trans ((congrArg (b ≫ ·) (Q.map_id _)).trans (Category.comp_id b))
  refine Eq.trans (congrArg (Q.map (T.toEquivariantMadsenTillmann 0) ≫ ·)
    ((Iso.eq_inv_comp i).2 (hi.trans hb))) ?_
  exact Eq.symm ((Category.assoc _ _ _).trans (congrArg (Q.map L.stageToStableSpan.bulk ≫ ·)
    ((Category.assoc _ _ _).trans (congrArg (i.inv ≫ ·) (Category.assoc _ _ _)))))

/-- **The theory with reflection structure of a class that corresponds to `u`** is the composite of
the second map `Σⁿ MTH_n^β → MTH^γ` of (8.1) with the twist of `u`, smashed with `S^{σ-1}`. -/
theorem reflectionPart_of_isComparisonClass
    {u : SequentialSpectrum.HomotopyClasses T.madsenTillmann (theoryTarget m andersonDual)}
    {x : SSet.π₀ (reflectionPositiveTheories T)} (h : IsComparisonClass u x) :
    SSet.mapπ₀ (bulkPart _ (T.reflectionLift.span 0)) x = equivariantClassesEquiv _ _
      (hoDelta.map ((toStableSpan T).1.2 ≫
        hoGamma.map ((Action.trivialHomotopyFunctor ℤˣ).map u))) := by
  have h₁ : T.reflectionLift.comparisonMap u =
      theoryClass (T.reflectionLift.span 0) (theoryTarget m andersonDual) x :=
    (isImageUnder_comparisonInto_iff_comparisonMap_eq T.reflectionLift andersonDual u x).1 h
  refine (mapπ₀_bulkPart (T.reflectionLift.span 0) x).trans
    (congrArg (fun y => equivariantClassesEquiv _ _ (hoDelta.map y)) ?_)
  exact (congrArg PositivitySpan.toBulk h₁.symm).trans
    ((PositivitySpan.toBulk_restrict _ _).trans (toBulk_stableClassesEquiv_symm u))

/-- **The positive theory of a class that corresponds to `u`** is the restriction of `u` along
`Σ^{n-1} MTH_{n-1} → MTH`. -/
theorem positivePart_of_isComparisonClass
    {u : SequentialSpectrum.HomotopyClasses T.madsenTillmann (theoryTarget m andersonDual)}
    {x : SSet.π₀ (reflectionPositiveTheories T)} (h : IsComparisonClass u x) :
    SSet.mapπ₀ (TheorySpaces.positiveMap T) x =
      componentOfClass (SequentialSpectrum.toHomotopyCategory.map (T.lowerToStable 0) ≫ u) := by
  obtain ⟨f, hf, rfl⟩ := h
  obtain ⟨-, -, -, h⟩ := TheorySpaces.exists_comparison_parts T
  rw [← hf] at h
  exact (SSet.mapπ₀_comp_apply _ _ _).symm.trans
    ((congrFun (mapπ₀_eq_of_homotopyClass_mk_eq h) _).trans (componentOfClass_map_comp _ _).symm)

end SymmetryType.Stabilization.ReflectionLift
