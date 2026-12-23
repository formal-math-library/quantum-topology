import Canon.AlgebraicTopology.StableHomotopy.ReflectionComparison
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.LevelwiseEquivalence

/-!
# The comparison of components on the stable span

The map (8.18) is restriction from the stable span to dimension `n`, read on stable theories. So the
class `x` is the image of the stable class `u` exactly when some component of the theories on the
stable span has a positive part of class `u` and restricts to `x`.

## Main statements

* `Supplements.TheorySpaces.precomp_comparisonInto`
* `FurtherNotions.TheorySpaces.mapπ₀_comparisonInto`
* `FurtherNotions.TheorySpaces.isImageUnder_comparisonInto_iff`
-/

open CategoryTheory HigherCat CobordismProgram
open FurtherTheory.FusionLoops.HigherCat (mapπ₀_eq_of_homotopyClass_mk_eq)

universe u

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  {T : S.Stabilization} (L : T.ReflectionLift) (J : SequentialSpectrum.{0})

namespace Supplements.TheorySpaces

open FurtherNotions.TheorySpaces

/-- Two classes of maps that become maps `r` and `r'` after composition with `s` and with an
equivalence `s'` correspond when `s` and `r` correspond to `s'` and `r'`. -/
theorem postcomp_eq_precomp_of_comm {X X' M M' Z Z' : SSet.{u}} [SSet.KanComplex Z] {s : X ⟶ M}
    {s' : X' ⟶ M'} (hs' : IsWeakEquivalence s') {r : X ⟶ Z} {r' : X' ⟶ Z'} {c : HomotopyClass M Z}
    {c' : HomotopyClass M' Z'} (hc : HomotopyClass.precomp s _ c = HomotopyClass.mk r)
    (hc' : HomotopyClass.precomp s' _ c' = HomotopyClass.mk r') {a : M' ⟶ M} {b : Z' ⟶ Z}
    {x : X' ⟶ X} (ha : s' ≫ a = x ≫ s) (hb : r' ≫ b = x ≫ r) :
    HomotopyClass.postcomp _ b c' = HomotopyClass.precomp a _ c := by
  refine (hs' Z).1 ?_
  obtain ⟨f, rfl⟩ := HomotopyClass.mk_surjective c
  obtain ⟨f', rfl⟩ := HomotopyClass.mk_surjective c'
  have h₁ := HomotopyClass.mk_comp_congr_left hc' b
  have h₂ := HomotopyClass.mk_comp_congr_right x hc
  simp only [HomotopyClass.postcomp_mk, HomotopyClass.precomp_mk, Category.assoc] at h₁ h₂ ⊢
  rw [h₁, hb, ← h₂, reassoc_of% ha]

/-- On the theories on the stable span the map (8.18) is restriction to dimension `n`. -/
theorem precomp_comparisonInto :
    HomotopyClass.precomp (stablePart L (theoryTarget m J)) _ (comparisonInto L J) =
      HomotopyClass.mk (positivityPullback.restrict (deltaSpan.map L.stageToStableSpan) _) :=
  (Equiv.ofBijective _ (isWeakEquivalence_stablePart L (theoryTarget m J)
    (theoriesInto L J))).apply_symm_apply _

end Supplements.TheorySpaces

namespace FurtherNotions.TheorySpaces

variable {J}

/-- On the theories on the stable span the map (8.18) is restriction to dimension `n`. -/
theorem mk_stablePart_comp {f : spectrumMaps T.madsenTillmann (theoryTarget m J) ⟶ theoriesInto L J}
    (hf : HomotopyClass.mk f = comparisonInto L J) :
    HomotopyClass.mk (stablePart L (theoryTarget m J) ≫ f) =
      HomotopyClass.mk (positivityPullback.restrict (deltaSpan.map L.stageToStableSpan) _) :=
  (congrArg (HomotopyClass.precomp (stablePart L (theoryTarget m J)) _) hf).trans
    (Supplements.TheorySpaces.precomp_comparisonInto L J)

/-- The effect of the map (8.18) on components. -/
theorem mapπ₀_comparisonInto
    {f : spectrumMaps T.madsenTillmann (theoryTarget m J) ⟶ theoriesInto L J}
    (hf : HomotopyClass.mk f = comparisonInto L J)
    (z : SSet.π₀ (positivityPullback (deltaSpan.obj L.stableSpan) (theoryTarget m J))) :
    SSet.mapπ₀ f (SSet.mapπ₀ (stablePart L (theoryTarget m J)) z) =
      SSet.mapπ₀ (positivityPullback.restrict (deltaSpan.map L.stageToStableSpan) _) z :=
  (SSet.mapπ₀_comp_apply _ _ z).symm.trans
    (congrFun (mapπ₀_eq_of_homotopyClass_mk_eq (mk_stablePart_comp L hf)) z)

/-- **The comparison relation on the stable span.** -/
theorem isImageUnder_comparisonInto_iff
    (u : SequentialSpectrum.HomotopyClasses T.madsenTillmann (theoryTarget m J))
    (x : SSet.π₀ (theoriesInto L J)) : IsImageUnder (comparisonInto L J) u x ↔
      ∃ z : SSet.π₀ (positivityPullback (deltaSpan.obj L.stableSpan) (theoryTarget m J)),
        SSet.mapπ₀ (stablePart L _) z = componentOfClass u ∧
          SSet.mapπ₀ (positivityPullback.restrict (deltaSpan.map L.stageToStableSpan) _) z = x := by
  constructor
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨z, hz⟩ := (isWeakEquivalence_stablePart L (theoryTarget m J)).bijective_mapπ₀.2
      (componentOfClass u)
    exact ⟨z, hz, (mapπ₀_comparisonInto L hf z).symm.trans (congrArg (SSet.mapπ₀ f) hz)⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨f, hf⟩ := Quot.exists_rep (comparisonInto L J)
    exact ⟨f, hf, (congrArg (SSet.mapπ₀ f) hz.symm).trans (mapπ₀_comparisonInto L hf z)⟩

end FurtherNotions.TheorySpaces
