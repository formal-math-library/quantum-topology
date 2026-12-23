/-
Regular solutions of two equations over an orbifold with ends which correspond to each other.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.GluedFamily
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.Matched
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.LiftedStabilizers

/-!
# Corresponding solutions

If an equation on a four-orbifold with ends changes a little, its regular solutions stay.  They keep
their limits, and they are carried to each other by automorphisms of the bundle as before.

## Main definitions

* `FurtherProofs.Orbifold.Family.member P l`: the member of the family for one parameter.
* `FurtherProofs.Orbifold.Family.Corresponds P P' W G r`: the solutions of `P` and `P'` correspond
  to each other by `r`.
-/

open scoped Manifold ContDiff Quaternion
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- The member of the family for one parameter. -/
abbrev member {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] (P : Family F Λ) (l : Λ) :
    Family F Unit :=
  P.comp (f := fun _ => l) contDiff_const

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}

/-- The regular solutions of `P` and `P'` with limits at the ends correspond to each other by `r`:
corresponding ones have the same limits, and they are carried to each other by automorphisms whose
slices are in `G` at the same time.  The same automorphisms keep their classes. -/
structure Corresponds (P P' : Family F Unit) (W : F.Ends N ε)
    (G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]))
    (r : (M → FormSpace) → (M → FormSpace) → Prop) : Prop where
  mem_withLimits_iff {A A' : M → FormSpace} : r A A' → ∀ x, A ∈ W.withLimits x ↔ A' ∈ W.withLimits x
  isAsymptotic_iff {A A' : M → FormSpace} : r A A' → ∀ a, W.IsAsymptotic A a ↔ W.IsAsymptotic A' a
  areSymmetric_iff {A A' B B' : M → FormSpace} : r A A' → r B B' →
    (F.AreSymmetric (W.symmetries G) A B ↔ F.AreSymmetric (W.symmetries G) A' B')
  isGaugeEquivalent_carry_iff {A A' : M → FormSpace} {U b} : r A A' → U ∈ W.symmetries G →
    ∀ h : F.IsTurn F U b, F.IsGaugeEquivalent (h.carry A) A ↔ F.IsGaugeEquivalent (h.carry A') A'
  exists_right {A : M → FormSpace} {x} :
    ((), A) ∈ (P.problem fun _ _ => ()).solutions {z | z.2 ∈ W.withLimits x} →
      (P.problem fun _ _ => ()).IsRegular ((), A) → ∃ A',
        (P'.problem fun _ _ => ()).IsSolution ((), A') ∧
          (P'.problem fun _ _ => ()).IsRegular ((), A') ∧ r A A'
  exists_left {A' : M → FormSpace} {x} :
    ((), A') ∈ (P'.problem fun _ _ => ()).solutions {z | z.2 ∈ W.withLimits x} →
      (P'.problem fun _ _ => ()).IsRegular ((), A') → ∃ A,
        (P.problem fun _ _ => ()).IsSolution ((), A) ∧
          (P.problem fun _ _ => ()).IsRegular ((), A) ∧ r A A'

/-- Solutions correspond in both directions. -/
theorem Corresponds.symm {P P' : Family F Unit} {W : F.Ends N ε}
    {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
    {r : (M → FormSpace) → (M → FormSpace) → Prop} (h : P.Corresponds P' W G r) :
    P'.Corresponds P W G (flip r) :=
  ⟨fun h1 x => (h.mem_withLimits_iff h1 x).symm, fun h1 a => (h.isAsymptotic_iff h1 a).symm,
    fun h1 h2 => (h.areSymmetric_iff h1 h2).symm,
    fun h1 hU h2 => (h.isGaugeEquivalent_carry_iff h1 hU h2).symm, h.exists_left, h.exists_right⟩

/-- **Automorphisms of slices** which extend for the solutions of one equation do so for those of
the other one. -/
theorem Corresponds.liftsStabilizers {P P' : Family F Unit} {W : F.Ends N ε}
    {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
    {r : (M → FormSpace) → (M → FormSpace) → Prop} (h : P.Corresponds P' W G r) {k : κ}
    {Z : Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} (hP : P.LiftsStabilizers W G k Z) :
    P'.LiftsStabilizers W G k Z := fun hA hr u hu => by
  obtain ⟨A, hA₁, hA₂, h1⟩ := h.exists_left hA hr
  obtain ⟨U, hU, hUu, b, hb, h2⟩ := hP ⟨hA₁, (h.mem_withLimits_iff h1 _).2 hA.2⟩ hA₂ u hu
  exact ⟨U, hU, hUu, b, hb, (h.isGaugeEquivalent_carry_iff h1 hU.1 hb).1 h2⟩

end FurtherProofs.Orbifold.Family
