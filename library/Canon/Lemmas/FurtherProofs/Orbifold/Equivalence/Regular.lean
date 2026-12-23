/-
Regular solutions of isomorphic problems over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Isomorphism
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Regular
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Limits
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Transfer

/-!
# Regular solutions of isomorphic problems over orbifolds

Isomorphic problems have the same regular solutions.

## Main results

* `FurtherProofs.Orbifold.Problem.Isomorphism.isRegularTo_iff`: problems whose solutions of small
  dimension are regular.
* `FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence.IsImage.isRegularTo_inter_iff`,
  `FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence.IsImage.isRegularTo_iff`: **images of
  regular problems are regular**.
-/

open scoped Manifold Quaternion
open Set Function MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [OrbifoldSpace I' N]
  [MeasurableSpace N] [BorelSpace N] {T' : MetricFrame I' N 4} {Λ Φ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]

/-- **Isomorphic problems** are regular up to the same dimension. -/
theorem Problem.Isomorphism.isRegularTo_iff
    {V D V' D' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup D]
    [InnerProductSpace ℝ D] [FiniteDimensional ℝ D] {𝒯 : Theory T V D} [NormedAddCommGroup V']
    [NormedSpace ℝ V'] [NormedAddCommGroup D'] [InnerProductSpace ℝ D'] [FiniteDimensional ℝ D']
    {𝒯' : Theory T' V' D'} {P : Problem 𝒯 Λ Φ} {P' : Problem 𝒯' Λ Φ} (e : P.Isomorphism P')
    {K : Set (Λ × (N → V'))} {k : ℤ} :
    P'.IsRegularTo K k ↔ P.IsRegularTo (e.pairs ⁻¹' K) k := by
  have h1 (z : Λ × (M → V)) : e.pairs z ∈ P'.solutions K ↔ z ∈ P.solutions (e.pairs ⁻¹' K) :=
    and_congr_left' (e.isSolution_iff z.1 z.2)
  have h2 (l : Λ) (L : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ) :
      Surjective (e.operators l L) ↔ Surjective L :=
    (EquivLike.comp_surjective _ ((e.values l).prodCongr (.refl ℝ Φ))).trans
      (EquivLike.surjective_comp ((ContinuousLinearEquiv.refl ℝ Λ).prodCongr e.jets).symm _)
  refine e.pairs.forall_congr_right.symm.trans (forall_congr' fun z => ?_)
  rw [h1]
  refine forall_congr' fun hz => ?_
  refine ⟨fun h L hL hF hk => ?_, fun h L hL hF hk => ?_⟩
  · obtain ⟨L', hL', hF', hi⟩ := (e.hasDimension_iff hz.1).2 ⟨L, hL, hF, rfl⟩
    obtain rfl := hL'.linearization_eq.symm.trans
      ((e.isLinearization_pairs_iff hz.1).2 hL).linearization_eq
    exact (h2 _ _).1 (h _ hL' hF' (hi.trans_le hk))
  · obtain ⟨L', hL', hF', hi⟩ := (e.hasDimension_iff hz.1).1 ⟨L, hL, hF, rfl⟩
    obtain rfl := hL.linearization_eq.symm.trans
      ((e.isLinearization_pairs_iff hz.1).2 hL').linearization_eq
    exact (h2 _ _).2 (h _ hL' hF' (hi.trans_le hk))

namespace QuaternionBundle.IsEquivalence.IsImage

variable [I.Boundaryless] [I'.Boundaryless] [T2Space M] [T2Space N] {E₀ : Type*}
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀] [MeasurableSpace E₀]
  [BorelSpace E₀] {H₀ : Type*} [TopologicalSpace H₀] {J : ModelWithCorners ℝ E₀ H₀} [J.Boundaryless]
  {κ : Type*} {S : κ → SliceDatum J} {ε : κ → ℝ} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {j : OpenPartialHomeomorph N M} {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set N}
  {h : F'.IsEquivalence F j U K} {P : Problem F.theory Λ Φ} {P' : Problem F'.theory Λ Φ}
  (hP : h.IsImage P P') (hc : ∀ y, Continuous fun l => (P.metric l).toFun y)
  (hc' : ∀ x, Continuous fun l => (P'.metric l).toFun x) {W : F.Ends S ε} {W' : F'.Ends S ε} {R : ℝ}
  (hj : ∀ k t y, R < ε k * t → j ((W'.endAt k).map (t, y)) = (W.endAt k).map (t, y))
  {x : ∀ k, (S k).CriticalClass} {k : ℤ}
include hP hc hc' hj

/-- **Images of regular problems are regular**, also for some of the parameters. -/
theorem isRegularTo_inter_iff {L : Set Λ} :
    P'.IsRegularTo {z | z.2 ∈ W'.withLimits x ∧ z.1 ∈ L} k ↔
      P.IsRegularTo {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ L} k := by
  have h1 : (hP.transfer hc hc').isomorphism.pairs ⁻¹' {z | z.2 ∈ W'.withLimits x ∧ z.1 ∈ L} =
      {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ L} :=
    ext fun z => and_congr_left' (h.carry_mem_withLimits hj)
  rw [← h1]
  exact (hP.transfer hc hc').isomorphism.isRegularTo_iff

/-- **Images of regular problems are regular.** -/
theorem isRegularTo_iff :
    P'.IsRegularTo {z | z.2 ∈ W'.withLimits x} k ↔ P.IsRegularTo {z | z.2 ∈ W.withLimits x} k := by
  simpa using hP.isRegularTo_inter_iff hc hc' hj (L := univ)

end QuaternionBundle.IsEquivalence.IsImage

end FurtherProofs.Orbifold
