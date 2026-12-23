/-
Regular families in classes of equations with unique continuation.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.GluedFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.RelativeRegular

/-!
# Classes of equations with unique continuation

Let a class of metrics and terms on a four-manifold with ends consist of equations with unique
continuation from the ends, and let it contain their sums with terms which begin late on the ends.
If a family of equations in the class is regular near the frontier of an open set of parameters,
then small perturbations on the ends make it regular on this set, and it stays in the class.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsContinuationClass W 𝒟 R`: such classes.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.isContinuationClass_slicedData`: sliced
  terms.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.isPathClosed_continuationData`: paths between
  equations with unique continuation.
* `FurtherProofs.InstantonKnot.Family.IsIn.exists_isRegularTo`: the regular families.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter Function
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {κ : Type} {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε} {R : ℝ}

namespace QuaternionBundle.Ends

/-- The equations in the class `𝒟` have unique continuation from the ends `W`.  The class contains
their sums with perturbations which begin on the ends after the time `R`. -/
structure IsContinuationClass (W : F.Ends N ε)
    (𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))) (R : ℝ) : Prop where
  subset : 𝒟 ⊆ W.continuationData R
  add_mem {G : T.Stretch} {τ : (M → FormSpace) → M → FormSpace} {q : Perturbation F} :
    (G, τ) ∈ 𝒟 → (∀ x ∈ q.support, R ≤ W.time x) → W.IsLate q.toFun R →
      (G, fun A => τ A + q.toFun A) ∈ 𝒟

/-- **All equations with unique continuation.** -/
theorem isContinuationClass_continuationData : W.IsContinuationClass (W.continuationData R) R :=
  ⟨subset_rfl, fun h _ hq => mem_continuationData_add (c := 1) h hq fun _ _ => by
    rw [one_smul, Pi.add_apply]⟩

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
include hM

/-- **Sliced data.** -/
theorem isContinuationClass_slicedData : W.IsContinuationClass (W.slicedData R) R := by
  refine ⟨slicedData_subset hM, ?_⟩
  rintro G τ q ⟨r, r', h0, hrr', hr', η, Ω, t, N', J', h1, h2⟩ - hq
  exact ⟨r, r', h0, hrr', hr', η, _, t, N', J', h1.inter_lt h0 hrr',
    (h2.mono inter_subset_left).add (hq.isSliced h1 h0 hrr' hr')⟩

/-- **Equations with unique continuation are joined by paths.** -/
theorem isPathClosed_continuationData [J.Boundaryless] [∀ k, PreconnectedSpace (N k).Slice]
    {Q : Perturbation F} (hQ : W.IsLate Q.toFun R) : Q.IsPathClosed (W.continuationData R) where
  switch_mem {G τ τ' c} h _ hτ := mem_continuationData_add (c := c) h
    (hQ.const_smul (1 - c)) fun A x => by
      rw [hτ]
      module
  mean_mem := by
    rintro G G' G'' τ τ' c ⟨⟨r, h0, h1, h2⟩, -⟩ ⟨⟨r', -, h1', h2'⟩, -⟩ - hG
    refine slicedData_subset hM (mem_slicedData_of_isLate hQ (R := max r r') (fun x hx => ?_)
      (h0.trans (le_max_left _ _)) (max_lt h1 h1'))
    rw [hG, h2 x ((le_max_left _ _).trans_lt hx), h2' x ((le_max_right _ _).trans_lt hx),
      ← add_smul, sub_add_cancel, one_smul]

end QuaternionBundle.Ends

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  {P : Family F Λ} {Q : Perturbation F} {U V : Set Λ} {k : ℤ}
  {𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))} [BoundarylessManifold I M]
  [SigmaCompactSpace M] [T2Space M] [J.Boundaryless] [Finite κ]

/-- **Regular families** in a class of equations with unique continuation, near a given family. -/
theorem Family.IsIn.exists_isRegularTo (hP : P.IsIn W Q 𝒟) (h𝒟 : W.IsContinuationClass 𝒟 R)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hN : ∀ k, (N k).term.IsRegular) [∀ k, Finite (N k).CriticalClass]
    (h𝓣 : ∀ k, ∃ 𝓣 : Set (SliceTerm (N k).bundle), 𝓣.Countable ∧ SliceTerm.Detects 𝓣)
    (hU : IsOpen U) (hUc : IsCompact (closure U)) (hV : IsOpen V) (hUV : frontier U ⊆ V)
    (hk : k ≤ 1) (hr : ∀ x, (P.problem fun _ _ => ()).IsRegularTo
      {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ V} k) :
    ∃ P' : Family F (Λ × ℝ), P'.IsIn W Q 𝒟 ∧ (∀ l, P'.AgreesAt (l, 0) P l) ∧
      (∃ K ⊆ U, IsCompact K ∧ ∀ l ∉ K, ∀ t, P'.AgreesAt (l, t) P l) ∧ ∀ (n : ℕ) (x),
        ((P'.comp (f := fun l => (l, (n + 1 : ℝ)⁻¹)) (by fun_prop)).problem
          fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ closure U} k := by
  obtain ⟨R₁, hR₁⟩ := (P.isCompact_core.image W.isEndSystem.contMDiff.continuous).bddAbove
  obtain ⟨R₂, hR₂⟩ := hP.isAdapted
  obtain ⟨R', hR, hRR₁, hRR₂⟩ : ∃ R', R ≤ R' ∧ R₁ ≤ R' ∧ R₂ ≤ R' :=
    ⟨max R (max R₁ R₂), by simp, by simp, by simp⟩
  have hc (x) (hx : x ∈ P.core) : W.time x ≤ R' := (hR₁ ⟨x, hx, rfl⟩).trans hRR₁
  choose 𝓣 h𝓣 hd using h𝓣
  obtain ⟨D, hD⟩ := W.exists_isDetecting h𝓣 R'
  have hPD : Disjoint P.core D.domain := disjoint_left.2 fun x hx hx' =>
    (hc x hx).not_gt (hD.lt_time hx')
  obtain ⟨S, hS, hS', h0, hK, h⟩ := hP.toIsOver.exists_isRegularTo hPD hD.isLocalOver hM hN hU hUc
    hV hUV (isUniversallyRegular_of_mem_continuationData hPD (fun l _ =>
      QuaternionBundle.Ends.continuationData_mono hR (h𝒟.subset (hP.mem l))) hc
        (fun k A hA t y ht => hR₂ k A hA t y (hRR₂.trans_lt ht)) hM hN hD hd) hk hr
  refine ⟨S, ⟨hS, fun z => ?_⟩, h0, hK, h⟩
  obtain ⟨h1, a, w, h2⟩ := hS' z
  rw [h1, show S.term z = fun A => P.term z.1 A + (a • D.perturbation w).toFun A from funext h2]
  exact h𝒟.add_mem (hP.mem z.1) (fun x hx => hR.trans (hD.lt_time hx).le)
    (((QuaternionBundle.Ends.isLate_of_isDetecting hD w).const_smul a).mono fun x hx =>
      hx.trans_le hR)

end FurtherProofs.InstantonKnot
