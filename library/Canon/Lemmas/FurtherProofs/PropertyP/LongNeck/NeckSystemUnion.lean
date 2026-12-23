/-
The critical points of necks with several components, and of necks with the opposite frame.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.LoopUnion
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.GluingFamily
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ReversedTime
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SteepUnion

/-!
# Necks with several components

A neck whose slices have several components has one critical point for each choice of critical
points on the components, whose level is the sum of theirs.

## Main results

* `FurtherProofs.PropertyP.SliceTerm.IsNeckSystem.neg`: the opposite frame.
* `FurtherProofs.PropertyP.SliceTerm.exists_isNeckSystem_union`: disjoint unions.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory Function

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [MulAction (Fin 2 → ℤˣ) N] {f : Fin 3 → (y : N) → TangentSpace J y}
  {hf : IsLocalFrameOn J E ∞ f univ}

section Opposite

variable {hf' : IsLocalFrameOn J E ∞ (fun i y => -f i y) univ} {S : SliceTerm hf pairTwist}
  {S' : SliceTerm hf' pairTwist} (hS : ∀ A, S'.toFun (-A) = S.toFun A) {κ : Type*}
  {x : κ → Fin 3 → N → ℍ[ℝ]} {m : κ → ℝ} {V : Set N}
include hS

/-- **The critical points of a neck** with the opposite frame. -/
theorem SliceTerm.IsNeckSystem.neg (h : S.IsNeckSystem V x m) :
    S'.IsNeckSystem V (fun k => -x k) fun k => -m k where
  isQuietSystem := h.isQuietSystem.neg hS
  eq_of_isGaugeEquivalent := fun ⟨u, hu, hux⟩ => h.eq_of_isGaugeEquivalent
    ⟨u, hu, neg_injective ((gaugeTransform_neg_frame u _).symm.trans hux)⟩
  isSteep := h.isSteep.neg hS
  exists_abs_function_le := by
    obtain ⟨β, hβ⟩ := h.exists_abs_function_le
    refine ⟨β, fun B hB => ?_⟩
    have h1 : S'.function B = -S.function (-B) := by
      have h2 : ∀ B, S'.toFun B = S.toFun (-B) := fun B => by rw [← hS, neg_neg]
      simp only [SliceTerm.function, h2, ← smul_neg, frameVolume_neg_frame hf, Pi.neg_apply,
        inner_neg_right, Finset.sum_neg_distrib, integral_neg, intervalIntegral.integral_neg,
        neg_neg]
    rw [h1, abs_neg]
    exact hβ _ hB.neg
  inter_connectedComponent_nonempty := h.inter_connectedComponent_nonempty

end Opposite

/-- **The critical points of a neck with several components.** -/
theorem SliceTerm.exists_isNeckSystem_union [BoundarylessManifold J N] [CompactSpace N] [T2Space N]
    {ι : Type*} [Fintype ι] {K : ι → Type*} [∀ l, TopologicalSpace (K l)]
    [∀ l, ChartedSpace H (K l)] [∀ l, IsManifold J ∞ (K l)] [∀ l, MeasurableSpace (K l)]
    [∀ l, BorelSpace (K l)] [∀ l, BoundarylessManifold J (K l)] [∀ l, CompactSpace (K l)]
    [∀ l, T2Space (K l)] [∀ l, MulAction (Fin 2 → ℤˣ) (K l)]
    {e : ∀ l, Fin 3 → (y : K l) → TangentSpace J y} {he : ∀ l, IsLocalFrameOn J E ∞ (e l) univ}
    {ht : IsTwist f pairTwist} {ht' : ∀ l, IsTwist (e l) pairTwist} {φ : ∀ l, K l → N}
    {V : ∀ l, Set (K l)} (h : ∀ l, IsFrameEmbedding J J (Fin 2 → ℤˣ) (e l) f (φ l))
    (hb : Bijective fun p : Σ l, K l => φ p.1 p.2) {P : ∀ l, SliceTerm (he l) pairTwist}
    (hP : ∀ l, (P l).IsLoopSum (ht' l) (V l)) {κ : ι → Type*} {x : ∀ l, κ l → Fin 3 → K l → ℍ[ℝ]}
    {m : ∀ l, κ l → ℝ} (hx : ∀ l, (P l).IsNeckSystem (V l) (x l) (m l)) :
    ∃ (S : SliceTerm hf pairTwist) (X : (∀ l, κ l) → Fin 3 → N → ℍ[ℝ]),
      S.IsLoopSum ht (⋃ l, φ l '' V l) ∧
      S.IsNeckSystem (⋃ l, φ l '' V l) X (fun c => ∑ l, m l (c l)) ∧
      (∀ l A i y, S.toFun A i (φ l y) = (P l).toFun (fun i y => A i (φ l y)) i y) ∧
      (∀ l A a i y, S.deriv A a i (φ l y) =
        (P l).deriv (fun i y => A i (φ l y)) (fun i y => a i (φ l y)) i y) ∧
      ∀ c l i y, X c i (φ l y) = x l (c l) i y := by
  obtain ⟨S, hS, hS1, hS2⟩ := SliceTerm.exists_isLoopSum_union h hb hP hf ht
  obtain ⟨X, hX, hX1⟩ := SliceTerm.exists_isQuietSystem_union h hb hS1 fun l => (hx l).isQuietSystem
  refine ⟨S, X, hS, ⟨hX, fun {c c'} hc => funext fun l => ?_,
    SliceTerm.isSteep_union h hb hS1 hX1 fun l => (hx l).isSteep, ?_, fun z => ?_⟩, hS1, hS2, hX1⟩
  · obtain ⟨u, hu, huX⟩ := hc
    refine (hx l).eq_of_isGaugeEquivalent ⟨_, (h l).comp_mem_gaugeGroup hu, funext₂ fun i y => ?_⟩
    have h1 := (h l).gaugeTransform_apply hu (X c) i y
    rw [huX, hX1, show (fun i y => X c i (φ l y)) = x l (c l) from funext₂ fun i y => hX1 c l i y]
      at h1
    exact h1
  · choose β hβ using fun l => (hx l).exists_abs_function_le
    refine ⟨∑ l, β l, fun B hB => ?_⟩
    rw [SliceTerm.function_union h hb hS1 hB]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => hβ l _ fun i =>
      ⟨(hB i).1.comp (h l).isLocalDiffeomorph.contMDiff, fun _ => (hB i).2.1 _, fun g y =>
        (congrArg (B i) ((h l).map_smul g y)).trans ((hB i).2.2 g _)⟩)
  · obtain ⟨⟨l, y⟩, rfl⟩ := hb.2 z
    obtain ⟨y', hy', hyy'⟩ := (hx l).inter_connectedComponent_nonempty y
    exact ⟨φ l y', mem_iUnion.2 ⟨l, y', hy', rfl⟩, (h l).isLocalDiffeomorph.contMDiff.continuous
      |>.image_connectedComponent_subset y ⟨y', hyy', rfl⟩⟩

end FurtherProofs.PropertyP
