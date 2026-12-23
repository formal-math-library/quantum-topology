/-
Solutions on sequences of four-manifolds with lower bounds of indices.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.Dimensions
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.EndSegments
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.Partial
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.DimensionsFrom
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.RegularFamily

/-!
# Dimensions from indices

On a sequence of four-manifolds with cylindrical ends there is a lower bound of the indices of
solutions up to late times on the ends.  Then it bounds the dimensions of solutions from below.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.HasIndicesFrom.eventually_hasDimensionsFrom`:
  the theorem.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle.Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]

/-- **Solutions** on a sequence of four-manifolds have dimensions from the lower bound. -/
theorem HasIndicesFrom.eventually_hasDimensionsFrom {ι : Type*}
    {l : Ultrafilter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]
    [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)] {T : ∀ i, MetricFrame I (M i) 4}
    {F : ∀ i, QuaternionBundle (T i)} {κ : Type*} [Finite κ] {N : κ → SliceDatum J} {ε : κ → ℝ}
    {W : ∀ i, (F i).Ends N ε} (hE : finrank ℝ E = 4) (hE' : finrank ℝ E' = 3)
    (hN : ∀ k, (N k).IsMorse) {P : ∀ i, Family (F i) Unit} (hP : ∀ i, (P i).IsCylindrical (W i))
    {m : ℤ} (h : HasIndicesFrom (l : Filter ι) W P m) {ρ : ι → ℝ} (hρ : Tendsto ρ l atTop) :
    ∀ᶠ i in l, (P i).HasDimensionsFrom (W i) univ m := by
  have := Fintype.ofFinite κ
  have (k : κ) := (hN k).finite
  have (k : κ) := (hN k).connectedSpace
  have hNr (k : κ) := (hN k).isRegular
  have hS (N : SliceDatum J) : ∃ R, ∀ i, (N.cylinder.toEnd i).IsSliceTermAfter
      N.perturbation.toFun R :=
    ⟨0, fun i A _ t y _ => by rcases i with i | i <;> exact one_smul ℝ _⟩
  choose c _ hc _ using fun i =>
    (W i).exists_hasIndices hE hE' hNr (hP i).isAdapted fun k => hS (N k)
  by_contra h0
  rw [← Ultrafilter.eventually_not] at h0
  obtain ⟨x₀⟩ : Nonempty (∀ k, (N k).CriticalClass) := by
    obtain ⟨i, hi⟩ := h0.exists
    by_contra h1
    exact hi fun x => (h1 ⟨x⟩).elim
  -- solutions of smaller dimensions, up to late times
  let δ (i : ι) : ℝ := (|ρ i| + 1)⁻¹
  have hδ0 (i) : 0 < δ i := by positivity
  have hδ : Tendsto δ l (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right _ 1 (tendsto_abs_atTop_atTop.comp hρ))
  have h1 (i : ι) : ∃ (A : M i → FormSpace) (x : ∀ k, (N k).CriticalClass) (b : ℝ),
      (F i).IsConnection A ∧ ρ i ≤ b ∧ (¬ (P i).HasDimensionsFrom (W i) univ m →
        ((P i).problem fun _ _ => ()).equation ((), A) = 0 ∧
        (∀ k, (W i).IsNearAfter A k (x k) (δ i) b) ∧
        ∫⁻ y in {y | b - (|ρ i| + 1) < (W i).time y}, (F i).endDensity (W i).time A y
          ∂(T i).volume ≤ ENNReal.ofReal (δ i) ∧
        8 * (W i).chargeBefore A (fun _ => b) + c i x ≤ m - 1 + 8 * δ i) := by
    by_cases hi : (P i).HasDimensionsFrom (W i) univ m
    · exact ⟨0, x₀, ρ i, isConnection_zero, le_rfl, fun h => (h hi).elim⟩
    simp only [Family.HasDimensionsFrom, not_forall, not_le] at hi
    obtain ⟨x, d, ⟨⟨⟩, A⟩, ⟨⟨hA, he, -⟩, hx, hd⟩, -, hdm⟩ := hi
    obtain ⟨d', hd', hd''⟩ := (hc i).exists_hasDimension hNr (hP i).isAdapted
      ((F i).theory.isCondition_of_subsingleton fun (_ : Unit) _ => ()) (z := ((), A))
        ((hP i).posDef ()) hA he hx
    obtain rfl := hasDimension_eq hd hd'
    obtain ⟨b, hρb, hb, hbE, hbc⟩ := exists_late_time hNr hA.1 hx
      (fun k => (hP i).isAdapted.exists_isSolutionAfter hA.1 he k) (hδ0 i) (|ρ i| + 1)
        (max 0 (ρ i))
    refine ⟨A, x, b, hA.1, (le_max_right _ _).trans hρb, fun _ => ⟨he, hb, hbE, ?_⟩⟩
    rw [chargeBefore, before_const _ ((le_max_left _ _).trans hρb)]
    have h2 : (d : ℝ) ≤ m - 1 := by exact_mod_cast Int.le_sub_one_of_lt hdm
    linarith [(abs_le.1 hbc).1]
  choose A x b hA hρb h1 using h1
  have hb : Tendsto b l atTop := tendsto_atTop_mono hρb hρ
  obtain ⟨u, hu⟩ : ∃ u, ∀ᶠ i in l, x i = u :=
    Ultrafilter.eventually_exists_iff.1 (.of_forall fun i => ⟨x i, rfl⟩)
  have hp : IsPartial l W P A (fun _ => b) u := by
    refine ⟨fun _ => hb, hA, fun r => h0.mono fun i hi x _ => congrFun (h1 i hi).1 x, fun k => ?_⟩
    choose B hB hBA hBs using fun i => (W i).exists_isConnection (k := k) (hA i)
    refine ⟨B, hB, hBA, fun {r} hr => ?_, fun {η} hη => ?_⟩
    · refine squeeze_zero' (.of_forall fun i => intervalIntegral.integral_nonneg (by linarith)
        fun t _ => sliceEnergy_nonneg _ _) ?_ hδ
      filter_upwards [h0, hb.eventually_ge_atTop (r + 1), hρ.eventually_ge_atTop r]
        with i hi hbi hρi
      refine (ENNReal.ofReal_le_ofReal_iff (hδ0 i).le).1 (((W i).ofReal_integral_sliceEnergy_le
        (hA i) (hB i) (hBA i) hr hbi).trans ((lintegral_mono_set fun y hy => ?_).trans
          (h1 i hi).2.2.1))
      have h2 := (abs_le.1 (show |(W i).time y - b i| ≤ r from hy.1)).1
      show b i - (|ρ i| + 1) < (W i).time y
      linarith [le_abs_self (ρ i)]
    · filter_upwards [h0, hu, hb.eventually_ge_atTop 1, hδ.eventually_le_const hη]
        with i hi hui hbi hδi
      have h2 : ε k * (ε k * b i) = b i := by rw [← mul_assoc, (W i).sign_mul_self, one_mul]
      rw [(hBs i _ (h2.symm ▸ hbi)).1, ← hui]
      exact ((h1 i hi).2.1 k _ h2.ge).mono hδi
  -- the numbers of the manifolds are bounded
  obtain ⟨η, hη, C, hC⟩ := ((eventually_all.2 fun k => (N k).eventually_hasGap).and
    h.eventually_innerPart_le).exists
  have h2 : ∀ᶠ i in l, 8 * (W i).chargeBefore (A i) (fun _ => b i) + c i u ≤ m - 1 + 8 * δ i := by
    filter_upwards [h0, hu] with i hi hui using hui ▸ (h1 i hi).2.2.2
  have h3 := h.le hp ⟨(m + 7 + C - ∑ k, ε k * (N k).limitPart η (u k)) / 8, ?_⟩ hc _ one_half_pos
  · obtain ⟨i, h3, h4, h5⟩ := (h3.and (h2.and (hδ.eventually_le_const
      (by norm_num : (0 : ℝ) < 1 / 32)))).exists
    linarith
  · filter_upwards [h2, hδ.eventually_le_const one_pos] with i h3 h4
    rw [(hc i).eq_innerPart_add hNr (hP i).isAdapted hη] at h3
    linarith [(abs_le.1 (hC i)).1]

end FurtherProofs.InstantonKnot.QuaternionBundle.Ends
