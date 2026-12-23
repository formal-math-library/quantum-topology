/-
Numbers of solutions at which one of several functions has a given value, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Level
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Condition
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Number

/-!
# Sums of steps as conditions over orbifolds

Several functions on the solutions of a problem are such that at most one of them comes near a given
value at a time.  Then the solutions at which one of the functions has this value are the solutions
of a single problem, whose condition is a sum of smooth steps.

## Main results

* `FurtherProofs.Orbifold.Theory.IsCondition.sumStep`: it is a condition.
* `FurtherProofs.Orbifold.Problem.number_level_sumStep`: the number for the sum of the steps
  is the sum of the numbers.
* `FurtherProofs.Orbifold.Problem.sum_number_level_eq_zero`: the number of the points of the
  boundary of a family of dimension one.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (contDiff_step step step_eq_one_iff step_nonneg step_of_ge)

open FurtherProofs.InstantonKnot (step_of_le sumStep)

private theorem sumStep_eq {Λ A ι : Type*} [Fintype ι] {b : ι → Λ → A → ℝ} {r : ι → ℝ} {i : ι}
    {l : Λ} {a : A} (hi : ∀ j ≠ i, b j l a < r j - 1) : sumStep b r l a = step (b i l a - r i) :=
  Finset.sum_eq_single i (fun j _ hj => step_of_le (by linarith [hi j hj]))
    fun h => absurd (Finset.mem_univ i) h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {V D : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  {𝒯 : Theory T V D} {Λ Φ : Type*}

namespace Problem

open FurtherProofs.InstantonKnot (contDiff_step step step_eq_one_iff step_nonneg step_of_ge)

open FurtherProofs.InstantonKnot (step_of_le sumStep)

variable [AddGroup Φ] {P : Problem 𝒯 Λ Φ} {K : Set (Λ × (M → V))} {z : Λ × (M → V)}

/-- The solutions on a level of a function. -/
theorem mem_solutions_level {u : Λ → (M → V) → ℝ} {a : ℝ} :
    z ∈ (P.level u a).solutions K ↔ z ∈ P.solutions K ∧ u z.1 z.2 = a :=
  ⟨fun h => ⟨⟨⟨h.1.1, h.1.2, (Prod.ext_iff.1 h.1.3).1⟩, h.2⟩,
    sub_eq_zero.1 (Prod.ext_iff.1 h.1.3).2⟩, fun h => ⟨⟨h.1.1.1, h.1.1.2,
    Prod.ext h.1.1.3 (sub_eq_zero.2 h.2)⟩, h.1.2⟩⟩

variable {ι : Type*} {b : ι → Λ → (M → V) → ℝ} {r : ι → ℝ}
  (hd : ∀ z ∈ P.solutions K, ∀ i, r i - 1 ≤ b i z.1 z.2 → ∀ j ≠ i, b j z.1 z.2 < r j - 1)
include hd

private theorem lt_of_mem {i : ι} (hz : z ∈ (P.level (b i) (r i)).solutions K) (j : ι)
    (hj : j ≠ i) : b j z.1 z.2 < r j - 1 := by
  rw [mem_solutions_level] at hz
  exact hd z hz.1 i (by linarith [hz.2]) j hj

/-- The solutions on the level of the sum of the steps. -/
theorem mem_solutions_level_sumStep [Fintype ι] : z ∈ (P.level (sumStep b r) 1).solutions K ↔
    ∃ i, z ∈ (P.level (b i) (r i)).solutions K := by
  refine ⟨fun hz => ?_, fun ⟨i, hz⟩ => mem_solutions_level.2 ⟨(mem_solutions_level.1 hz).1,
    (sumStep_eq (lt_of_mem hd hz)).trans (step_eq_one_iff.2
      (sub_eq_zero.2 (mem_solutions_level.1 hz).2))⟩⟩
  rw [mem_solutions_level] at hz
  obtain ⟨i, hi⟩ : ∃ i, r i - 1 ≤ b i z.1 z.2 := by
    by_contra! h
    have := hz.2
    rw [sumStep, Finset.sum_eq_zero fun j _ => step_of_le (by linarith [h j])] at this
    exact zero_ne_one this
  exact ⟨i, mem_solutions_level.2 ⟨hz.1, sub_eq_zero.1 (step_eq_one_iff.1
    ((sumStep_eq (hd z hz.1 i hi)).symm.trans hz.2))⟩⟩

end Problem

variable [FiniteDimensional ℝ D] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ]
  [NormedSpace ℝ Φ] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Fintype ι] {b : ι → Λ → (M → V) → ℝ} {r : ι → ℝ}

namespace Theory.IsCondition

open FurtherProofs.InstantonKnot (contDiff_step step step_eq_one_iff step_nonneg step_of_ge)

open FurtherProofs.InstantonKnot (step_of_le sumStep)

/-- Conditions are continuous along lines. -/
theorem continuousAt_line {C : Λ → (M → V) → Φ} (hC : 𝒯.IsCondition C) {z : Λ × (M → V)}
    (hz : 𝒯.IsField z.2) (l : Λ) {J : 𝒯.bundle.jets} {w : M → D} (hJ : 𝒯.bundle.IsJet J.1 w) :
    ContinuousAt (fun s : ℝ => C (z + s • (l, fun x => 𝒯.inclusion (w x))).1
      (z + s • (l, fun x => 𝒯.inclusion (w x))).2) 0 := by
  obtain ⟨c, hc, h⟩ := hC.exists_contDiff hz
  have h1 : Continuous fun s : ℝ => c (z.1 + s • l, s • J) := hc.continuous.comp (by fun_prop)
  refine h1.continuousAt.congr (.of_forall fun s => ?_)
  dsimp only
  rw [← h _ (s • J) (fun x => s • w x) (hJ.smul s)]
  exact congrArg (C _) (funext fun x => congrArg (z.2 x + ·) (map_smul 𝒯.inclusion s (w x)))

/-- Sums of conditions. -/
theorem sum {C : ι → Λ → (M → V) → ℝ} (hC : ∀ i, 𝒯.IsCondition (C i)) :
    𝒯.IsCondition fun l A => ∑ i, C i l A := by
  classical
  refine Finset.induction_on (motive := fun s => 𝒯.IsCondition fun l A => ∑ i ∈ s, C i l A)
    Finset.univ ?_ fun i s hi h => ?_
  · simpa using 𝒯.isCondition_of_contDiff (Λ := Λ) (f := fun _ => (0 : ℝ)) contDiff_const
  · simp only [Finset.sum_insert hi]
    exact ((hC i).prodMk h).comp (f := fun y => y.2.1 + y.2.2) (by fun_prop)

theorem sumStep (hb : ∀ i, 𝒯.IsCondition (b i)) : 𝒯.IsCondition (sumStep b r) :=
  sum fun i => (hb i).comp (f := fun y => step (y.2 - r i)) (contDiff_step.comp (by fun_prop))

end Theory.IsCondition

namespace Problem

open FurtherProofs.InstantonKnot (contDiff_step step step_eq_one_iff step_nonneg step_of_ge)

open FurtherProofs.InstantonKnot (step_of_le sumStep)

variable {P : Problem 𝒯 Λ Φ} {K : Set (Λ × (M → V))} {i : ι} {z : Λ × (M → V)}
  (hb : ∀ i, 𝒯.IsCondition (b i))
  (hd : ∀ z ∈ P.solutions K, ∀ i, r i - 1 ≤ b i z.1 z.2 → ∀ j ≠ i, b j z.1 z.2 < r j - 1)
include hb hd

/-- On the level of the sum of the steps the linearised problem is that of one of the functions. -/
theorem isLinearization_level_sumStep (hz : z ∈ (P.level (b i) (r i)).solutions K)
    {L : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ × ℝ} :
    (P.level (sumStep b r) 1).IsLinearization z L ↔ (P.level (b i) (r i)).IsLinearization z L := by
  have hz' := mem_solutions_level.1 hz
  refine forall_congr' fun l => forall_congr' fun J => forall_congr' fun w =>
    forall_congr' fun hw => and_congr Iff.rfl (EventuallyEq.hasDerivAt_iff ?_)
  have h1 (j : ι) : Tendsto (fun s : ℝ => b j (z + s • (l, fun x => 𝒯.inclusion (w x))).1
      (z + s • (l, fun x => 𝒯.inclusion (w x))).2) (𝓝 0) (𝓝 (b j z.1 z.2)) := by
    simpa [ContinuousAt] using (hb j).continuousAt_line hz'.1.1.isField l hw
  have h2 := (h1 i).eventually_const_lt (u := r i - 1 / 2) (by linarith [hz'.2])
  have h3 := eventually_all.2 fun j => eventually_imp_distrib_left.2 fun hj =>
    (h1 j).eventually_lt_const (lt_of_mem hd hz j hj)
  filter_upwards [h2, h3] with s h2 h3
  refine Prod.ext rfl ?_
  change sumStep b r _ _ - 1 = _ - r i
  rw [sumStep_eq h3, step_of_ge (by linarith)]
  ring

theorem isRegular_level_sumStep (hz : z ∈ (P.level (b i) (r i)).solutions K) :
    (P.level (sumStep b r) 1).IsRegular z ↔ (P.level (b i) (r i)).IsRegular z :=
  exists_congr fun _ => and_congr (isLinearization_level_sumStep hb hd hz) Iff.rfl

/-- **The level of a sum of steps.**  If at most one of the functions `b i` comes near its value
`r i` at a time, the number of solutions at which the sum of the steps is one is the sum of the
numbers of solutions at which one of the functions has this value. -/
theorem number_level_sumStep
    {sgn : Λ × (M → V) → (Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × (Φ × ℝ)) → ℤ}
    (hs : ∀ i, ∀ z ∈ (P.level (b i) (r i)).solutions K, ∀ z' ∈ (P.level (b i) (r i)).solutions K,
      z.1 = z'.1 → 𝒯.IsGaugeEquivalent z.2 z'.2 → (P.level (b i) (r i)).IsRegular z →
        (P.level (b i) (r i)).IsRegular z' ∧ sgn z ((P.level (b i) (r i)).linearization z) =
          sgn z' ((P.level (b i) (r i)).linearization z'))
    (hf : ∀ i, Finite (Quotient ((P.level (b i) (r i)).setoid K))) :
    (P.level (sumStep b r) 1).number K sgn = ∑ i, (P.level (b i) (r i)).number K sgn := by
  classical
  set Q := P.level (sumStep b r) 1
  have h2 {z} : z ∈ Q.solutions K ↔ _ := mem_solutions_level_sumStep hd
  have h3 {i z z'} (hz : z ∈ (P.level (b i) (r i)).solutions K) (hz' : z' ∈ Q.solutions K)
      (h : z.1 = z'.1) (h' : 𝒯.IsGaugeEquivalent z.2 z'.2) :
      z' ∈ (P.level (b i) (r i)).solutions K := by
    rw [mem_solutions_level] at hz ⊢
    exact ⟨(mem_solutions_level.1 hz').1, ((congrArg (b i · z'.2) h).symm.trans
      ((hb i).eq_of_isGaugeEquivalent z.1 hz.1.1.isField h').symm).trans hz.2⟩
  have h5 {i z} (hz : z ∈ (P.level (b i) (r i)).solutions K) :
      Q.linearization z = (P.level (b i) (r i)).linearization z := by
    by_cases h : ∃ L, (P.level (b i) (r i)).IsLinearization z L
    · obtain ⟨L, hL⟩ := h
      exact ((isLinearization_level_sumStep hb hd hz).2 hL).linearization_eq.trans
        hL.linearization_eq.symm
    · rw [linearization, linearization, dif_neg h, dif_neg fun ⟨L, hL⟩ => h
        ⟨L, (isLinearization_level_sumStep hb hd hz).1 hL⟩]
  -- the classes
  let φ (p : Σ i, Quotient ((P.level (b i) (r i)).setoid K)) : Quotient (Q.setoid K) :=
    ⟦⟨p.2.out.1, h2.2 ⟨p.1, p.2.out.2⟩⟩⟧
  have h6 : Function.Bijective φ := by
    refine ⟨fun ⟨i, c⟩ ⟨j, d⟩ h => ?_, fun q => ?_⟩
    · have h := Quotient.exact h
      have h7 := h3 c.out.2 (h2.2 ⟨j, d.out.2⟩) h.1 h.2
      obtain rfl : i = j := by
        by_contra hij
        linarith [lt_of_mem hd h7 j (Ne.symm hij), (mem_solutions_level.1 d.out.2).2]
      rw [← c.out_eq, ← d.out_eq]
      exact congrArg (Sigma.mk i) (Quotient.sound h)
    · obtain ⟨i, hi⟩ := h2.1 q.out.2
      refine ⟨⟨i, ⟦⟨q.out.1, hi⟩⟧⟩, Eq.trans (b := ⟦q.out⟧) (Quotient.sound ?_) q.out_eq⟩
      exact Quotient.mk_out (s := (P.level (b i) (r i)).setoid K) ⟨q.out.1, hi⟩
  have := fun i => Fintype.ofFinite (Quotient ((P.level (b i) (r i)).setoid K))
  rw [number, count, ← finsum_comp φ h6, finsum_eq_sum_of_fintype, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [number, count, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h7 := Quotient.mk_out (s := Q.setoid K) ⟨c.out.1, h2.2 ⟨i, c.out.2⟩⟩
  have h8 := h3 c.out.2 (φ ⟨i, c⟩).out.2 h7.1.symm (𝒯.equivalence.symm h7.2)
  by_cases h9 : (P.level (b i) (r i)).IsRegular c.out.1
  · have h10 := hs i _ c.out.2 _ h8 h7.1.symm (𝒯.equivalence.symm h7.2) h9
    rw [if_pos h9, if_pos ((isRegular_level_sumStep hb hd h8).2 h10.1), h5 h8, h10.2]
  · rw [if_neg h9, if_neg fun h => h9
      (hs i _ h8 _ c.out.2 h7.1 h7.2 ((isRegular_level_sumStep hb hd h8).1 h)).1]

/-- **The boundary of a family of dimension one.**  If at most one of the functions `b i` comes near
its value `r i` at a time, and if the solutions at which no function exceeds its value are compact,
the numbers of solutions at which one of them has its value add up to zero.  The hypothesis `hT`
says that on such families the number of solutions on a level of a condition is constant. -/
theorem sum_number_level_eq_zero
    {sgn : Λ × (M → V) → (Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × (Φ × ℝ)) → ℤ}
    {C : (ℕ → Λ × (M → V)) → Prop}
    (hT : ∀ u : Λ → (M → V) → ℝ, 𝒯.IsCondition u → (∀ l A, 0 ≤ u l A) →
      (∀ z : ℕ → Λ × (M → V), (∀ n, z n ∈ P.solutions K ∧ u (z n).1 (z n).2 ≤ 1) →
        ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ C (z ∘ ψ)) →
      (∀ z ∈ (P.level u 1).solutions K, (P.level u 1).IsRegular z) →
        (P.level u 1).number K sgn = 0)
    (hC : ∀ z : ℕ → Λ × (M → V), (∀ n, z n ∈ P.solutions K ∧ ∀ i, b i (z n).1 (z n).2 ≤ r i) →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ C (z ∘ ψ))
    (hr : ∀ i, ∀ z ∈ (P.level (b i) (r i)).solutions K, (P.level (b i) (r i)).IsRegular z)
    (hs : ∀ i, ∀ z ∈ (P.level (b i) (r i)).solutions K, ∀ z' ∈ (P.level (b i) (r i)).solutions K,
      z.1 = z'.1 → 𝒯.IsGaugeEquivalent z.2 z'.2 →
        sgn z ((P.level (b i) (r i)).linearization z) =
          sgn z' ((P.level (b i) (r i)).linearization z'))
    (hf : ∀ i, Finite (Quotient ((P.level (b i) (r i)).setoid K))) :
    ∑ i, (P.level (b i) (r i)).number K sgn = 0 := by
  rw [← number_level_sumStep hb hd (fun i z hz z' hz' h h' _ =>
    ⟨hr i z' hz', hs i z hz z' hz' h h'⟩) hf]
  refine hT _ (.sumStep hb) (fun l A => Finset.sum_nonneg fun i _ => step_nonneg _)
    (fun z hz => hC z fun n => ⟨(hz n).1, fun i => ?_⟩) fun z hz => ?_
  · by_contra! h
    have h1 := (Finset.single_le_sum (f := fun i => step (b i (z n).1 (z n).2 - r i))
      (fun i _ => step_nonneg _) (Finset.mem_univ i)).trans (hz n).2
    rw [step_of_ge (by linarith)] at h1
    linarith
  · obtain ⟨i, hi⟩ := (mem_solutions_level_sumStep hd).1 hz
    exact (isRegular_level_sumStep hb hd hi).2 (hr i z hi)

end Problem

end FurtherProofs.Orbifold
