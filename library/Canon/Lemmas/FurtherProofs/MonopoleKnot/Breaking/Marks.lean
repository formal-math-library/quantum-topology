/-
Times where the energy of a sequence of trajectories concentrates.
-/
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Times where energy concentrates

Along a sequence of functions with bounded energy the times near which there is more than a given
energy stay, for a subsequence, near finitely many times whose distances tend to infinity.

## Main results

* `FurtherProofs.MonopoleKnot.exists_marks`
-/

open Filter Set MeasureTheory Topology

namespace FurtherProofs.MonopoleKnot

/-- Windows far from each other have together at most the whole energy. -/
theorem card_mul_le_of_windows {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ t, 0 ≤ f t) {η E : ℝ}
    {ι : Type*} [Fintype ι] [Nonempty ι] {r : ι → ℝ} (h : ∀ i j, i ≠ j → 5 ≤ |r i - r j|)
    (hη : ∀ i, η < ∫ t in (r i - 2)..(r i + 3), f t)
    (hE : ∀ i j, r i ≤ r j → ∫ t in (r i - 2)..(r j + 3), f t ≤ E) :
    Fintype.card ι * η ≤ E := by
  obtain ⟨i, hi⟩ := Finite.exists_min r
  obtain ⟨j, hj⟩ := Finite.exists_max r
  have hI (a b : ℝ) : IntegrableOn f (Ioc a b) :=
    (hf.integrableOn_Icc (a := a) (b := b)).mono_set Ioc_subset_Icc_self
  have h1 : ∑ l, ∫ t in (r l - 2)..(r l + 3), f t = ∫ t in ⋃ l, Ioc (r l - 2) (r l + 3), f t := by
    rw [integral_iUnion_fintype (fun _ => measurableSet_Ioc) (fun a b hab => ?_) fun _ => hI _ _]
    · exact Finset.sum_congr rfl fun l _ => intervalIntegral.integral_of_le (by linarith)
    · refine disjoint_left.2 fun t ht ht' => ?_
      have h2 := h a b hab
      simp only [mem_Ioc] at ht ht'
      rcases le_abs.1 h2 with h3 | h3 <;> linarith
  calc Fintype.card ι * η = ∑ _l : ι, η := by simp
    _ ≤ ∑ l, ∫ t in (r l - 2)..(r l + 3), f t := Finset.sum_le_sum fun l _ => (hη l).le
    _ = ∫ t in ⋃ l, Ioc (r l - 2) (r l + 3), f t := h1
    _ ≤ ∫ t in Ioc (r i - 2) (r j + 3), f t := by
      refine setIntegral_mono_set (hI _ _) (ae_of_all _ hf0) (LE.le.eventuallyLE ?_)
      exact iUnion_subset fun l => Ioc_subset_Ioc (by linarith [hi l]) (by linarith [hj l])
    _ = ∫ t in (r i - 2)..(r j + 3), f t :=
      (intervalIntegral.integral_of_le (by linarith [hi j])).symm
    _ ≤ E := hE i j (hi j)

/-- Times whose distances tend to infinity have, for a subsequence, a constant order. -/
theorem exists_sort_marks {N : ℕ} {ι : Type*} (e₀ : Fin N ≃ ι) {τ : ι → ℕ → ℝ}
    (h : ∀ i j, i ≠ j → Tendsto (fun n => |τ i n - τ j n|) atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ e : Fin N ≃ ι, ∀ i j, i < j →
      Tendsto (fun n => τ (e j) (φ n) - τ (e i) (φ n)) atTop atTop := by
  let s (n : ℕ) : Equiv.Perm (Fin N) := Tuple.sort fun i => τ (e₀ i) n
  obtain ⟨p, hp⟩ := Finite.exists_infinite_fiber s
  obtain ⟨φ, hφ, h1⟩ := extraction_of_frequently_atTop
    (Nat.frequently_atTop_iff_infinite.2 (infinite_coe_iff.1 hp))
  refine ⟨φ, hφ, p.trans e₀, fun i j hij => ?_⟩
  refine ((h (p.trans e₀ j) (p.trans e₀ i) fun h2 => hij.ne' ((p.trans e₀).injective h2)).comp
    hφ.tendsto_atTop).congr fun n => abs_of_nonneg (sub_nonneg.2 ?_)
  have h2 : s (φ n) = p := h1 n
  rw [← h2]
  exact Tuple.monotone_sort (fun i => τ (e₀ i) (φ n)) hij.le

/-- **Times where energy concentrates.** -/
theorem exists_marks {η E : ℝ} (hη : 0 < η) {I : ℕ → Set ℝ} {f : ℕ → ℝ → ℝ}
    (hf : ∀ n, Continuous (f n)) (hf0 : ∀ n t, 0 ≤ f n t)
    (hE : ∀ n, ∀ a ∈ I n, ∀ b ∈ I n, a ≤ b → ∫ t in (a - 2)..(b + 3), f n t ≤ E) {M : ℕ}
    {σ : Fin M → ℕ → ℝ} (hσ : ∀ i n, σ i n ∈ I n)
    (hσ' : ∀ i j, i ≠ j → Tendsto (fun n => |σ i n - σ j n|) atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (N : ℕ) (τ : Fin N → ℕ → ℝ), (∀ i n, τ i n ∈ I (φ n)) ∧
      (∀ i j, i < j → Tendsto (fun n => τ j n - τ i n) atTop atTop) ∧
      (∀ i, ∃ j, ∀ᶠ n in atTop, τ j n = σ i (φ n)) ∧ ∃ R : ℝ, ∀ n, ∀ s ∈ I (φ n),
        (∀ i, R ≤ |s - τ i n|) → ∫ t in (s - 2)..(s + 3), f (φ n) t ≤ η := by
  let P (N : ℕ) (φ : ℕ → ℕ) (ρ : Fin N → ℕ → ℝ) : Prop := StrictMono φ ∧
    (∀ i n, ρ i n ∈ I (φ n)) ∧ (∀ i n, η < ∫ t in (ρ i n - 2)..(ρ i n + 3), f (φ n) t) ∧
    (∀ i j, i ≠ j → Tendsto (fun n => |ρ i n - ρ j n|) atTop atTop) ∧
    ∀ i j, Tendsto (fun n => |ρ i n - σ j (φ n)|) atTop atTop
  have h0 : ∃ N, (∃ φ ρ, P N φ ρ) ∧ ¬∃ φ ρ, P (N + 1) φ ρ := by
    by_contra! h
    have h1 (N : ℕ) : ∃ φ ρ, P N φ ρ := by
      induction N with
      | zero => exact ⟨id, Fin.elim0, strictMono_id, by simp⟩
      | succ N hN => exact h N hN
    obtain ⟨N, hN⟩ := exists_nat_gt (E / η)
    obtain ⟨φ, ρ, hφ, h2, h3, h4, -⟩ := h1 (N + 1)
    have h5 : ∀ᶠ n in atTop, ∀ i j, i ≠ j → 5 ≤ |ρ i n - ρ j n| := by
      simp only [eventually_all]
      exact fun i j hij => (h4 i j hij).eventually_ge_atTop 5
    obtain ⟨n, hn⟩ := h5.exists
    have h6 := card_mul_le_of_windows (hf (φ n)) (hf0 _) hn (fun i => h3 i n)
      fun i j hij => hE _ _ (h2 i n) _ (h2 j n) hij
    rw [div_lt_iff₀ hη] at hN
    simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at h6
    linarith
  obtain ⟨N, ⟨φ, ρ, hφ, h1, h2, h3, h4⟩, hN⟩ := h0
  have h5 : ∃ R : ℕ, ∀ᶠ n in atTop, ∀ s ∈ I (φ n), (∀ i, (R : ℝ) ≤ |s - ρ i n|) →
      (∀ j, (R : ℝ) ≤ |s - σ j (φ n)|) → ∫ t in (s - 2)..(s + 3), f (φ n) t ≤ η := by
    by_contra! h
    obtain ⟨ψ, hψ, h6⟩ := extraction_forall_of_frequently h
    choose s hs h7 h8 h9 using h6
    have h10 (r : ℕ → ℝ) (hr : ∀ n : ℕ, (n : ℝ) ≤ |s n - r n|) :
        Tendsto (fun n => |s n - r n|) atTop atTop :=
      tendsto_atTop_mono hr tendsto_natCast_atTop_atTop
    refine hN ⟨φ ∘ ψ, Fin.cons s fun i n => ρ i (ψ n), hφ.comp hψ, Fin.cases hs fun i n => h1 i _,
      Fin.cases h9 fun i n => h2 i _, Fin.cases (Fin.cases (fun h => (h rfl).elim) fun j _ =>
        h10 _ fun n => h7 n j) fun i => Fin.cases (fun _ => ?_) fun j hij => ?_,
      Fin.cases (fun j => h10 _ fun n => h8 n j) fun i j => (h4 i j).comp hψ.tendsto_atTop⟩
    · simpa [abs_sub_comm] using h10 _ fun n => h7 n i
    · exact (h3 i j fun h => hij (congrArg _ h)).comp hψ.tendsto_atTop
  obtain ⟨R, h5⟩ := h5
  obtain ⟨m, hm⟩ := eventually_atTop.1 h5
  let τ : Fin M ⊕ Fin N → ℕ → ℝ := Sum.elim (fun i n => σ i (φ (n + m))) fun i n => ρ i (n + m)
  have h6 : Tendsto (· + m) atTop atTop := tendsto_add_atTop_nat m
  have hτ : ∀ i j, i ≠ j → Tendsto (fun n => |τ i n - τ j n|) atTop atTop := by
    rintro (i | i) (j | j) hij
    · exact (hσ' i j fun h => hij (congrArg _ h)).comp (hφ.tendsto_atTop.comp h6)
    · simpa [τ, abs_sub_comm, Function.comp_def] using (h4 j i).comp h6
    · exact (h4 i j).comp h6
    · exact (h3 i j fun h => hij (congrArg _ h)).comp h6
  obtain ⟨ψ, hψ, e, he⟩ := exists_sort_marks finSumFinEquiv.symm hτ
  refine ⟨fun n => φ (ψ n + m), fun a b hab => hφ (Nat.add_lt_add_right (hψ hab) m), M + N,
    fun i n => τ (e i) (ψ n), fun i n => ?_, he, fun i => ⟨e.symm (.inl i), ?_⟩, R,
    fun n s hs h => hm _ (Nat.le_add_left _ _) s hs (fun i => ?_) fun i => ?_⟩
  · change τ (e i) (ψ n) ∈ I (φ (ψ n + m))
    rcases e i with i | i
    exacts [hσ i _, h1 i _]
  · simp [τ]
  · simpa [τ] using h (e.symm (.inr i))
  · simpa [τ] using h (e.symm (.inl i))

end FurtherProofs.MonopoleKnot
