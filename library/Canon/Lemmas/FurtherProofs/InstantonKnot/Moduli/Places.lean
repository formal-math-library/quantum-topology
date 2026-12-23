/-
Integrals that are exponentially small in the distance of the energy.
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Places of the energy

The energy of a point of a moduli space sits at finitely many places.  If the points with given
places have bounded measure and an integrand is exponentially small in the distance of the places
from some centres, then the integral over the points far away is at most the tail of a convergent
series.

## Main definition

* `FurtherProofs.InstantonKnot.placesTail`: the tail of the series.

## Main results

* `FurtherProofs.InstantonKnot.tendsto_placesTail`: the tails tend to zero.
* `FurtherProofs.InstantonKnot.exists_forall_notMem`: intervals without places.
* `FurtherProofs.InstantonKnot.lintegral_le_placesTail`: the bound for the integral.
* `FurtherProofs.InstantonKnot.lintegral_le_placesTail_of_far`: places on the ends of a manifold.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace FurtherProofs.InstantonKnot

/-- The tail of the series that bounds an integral in terms of the places of the energy. -/
noncomputable def placesTail (a δ : ℝ) (m q R : ℕ) : ℝ≥0∞ :=
  ∑' d : ℕ, ENNReal.ofReal (a * ((q * (2 * (d + R) + 1) + 1) ^ m * Real.exp (-δ * (d + R))))

/-- The series converges. -/
theorem summable_places {δ : ℝ} (hδ : 0 < δ) (m q : ℕ) :
    Summable fun n : ℕ => ((q : ℝ) * (2 * n + 1) + 1) ^ m * Real.exp (-δ * n) := by
  have h1 := ((summable_nat_add_iff 1).2 (Real.summable_pow_mul_exp_neg_nat_mul m hδ)).mul_left
    ((2 * q + 1) ^ m * Real.exp δ)
  refine h1.of_nonneg_of_le (fun n => by positivity) fun n => ?_
  have h2 : Real.exp (-δ * n) = Real.exp δ * Real.exp (-δ * (n + 1 : ℕ)) := by
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  have h3 : ((q : ℝ) * (2 * n + 1) + 1) ^ m ≤ (2 * q + 1) ^ m * ((n + 1 : ℕ) : ℝ) ^ m := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ m
    push_cast
    nlinarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  rw [h2]
  calc _ ≤ (2 * q + 1) ^ m * ((n + 1 : ℕ) : ℝ) ^ m * (Real.exp δ * Real.exp (-δ * (n + 1 : ℕ))) :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = _ := by ring

/-- The terms of the series. -/
private theorem placesTail_eq (a δ : ℝ) (m q : ℕ) : placesTail a δ m q = fun R =>
    ∑' d : ℕ, (fun n : ℕ => ENNReal.ofReal (a * (((q : ℝ) * (2 * n + 1) + 1) ^ m *
      Real.exp (-δ * n)))) (d + R) := by
  ext R
  refine tsum_congr fun d => ?_
  push_cast
  rfl

/-- The sum of the series is finite. -/
private theorem tsum_places_ne_top {δ : ℝ} (hδ : 0 < δ) (a : ℝ) (m q : ℕ) :
    ∑' n : ℕ, ENNReal.ofReal (a * (((q : ℝ) * (2 * n + 1) + 1) ^ m * Real.exp (-δ * n))) ≠ ⊤ :=
  ((summable_places hδ m q).mul_left a).tsum_ofReal_ne_top

/-- The tails are finite. -/
theorem placesTail_ne_top {δ : ℝ} (hδ : 0 < δ) (a : ℝ) (m q R : ℕ) :
    placesTail a δ m q R ≠ ⊤ := by
  rw [placesTail_eq]
  exact ne_top_of_le_ne_top (tsum_places_ne_top hδ a m q)
    (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective R) _)

/-- The tails tend to zero. -/
theorem tendsto_placesTail {δ : ℝ} (hδ : 0 < δ) (a : ℝ) (m q : ℕ) :
    Tendsto (placesTail a δ m q) atTop (𝓝 0) := by
  rw [placesTail_eq]
  exact ENNReal.tendsto_sum_nat_add _ (tsum_places_ne_top hδ a m q)

/-- There are few sets with at most `m` elements in a finite set. -/
theorem exists_finset_card_le_pow {α : Type*} (I : Finset α) (m : ℕ) :
    ∃ Q : Finset (Finset α), Q.card ≤ (I.card + 1) ^ m ∧ ∀ P ⊆ I, P.card ≤ m → P ∈ Q := by
  classical
  refine ⟨(Fintype.piFinset fun _ : Fin m => Finset.insertNone I).image fun f =>
    Finset.eraseNone (Finset.univ.image f), Finset.card_image_le.trans ?_, fun P hP hm => ?_⟩
  · rw [Fintype.card_piFinset_const, Finset.card_insertNone]
  · refine Finset.mem_image.2 ⟨fun i => P.toList[(i : ℕ)]?, Fintype.mem_piFinset.2 fun i =>
      Finset.mem_insertNone.2 fun a ha => hP (Finset.mem_toList.1 (List.mem_of_getElem? ha)), ?_⟩
    ext a
    simp only [Finset.mem_eraseNone, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨i, hi⟩ => Finset.mem_toList.1 (List.mem_of_getElem? hi), fun ha => ?_⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (Finset.mem_toList.2 ha)
    exact ⟨⟨i, ((List.getElem?_eq_some_iff.1 hi).1.trans_eq P.length_toList).trans_le hm⟩, hi⟩

/-- Among `m + 1` successive intervals of the length `L` one is free of `m` places. -/
theorem exists_forall_notMem {κ : Type*} {S : Finset (κ × ℕ)} {m : ℕ} (hS : S.card ≤ m) (l : κ)
    (a L : ℕ) :
    ∃ b, a ≤ b ∧ b + L ≤ a + (m + 1) * L ∧ ∀ n ∈ Ico b (b + L), (l, n) ∉ S := by
  by_contra! h
  have h0 (i : ℕ) (hi : i ≤ m) : ∃ n ∈ Ico (a + i * L) (a + i * L + L), (l, n) ∈ S :=
    h _ (Nat.le_add_right a _) (by
      have : (i + 1) * L ≤ (m + 1) * L := Nat.mul_le_mul_right L (by omega)
      rw [Nat.add_one_mul i] at this
      omega)
  choose! f hf hfS using h0
  have h1 {i j n : ℕ} (hi : n < a + i * L + L) (hj : a + j * L ≤ n) : j ≤ i := by
    by_contra! h
    have : (i + 1) * L ≤ j * L := Nat.mul_le_mul_right L h
    rw [Nat.add_one_mul] at this
    omega
  have h2 := Finset.card_le_card_of_injOn (s := Finset.range (m + 1)) (t := S) (fun i => (l, f i))
    (fun i hi => hfS i (Finset.mem_range_succ_iff.1 hi)) fun i hi j hj hij => by
      have hi := hf i (Finset.mem_range_succ_iff.1 hi)
      have hj := hf j (Finset.mem_range_succ_iff.1 hj)
      rw [show f i = f j from congrArg Prod.snd hij] at hi
      exact le_antisymm (h1 hj.2 hi.1) (h1 hi.2 hj.1)
  rw [Finset.card_range] at h2
  omega

/-- A set in which separated points are few is covered by few of the sets `U c`. -/
theorem exists_finset_subset_biUnion {S : Type*} {U : S → Set S} {N : ℕ} (hU : ∀ c, c ∈ U c)
    (hUs : ∀ c x, x ∈ U c → c ∈ U x) {E : Set S}
    (hN : ∀ C : Finset S, ↑C ⊆ E → (C : Set S).Pairwise (fun c c' => c' ∉ U c) → C.card ≤ N) :
    ∃ C : Finset S, C.card ≤ N ∧ E ⊆ ⋃ c ∈ C, U c := by
  classical
  by_contra! hcon
  suffices h : ∀ n, ∃ C : Finset S, ↑C ⊆ E ∧ (C : Set S).Pairwise (fun c c' => c' ∉ U c) ∧
      C.card = n by
    obtain ⟨C, h1, h2, h3⟩ := h (N + 1)
    exact absurd (hN C h1 h2) (by omega)
  intro n
  induction n with
  | zero => exact ⟨∅, by simp, by simp, rfl⟩
  | succ n ih =>
    obtain ⟨C, h1, h2, h3⟩ := ih
    obtain ⟨x, hx, hxC⟩ := not_subset.1 (hcon C (hN C h1 h2))
    have hxC' : ∀ c ∈ C, x ∉ U c := fun c hc hxc => hxC (mem_biUnion hc hxc)
    refine ⟨insert x C, ?_, ?_, ?_⟩
    · rw [Finset.coe_insert]
      exact insert_subset hx h1
    · rw [Finset.coe_insert]
      exact h2.insert fun c hc _ => ⟨fun h => hxC' c hc (hUs _ _ h), hxC' c hc⟩
    · rw [Finset.card_insert_of_notMem fun h => hxC' x h (hU x), h3]

/-- **Integrals that are small far away.**  Each point `x` has a finite set `p x` of places, which
lies in a small set `W (D x)`.  If the points with one set of places are covered by few sets `U c`
of bounded measure and `f x` is exponentially small in `D x`, then the integral of `f` over the
points with `R ≤ D x` has a bound that depends only on the constants. -/
theorem lintegral_le_placesTail {S ι : Type*} [MeasurableSpace S] {μ : Measure S} {f : S → ℝ≥0∞}
    {p : S → Finset ι} {W : ℕ → Finset ι} {U : S → Set S} {a K : ℝ≥0} {b : ℝ≥0∞} {δ : ℝ}
    {N m q : ℕ} (hU : ∀ c, c ∈ U c) (hUs : ∀ c x, x ∈ U c → c ∈ U x) (ha : ∀ c, μ (U c) ≤ a)
    (hp : ∀ c, (p c).card ≤ m)
    (hN : ∀ C : Finset S, (∀ c ∈ C, ∀ c' ∈ C, p c = p c') →
      (C : Set S).Pairwise (fun c c' => c' ∉ U c) → C.card ≤ N)
    (hW : ∀ d, (W d).card ≤ q * (2 * d + 1)) {D : S → ℕ} (hD : ∀ x, p x ⊆ W (D x))
    (hf : ∀ x, f x ≤ b * ENNReal.ofReal (K * Real.exp (-δ * D x))) (R : ℕ) :
    ∫⁻ x in {x | R ≤ D x}, f x ∂μ ≤ b * placesTail (N * a * K) δ m q R := by
  -- the points with one set of places
  have h1 (P : Finset ι) : μ (p ⁻¹' {P}) ≤ N * a := by
    obtain ⟨C, hC, hCP⟩ := exists_finset_subset_biUnion hU hUs (E := p ⁻¹' {P}) fun C hC =>
      hN C fun c hc c' hc' => (hC hc).trans (hC hc').symm
    calc μ (p ⁻¹' {P}) ≤ ∑ c ∈ C, μ (U c) :=
          (measure_mono hCP).trans (measure_biUnion_finset_le C U)
      _ ≤ C.card * (a : ℝ≥0∞) := by
        rw [← nsmul_eq_mul]
        exact Finset.sum_le_card_nsmul C _ _ fun c _ => ha c
      _ ≤ _ := by gcongr
  -- the points at one distance
  have h2 (e : ℕ) : μ (D ⁻¹' {e}) ≤
      ENNReal.ofReal ((q * (2 * e + 1) + 1) ^ m) * (N * a) := by
    obtain ⟨Q, hQ, hmem⟩ := exists_finset_card_le_pow (W e) m
    have hsub : D ⁻¹' {e} ⊆ ⋃ P ∈ Q, p ⁻¹' {P} := fun x hx =>
      mem_biUnion (hmem (p x) ((hD x).trans_eq (congrArg W hx)) (hp x)) rfl
    calc μ (D ⁻¹' {e}) ≤ ∑ P ∈ Q, μ (p ⁻¹' {P}) :=
          (measure_mono hsub).trans (measure_biUnion_finset_le Q _)
      _ ≤ Q.card * (N * a) := by
        rw [← nsmul_eq_mul]
        exact Finset.sum_le_card_nsmul Q _ _ fun P _ => h1 P
      _ ≤ _ := by
        gcongr
        rw [← ENNReal.ofReal_natCast]
        refine ENNReal.ofReal_le_ofReal ?_
        exact_mod_cast hQ.trans (Nat.pow_le_pow_left (Nat.succ_le_succ (hW e)) m)
  have h3 : {x | R ≤ D x} = ⋃ d : ℕ, D ⁻¹' {d + R} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_preimage, mem_singleton_iff]
    exact ⟨fun hx => ⟨D x - R, by omega⟩, fun ⟨d, hd⟩ => by omega⟩
  rw [h3, placesTail, ← ENNReal.tsum_mul_left]
  refine (lintegral_iUnion_le _ _).trans (ENNReal.tsum_le_tsum fun d => ?_)
  calc ∫⁻ x in D ⁻¹' {d + R}, f x ∂μ
      ≤ ∫⁻ _ in D ⁻¹' {d + R}, b * ENNReal.ofReal (K * Real.exp (-δ * (d + R))) ∂μ :=
        setLIntegral_mono measurable_const fun x hx => by
          simpa [show D x = d + R from hx] using hf x
    _ = b * ENNReal.ofReal (K * Real.exp (-δ * (d + R))) * μ (D ⁻¹' {d + R}) :=
        setLIntegral_const _ _
    _ ≤ b * ENNReal.ofReal (K * Real.exp (-δ * (d + R))) *
        (ENNReal.ofReal ((q * (2 * (d + R : ℕ) + 1) + 1) ^ m) * (N * a)) := by
        gcongr
        exact h2 (d + R)
    _ = _ := by
        rw [mul_assoc, ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg N), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        push_cast
        ring

/-- There are few places near the times `0` and `r` of the ends. -/
private theorem exists_finset_places {κ : Type*} [Finite κ] (r : κ → ℝ) (d : ℕ) :
    ∃ W : Finset (κ × ℕ), W.card ≤ 4 * Nat.card κ * (2 * d + 1) ∧
      ∀ i : κ × ℕ, min i.2 ⌊|(i.2 : ℝ) - r i.1|⌋₊ ≤ d → i ∈ W := by
  classical
  have := Fintype.ofFinite κ
  let J (l : κ) : Finset ℕ := .range (d + 1) ∪ .Icc ⌈r l - (d + 1)⌉₊ ⌊r l + (d + 1)⌋₊
  have hJ (l : κ) : (J l).card ≤ 4 * (2 * d + 1) := by
    refine (Finset.card_union_le _ _).trans ?_
    rw [Finset.card_range, Nat.card_Icc]
    have h1 : ⌊r l + (d + 1)⌋₊ ≤ ⌈r l - (d + 1)⌉₊ + 2 * (d + 1) := by
      refine Nat.floor_le_of_le ?_
      push_cast
      linarith [Nat.le_ceil (r l - (d + 1))]
    omega
  refine ⟨Finset.univ.biUnion fun l => (J l).image (Prod.mk l), ?_, fun ⟨l, j⟩ h => ?_⟩
  · refine (Finset.card_biUnion_le_card_mul _ _ _ fun l _ => Finset.card_image_le.trans
      (hJ l)).trans_eq ?_
    rw [Finset.card_univ, Nat.card_eq_fintype_card]
    ring
  · refine Finset.mem_biUnion.2 ⟨l, Finset.mem_univ l, Finset.mem_image_of_mem _ ?_⟩
    rcases min_le_iff.1 h with h | h
    · exact Finset.mem_union_left _ (Finset.mem_range_succ_iff.2 h)
    · have h1 := abs_lt.1 ((Nat.lt_floor_add_one _).trans_le
        (add_le_add_left (Nat.cast_le.2 h) 1) : |(j : ℝ) - r l| < d + 1)
      refine Finset.mem_union_right _ (Finset.mem_Icc.2 ⟨Nat.ceil_le.2 ?_, Nat.le_floor ?_⟩) <;>
      linarith [h1.1, h1.2]

/-- **Integrals over points whose places are far** from the times `0` and `r` of the ends. -/
theorem lintegral_le_placesTail_of_far {S κ : Type*} [Finite κ] [PseudoEMetricSpace S]
    [MeasurableSpace S] {μ : Measure S} {f : S → ℝ≥0∞} {p : S → Finset (κ × ℕ)} {m n : ℕ}
    (hm : ∀ q, (p q).card ≤ m) {ρ V : ℝ≥0} (hρ : 0 < ρ) (hV : ∀ q, μ {q' | edist q' q < ρ} ≤ V)
    (hn : ∀ C : Finset S, (∀ c ∈ C, ∀ c' ∈ C, p c = p c') →
      (C : Set S).Pairwise (fun c c' => ¬edist c' c < ρ) → C.card ≤ n)
    (r : κ → ℝ) {b : ℝ≥0∞} {G : ℝ≥0} {δ : ℝ} (hf : ∀ (q : S) (d : ℕ),
      (d = 0 ∨ ∃ i ∈ p q, d ≤ i.2 ∧ (d : ℝ) ≤ |i.2 - r i.1|) →
        f q ≤ b * ENNReal.ofReal (G * Real.exp (-δ * d))) (D : ℕ) :
    ∫⁻ q in {q | D = 0 ∨ ∃ i ∈ p q, D ≤ i.2 ∧ (D : ℝ) ≤ |i.2 - r i.1|}, f q ∂μ ≤
      b * placesTail (n * V * G) δ m (4 * Nat.card κ) D := by
  choose W hW hW' using exists_finset_places r
  let d (q : S) : ℕ := (p q).sup fun i => min i.2 ⌊|(i.2 : ℝ) - r i.1|⌋₊
  have h1 (D : ℕ) (i : κ × ℕ) :
      D ≤ min i.2 ⌊|(i.2 : ℝ) - r i.1|⌋₊ ↔ D ≤ i.2 ∧ (D : ℝ) ≤ |i.2 - r i.1| := by
    rw [le_min_iff, Nat.le_floor_iff (abs_nonneg _)]
  have h2 (q : S) (i : κ × ℕ) (hi : i ∈ p q) : min i.2 ⌊|(i.2 : ℝ) - r i.1|⌋₊ ≤ d q :=
    Finset.le_sup (f := fun i => min i.2 ⌊|(i.2 : ℝ) - r i.1|⌋₊) hi
  refine (lintegral_mono_set (t := {q | D ≤ d q}) ?_).trans
    (lintegral_le_placesTail (p := p) (W := W) (U := fun c => {c' | edist c' c < ρ})
      (fun c => ?_) (fun c x hx => ?_) hV hm hn hW (fun q i hi => hW' _ i (h2 q i hi))
      (fun q => hf q _ ?_) D)
  · rintro q (rfl | ⟨i, hi, h⟩)
    · exact Nat.zero_le _
    · exact ((h1 D i).2 h).trans (h2 q i hi)
  · rw [mem_ofPred_eq, edist_self]
    exact_mod_cast hρ
  · rwa [mem_ofPred_eq, edist_comm]
  · obtain h | h := (p q).eq_empty_or_nonempty
    · exact .inl (by simp [d, h])
    · obtain ⟨i, hi, h⟩ := (p q).exists_mem_eq_sup h fun i => min i.2 ⌊|(i.2 : ℝ) - r i.1|⌋₊
      exact .inr ⟨i, hi, (h1 _ i).1 h.le⟩

end FurtherProofs.InstantonKnot
