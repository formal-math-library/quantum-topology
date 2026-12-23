/-
Solutions which are never near other classes than their limits.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.AtMostOnce
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.ManyTimes
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.RegularEquation

/-!
# Solutions near other classes

A solution of small dimension on a four-manifold with ends is considered at eight times which are
far from each other.  If its limits are not the given ones, then at one of these times it is near
another class.  So the solutions with the given limits which are near no other class at these times
have convergent subsequences: trajectories which are lost would have to return to the given limits,
and this takes eight dimensions.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsGrading.exists_forall_exists_isNear`: the
  solutions with other limits.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsGrading.exists_tendsto_of_not_isNear`: the
  solutions with the given limits.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle.Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {W : F.Ends N ε} {x : ∀ k, (N k).CriticalClass}

/-- **The slices of a limit without bubbles** are near those of the sequence. -/
theorem IsLimitBefore.eventually_isNear {Λ Φ ι : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {P : Problem F.theory Λ Φ} {l : Filter ι}
    {z : ι → Λ × (M → FormSpace)} {t : ι → ℝ} {z' : Λ × (M → FormSpace)}
    (h : W.IsLimitBefore P l z t z' x 0) (ht : Tendsto t l atTop) {k : κ} {r : ℝ} (hr : 0 < ε k * r)
    {s : (N k).CriticalClass} {η θ : ℝ} (hηθ : η < θ)
    (hs : (N k).IsNear η ((W.toEnd k).slice z'.2 r) s) :
    ∀ᶠ n in l, (N k).IsNear θ ((W.toEnd k).slice (z n).2 r) s := by
  filter_upwards [h.exists_isClose rfl (ENNReal.ofReal_pos.2 (sub_pos.2 hηθ)),
    ht.eventually_ge_atTop (ε k * r)] with n ⟨A, hA, hAz, g, hg, hgA⟩ ht
  have hp (y : (N k).Slice) : (r, y) ∈ (W.endAt k).map.source :=
    ((W.endAt k).mem_source_map _).2 hr
  have h1 : (W.toEnd k).slice A r = (W.toEnd k).slice (z n).2 r := funext fun y => PiLp.ext fun i =>
    congrArg (fun v : FormSpace => v i.succ)
      (hAz _ ((W.isEndSystem.apply_map k _ (hp y)).trans_le ht))
  have h2 := (W.toEnd k).slice_gaugeTransform hg.1 A (t := r) hr
  have h3 := hs.of_norm_sub_le (B := (W.toEnd k).slice (F.gaugeTransform g A) r) (η := θ - η)
    fun y => ?_
  · rw [sub_add_cancel, h2] at h3
    exact h1 ▸ SliceDatum.IsNear.of_gaugeTransform ((W.toEnd k).slice_mem_gaugeGroup hg hr) h3
  · have h4 := hgA.enorm_le ((W.endAt k).map (r, y)) (notMem_empty _)
    rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (sub_pos.2 hηθ).le] at h4
    have h5 := norm_tailForm_le (F.gaugeTransform g A ((W.endAt k).map (r, y)) -
      z'.2 ((W.endAt k).map (r, y)))
    rw [map_sub] at h5
    exact h5.trans h4

/-- **Broken limits which lose nothing** are limits of subsequences. -/
theorem IsBrokenLimit.exists_strictMono {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {P : Problem F.theory Λ Φ}
    {z : ℕ → Λ × (M → FormSpace)} {z' : Λ × (M → FormSpace)}
    (h : W.IsBrokenLimit P (hyperfilter ℕ) z x z' x 0 0) : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ δ > 0, ∀ᶠ n in atTop, ∃ g ∈ F.gaugeGroup,
        T.IsClose ∅ (F.gaugeTransform g (z (φ n)).2) z'.2 δ := by
  obtain ⟨φ, hφ, hφl⟩ := extraction_forall_of_frequently (P := fun j n => ∃ g ∈ F.gaugeGroup,
    T.IsClose ∅ (F.gaugeTransform g (z n).2) z'.2 (j + 1)⁻¹) fun j =>
      (h.exists_isClose rfl rfl rfl (by simp)).frequently.filter_mono Nat.hyperfilter_le_atTop
  refine ⟨φ, hφ, fun θ hθ => ?_⟩
  obtain ⟨i, hi⟩ := ENNReal.exists_inv_nat_lt hθ.ne'
  filter_upwards [eventually_ge_atTop i] with n hn
  refine (hφl n).imp fun g hg => ⟨hg.1, hg.2.mono subset_rfl (le_trans ?_ hi.le)⟩
  exact ENNReal.inv_le_inv.2 ((Nat.cast_le.2 hn).trans le_self_add)

variable [Finite κ] {P : Perturbation F} {c₀ : (∀ k, (N k).CriticalClass) → ℝ}
  {c : ∀ k, (N k).CriticalClass → (N k).CriticalClass → ℝ}
  (hg : W.IsGrading P.problem univ c₀ c) {m : ℕ} (hlim : ∀ z : ℕ → Unit × (M → FormSpace),
    (∀ n, z n ∈ P.problem.solutions (W.ofDimension P.problem x m)) →
      ∃ z' u k q, W.IsBrokenLimit P.problem (hyperfilter ℕ) z x z' u k q)
include hg hlim

/-- **Solutions with another limit than `w`** at the end `k`.  Let `n` be the dimension of
trajectories from this limit to `w` further out, modulo eight.  If the dimension is less than
`8 - n`, then at one of eight times the solution is near another class than `w`. -/
theorem IsGrading.exists_forall_exists_isNear {k : κ} {δ : (N k).CriticalClass → ZMod 8}
    (hδ : (N k).IsDegree (c k) δ) {w : (N k).CriticalClass} (hw : x k ≠ w) {n : ℕ}
    (hn : (n : ZMod 8) = if 0 < ε k then δ (x k) - δ w else δ w - δ (x k)) (hmn : m + n < 8)
    {η : ℝ} (hη : 0 < η) : ∃ L : ℝ, ∀ r : Fin 8 → ℝ, (∀ i, L ≤ r i) →
      (∀ i j, i ≠ j → L ≤ |r i - r j|) →
        ∀ z ∈ P.problem.solutions (W.ofDimension P.problem x m), ∃ i, ∃ s ≠ w,
          (N k).IsNear η ((W.toEnd k).slice z.2 (ε k * r i)) s := by
  by_contra! h
  choose r hr hr' z hz hrz using fun n : ℕ => h n
  obtain ⟨z', u, m', q, hl⟩ := hlim z hz
  obtain ⟨d, e, -, -, h0, he, hde⟩ :=
    hg.exists_eq_add isClosed_univ hl fun n => ⟨hz n, mem_univ _⟩
  have := Fintype.ofFinite κ
  have hem : e k ≤ m := by
    rw [finsum_eq_sum_of_fintype] at hde
    have h1 := Finset.single_le_sum (f := fun k => (e k : ℤ)) (fun k _ => Int.natCast_nonneg _)
      (Finset.mem_univ k)
    have := h0 rfl
    beta_reduce at h1
    omega
  have hat : Tendsto (fun n : ℕ => (n : ℝ)) (hyperfilter ℕ) atTop :=
    tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop
  obtain ⟨i, -, v, hv, d', hd', h1, h2⟩ := hl.exists_forall_isNear (hg.isGrading k) hδ (he k)
    (S := Finset.univ) (r := fun (i : Fin 8) n => r n i) (by simp; omega)
    (fun i _ => tendsto_atTop_mono (fun n => hr n i) hat)
    fun i _ j _ hij => tendsto_atTop_mono (fun n => hr' n i j hij) hat
  obtain rfl : v = w := by
    by_contra hvw
    obtain ⟨n, hn⟩ := (hv η hη).exists
    exact hrz n i v hvw hn
  have h3 : ((d' + n : ℕ) : ZMod 8) = 0 := by
    rw [Nat.cast_add, h1, hn]
    split_ifs <;> ring
  have h4 : d' ≠ 0 := fun h => hw (h2 h).symm
  have h5 := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 h3)
  omega

/-- **Solutions which are near no other classes than their limits** at times `r k i`, as in
`exists_forall_exists_isNear`, have convergent subsequences. -/
theorem IsGrading.exists_tendsto_of_not_isNear (hm : m < 8)
    {δ : ∀ k, (N k).CriticalClass → ZMod 8} (hδ : ∀ k, (N k).IsDegree (c k) (δ k))
    {η : ℝ} (hη : 0 < η) {r : κ → Fin 8 → ℝ} (hr0 : ∀ k i, 0 < r k i)
    (hr : ∀ (u : ∀ k, (N k).CriticalClass) (m' n : ℕ) (k : κ), u k ≠ x k → (n : ZMod 8) =
      (if 0 < ε k then δ k (u k) - δ k (x k) else δ k (x k) - δ k (u k)) → m' + n < 8 →
        ∀ z ∈ P.problem.solutions (W.ofDimension P.problem u m'), ∃ i, ∃ s ≠ x k,
          (N k).IsNear (η / 2) ((W.toEnd k).slice z.2 (ε k * r k i)) s)
    {z : ℕ → Unit × (M → FormSpace)}
    (hz : ∀ n, z n ∈ P.problem.solutions (W.ofDimension P.problem x m))
    (hzr : ∀ n k i, ∀ s ≠ x k, ¬(N k).IsNear η ((W.toEnd k).slice (z n).2 (ε k * r k i)) s) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z' ∈ P.problem.solutions (W.ofDimension P.problem x m),
      ∀ δ > 0, ∀ᶠ n in atTop, ∃ g ∈ F.gaugeGroup,
        T.IsClose ∅ (F.gaugeTransform g (z (φ n)).2) z'.2 δ := by
  obtain ⟨z', u, m', q, hl⟩ := hlim z hz
  obtain ⟨d, e, hd, -, h0, he, hde⟩ :=
    hg.exists_eq_add isClosed_univ hl fun n => ⟨hz n, mem_univ _⟩
  have := Fintype.ofFinite κ
  have h0 : 0 ≤ d := h0 rfl
  have hem (k : κ) : d + 8 * m' + e k ≤ m := by
    rw [finsum_eq_sum_of_fintype] at hde
    have h1 := Finset.single_le_sum (f := fun k => (e k : ℤ)) (fun k _ => Int.natCast_nonneg _)
      (Finset.mem_univ k)
    beta_reduce at h1
    omega
  obtain ⟨t, ht, h1, h2⟩ := hl.exists_isLimitBefore
  have hek (k : κ) := (h2 k).natCast_eq (hg.isGrading k) (hδ k) (he k)
  have hsum : 0 ≤ ∑ᶠ k, (e k : ℤ) := finsum_nonneg fun k => Int.natCast_nonneg _
  obtain rfl : m' = 0 := by omega
  obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have hz' : z' ∈ P.problem.solutions (W.ofDimension P.problem u d) :=
    ⟨⟨h1.isField, h1.equation_eq_zero, rfl⟩, h1.mem_withLimits, hd⟩
  -- the limit has the same limits on the ends
  obtain rfl : u = x := by
    funext k
    by_contra hk
    obtain ⟨i, s, hs, h3⟩ := hr u d (e k) k hk (hek k) (by have := hem k; omega) z' hz'
    have hε : ε k * (ε k * r k i) = r k i := by rw [← mul_assoc, W.sign_mul_self, one_mul]
    obtain ⟨n, hn⟩ := (h1.eventually_isNear ht (hε.symm ▸ hr0 k i) (half_lt_self hη) h3).exists
    exact hzr n k i s hs hn
  -- so nothing is lost
  have hek (k : κ) : e k = 0 := by
    have h3 : (e k : ZMod 8) = 0 := (hek k).trans (by simp)
    exact Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).1 h3) (by have := hem k; omega)
  obtain rfl : m = d := by
    simp only [hek, Nat.cast_zero, finsum_zero] at hde
    omega
  have hq : q = 0 := funext fun k => by
    have h3 := he k
    have h4 := (hg.isGrading k).add (u k) (u k) (u k)
    rw [ite_self, hek, Nat.cast_zero] at h3
    rw [Pi.zero_apply]
    linarith
  obtain ⟨φ, hφ, h3⟩ := (hq ▸ hl).exists_strictMono
  exact ⟨φ, hφ, z', hz', h3⟩

end FurtherProofs.InstantonKnot.QuaternionBundle.Ends
