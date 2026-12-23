/-
Staircases over a surface are connected.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Staircase
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Separation.Hausdorff

/-!
# Staircases are connected

A staircase over a surface whose band does not separate it is connected, if its lowest floor is
connected and contains the band.

## Main results

* `InstantonKnot.continuous_wind`: the map that winds across the band is continuous.
* `InstantonKnot.isConnected_stairs`: staircases are connected.
-/

open Function Set Topology

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {S : Type*} {b : Circle × ℝ → S} {k : ℕ} {A : Set S}

theorem continuous_ramp : Continuous ramp := by
  unfold ramp
  fun_prop

theorem ramp_of_le {t : ℝ} (ht : t ≤ -1) : ramp t = 0 := by
  rw [ramp, max_eq_left ((min_le_right _ _).trans (by linarith))]

theorem ramp_of_ge {t : ℝ} (ht : 1 ≤ t) : ramp t = 1 := by
  rw [ramp, min_eq_left (by linarith), max_eq_right zero_le_one]

theorem wind_apply (hb : Injective b) (p : Circle × ℝ) :
    wind b (b p) = Circle.exp (-(2 * Real.pi * ramp p.2)) :=
  hb.extend_apply _ _ _

variable [TopologicalSpace S]

/-- A function that depends on the height in the band only, and is constant outside of it, is
continuous where it is in the band. -/
theorem continuousAt_extend_band [T2Space S] (hb : IsOpenEmbedding b) {X : Type*}
    [TopologicalSpace X] {φ : ℝ → X} {c : X} (hφ : ∀ t, 1 ≤ |t| → φ t = c) {x : S}
    (hx : ∀ z t, b (z, t) = x → ContinuousAt φ t) :
    ContinuousAt (extend b (fun p => φ p.2) fun _ => c) x := by
  by_cases h : x ∈ range b
  · obtain ⟨⟨z, t⟩, rfl⟩ := h
    refine hb.continuousAt_iff.1 ?_
    rw [show extend b (fun p => φ p.2) (fun _ => c) ∘ b = fun p => φ p.2 from
      funext fun p => hb.injective.extend_apply _ _ p]
    exact ContinuousAt.comp (f := Prod.snd) (g := φ) (x := (z, t)) (hx z t rfl) continuousAt_snd
  · have hcl : IsClosed (b '' (univ ×ˢ Icc (-1 : ℝ) 1)) :=
      ((isCompact_univ.prod isCompact_Icc).image hb.continuous).isClosed
    refine (continuousAt_const (y := c)).congr (Filter.eventuallyEq_of_mem
      (hcl.isOpen_compl.mem_nhds fun ⟨p, _, hp⟩ => h ⟨p, hp⟩) fun y hy => ?_)
    by_cases hy' : y ∈ range b
    · obtain ⟨p, rfl⟩ := hy'
      rw [hb.injective.extend_apply]
      refine (hφ _ (not_lt.1 fun hp => hy ⟨p, ⟨mem_univ _, ?_⟩, rfl⟩)).symm
      exact ⟨(abs_lt.1 hp).1.le, (abs_lt.1 hp).2.le⟩
    · exact (extend_apply' (fun p => φ p.2) (fun _ => c) _ hy').symm

/-- The map that winds across the band is continuous. -/
theorem continuous_wind [T2Space S] (hb : IsOpenEmbedding b) : Continuous (wind b) :=
  continuous_iff_continuousAt.2 fun x => continuousAt_extend_band hb
    (φ := fun t => Circle.exp (-(2 * Real.pi * ramp t))) (c := 1) (fun t ht => by
      rcases le_abs.1 ht with h | h
      · simp [ramp_of_ge h]
      · simp [ramp_of_le (show t ≤ -1 by linarith)]) fun z t _ =>
    (Circle.exp.continuous.comp (continuous_const.mul continuous_ramp).neg).continuousAt

theorem exp_div_pow (hk : 0 < k) (r : ℝ) :
    Circle.exp (2 * Real.pi * r / k) ^ k = Circle.exp (2 * Real.pi * r) := by
  rw [← Circle.exp_natCast_mul, mul_div_cancel₀ _ (by positivity)]

/-- The `k`-th roots of a point of the circle. -/
theorem exists_eq_exp_div (hk : 0 < k) {ζ : Circle} {r : ℝ}
    (h : ζ ^ k = Circle.exp (2 * Real.pi * r)) :
    ∃ m < k, ζ = Circle.exp (2 * Real.pi * (m + r) / k) := by
  obtain ⟨s, rfl⟩ := Circle.exp_surjective ζ
  rw [← Circle.exp_natCast_mul, Circle.exp_eq_exp] at h
  obtain ⟨n, hn⟩ := h
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hkz : (0 : ℤ) < k := by exact_mod_cast hk
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg n hkz.ne')
  have hlt := Int.emod_lt_of_pos n hkz
  refine ⟨m, by omega, Circle.exp_eq_exp.2 ⟨n / k, ?_⟩⟩
  have h1 : (n : ℝ) = m + k * (n / k : ℤ) := by
    have := Int.emod_add_mul_ediv n k
    rw [hm] at this
    exact_mod_cast this.symm
  rw [div_add' _ _ _ hk'.ne', eq_div_iff hk'.ne', mul_comm s, hn, h1]
  ring

/-- **Staircases are connected.** -/
theorem isConnected_stairs [T2Space S] (hb : IsOpenEmbedding b) (hA : IsConnected A)
    (hbA : range b ⊆ A) (hc : IsConnected (range fun z => b (z, 0))ᶜ) (hk : 0 < k) :
    IsConnected (stairs k b A) := by
  have hk' : (k : ℝ) ≠ 0 := by positivity
  let E : ℝ → Circle := fun r => Circle.exp (2 * Real.pi * r / k)
  have hE : Continuous E := by fun_prop
  -- the slopes over the band
  let P : ℤ → Circle × ℝ → S × Circle := fun m p => (b p, E (m - ramp p.2))
  have hP : ∀ m p, P m p ∈ stairs k b A := fun m p => by
    refine ⟨?_, Or.inl (hbA (mem_range_self p))⟩
    show E _ ^ k = wind b (b p)
    rw [wind_apply hb.injective, exp_div_pow hk, mul_sub, Circle.exp_sub,
      Circle.exp_two_pi_mul_int, one_div, Circle.exp_neg]
  have hPc : ∀ m, Continuous (P m) := fun m => hb.continuous.prodMk
    (hE.comp (continuous_const.sub (continuous_ramp.comp continuous_snd)))
  refine ⟨⟨_, hP 0 (1, 0)⟩, isPreconnected_of_forall_constant fun f hf => ?_⟩
  -- the value on each slope
  let d : ℤ → Bool := fun m => f (P m (1, 0))
  have hd : ∀ m p, f (P m p) = d m := fun m p =>
    isPreconnected_univ.constant (hf.comp_continuous (hPc m) (hP m)).continuousOn
      (mem_univ p) (mem_univ _)
  -- the floors
  let u : S → ℝ := extend b (fun p => (if p.2 < 0 then 0 else 1) - ramp p.2) fun _ => 0
  have hub : ∀ p, u (b p) = (if p.2 < 0 then 0 else 1) - ramp p.2 := hb.injective.extend_apply _ _
  have hux : ∀ x ∉ range b, u x = 0 := extend_apply' _ _
  let F : ℤ → S → S × Circle := fun m x => (x, E (m + u x))
  have hFb : ∀ m z t, F m (b (z, t)) = if t < 0 then P m (z, t) else P (m + 1) (z, t) :=
    fun m z t => by
      simp only [F, P, hub]
      split_ifs
      · rw [zero_sub, sub_eq_add_neg]
      · rw [Int.cast_add, Int.cast_one, add_sub_assoc]
  have hFx : ∀ m, ∀ x ∉ range b, F m x = (x, E m) := fun m x hx => by
    simp only [F, hux x hx, add_zero]
  have hcore : ∀ z t, t ≠ 0 → b (z, t) ∈ (range fun z => b (z, 0))ᶜ := by
    rintro z t ht ⟨w, hw⟩
    exact ht (congrArg Prod.snd (hb.injective hw)).symm
  have hFc : ∀ m, ∀ x ∈ (range fun z => b (z, 0))ᶜ, ContinuousAt (F m) x := fun m x hx => by
    refine continuousAt_id.prodMk (hE.continuousAt.comp (continuousAt_const.add ?_))
    refine continuousAt_extend_band hb (φ := fun t => (if t < 0 then 0 else 1) - ramp t) (c := 0)
      (fun t ht => ?_) fun z t hzt => ?_
    · rcases le_abs.1 ht with h | h
      · rw [if_neg (by linarith), ramp_of_ge h, sub_self]
      · rw [if_pos (by linarith), ramp_of_le (by linarith), sub_self]
    · have ht : t ≠ 0 := fun h0 => hx ⟨z, by rw [← h0]; exact hzt⟩
      refine ContinuousAt.sub ?_ continuous_ramp.continuousAt
      rcases ht.lt_or_gt with h | h
      · exact continuousAt_const.congr (Filter.eventuallyEq_of_mem (Iio_mem_nhds h)
          fun s hs => (if_pos hs).symm)
      · exact continuousAt_const.congr (Filter.eventuallyEq_of_mem (Ioi_mem_nhds h)
          fun s hs => (if_neg (not_lt.2 (le_of_lt hs))).symm)
  -- the value is the same on all slopes
  have hstep : ∀ m : ℕ, 0 < m → m < k → ∀ x ∈ (range fun z => b (z, 0))ᶜ,
      f (F m x) = d m ∧ d (m + 1) = d m := fun m hm hmk => by
    have hmem : ∀ x, F m x ∈ stairs k b A := fun x => by
      by_cases hx : x ∈ range b
      · obtain ⟨⟨z, t⟩, rfl⟩ := hx
        rw [hFb]
        split_ifs
        exacts [hP _ _, hP _ _]
      · rw [hFx m x hx]
        refine ⟨?_, Or.inr fun h1 => ?_⟩
        · show E _ ^ k = wind b x
          rw [exp_div_pow hk, wind_of_notMem hx, Circle.exp_two_pi_mul_int]
        · obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h1
          rw [div_eq_iff hk', Int.cast_natCast] at hn
          have : (m : ℝ) = n * k := by
            have := Real.two_pi_pos
            apply mul_left_cancel₀ this.ne'
            linarith
          have h2 : (m : ℤ) = n * k := by exact_mod_cast this
          have h3 : 0 < n := (pos_iff_pos_of_mul_pos (show 0 < n * (k : ℤ) by omega)).2 (by omega)
          nlinarith
    have hcont : ContinuousOn (fun x => f (F m x)) (range fun z => b (z, 0))ᶜ := fun x hx =>
      ((hf _ (hmem x)).comp (hFc m x hx).continuousWithinAt fun y _ => hmem y)
    have h1 : f (F m (b (1, -1))) = d m := by
      rw [hFb, if_pos (by norm_num), hd]
    have h2 : f (F m (b (1, 1))) = d (m + 1) := by
      rw [hFb, if_neg (by norm_num), hd]
    intro x hx
    have h3 := hc.isPreconnected.constant hcont hx (hcore 1 (-1) (by norm_num))
    have h4 := hc.isPreconnected.constant hcont (hcore 1 1 (by norm_num))
      (hcore 1 (-1) (by norm_num))
    exact ⟨h3.trans h1, h2.symm.trans (h4.trans h1)⟩
  have hall : ∀ m : ℕ, m < k → d (m + 1) = d 1 := fun m hm => by
    induction m with
    | zero => rw [Nat.cast_zero, zero_add]
    | succ m ih =>
      have := (hstep (m + 1) (by omega) hm _ (hcore 1 1 one_ne_zero)).2
      push_cast at this ⊢
      exact this.trans (ih (by omega))
  have hzero : d 0 = d 1 := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [← hall m (by omega)]
    refine congrArg f (Prod.ext rfl ?_)
    show E (((0 : ℤ) : ℝ) - ramp 0) = E (((m + 1 : ℤ) : ℝ) - ramp 0)
    refine (Circle.exp_eq_exp.2 ⟨1, ?_⟩).symm
    push_cast at hk' ⊢
    field_simp
    ring
  have hband : ∀ m < k, ∀ p, f (F m (b p)) = d 1 := fun m hm p => by
    rw [hFb]
    split_ifs
    · rw [hd]
      rcases m.eq_zero_or_pos with rfl | h
      · exact hzero
      · obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
        exact_mod_cast hall l (by omega)
    · rw [hd]
      exact hall m hm
  -- the value everywhere
  have hfloor : ∀ x, Circle.exp (2 * Real.pi * u x) = wind b x := fun x => by
    by_cases hx : x ∈ range b
    · obtain ⟨p, rfl⟩ := hx
      rw [wind_apply hb.injective, hub]
      split_ifs
      · rw [zero_sub, mul_neg]
      · rw [mul_sub, mul_one, Circle.exp_sub, Circle.exp_two_pi, one_div, Circle.exp_neg]
    · rw [wind_of_notMem hx, hux x hx, mul_zero, Circle.exp_zero]
  have hlow : ∀ x ∈ A, f (F 0 x) = d 1 := fun x hx => by
    have hmem : MapsTo (F 0) A (stairs k b A) := fun y hy =>
      ⟨(exp_div_pow hk _).trans (by simpa using hfloor y), Or.inl hy⟩
    have hcont : ContinuousOn (fun y => f (F 0 y)) A := fun y hy => by
      by_cases hyb : y ∈ range b
      · refine ((continuousAt_const (y := d 1)).congr (Filter.eventuallyEq_of_mem
          (hb.isOpen_range.mem_nhds hyb) ?_)).continuousWithinAt
        rintro _ ⟨p, rfl⟩
        exact (hband 0 hk p).symm
      · exact (hf _ (hmem hy)).comp (hFc 0 y fun ⟨z, hz⟩ => hyb ⟨_, hz⟩).continuousWithinAt hmem
    exact (hA.isPreconnected.constant hcont hx (hbA (mem_range_self (1, 0)))).trans
      (hband 0 hk (1, 0))
  have key : ∀ y ∈ stairs k b A, f y = d 1 := by
    rintro ⟨x, ζ⟩ ⟨h1, h2⟩
    obtain ⟨m, hm, rfl⟩ := exists_eq_exp_div hk (h1.trans (hfloor x).symm)
    by_cases hx : x ∈ range b
    · obtain ⟨p, rfl⟩ := hx
      exact hband m hm p
    · rcases m.eq_zero_or_pos with rfl | h
      · exact hlow x (h2.resolve_right fun h3 => h3 (by simp [hux x hx]))
      · refine (hstep m h hm x fun ⟨z, hz⟩ => hx ⟨_, hz⟩).1.trans ?_
        obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
        exact hall l (by omega)
  exact fun x hx y hy => (key x hx).trans (key y hy).symm

end FurtherProofs.InstantonKnot
