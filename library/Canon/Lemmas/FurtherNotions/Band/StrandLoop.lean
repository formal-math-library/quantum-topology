/-
The closed curves that run through the strands of a permutation.
-/
import Canon.Lemmas.FurtherNotions.Band.CycleInversions
import Canon.Lemmas.FurtherNotions.Band.StripStrand
import Canon.Lemmas.FurtherNotions.LoopClass.GenericLoop
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The closed curves of a system of strands

A system of strands for a permutation `σ` of `k` letters consists of `k` strands through the strip
`|im z| ≤ π` of the plane, the strand `i` from the `i`-th lower to the `σ i`-th upper end, any two
of which cross at most once.  The exponential function closes the strip to a ring around the origin,
and the strands of a cycle of `σ` to a closed curve, which runs around the origin as many times as
the cycle has elements.

* `FurtherNotions.IsStrandSystem θ x σ E`: the sets `E i` form a system of strands for `σ`.
* `FurtherNotions.IsStrandSystem.inter_nonempty_iff`: two strands cross if and only if `σ` reverses
  their order.
* `FurtherNotions.IsStrandSystem.exists_loop`: the closed curve of a cycle of length `T` is generic, and
  the number of its double points has the parity of `T - 1`.
-/

open Set Topology MarkedSurface Function
open scoped Real

namespace FurtherNotions

/-- Paths each of which starts where the previous one ends form a continuous curve. -/
theorem continuous_floor_fract {X : Type*} [TopologicalSpace X] {f : ℤ → ℝ → X}
    (hf : ∀ n, ContinuousOn (f n) (Icc 0 1)) (h : ∀ n, f n 1 = f (n + 1) 0) :
    Continuous fun u : ℝ => f ⌊u⌋ (Int.fract u) := by
  refine LocallyFinite.continuous (f := fun n : ℤ => Icc (n : ℝ) (n + 1)) (fun x => ?_)
    (iUnion_Icc_intCast ℝ) (fun n => isClosed_Icc) fun n => ?_
  · refine ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith),
      (finite_Icc ⌊x - 2⌋ ⌈x + 1⌉).subset ?_⟩
    rintro n ⟨y, ⟨h1, h2⟩, h3, h4⟩
    refine ⟨?_, ?_⟩
    · exact_mod_cast (show (⌊x - 2⌋ : ℝ) ≤ n by linarith [Int.floor_le (x - 2)])
    · exact_mod_cast (show (n : ℝ) ≤ x + 1 by linarith).trans (Int.le_ceil _)
  · have h1 : ContinuousOn (fun u : ℝ => f n (u - n)) (Icc (n : ℝ) (n + 1)) :=
      (hf n).comp (by fun_prop) fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
    refine h1.congr fun u hu => ?_
    rcases hu.2.eq_or_lt with h2 | h2
    · have h3 : ⌊u⌋ = n + 1 := by
        rw [h2]
        exact_mod_cast Int.floor_intCast (R := ℝ) (n + 1)
      have h4 : Int.fract u = 0 := by
        rw [Int.fract, h3, h2]
        push_cast
        ring
      change f ⌊u⌋ (Int.fract u) = f n (u - n)
      rw [h3, h4, h2, add_sub_cancel_left, h]
    · have h3 : ⌊u⌋ = n := Int.floor_eq_iff.2 ⟨hu.1, h2⟩
      change f ⌊u⌋ (Int.fract u) = f n (u - n)
      rw [Int.fract, h3]

/-- The subsets `E i` of the plane form a *system of strands* for the permutation `σ`: the set `E i`
is a strand from `x i - π i` to `x (σ i) + π i`, where `x 0 < … < x (k - 1)`, two strands have at
most one common point, where they cross, and there is no common point of three strands. -/
structure IsStrandSystem (θ : ℝ) {k : ℕ} (x : Fin k → ℝ) (σ : Equiv.Perm (Fin k))
    (E : Fin k → Set ℂ) : Prop where
  /-- The strands are in order. -/
  strictMono : StrictMono x
  /-- The sets are strands. -/
  strand : ∀ i, IsStrand θ (x i) (x (σ i)) (E i)
  /-- Two strands have at most one common point. -/
  subsingleton : ∀ i j, i ≠ j → (E i ∩ E j).Subsingleton
  /-- Two strands cross at their common point. -/
  crosses : ∀ i j, i ≠ j → ∀ p ∈ E i ∩ E j, CrossesAt (E i) (E j) p
  /-- Three strands have no common point. -/
  triple : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → ∀ p ∈ E i ∩ E j, p ∉ E l

namespace IsStrandSystem

variable {θ : ℝ} {k : ℕ} {x : Fin k → ℝ} {σ : Equiv.Perm (Fin k)} {E : Fin k → Set ℂ}

/-- Points of strands with the same exponential are equal, if neither is an upper end. -/
theorem eq_of_exp_eq {z w : ℂ} (hz1 : -π ≤ z.im) (hz2 : z.im < π) (hw1 : -π ≤ w.im)
    (hw2 : w.im < π) (h : Complex.exp z = Complex.exp w) : z = w := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have him : z.im = w.im + n * (2 * π) := by
    rw [hn]
    simp
  have h1 : (n : ℝ) < 1 := by
    by_contra hcon
    push Not at hcon
    nlinarith [Real.pi_pos]
  have h2 : (-1 : ℝ) < n := by
    by_contra hcon
    push Not at hcon
    nlinarith [Real.pi_pos]
  have h3 : n = 0 := by
    have h4 : n < 1 := by exact_mod_cast h1
    have h5 : -1 < n := by exact_mod_cast h2
    omega
  rw [hn, h3]
  simp

/-- The crossing of two strands lies in the open strip. -/
theorem abs_im_lt (h : IsStrandSystem θ x σ E) {i j : Fin k} (hij : i ≠ j) {q : ℂ}
    (hq : q ∈ E i ∩ E j) : |q.im| < π :=
  (h.strand i).abs_im_lt hq.1 (fun e => hij (h.strictMono.injective (by
    have h1 := (h.strand j).low q hq.2 (by rw [e]; exact neg_lt_neg (h.strand i).lt_pi)
    rw [← h1, e]))) fun e => hij (σ.injective (h.strictMono.injective (by
    have h1 := (h.strand j).high q hq.2 (by rw [e]; exact (h.strand i).lt_pi)
    rw [← h1, e])))

/-- Two strands cross if and only if the permutation reverses their order. -/
theorem inter_nonempty_iff (h : IsStrandSystem θ x σ E) {i j : Fin k} (hij : i < j) :
    (E i ∩ E j).Nonempty ↔ σ j < σ i := by
  have h1 := (h.strand i).inter_nonempty_iff (h.strand j) (h.strictMono.injective.ne hij.ne')
    (h.strictMono.injective.ne (σ.injective.ne hij.ne')) (h.subsingleton i j hij.ne)
    (h.crosses i j hij.ne)
  rw [h1, h.strictMono.lt_iff_lt, h.strictMono.lt_iff_lt]
  exact iff_true_left hij

/-- **The parity of the number of double points.**  The number of the crossings between the strands
of a cycle of length `T` has the parity of `T - 1`. -/
theorem even_ncard_crossings (h : IsStrandSystem θ x σ E) (i₀ : Fin k) :
    Even ({p | ∃ i j, σ.SameCycle i₀ i ∧ σ.SameCycle i₀ j ∧ i ≠ j ∧
      p ∈ Complex.exp '' (E i ∩ E j)}.ncard + minimalPeriod σ i₀ + 1) := by
  classical
  set N : Finset (Fin k × Fin k) := Finset.univ.filter fun p =>
    σ.SameCycle i₀ p.1 ∧ σ.SameCycle i₀ p.2 ∧ p.1 < p.2 ∧ σ p.2 < σ p.1
  have hmem : ∀ p, p ∈ N ↔ σ.SameCycle i₀ p.1 ∧ σ.SameCycle i₀ p.2 ∧ p.1 < p.2 ∧ σ p.2 < σ p.1 :=
    fun p => by simp [N]
  have hpt : ∀ p ∈ N, ∃ q, q ∈ E p.1 ∩ E p.2 := fun p hp =>
    (h.inter_nonempty_iff ((hmem p).1 hp).2.2.1).2 ((hmem p).1 hp).2.2.2
  choose! q hq using hpt
  have hinj : InjOn (fun p => Complex.exp (q p)) (N : Set (Fin k × Fin k)) := by
    intro p hp r hr hpr
    have hp' := (hmem p).1 hp
    have hr' := (hmem r).1 hr
    have hqp := h.abs_im_lt hp'.2.2.1.ne (hq p hp)
    have hqr := h.abs_im_lt hr'.2.2.1.ne (hq r hr)
    have hqq : q p = q r := eq_of_exp_eq (abs_lt.1 hqp).1.le (abs_lt.1 hqp).2 (abs_lt.1 hqr).1.le
      (abs_lt.1 hqr).2 hpr
    have hthird : ∀ l, q p ∈ E l → l = p.1 ∨ l = p.2 := fun l hl => by
      by_contra hcon
      rw [not_or] at hcon
      exact h.triple p.1 p.2 l hp'.2.2.1.ne (Ne.symm hcon.1) (Ne.symm hcon.2) _ (hq p hp) hl
    have h1 := hthird r.1 (hqq ▸ (hq r hr).1)
    have h2 := hthird r.2 (hqq ▸ (hq r hr).2)
    have h3 := hp'.2.2.1
    have h4 := hr'.2.2.1
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd h4 (by rw [h1, h2]; exact lt_irrefl _)
    · exact Prod.ext h1.symm h2.symm
    · exact absurd h4 (by rw [h1, h2]; exact h3.not_gt)
    · exact absurd h4 (by rw [h1, h2]; exact lt_irrefl _)
  have hD : {p | ∃ i j, σ.SameCycle i₀ i ∧ σ.SameCycle i₀ j ∧ i ≠ j ∧
      p ∈ Complex.exp '' (E i ∩ E j)} =
      (fun p => Complex.exp (q p)) '' (N : Set (Fin k × Fin k)) := by
    ext z
    constructor
    · rintro ⟨i, j, hi, hj, hij, w, hw, rfl⟩
      have hlt : ∀ i j, σ.SameCycle i₀ i → σ.SameCycle i₀ j → i < j → w ∈ E i ∩ E j →
          Complex.exp w ∈ (fun p => Complex.exp (q p)) '' (N : Set (Fin k × Fin k)) :=
        fun i j hi hj hij hw => by
          have hN : (i, j) ∈ N := (hmem _).2 ⟨hi, hj, hij, (h.inter_nonempty_iff hij).1 ⟨w, hw⟩⟩
          exact ⟨(i, j), hN, congrArg _ (h.subsingleton i j hij.ne (hq (i, j) hN) hw)⟩
      rcases lt_or_gt_of_ne hij with h1 | h1
      · exact hlt i j hi hj h1 hw
      · exact hlt j i hj hi h1 hw.symm
    · rintro ⟨p, hp, rfl⟩
      have hp' := (hmem p).1 hp
      exact ⟨p.1, p.2, hp'.1, hp'.2.1, hp'.2.2.1.ne, q p, hq p hp, rfl⟩
  rw [hD, hinj.ncard_image, ncard_coe_finset]
  convert! even_card_inversions_cycle σ i₀

open LoopClass in
/-- **The closed curve through a cycle of strands.**  Let `T` be the length of the cycle of `i₀`
under `σ`.  The exponentials of the strands of the cycle, one after the other, form a generic closed
curve `exp ∘ F` of period `T` that runs `T` times around the origin, and the number of its double
points has the parity of `T - 1`. -/
theorem exists_loop (h : IsStrandSystem θ x σ E) (i₀ : Fin k) :
    ∃ F : ℝ → ℂ, Continuous F ∧
      (∀ u, F (u + minimalPeriod σ i₀) = F u + (2 * π * minimalPeriod σ i₀ : ℝ) * Complex.I) ∧
      IsGenericLoop (fun u => Complex.exp (F u)) (minimalPeriod σ i₀) ∧
      (range fun u => Complex.exp (F u)) = ⋃ i ∈ {i | σ.SameCycle i₀ i}, Complex.exp '' E i ∧
      Even ({p | ∃ s t, Complex.exp (F s) = p ∧ Complex.exp (F t) = p ∧
        ¬ Congruent (minimalPeriod σ i₀) s t}.ncard + minimalPeriod σ i₀ + 1) := by
  choose g hg hinj himg hg0 hg1 using fun i => (h.strand i).isArc
  set T := minimalPeriod σ i₀
  have hT : 0 < T := minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts i₀)
  -- the cycle
  have hσ : ∀ n : ℤ, σ ((σ ^ n) i₀) = (σ ^ (n + 1)) i₀ := fun n => by
    rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply]
  have hper : ∀ n m : ℤ, (σ ^ n) i₀ = (σ ^ m) i₀ ↔ (T : ℤ) ∣ n - m := fun n m => by
    have h1 : (σ ^ (n - m)) i₀ = i₀ ↔ (T : ℤ) ∣ n - m :=
      MulAction.zpow_smul_eq_iff_minimalPeriod_dvd (a := σ) (b := i₀)
    rw [← h1, sub_eq_neg_add, zpow_add, Equiv.Perm.mul_apply, zpow_neg, Equiv.Perm.inv_eq_iff_eq]
  -- the curve
  set f : ℤ → ℝ → ℂ := fun n s => g ((σ ^ n) i₀) s + (2 * π * n : ℝ) * Complex.I with hfdef
  have hf : ∀ n, ContinuousOn (f n) (Icc 0 1) := fun n => (hg _).add continuousOn_const
  have hf1 : ∀ n, f n 1 = f (n + 1) 0 := fun n => by
    simp only [f]
    rw [hg1, hg0, hσ]
    refine Complex.ext ?_ ?_
    · simp
    · simp
      ring
  set F : ℝ → ℂ := fun u => f ⌊u⌋ (Int.fract u) with hFdef
  have hF : Continuous F := continuous_floor_fract hf hf1
  have hfexp : ∀ n s, Complex.exp (f n s) = Complex.exp (g ((σ ^ n) i₀) s) := fun n s =>
    Complex.exp_eq_exp_iff_exists_int.2 ⟨n, by
      simp only [f]
      push_cast
      ring⟩
  have hfr : ∀ u : ℝ, Int.fract u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩
  have hmem : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, g i s ∈ E i := fun i s hs =>
    himg i ▸ mem_image_of_mem (g i) hs
  -- the curve does not reach the upper end of a strand before the next strand begins
  have him : ∀ (i : Fin k) (u : ℝ), -π ≤ (g i (Int.fract u)).im ∧ (g i (Int.fract u)).im < π :=
    fun i u => by
      have h1 := abs_le.1 ((h.strand i).abs_im_le _ (hmem i _ (hfr u)))
      refine ⟨h1.1, h1.2.lt_of_ne fun e => (Int.fract_lt_one u).ne ?_⟩
      refine hinj i (hfr u) (right_mem_Icc.2 zero_le_one) ?_
      rw [hg1]
      exact Complex.ext ((h.strand i).high _ (hmem i _ (hfr u)) (e ▸ (h.strand i).lt_pi)) e
  have hkey : ∀ s t, Complex.exp (F s) = Complex.exp (F t) ↔
      g ((σ ^ ⌊s⌋) i₀) (Int.fract s) = g ((σ ^ ⌊t⌋) i₀) (Int.fract t) := fun s t => by
    simp only [hFdef]
    rw [hfexp, hfexp]
    exact ⟨fun e => eq_of_exp_eq (him _ s).1 (him _ s).2 (him _ t).1 (him _ t).2 e,
      fun e => congrArg _ e⟩
  have hcong : ∀ s t, Complex.exp (F s) = Complex.exp (F t) → (σ ^ ⌊s⌋) i₀ = (σ ^ ⌊t⌋) i₀ →
      Congruent T s t := fun s t hst e => by
    rw [hkey, e] at hst
    have h1 := hinj _ (hfr s) (hfr t) hst
    obtain ⟨n, hn⟩ := (hper _ _).1 e
    refine ⟨n, ?_⟩
    have h2 : (⌊s⌋ : ℝ) - ⌊t⌋ = T * n := by exact_mod_cast hn
    linarith [Int.floor_add_fract s, Int.floor_add_fract t]
  have hcong' : ∀ s t, Congruent T s t → (σ ^ ⌊s⌋) i₀ = (σ ^ ⌊t⌋) i₀ := by
    rintro s t ⟨n, rfl⟩
    refine (hper _ _).2 ⟨n, ?_⟩
    have h1 : t + n * T = t + ((n * T : ℤ) : ℝ) := by push_cast; ring
    rw [h1, Int.floor_add_intCast]
    ring
  have hval : ∀ (n : ℤ) (a : ℝ), a ∈ Ico (0 : ℝ) 1 →
      ⌊(n : ℝ) + a⌋ = n ∧ Int.fract ((n : ℝ) + a) = a := fun n a ha =>
    ⟨Int.floor_eq_iff.2 ⟨by linarith [ha.1], by linarith [ha.2]⟩, by
      rw [Int.fract_intCast_add, Int.fract_eq_self.2 ha]⟩
  have hD : {p | ∃ s t, Complex.exp (F s) = p ∧ Complex.exp (F t) = p ∧ ¬ Congruent T s t} =
      {p | ∃ i j, σ.SameCycle i₀ i ∧ σ.SameCycle i₀ j ∧ i ≠ j ∧
        p ∈ Complex.exp '' (E i ∩ E j)} := by
    ext p
    constructor
    · rintro ⟨s, t, rfl, hst, hn⟩
      refine ⟨(σ ^ ⌊s⌋) i₀, (σ ^ ⌊t⌋) i₀, ⟨_, rfl⟩, ⟨_, rfl⟩, fun e => hn (hcong s t hst.symm e),
        g ((σ ^ ⌊s⌋) i₀) (Int.fract s), ⟨hmem _ _ (hfr s), ?_⟩, (hfexp _ _).symm⟩
      rw [(hkey s t).1 hst.symm]
      exact hmem _ _ (hfr t)
    · rintro ⟨_, _, ⟨n, rfl⟩, ⟨m, rfl⟩, hij, q, hq, rfl⟩
      have hpar : ∀ n : ℤ, q ∈ E ((σ ^ n) i₀) →
          ∃ s, Complex.exp (F s) = Complex.exp q ∧ ⌊s⌋ = n := fun n hqn => by
        obtain ⟨a, ha, haq⟩ : q ∈ g ((σ ^ n) i₀) '' Icc 0 1 := (himg _).symm ▸ hqn
        have ha1 : a ∈ Ico (0 : ℝ) 1 := ⟨ha.1, ha.2.lt_of_ne fun e => by
          have h1 := h.abs_im_lt hij hq
          rw [← haq, e, hg1] at h1
          simp [abs_of_pos Real.pi_pos] at h1⟩
        obtain ⟨h1, h2⟩ := hval n a ha1
        refine ⟨n + a, ?_, h1⟩
        simp only [hFdef]
        rw [hfexp, h1, h2, haq]
      obtain ⟨s, hs, hsn⟩ := hpar n hq.1
      obtain ⟨t, ht, htm⟩ := hpar m hq.2
      refine ⟨s, t, hs, ht, fun hst => hij ?_⟩
      rw [← hsn, ← htm]
      exact hcong' s t hst
  have hdouble : ∀ s t, Complex.exp (F s) = Complex.exp (F t) → ¬ Congruent T s t →
      (σ ^ ⌊s⌋) i₀ ≠ (σ ^ ⌊t⌋) i₀ ∧
        g ((σ ^ ⌊s⌋) i₀) (Int.fract s) ∈ E ((σ ^ ⌊s⌋) i₀) ∩ E ((σ ^ ⌊t⌋) i₀) := fun s t hst hn =>
    ⟨fun e => hn (hcong s t hst e), hmem _ _ (hfr s), (hkey s t).1 hst ▸ hmem _ _ (hfr t)⟩
  have hshift : ∀ u, F (u + T) = F u + (2 * π * T : ℝ) * Complex.I := fun u => by
    have h1 : u + (T : ℝ) = u + ((T : ℤ) : ℝ) := by push_cast; rfl
    have h2 : (σ ^ (⌊u⌋ + (T : ℤ))) i₀ = (σ ^ ⌊u⌋) i₀ := (hper _ _).2 ⟨1, by ring⟩
    simp only [hFdef, hfdef]
    rw [h1, Int.floor_add_intCast, Int.fract_add_intCast, h2]
    push_cast
    ring
  refine ⟨F, hF, hshift, ⟨by exact_mod_cast hT, Complex.continuous_exp.comp hF, fun u => ?_,
    fun s t hst hn => ⟨fun u hu => ?_, ?_⟩, ?_⟩, ?_, hD ▸ h.even_ncard_crossings i₀⟩
  · rw [hshift]
    exact Complex.exp_eq_exp_iff_exists_int.2 ⟨T, by push_cast; ring⟩
  · -- a third passage
    obtain ⟨hij, hq⟩ := hdouble s t hst hn
    by_contra hcon
    push Not at hcon
    have h1 : (σ ^ ⌊s⌋) i₀ ≠ (σ ^ ⌊u⌋) i₀ := fun e => hcon.1 (hcong u s hu e.symm)
    have h2 : (σ ^ ⌊t⌋) i₀ ≠ (σ ^ ⌊u⌋) i₀ := fun e => hcon.2 (hcong u t (hu.trans hst) e.symm)
    exact h.triple _ _ _ hij h1 h2 _ hq ((hkey u s).1 hu ▸ hmem _ _ (hfr u))
  · -- the chart at a crossing
    obtain ⟨hij, hq⟩ := hdouble s t hst hn
    set q := g ((σ ^ ⌊s⌋) i₀) (Int.fract s) with hqdef
    have hqt : g ((σ ^ ⌊t⌋) i₀) (Int.fract t) = q := ((hkey s t).1 hst).symm
    have hqπ := h.abs_im_lt hij hq
    obtain ⟨e, hqe, hq0, hei, hej⟩ := h.crosses _ _ hij q hq
    rw [image_inter_source_eq_iff] at hei hej
    have hqs : q ∈ Complex.expOpenPartialHomeomorph.source := abs_lt.1 hqπ
    have hcs : Complex.exp (F s) = Complex.exp q := hfexp _ _
    have hlog : Complex.expOpenPartialHomeomorph.symm (Complex.exp q) = q :=
      Complex.expOpenPartialHomeomorph.left_inv hqs
    have hnear : ∀ v, g ((σ ^ ⌊v⌋) i₀) (Int.fract v) = q → ∀ᶠ u in 𝓝 v,
        Complex.expOpenPartialHomeomorph.symm (Complex.exp (F u)) ∈
          e.source ∩ E ((σ ^ ⌊v⌋) i₀) := fun v hv => by
      have hv0 : Int.fract v ≠ 0 := fun h0 => by
        rw [h0, hg0] at hv
        rw [← hv] at hqπ
        simp [abs_of_pos Real.pi_pos] at hqπ
      have hfloor : ∀ᶠ u in 𝓝 v, ⌊u⌋ = ⌊v⌋ := by
        have h1 : (⌊v⌋ : ℝ) < v := by
          have h2 := Int.floor_add_fract v
          have h3 := (Int.fract_nonneg v).lt_of_ne hv0.symm
          linarith
        filter_upwards [Ioo_mem_nhds h1 (Int.lt_floor_add_one v)] with u hu
        exact Int.floor_eq_iff.2 ⟨hu.1.le, hu.2⟩
      have hH : ContinuousAt (fun u => F u - (2 * π * ⌊v⌋ : ℝ) * Complex.I) v :=
        (hF.sub continuous_const).continuousAt
      have hHv : F v - (2 * π * ⌊v⌋ : ℝ) * Complex.I = q := by
        simp only [hFdef, hfdef]
        rw [hv, add_sub_cancel_right]
      have hnhds : e.source ∩ Complex.expOpenPartialHomeomorph.source ∈
          𝓝 (F v - (2 * π * ⌊v⌋ : ℝ) * Complex.I) := by
        rw [hHv]
        exact (e.open_source.inter Complex.expOpenPartialHomeomorph.open_source).mem_nhds ⟨hqe, hqs⟩
      filter_upwards [hfloor, hH.preimage_mem_nhds hnhds] with u hu hu1
      have h1 : F u - (2 * π * ⌊v⌋ : ℝ) * Complex.I = g ((σ ^ ⌊v⌋) i₀) (Int.fract u) := by
        simp only [hFdef, hfdef]
        rw [hu, add_sub_cancel_right]
      rw [mem_preimage, h1] at hu1
      have h2 : Complex.exp (F u) = Complex.exp (g ((σ ^ ⌊v⌋) i₀) (Int.fract u)) := by
        rw [← hu]
        exact hfexp _ _
      rw [h2, show Complex.expOpenPartialHomeomorph.symm
        (Complex.exp (g ((σ ^ ⌊v⌋) i₀) (Int.fract u))) = g ((σ ^ ⌊v⌋) i₀) (Int.fract u) from
        Complex.expOpenPartialHomeomorph.left_inv hu1.2]
      exact ⟨hu1.1, hmem _ _ (hfr u)⟩
    refine ⟨Complex.expOpenPartialHomeomorph.symm.trans e, ?_, ?_, ?_, ?_⟩
    · rw [hcs]
      refine ⟨Complex.expOpenPartialHomeomorph.map_source hqs, ?_⟩
      change Complex.expOpenPartialHomeomorph.symm (Complex.exp q) ∈ e.source
      rwa [hlog]
    · rw [hcs, OpenPartialHomeomorph.coe_trans, Function.comp_apply, hlog, hq0]
    · filter_upwards [hnear s rfl] with u hu
      exact (hei _ hu.1).1 hu.2
    · filter_upwards [hnear t hqt] with u hu
      exact (hej _ hu.1).1 hu.2
  · rw [hD]
    refine (finite_iUnion fun i => finite_iUnion fun j => finite_iUnion fun hij : i ≠ j =>
      ((h.subsingleton i j hij).finite.image Complex.exp)).subset ?_
    rintro p ⟨i, j, -, -, hij, hp⟩
    exact mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨hij, hp⟩⟩⟩
  · ext p
    constructor
    · rintro ⟨u, rfl⟩
      exact mem_biUnion (x := (σ ^ ⌊u⌋) i₀) ⟨_, rfl⟩ ⟨_, hmem _ _ (hfr u), (hfexp _ _).symm⟩
    · intro hp
      obtain ⟨_, ⟨n, rfl⟩, q, hq, rfl⟩ := mem_iUnion₂.1 hp
      obtain ⟨a, ha, rfl⟩ : q ∈ g ((σ ^ n) i₀) '' Icc 0 1 := (himg _).symm ▸ hq
      rcases ha.2.eq_or_lt with h1 | h1
      · obtain ⟨h2, h3⟩ := hval (n + 1) 0 ⟨le_rfl, zero_lt_one⟩
        refine ⟨((n + 1 : ℤ) : ℝ) + 0, ?_⟩
        change Complex.exp (f _ _) = _
        rw [h2, h3, ← hf1, hfexp, h1]
      · obtain ⟨h2, h3⟩ := hval n a ⟨ha.1, h1⟩
        refine ⟨(n : ℝ) + a, ?_⟩
        change Complex.exp (f _ _) = _
        rw [h2, h3, hfexp]

end IsStrandSystem

end FurtherNotions
