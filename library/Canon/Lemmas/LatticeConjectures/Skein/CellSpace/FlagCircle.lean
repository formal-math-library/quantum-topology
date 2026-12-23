import Canon.Lemmas.LatticeConjectures.Skein.CellSpace.Gluing
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Flags glued to a circle

Two fixed-point-free involutions that join all of finitely many flags glue the segments of the
flags to a circle: going along the segments alternately across the one and the other end meets
every flag exactly once.

## Main results

* `LatticeConjectures.SimplexGluing.nonempty_homeomorph_circle`: the glued space is a circle.
-/

noncomputable section

namespace LatticeConjectures.SimplexGluing

open Function Set

variable {Φ : Type*} (c : Fin 2 → Φ → Φ)

/-- The end by which a segment is left, by the parity of the step. -/
def exitEntry (b : Bool) : Fin 2 :=
  if b then 1 else 0

/-- A step from a segment to the next one: across its exit, with the parity changed. -/
def segmentStep (q : Φ × Bool) : Φ × Bool :=
  (c (exitEntry q.2) q.1, !q.2)

variable {c} (hinv : ∀ i, Involutive (c i)) (hne : ∀ i f, c i f ≠ f)

include hinv in
/-- A step back undoes a step. -/
theorem segmentStep_back (q : Φ × Bool) :
    segmentStep c ((c (exitEntry (!q.2)) q.1), !q.2) = q := by
  obtain ⟨f, b⟩ := q
  simp [segmentStep, hinv _ f]

include hinv in
/-- The step is injective. -/
theorem segmentStep_injective : Injective (segmentStep c) := by
  rintro ⟨f, b⟩ ⟨f', b'⟩ h
  simp only [segmentStep, Prod.mk.injEq, Bool.not_inj_iff] at h
  obtain ⟨h, rfl⟩ := h
  rw [(hinv _).injective h]

include hinv hne in
/-- The orbit of a flag never meets it with the other parity. -/
theorem iterate_segmentStep_ne (m : ℕ) : ∀ f b, (segmentStep c)^[m] (f, b) ≠ (f, !b) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro f b h
    match m with
    | 0 => exact Bool.not_ne_self b (congrArg Prod.snd h).symm
    | 1 => exact hne _ f (congrArg Prod.fst h)
    | m + 2 =>
      rw [iterate_succ_apply', ← segmentStep_back hinv (f, !b)] at h
      have h' := segmentStep_injective hinv h
      rw [iterate_succ_apply] at h'
      simp only [segmentStep, Bool.not_not] at h'
      exact ih m (by omega) (c (exitEntry b) f) (!b) (by simpa using h')

/-- The parameter along a segment. -/
def segmentParam (b : Bool) (t : stdSimplex ℝ (Fin 2)) : ℝ :=
  if b then t.1 0 else t.1 1

/-- The parameter is the coordinate of the end by which the segment is entered. -/
theorem segmentParam_eq (b : Bool) (t : stdSimplex ℝ (Fin 2)) :
    segmentParam b t = t.1 (exitEntry (!b)) := by
  cases b <;> rfl

/-- The parameter and that of the opposite direction add up to one. -/
theorem segmentParam_add (b : Bool) (t : stdSimplex ℝ (Fin 2)) :
    segmentParam b t + segmentParam (!b) t = 1 := by
  have : t.1 0 + t.1 1 = 1 := stdSimplex.add_eq_one t
  cases b <;> simp [segmentParam] <;> linarith

include hinv hne in
/-- **The segments are numbered along the walk** through them: each flag has a number and a
direction, either change turns the direction round, and the change at the exit raises the number
by one. -/
theorem exists_numbering [Finite Φ] [Nonempty Φ] (hΦ : ∀ f g, changeSetoid c univ f g) :
    ∃ (N : ℕ) (k : Φ → ℕ) (side : Φ → Bool), 0 < N ∧ (∀ f, k f < N) ∧ Injective k ∧
      (∀ n < N, ∃ f, k f = n) ∧ (∀ f i, side (c i f) = !side f) ∧
      ∀ f, k (c (exitEntry (side f)) f) = (k f + 1) % N := by
  obtain ⟨f₀⟩ : Nonempty Φ := inferInstance
  set q : ℕ → Φ × Bool := fun n => (segmentStep c)^[n] (f₀, false) with hq
  set N := minimalPeriod (segmentStep c) (f₀, false) with hN
  have hNpos : 0 < N :=
    minimalPeriod_pos_of_mem_periodicPts ((segmentStep_injective hinv).mem_periodicPts _)
  have hperiod : ∀ n, q (n % N) = q n := fun n => iterate_mod_minimalPeriod_eq
  have hsucc : ∀ n, q (n + 1) = segmentStep c (q n) := fun n =>
    iterate_succ_apply' (segmentStep c) n _
  have hback : ∀ n, q (n + (N - 1)) = (c (exitEntry (!(q n).2)) (q n).1, !(q n).2) := fun n => by
    refine segmentStep_injective hinv (((hsucc _).symm.trans ?_).trans
      (segmentStep_back hinv (q n)).symm)
    simp only [hq]
    rw [show n + (N - 1) + 1 = n + N by omega, iterate_add_apply, iterate_minimalPeriod]
  have hends : ∀ n (i : Fin 2), i = exitEntry (q n).2 ∨ i = exitEntry (!(q n).2) := fun n i => by
    fin_cases i <;> cases (q n).2 <;> simp [exitEntry]
  have hstep : ∀ n i, ∃ m, q m = (c i (q n).1, !(q n).2) := fun n i => by
    rcases hends n i with rfl | rfl
    exacts [⟨n + 1, hsucc n⟩, ⟨n + (N - 1), hback n⟩]
  have hcover : ∀ f, ∃ n, (q n).1 = f := by
    intro f
    have key := changeSetoid_induction c (fun f => ∃ n, (q n).1 = f) ?_ (hΦ f f₀)
    · exact key ▸ ⟨0, rfl⟩
    intro i _ g
    have hone : ∀ g, (∃ n, (q n).1 = g) → ∃ n, (q n).1 = c i g := by
      rintro g ⟨n, rfl⟩
      obtain ⟨m, hm⟩ := hstep n i
      exact ⟨m, congrArg Prod.fst hm⟩
    refine propext ⟨fun h => ?_, hone g⟩
    have := hone _ h
    rwa [hinv i g] at this
  have hparity : ∀ m n, (q m).1 = (q n).1 → q m = q n := by
    intro m n h
    wlog hmn : m ≤ n generalizing m n
    · exact (this n m h.symm (le_of_not_ge hmn)).symm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have hd : (segmentStep c)^[d] (q m) = q (m + d) := by
      simp only [hq]
      rw [Nat.add_comm m d, iterate_add_apply]
    refine Prod.ext h ?_
    by_contra hb
    refine iterate_segmentStep_ne hinv hne d (q m).1 (q m).2 ?_
    rw [Prod.eta, hd]
    exact Prod.ext h.symm (by revert hb; cases (q m).2 <;> cases (q (m + d)).2 <;> simp)
  choose num hnum using hcover
  have hk : ∀ f, (q (num f % N)).1 = f := fun f => by rw [hperiod]; exact hnum f
  have hkmod : ∀ f n, (q n).1 = f → num f % N = n % N := fun f n h => by
    refine (iterate_injOn_Iio_minimalPeriod (f := segmentStep c) (x := (f₀, false)))
      (Nat.mod_lt _ hNpos) (Nat.mod_lt n hNpos) ?_
    change q (num f % N) = q (n % N)
    rw [hperiod n]
    exact hparity _ _ ((hk f).trans h.symm)
  refine ⟨N, fun f => num f % N, fun f => (q (num f % N)).2, hNpos, fun f => Nat.mod_lt _ hNpos,
    fun f g h => by rw [← hk f, ← hk g, show num f % N = num g % N from h],
    fun n hn => ⟨_, (hkmod _ n rfl).trans (Nat.mod_eq_of_lt hn)⟩, fun f i => ?_, fun f => ?_⟩
  · obtain ⟨m, hm⟩ := hstep (num f % N) i
    rw [hk] at hm
    change (q (num (c i f) % N)).2 = _
    rw [hkmod _ m (congrArg Prod.fst hm), hperiod, hm]
  · refine hkmod _ _ ?_
    rw [hsucc]
    exact congrArg (c _) (hk f)

/-- On the circle cut into `N` arcs a number may be reduced modulo `N`. -/
theorem exp_natCast_mod {N : ℕ} (hN : 0 < N) (n : ℕ) :
    Circle.exp (2 * Real.pi * (((n % N : ℕ) : ℝ) / N)) =
      Circle.exp (2 * Real.pi * ((n : ℝ) / N)) := by
  symm
  refine Circle.exp_eq_exp.2 ⟨((n / N : ℕ) : ℤ), ?_⟩
  rw [Int.cast_natCast]
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hdiv : (n : ℝ) = ((n % N : ℕ) : ℝ) + (N : ℝ) * ((n / N : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mod_add_div n N).symm
  generalize n / N = a, n % N = b at hdiv
  rw [hdiv]
  field_simp

/-- A point of the circle cut into `N` arcs has one number and one parameter. -/
theorem eq_of_exp_eq {N k k' : ℕ} (hk : k < N) (hk' : k' < N) {s s' : ℝ} (hs : s ∈ Ico (0 : ℝ) 1)
    (hs' : s' ∈ Ico (0 : ℝ) 1)
    (h : Circle.exp (2 * Real.pi * ((k + s) / N)) = Circle.exp (2 * Real.pi * ((k' + s') / N))) :
    k = k' ∧ s = s' := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (k.zero_le.trans_lt hk)
  have hkf : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
  have hkf' : (k' : ℝ) + 1 ≤ N := by exact_mod_cast hk'
  have hm' : (k : ℝ) + s = k' + s' + m * N := by
    field_simp at hm
    nlinarith [Real.pi_pos, hm]
  obtain rfl : m = 0 := by
    have h1 : (m : ℝ) * N < 1 * N := by
      linarith [hs.1, hs.2, hs'.1, k'.cast_nonneg (α := ℝ)]
    have h2 : (-1 : ℝ) * N < m * N := by
      linarith [hs.1, hs'.2, hs'.1, k.cast_nonneg (α := ℝ)]
    have h3 : m < 1 := by exact_mod_cast lt_of_mul_lt_mul_right h1 hN.le
    have h4 : -1 < m := by exact_mod_cast lt_of_mul_lt_mul_right h2 hN.le
    omega
  rw [Int.cast_zero, zero_mul, add_zero] at hm'
  obtain rfl : k = k' := by
    have h1 : (k : ℝ) < (k' + 1 : ℕ) := by push_cast; linarith [hs.1, hs'.2]
    have h2 : (k' : ℝ) < (k + 1 : ℕ) := by push_cast; linarith [hs.2, hs'.1]
    have := Nat.cast_lt.1 h1
    have := Nat.cast_lt.1 h2
    omega
  exact ⟨rfl, add_left_cancel hm'⟩

/-- Every point of the circle cut into `N` arcs has a number and a parameter. -/
theorem exists_exp_eq {N : ℕ} (hN : 0 < N) (z : Circle) :
    ∃ n < N, ∃ s ∈ Ico (0 : ℝ) 1, Circle.exp (2 * Real.pi * ((n + s) / N)) = z := by
  obtain ⟨x, rfl⟩ := Circle.exp_surjective z
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  set r := x / (2 * Real.pi) - ⌊x / (2 * Real.pi)⌋ with hr
  have hr0 : 0 ≤ r := Int.fract_nonneg _
  have hr1 : r < 1 := Int.fract_lt_one _
  refine ⟨⌊r * N⌋₊, (Nat.floor_lt (by positivity)).2 (by nlinarith), r * N - ⌊r * N⌋₊,
    ⟨by linarith [Nat.floor_le (by positivity : 0 ≤ r * N)],
      by linarith [Nat.lt_floor_add_one (r * N)]⟩, ?_⟩
  refine Circle.exp_eq_exp.2 ⟨-⌊x / (2 * Real.pi)⌋, ?_⟩
  rw [add_sub_cancel, mul_div_cancel_right₀ r hN'.ne', hr]
  push_cast
  field_simp
  ring

include hinv hne in
/-- **Flags with two changes glue to a circle.** -/
theorem nonempty_homeomorph_circle [Finite Φ] [Nonempty Φ]
    (hΦ : ∀ f g, changeSetoid c univ f g) :
    Nonempty (Space c ≃ₜ Circle) := by
  obtain ⟨N, k, side, hN, hkN, hkinj, hksurj, hside, hnext⟩ := exists_numbering hinv hne hΦ
  let φ₀ : (Σ _ : Φ, stdSimplex ℝ (Fin 2)) → Circle := fun a =>
    Circle.exp (2 * Real.pi * ((k a.1 + segmentParam (side a.1) a.2) / N))
  have hexit : ∀ f (t : stdSimplex ℝ (Fin 2)), t.1 (exitEntry (side f)) = 0 →
      φ₀ ⟨f, t⟩ = φ₀ ⟨c (exitEntry (side f)) f, t⟩ := fun f t h => by
    have h0 : segmentParam (!side f) t = 0 := by rw [segmentParam_eq, Bool.not_not, h]
    have h1 : segmentParam (side f) t = 1 := by linarith [segmentParam_add (side f) t]
    change Circle.exp _ = Circle.exp _
    simp only [h1, hnext, hside, h0, add_zero, exp_natCast_mod hN, Nat.cast_add, Nat.cast_one]
  have hφ : ∀ a b : Σ _ : Φ, stdSimplex ℝ (Fin 2),
      (∃ i, b.1 = c i a.1 ∧ a.2 = b.2 ∧ (a.2 : Fin 2 → ℝ) i = 0) → φ₀ a = φ₀ b := by
    rintro ⟨f, t⟩ ⟨g, u⟩ ⟨i, rfl, rfl, hi⟩
    change t.1 i = 0 at hi
    by_cases e : i = exitEntry (side f)
    · subst e
      exact hexit f t hi
    · have e' : i = exitEntry (side (c i f)) := by
        rw [hside]
        revert e
        fin_cases i <;> cases side f <;> simp [exitEntry]
      have h := hexit (c i f) t (e' ▸ hi)
      rw [← e', hinv i f] at h
      exact h.symm
  let φ : Space c → Circle := Quot.lift φ₀ hφ
  have hφc : Continuous φ := continuous_quot_lift _ (continuous_sigma fun f => by
    refine Circle.exp.continuous.comp (continuous_const.mul
      (((continuous_const (y := (k f : ℝ))).add ?_).div_const (N : ℝ)))
    simp only [segmentParam_eq]
    exact continuous_simplexCoord _)
  have hnorm : ∀ y : Space c, ∃ f t, mk c f t = y ∧ segmentParam (side f) t ∈ Ico (0 : ℝ) 1 := by
    intro y
    obtain ⟨f, t, rfl⟩ := exists_mk_eq c y
    have hnn : ∀ b, 0 ≤ segmentParam b t := fun b => segmentParam_eq b t ▸ t.2.1 _
    by_cases h : segmentParam (side f) t < 1
    · exact ⟨f, t, rfl, hnn _, h⟩
    have h0 : segmentParam (!side f) t = 0 := by
      linarith [segmentParam_add (side f) t, hnn (!side f)]
    refine ⟨c (exitEntry (side f)) f, t, (Quot.sound ⟨_, rfl, rfl, ?_⟩).symm, ?_⟩
    · rw [hside, h0]
      exact ⟨le_rfl, one_pos⟩
    · rwa [segmentParam_eq, Bool.not_not] at h0
  refine ⟨(hφc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ ⟨fun y y' h => ?_, fun z => ?_⟩))⟩
  · obtain ⟨f, t, rfl, ht⟩ := hnorm y
    obtain ⟨f', t', rfl, ht'⟩ := hnorm y'
    obtain ⟨hk, hs⟩ := eq_of_exp_eq (hkN f) (hkN f') ht ht' h
    obtain rfl := hkinj hk
    refine congrArg (mk c f) (Subtype.ext (funext fun i => ?_))
    have h1 := segmentParam_add (side f) t
    have h2 := segmentParam_add (side f) t'
    cases hb : side f <;> simp only [hb, segmentParam, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, if_false, if_true] at hs h1 h2 <;> fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;> linarith
  · obtain ⟨n, hn, s, hs, rfl⟩ := exists_exp_eq hN z
    obtain ⟨f, rfl⟩ := hksurj n hn
    let t : stdSimplex ℝ (Fin 2) :=
      ⟨if side f then ![s, 1 - s] else ![1 - s, s], fun i => by
          fin_cases i <;> cases side f <;> simp <;> linarith [hs.1, hs.2], by
        rw [Fin.sum_univ_two]
        cases side f <;> simp⟩
    have ht : segmentParam (side f) t = s := by
      simp only [segmentParam, t]
      cases side f <;> simp
    exact ⟨mk c f t, congrArg (fun x : ℝ => Circle.exp (2 * Real.pi * ((k f + x) / N))) ht⟩

end LatticeConjectures.SimplexGluing
