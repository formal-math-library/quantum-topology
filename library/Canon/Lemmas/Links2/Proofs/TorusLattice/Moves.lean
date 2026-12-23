/-
Moves of lattice cycles on the torus as elementary homotopies.
-/
import Canon.Lemmas.Links2.Proofs.TorusLattice.Path

/-!
# Moves of lattice cycles

The proofs on skein algebras of the torus simplify cycles of a square lattice by moves across one
square without a hole.  A flip is an elementary homotopy between closed edge paths with the same
number of steps; a reduction is an elementary homotopy at a turn followed by the removal of a step
and its reverse.

## Main results

* `Published2.Links.TorusLattice.flips_iff`
* `Published2.Links.TorusLattice.reduces_iff`
* `Published2.Links.TorusLattice.moves_iff`
-/

open Canon.Skein.Torus.Lattice Published2.TorusLattice

namespace Published2.Links.TorusLattice

variable {N : ℤ × ℤ} {H : Set (ℤ × ℤ)} {C C' : Cycle N}

/-- A cycle with a turn has at least two steps. -/
theorem two_le_length {i : ℤ}
    (h : C.point (i + 1) - C.point i ≠ C.point i - C.point (i - 1)) : 2 ≤ C.length := by
  by_contra hlt
  have h1 : C.length = 1 := by have := C.length_pos; omega
  refine h ?_
  have e₁ := C.periodic i
  have e₂ := C.periodic (i - 1)
  rw [h1] at e₁ e₂
  push_cast at e₁ e₂
  rw [sub_add_cancel] at e₂
  rw [e₁, e₂]
  abel

/-- **A flip is an elementary homotopy between closed paths with the same number of steps.** -/
theorem elementaryHomotopy_of_flips (h : Flips H C C') : C'.length = C.length ∧
    ∃ i, C'.point i = C.point i ∧ ElementaryHomotopy (squares N H) (vertex N (C.point i))
      (path C.point i C.length) (path C'.point i C'.length) := by
  obtain ⟨i, hturn, -, hblock, hlen, -, hflip, hrest⟩ := h
  have h2 := two_le_length hturn
  obtain ⟨m, hm⟩ : ∃ m, C.length = m + 2 := ⟨C.length - 2, by omega⟩
  have hn : ∀ s : ℤ, 0 < s → s < C.length → ¬(C.length : ℤ) ∣ s := fun s h₀ h₁ h =>
    (Int.le_of_dvd h₀ h).not_gt h₁
  have e₀ : C'.point (i - 1) = C.point (i - 1) := hrest _ fun h => hn 1 (by omega) (by omega)
    (by simpa using h)
  have e₁ : C'.point i = C.point (i - 1) + C.point (i + 1) - C.point i := hflip i (by simp)
  have e₂ : ∀ s : ℕ, s ≤ m → C'.point (i + 1 + s) = C.point (i + 1 + s) := fun s hs =>
    hrest _ fun h => hn (1 + s) (by omega) (by omega) (by convert h using 1; ring)
  refine ⟨hlen, i - 1, e₀, ?_⟩
  have e₃ := e₂ 0 (Nat.zero_le m)
  push_cast at e₃
  rw [add_zero] at e₃
  have p₁ : path C.point (i - 1) (m + 2) = stepNumber (C.point i - C.point (i - 1)) ::
      stepNumber (C.point (i + 1) - C.point i) :: path C.point (i + 1) m := by
    simp only [path, sub_add_cancel]
  have p₂ : path C'.point (i - 1) (m + 2) = stepNumber (C.point (i + 1) - C.point i) ::
      stepNumber (C.point i - C.point (i - 1)) :: path C.point (i + 1) m := by
    simp only [path, sub_add_cancel]
    rw [path_congr e₂, e₀, e₁, e₃, show C.point (i - 1) + C.point (i + 1) - C.point i -
      C.point (i - 1) = C.point (i + 1) - C.point i by abel, show C.point (i + 1) -
        (C.point (i - 1) + C.point (i + 1) - C.point i) = C.point i - C.point (i - 1) by abel]
  have s₁ := C.step (i - 1)
  rw [sub_add_cancel] at s₁
  rw [hlen, hm, p₁, p₂]
  refine elementaryHomotopy_corner (eq_add_one_or _ _ (fun h => hturn ?_) fun h => ?_) ?_ _
  · rw [← planeStep_stepNumber (C.step i), ← h, planeStep_stepNumber s₁]
  · have := congrArg planeStep h
    rw [planeStep_add_two, planeStep_stepNumber (C.step i), planeStep_stepNumber s₁] at this
    refine C.no_backtrack (i - 1) ?_
    rw [show i - 1 + 2 = i + 1 by ring]
    rw [neg_sub, sub_left_inj] at this
    exact this
  · rw [planeStep_stepNumber (C.step i), planeStep_stepNumber s₁]
    convert hblock using 2
    abel

/-- The two steps at a turn differ. -/
theorem ne_of_turn : ∀ k l : Fin 4, (l = k + 1 ∨ k = l + 1) → k ≠ l := by
  decide

/-- The two points next to a turn are congruent only for periods one. -/
theorem dvd_one_of_turn (k l : Fin 4) (h : l = k + 1 ∨ k = l + 1) {u : ℤ × ℤ}
    (hc : Cong N (u + planeStep k) (u + planeStep l)) : N.1 ∣ 1 ∧ N.2 ∣ 1 := by
  obtain ⟨h₁, h₂⟩ := hc
  rcases h with rfl | rfl
  · fin_cases k <;> simp_all [planeStep]
  · fin_cases l <;> simp_all [planeStep]

/-- **An elementary homotopy between closed paths with the same number of steps is a flip.** -/
theorem flips_of_elementaryHomotopy (hlen : C'.length = C.length) {i : ℤ}
    (hi : C'.point i = C.point i) (h : ElementaryHomotopy (squares N H) (vertex N (C.point i))
      (path C.point i C.length) (path C'.point i C'.length)) : Flips H C C' := by
  obtain ⟨a, b, k, l, hC, hC', hkl, hblock⟩ := (elementaryHomotopy_iff (by simp [hlen])).1 h
  have hn : C.length = a.length + 2 + b.length := by
    have := congrArg List.length hC
    simp only [length_path, List.length_append, List.length_cons] at this
    omega
  set t := a.length
  -- the points of both lifts over one period
  have P : ∀ s ≤ C.length, C.point i + (((a ++ k :: l :: b).take s).map planeStep).sum =
      C.point (i + s) := fun s hs => by
    rw [← hC]
    exact add_sum_take_path C.step i hs
  have P' : ∀ s ≤ C.length, C.point i + (((a ++ l :: k :: b).take s).map planeStep).sum =
      C'.point (i + s) := fun s hs => by
    rw [← hC', ← hi]
    exact add_sum_take_path C'.step i (hlen ▸ hs)
  have F₁ : ∀ s ≤ C.length, s ≠ t + 1 → C'.point (i + s) = C.point (i + s) := fun s hs hst => by
    rw [← P s hs, ← P' s hs]
    rcases Nat.lt_or_ge s (t + 1) with h | h
    · rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
    · obtain ⟨r, rfl⟩ : ∃ r, s = t + (r + 2) := ⟨s - t - 2, by omega⟩
      simp only [List.take_append, t, Nat.add_sub_cancel_left, List.take_succ_cons, List.map_append,
        List.map_cons, List.sum_append, List.sum_cons]
      abel
  have F₂ : C.point (i + (t + 1 : ℕ)) = C.point (i + t) + planeStep k ∧
      C.point (i + (t + 2 : ℕ)) = C.point (i + t) + planeStep k + planeStep l ∧
      C'.point (i + (t + 1 : ℕ)) = C.point (i + t) + planeStep l := by
    rw [← P t (by omega), ← P (t + 1) (by omega), ← P (t + 2) (by omega), ← P' (t + 1) (by omega)]
    simp [t, List.take_length_add_append, add_assoc]
  have hu : C.point i + (a.map planeStep).sum = C.point (i + t) := by
    rw [← P t (by omega), List.take_left]
  have hshift : C'.shift = C.shift := by
    have e := F₁ C.length le_rfl (by omega)
    have e' := C'.periodic i
    rw [hlen, e, C.periodic, hi] at e'
    exact (add_left_cancel e').symm
  rw [hu] at hblock
  obtain ⟨f₁, f₂, f₃⟩ := F₂
  -- the vertex after the first `t + 1` steps is replaced
  have q : ∀ j : ℤ, ∃ (s : ℕ) (r : ℤ), s < C.length ∧ j = i + s + r * C.length := fun j =>
    ⟨((j - i) % C.length).toNat, (j - i) / C.length, by
      have := Int.emod_lt_of_pos (j - i) (b := C.length) (by omega)
      have := Int.emod_nonneg (j - i) (b := C.length) (by omega)
      omega, by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
      have := Int.emod_add_mul_ediv (j - i) C.length
      linear_combination -this⟩
  have G₁ : ∀ j, ¬(C.length : ℤ) ∣ j - (i + (t + 1 : ℕ)) → C'.point j = C.point j := fun j hj => by
    obtain ⟨s, r, hs, rfl⟩ := q j
    have := C'.point_add_mul (i + s) r
    rw [hlen] at this
    rw [this, C.point_add_mul, hshift, F₁ s hs.le fun h => hj ⟨r, by subst h; ring⟩]
  have G₂ : ∀ j, (C.length : ℤ) ∣ j - (i + (t + 1 : ℕ)) →
      C'.point j = C.point (j - 1) + C.point (j + 1) - C.point j := fun j ⟨r, hr⟩ => by
    obtain rfl : j = i + (t + 1 : ℕ) + r * C.length := by linear_combination hr
    have := C'.point_add_mul (i + (t + 1 : ℕ)) r
    rw [hlen] at this
    rw [this, hshift, f₃, C.point_add_mul, f₁,
      show i + (t + 1 : ℕ) + r * C.length - 1 = i + t + r * C.length by push_cast; ring,
      show i + (t + 1 : ℕ) + r * C.length + 1 = i + (t + 2 : ℕ) + r * C.length by push_cast; ring,
      C.point_add_mul, C.point_add_mul, f₂]
    abel
  have e₀ : i + (t + 1 : ℕ) - 1 = i + t := by push_cast; ring
  have e₁ : i + (t + 1 : ℕ) + 1 = i + (t + 2 : ℕ) := by push_cast; ring
  refine ⟨i + (t + 1 : ℕ), ?_, fun j hj => ?_, ?_, hlen, hshift, G₂, G₁⟩
  · rw [e₀, e₁, f₁, f₂, add_sub_cancel_left, add_sub_cancel_left]
    exact fun h => ne_of_turn k l hkl (planeStep_injective h).symm
  · rw [← G₂ _ (by simp)] at hj
    by_cases hd : (C.length : ℤ) ∣ j - (i + (t + 1 : ℕ))
    · obtain ⟨r, hr⟩ := hd
      obtain rfl : j = i + (t + 1 : ℕ) + r * C.length := by linear_combination hr
      rw [C.point_add_mul] at hj
      have hc := (C.cong_add_smul _ r).symm.trans hj
      rw [f₁, f₃] at hc
      obtain ⟨h₁, h₂⟩ := dvd_one_of_turn k l hkl hc
      obtain ⟨r', hr'⟩ := C.injective 0 1 ⟨h₁.trans (one_dvd _), h₂.trans (one_dvd _)⟩
      have : (C.length : ℤ) ∣ 1 := ⟨-r', by linear_combination -hr'⟩
      have := Int.le_of_dvd one_pos this
      omega
    · rw [← G₁ j hd] at hj
      obtain ⟨r, hr⟩ := C'.injective _ _ hj
      exact hd ⟨r, by rw [hr, hlen]; ring⟩
  · rw [e₀, e₁, f₂, ← add_assoc, ← add_assoc]
    exact hblock

/-- **Flips are the elementary homotopies between cycles with the same number of steps**, read on
closed edge paths from a common vertex. -/
theorem flips_iff : Flips H C C' ↔ C'.length = C.length ∧
    ∃ i, C'.point i = C.point i ∧ ElementaryHomotopy (squares N H) (vertex N (C.point i))
      (path C.point i C.length) (path C'.point i C'.length) :=
  ⟨elementaryHomotopy_of_flips, fun ⟨hlen, _, hi, h⟩ => flips_of_elementaryHomotopy hlen hi h⟩

/-- A turn consists of a step of a frame and the reverse of the other. -/
theorem isFrame_of_turn (k l : Fin 4) (h : l = k + 1 ∨ k = l + 1) :
    IsFrame (planeStep l) (planeStep (k + 2)) := by
  rcases h with rfl | rfl
  · fin_cases k <;> simp [planeStep, IsFrame, IsStep]
  · fin_cases l <;> simp [planeStep, IsFrame, IsStep]

/-- An elementary homotopy that exchanges the first two steps. -/
theorem turn_of_elementaryHomotopy {u : ℤ × ℤ} {k l : Fin 4} {w : List (Fin 4)}
    (h : ElementaryHomotopy (squares N H) (vertex N u) (k :: l :: w) (l :: k :: w)) :
    (l = k + 1 ∨ k = l + 1) ∧ ¬Blocked N H (u + u + planeStep k + planeStep l) := by
  obtain ⟨a, b, k', l', h₁, h₂, hkl, hb⟩ := (elementaryHomotopy_iff (by simp)).1 h
  cases a with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at h₁ h₂
    obtain ⟨rfl, rfl, -⟩ := h₁
    exact ⟨hkl, by simpa using hb⟩
  | cons x a =>
    simp only [List.cons_append, List.cons.injEq] at h₁ h₂
    obtain rfl : k = l := h₁.1.trans h₂.1.symm
    have := h₁.2.symm.trans h₂.2
    simp only [List.append_cancel_left_eq, List.cons.injEq] at this
    exact absurd this.1 (ne_of_turn k' l' hkl)

/-- **Reductions are elementary homotopies at a turn**: the turn `k, l, k + 2` becomes
`l, k, k + 2`, and the step `k` and its reverse are removed. -/
theorem reduces_iff : Reduces H C C' ↔ ∃ (j : ℤ) (k l : Fin 4) (w : List (Fin 4)),
    C'.point 0 = C.point j ∧ path C.point j C.length = k :: l :: (k + 2) :: w ∧
      path C'.point 0 C'.length = l :: w ∧
        ElementaryHomotopy (squares N H) (vertex N (C.point j)) (k :: l :: (k + 2) :: w)
          (l :: k :: (k + 2) :: w) := by
  constructor
  · rintro ⟨j, e, f, ⟨⟨he, hf, hef⟩, -, hbase, hlast⟩, hblock, hlen, -, h0, hpt⟩
    obtain ⟨m, hm⟩ : ∃ m, C'.length = m + 1 := ⟨C'.length - 1, by have := C'.length_pos; omega⟩
    have b₀ := hbase 0 (by omega)
    have b₁ := hbase 1 le_rfl
    have b₂ := hlast
    push_cast at b₀ b₁ b₂
    rw [add_zero, zero_smul, add_zero] at b₀
    rw [one_smul] at b₁ b₂
    have hk : stepNumber f = stepNumber (-f) + 2 := planeStep_injective (by
      rw [planeStep_add_two, planeStep_stepNumber hf, planeStep_stepNumber hf.neg, neg_neg])
    have e₃ : j + 1 + 1 + 1 = j + 3 := by ring
    rw [add_assoc, show (1 : ℤ) + 2 = 3 by norm_num] at b₂
    refine ⟨j, stepNumber (-f), stepNumber e, path C.point (j + 3) m, h0, ?_, ?_, ?_⟩
    · rw [← hlen, hm, ← hk]
      simp only [path, b₀, b₁, e₃, b₂]
      rw [show C.point j - f - C.point j = -f by abel,
        show C.point j - f + e - (C.point j - f) = e by abel,
        show C.point j + e - (C.point j - f + e) = f by abel]
    · rw [hm, path, path_congr (q := C.point) (j := j + 3) fun s hs => ?_, h0]
      · have := hpt 1 one_pos (by omega)
        push_cast at this
        rw [zero_add, this, add_assoc, show (1 : ℤ) + 2 = 3 by norm_num, b₂, add_sub_cancel_left]
      · have := hpt (s + 1) (by omega) (by omega)
        push_cast at this
        rw [zero_add, add_comm 1, this]
        congr 1
        ring
    · refine elementaryHomotopy_corner ?_ ?_ _
      · rcases he with rfl | rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl | rfl <;>
          first | (exfalso; revert hef; decide) | decide
      · rw [planeStep_stepNumber hf.neg, planeStep_stepNumber he]
        simpa [Cycle.stripCentre, sub_eq_add_neg] using hblock
  · rintro ⟨j, k, l, w, h0, hC, hC', h⟩
    obtain ⟨hkl, hblock⟩ := turn_of_elementaryHomotopy h
    have hn : C.length = w.length + 3 := by simpa using congrArg List.length hC
    have hn' : C'.length = w.length + 1 := by simpa using congrArg List.length hC'
    have P : ∀ s ≤ C.length, C.point j + (((k :: l :: (k + 2) :: w).take s).map planeStep).sum =
        C.point (j + s) := fun s hs => by
      rw [← hC]
      exact add_sum_take_path C.step j hs
    have P' : ∀ s ≤ C'.length, C.point j + (((l :: w).take s).map planeStep).sum =
        C'.point s := fun s hs => by
      rw [← hC', ← h0]
      simpa using add_sum_take_path C'.step 0 hs
    have hpt : ∀ s : ℕ, 0 < s → s ≤ C'.length → C'.point s = C.point (j + s + 2) := by
      intro s hs hs'
      obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, by omega⟩
      have := P (r + 3) (by omega)
      rw [← P' _ hs', show j + (r + 1 : ℕ) + 2 = j + (r + 3 : ℕ) by push_cast; ring, ← this]
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, planeStep_add_two]
      abel
    have p₁ := P 1 (by omega)
    have p₂ := P 2 (by omega)
    have p₃ := P 3 (by omega)
    simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, planeStep_add_two, add_zero] at p₁ p₂ p₃
    push_cast at p₁ p₂ p₃
    refine ⟨j, planeStep l, planeStep (k + 2),
      ⟨isFrame_of_turn k l hkl, one_pos, fun s hs => ?_, ?_⟩, ?_, by omega, ?_, h0, hpt⟩
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hs with rfl | rfl
      · push_cast
        rw [add_zero, ← p₁, planeStep_add_two, zero_smul, add_zero, sub_neg_eq_add]
      · push_cast
        rw [add_assoc, show (1 : ℤ) + 1 = 2 by norm_num, ← p₂, planeStep_add_two, one_smul,
          sub_neg_eq_add, add_assoc]
    · push_cast
      rw [add_assoc, show (1 : ℤ) + 2 = 3 by norm_num, ← p₃, one_smul]
      abel
    · simpa [Cycle.stripCentre, planeStep_add_two] using hblock
    · have e := hpt C'.length C'.length_pos le_rfl
      have e' := C'.periodic 0
      rw [zero_add, e, h0, add_assoc, show (C'.length : ℤ) + 2 = C.length by omega,
        C.periodic] at e'
      exact (add_left_cancel e').symm

/-- **The moves of lattice cycles are the elementary homotopies** of closed edge paths that keep the
number of steps, and those at a turn followed by the removal of a step and its reverse. -/
theorem moves_iff : Moves H C C' ↔
    (C'.length = C.length ∧
      ∃ i, C'.point i = C.point i ∧ ElementaryHomotopy (squares N H) (vertex N (C.point i))
        (path C.point i C.length) (path C'.point i C'.length)) ∨
    ∃ (j : ℤ) (k l : Fin 4) (w : List (Fin 4)),
      C'.point 0 = C.point j ∧ path C.point j C.length = k :: l :: (k + 2) :: w ∧
        path C'.point 0 C'.length = l :: w ∧
          ElementaryHomotopy (squares N H) (vertex N (C.point j)) (k :: l :: (k + 2) :: w)
            (l :: k :: (k + 2) :: w) :=
  or_congr flips_iff reduces_iff

end Published2.Links.TorusLattice
