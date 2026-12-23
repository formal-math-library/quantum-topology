/-
Weighted grids on states that respect a division of the circles in two.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.Fusion
import Canon.Lemmas.Grid.Gauge

/-!
# States respecting a division of the circles

Divide the vertical and the horizontal circles of a grid each into two sets of the same sizes.
The grid states sending each set of vertical circles to the corresponding set of horizontal ones
are pairs of states of two fused grids, and when the blocks holding points of the other part have
weight zero the weighted matrix between these states is, after a change of signs of the states,
the sum of the matrices of the two fused grids, the second with the sign of the first state
(`Grid.exists_sign_split`): the tensor product of the two complexes.

## Main declarations

* `Grid.CircleSplit`, `Grid.CircleSplit.lift`.
* `Grid.exists_sign_split`.
-/

open Finset Equiv

namespace Grid

variable {N q p : ℕ}

/-- A division of the circles of a grid in two, with a state respecting it. -/
structure CircleSplit (N q p : ℕ) where
  /-- The vertical circles of the first set. -/
  col : Fin (q + 1) ↪o Fin N
  /-- The horizontal circles of the first set. -/
  row : Fin (q + 1) ↪o Fin N
  /-- The vertical circles of the second set. -/
  col' : Fin (p + 1) ↪o Fin N
  /-- The horizontal circles of the second set. -/
  row' : Fin (p + 1) ↪o Fin N
  /-- The state. -/
  base : Perm (Fin N)
  /-- The state on the first set. -/
  base_col : ∀ i, base (col i) = row i
  /-- The state on the second set. -/
  base_col' : ∀ i, base (col' i) = row' i
  /-- The sets are disjoint. -/
  ne : ∀ i j, col i ≠ col' j
  /-- The sets cover everything. -/
  cover : ∀ c, c ∈ Set.range col ∨ c ∈ Set.range col'

namespace CircleSplit

variable (D : CircleSplit N q p)

/-- A circle is in the second set exactly if it is not in the first. -/
theorem notMem_range_iff (c : Fin N) : c ∉ Set.range D.col ↔ c ∈ Set.range D.col' := by
  refine ⟨(D.cover c).resolve_left, ?_⟩
  rintro ⟨j, rfl⟩ ⟨i, hi⟩
  exact D.ne i j hi

/-- The state with the given parts. -/
def lift (x : Perm (Fin (q + 1))) (u : Perm (Fin (p + 1))) : Perm (Fin N) :=
  fuseLift D.col (fuseLift D.col' D.base u) x

/-- With the second part fixed the state is `base` on the first set. -/
theorem base_right (u : Perm (Fin (p + 1))) (i : Fin (q + 1)) :
    fuseLift D.col' D.base u (D.col i) = D.row i := by
  rw [fuseLift_of_notMem _ fun ⟨j, hj⟩ => D.ne i j hj.symm, D.base_col]

/-- With the first part fixed the state is `base` on the second set. -/
theorem base_left (x : Perm (Fin (q + 1))) (j : Fin (p + 1)) :
    fuseLift D.col D.base x (D.col' j) = D.row' j := by
  rw [fuseLift_of_notMem _ fun ⟨i, hi⟩ => D.ne i j hi, D.base_col']

/-- The value on the first set. -/
theorem lift_col (x : Perm (Fin (q + 1))) (u : Perm (Fin (p + 1))) (i : Fin (q + 1)) :
    D.lift x u (D.col i) = D.row (x i) :=
  fuseLift_apply (D.base_right u) x i

/-- The value on the second set. -/
theorem lift_col' (x : Perm (Fin (q + 1))) (u : Perm (Fin (p + 1))) (j : Fin (p + 1)) :
    D.lift x u (D.col' j) = D.row' (u j) := by
  rw [lift, fuseLift_of_notMem _ ((D.notMem_range_iff _).2 ⟨j, rfl⟩),
    fuseLift_apply D.base_col']

/-- The parts in the other order. -/
theorem lift_eq' (x : Perm (Fin (q + 1))) (u : Perm (Fin (p + 1))) :
    D.lift x u = fuseLift D.col' (fuseLift D.col D.base x) u := by
  refine Equiv.ext fun c => ?_
  rcases D.cover c with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · rw [lift_col, fuseLift_of_notMem _ fun ⟨j, hj⟩ => D.ne i j hj.symm, fuseLift_apply D.base_col]
  · rw [lift_col', fuseLift_apply (D.base_left x)]

/-- States with different parts are different. -/
theorem lift_inj {x x' : Perm (Fin (q + 1))} {u u' : Perm (Fin (p + 1))} :
    D.lift x u = D.lift x' u' ↔ x = x' ∧ u = u' := by
  refine ⟨fun h => ⟨Equiv.ext fun i => D.row.injective ?_, Equiv.ext fun j => D.row'.injective ?_⟩,
    fun h => by rw [h.1, h.2]⟩
  · rw [← D.lift_col x u i, ← D.lift_col x' u' i, h]
  · rw [← D.lift_col' x u j, ← D.lift_col' x' u' j, h]

/-- Exchanging two circles of the first set. -/
theorem lift_mul_swap (x : Perm (Fin (q + 1))) (u : Perm (Fin (p + 1))) (a b : Fin (q + 1)) :
    D.lift (x * swap a b) u = D.lift x u * swap (D.col a) (D.col b) :=
  fuseLift_mul_swap (D.base_right u) x a b

/-- Exchanging two circles of the second set. -/
theorem lift_mul_swap' (x : Perm (Fin (q + 1))) (u : Perm (Fin (p + 1))) (a b : Fin (p + 1)) :
    D.lift x (u * swap a b) = D.lift x u * swap (D.col' a) (D.col' b) := by
  rw [lift_eq', fuseLift_mul_swap (D.base_left x), ← lift_eq']

/-- A transposition changing both parts of a state does not exist. -/
theorem eq_or_eq_of_mul_swap {x x' : Perm (Fin (q + 1))} {u u' : Perm (Fin (p + 1))} {a b : Fin N}
    (h : D.lift x u * swap a b = D.lift x' u') : x = x' ∨ u = u' := by
  by_cases ha : a ∈ Set.range D.col <;> by_cases hb : b ∈ Set.range D.col
  · right
    refine Equiv.ext fun j => D.row'.injective ?_
    rw [← D.lift_col' x u j, ← D.lift_col' x' u' j, ← h, Perm.mul_apply,
      swap_apply_of_ne_of_ne (fun e => ?_) fun e => ?_]
    · exact (D.notMem_range_iff a).2 ⟨j, e⟩ ha
    · exact (D.notMem_range_iff b).2 ⟨j, e⟩ hb
  · obtain ⟨i, rfl⟩ := ha
    obtain ⟨j, rfl⟩ := (D.notMem_range_iff b).1 hb
    have h' := DFunLike.congr_fun h (D.col i)
    rw [Perm.mul_apply, swap_apply_left, lift_col', lift_col, ← D.base_col', ← D.base_col] at h'
    exact absurd (D.base.injective h').symm (D.ne _ _)
  · obtain ⟨i, rfl⟩ := hb
    obtain ⟨j, rfl⟩ := (D.notMem_range_iff a).1 ha
    have h' := DFunLike.congr_fun h (D.col i)
    rw [Perm.mul_apply, swap_apply_right, lift_col', lift_col, ← D.base_col', ← D.base_col] at h'
    exact absurd (D.base.injective h').symm (D.ne _ _)
  · left
    refine Equiv.ext fun i => D.row.injective ?_
    rw [← D.lift_col x u i, ← D.lift_col x' u' i, ← h, Perm.mul_apply,
      swap_apply_of_ne_of_ne (fun e => ha ⟨i, e⟩) fun e => hb ⟨i, e⟩]

end CircleSplit

/-- A function on the states changing sign under every exchange of neighbouring circles is the
sign up to a constant. -/
theorem eq_sign_mul_of_swap {n : ℕ} (f : Perm (Fin (n + 1)) → ℤˣ)
    (h : ∀ (x : Perm (Fin (n + 1))) (i : Fin n), f (x * swap i.castSucc i.succ) = -f x)
    (x : Perm (Fin (n + 1))) : f x = Perm.sign x * f 1 := by
  have hmem : x ∈ Submonoid.closure (Set.range fun i : Fin n => swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]
    trivial
  suffices ∀ y, f (y * x) = Perm.sign x * f y by simpa using this 1
  induction hmem using Submonoid.closure_induction with
  | mem z hz =>
    obtain ⟨i, rfl⟩ := hz
    intro y
    rw [h, Perm.sign_swap (Fin.castSucc_lt_succ).ne]
    simp
  | one => simp
  | mul a b _ _ ha hb =>
    intro y
    rw [← mul_assoc, hb, ha, map_mul, ← mul_assoc, mul_comm (Perm.sign b)]

/-- Changing the signs of the states keeps the rules of a sign assignment. -/
theorem SignAssignment.exists_regauge {n : ℕ} (S : SignAssignment n) (φ : Perm (Fin n) → ℤˣ) :
    ∃ T : SignAssignment n, ∀ r, T.sign r = φ r.src * φ r.tgt * S.sign r := by
  refine ⟨⟨fun r => φ r.src * φ r.tgt * S.sign r, fun r₁ r₂ r₁' r₂' h1 h2 h3 h4 h5 h6 => ?_,
    fun r₁ r₂ h1 h2 => ?_, fun r₁ r₂ h1 h2 => ?_⟩, fun r => rfl⟩
  · show _ * _ * _ * (_ * _ * _) = -(_ * _ * _ * (_ * _ * _))
    have e := S.sq r₁ r₂ r₁' r₂' h1 h2 h3 h4 h5 h6
    rw [h1, h2, h3, h4]
    calc _ = φ r₁'.src * φ r₂'.tgt * (φ r₂.src * φ r₂.src) * (S.sign r₁ * S.sign r₂) := by ac_rfl
      _ = -(φ r₁'.src * φ r₂'.tgt * (φ r₂'.src * φ r₂'.src) * (S.sign r₁' * S.sign r₂')) := by
        rw [e, Int.units_mul_self, Int.units_mul_self, mul_neg]
      _ = _ := by congr 1; ac_rfl
  all_goals
    show _ * _ * _ * (_ * _ * _) = _
    have hsw : r₂.tgt = r₁.src := by
      obtain ⟨a, b, -, hj⟩ := h2
      rw [r₂.tgt_eq, ← h1, r₁.tgt_eq, mul_assoc]
      first
        | rw [(cols_of_juxt_eq_vAnnulus h1 hj).1, (cols_of_juxt_eq_vAnnulus h1 hj).2,
            swap_mul_self, mul_one]
        | rw [(cols_of_juxt_eq_hAnnulus hj).1, (cols_of_juxt_eq_hAnnulus hj).2,
            swap_comm r₁.rect.right, swap_mul_self, mul_one]
    rw [h1, hsw]
    calc _ = (φ r₁.src * φ r₁.src) * (φ r₂.src * φ r₂.src) * (S.sign r₁ * S.sign r₂) := by ac_rfl
      _ = _ := by
        rw [Int.units_mul_self, Int.units_mul_self, one_mul, one_mul]
        first | exact S.vert r₁ r₂ h1 h2 | exact S.horiz r₁ r₂ h1 h2

/-- **The weighted matrix on the states respecting a division** is, up to signs of the states,
that of the tensor product of the two fused grids. -/
theorem exists_sign_split {A : Type*} [CommRing A] (D : CircleSplit N q p)
    (w : Fin N × Fin N → A)
    (hw : ∀ u : Perm (Fin (p + 1)), ∀ j, fuseWeight D.col D.row w
      (fuseIndex D.col (D.col' j), fuseIndex D.row (D.row' (u j))) = 0)
    (hw' : ∀ x : Perm (Fin (q + 1)), ∀ i, fuseWeight D.col' D.row' w
      (fuseIndex D.col' (D.col i), fuseIndex D.row' (D.row (x i))) = 0)
    (S : SignAssignment N) :
    ∃ (T : SignAssignment (q + 1)) (T' : SignAssignment (p + 1))
      (η : Perm (Fin (q + 1)) → Perm (Fin (p + 1)) → ℤˣ),
      ∀ x x' u u', ((η x u * η x' u' : ℤˣ) : ℤ) •
          weightedMatrix S w (D.lift x u) (D.lift x' u') =
        (if u = u' then weightedMatrix T (fuseWeight D.col D.row w) x x' else 0) +
          if x = x' then (Perm.sign x : ℤ) • weightedMatrix T' (fuseWeight D.col' D.row' w) u u'
            else 0 := by
  classical
  -- spin signs in place of the given assignment
  obtain ⟨s, hs⟩ := exists_isSpinSign N
  obtain ⟨S₀, hS₀⟩ := hs.exists_signAssignment
  obtain ⟨g, hg⟩ := S.exists_gauge S₀
  -- the signs of the two fused grids, for every state of the other
  choose T hT using fun u => (hs.restrict (D.base_right u)).exists_signAssignment
  choose T' hT' using fun x => (hs.restrict (D.base_left x)).exists_signAssignment
  choose f hf using fun u => (T u).exists_gauge (T 1)
  -- the signs of the second grid in the gauge of the first
  let σ : Perm (Fin (q + 1)) → EmptyRectB (p + 1) → ℤˣ := fun x r =>
    f r.src x * f r.tgt x * (T' x).sign r
  have hσ : ∀ (r : EmptyRectB (p + 1)) x, σ x r = Perm.sign x * σ 1 r := fun r x => by
    refine eq_sign_mul_of_swap (fun x => σ x r) (fun x i => ?_) x
    have hi : (i.castSucc : Fin (q + 1)) ≠ i.succ := (Fin.castSucc_lt_succ).ne
    have he := emptyAt_of_val_eq_succ x (a := i.castSucc) (b := i.succ) (by simp)
    let e := EmptyRectB.ofCols x i.castSucc i.succ hi he
    have h := hs.disjoint (D.lift x r.src) (D.col i.castSucc) (D.col i.succ) (D.col' r.rect.left)
      (D.col' r.rect.right) (D.col.injective.ne hi) (D.col'.injective.ne r.rect.left_ne_right)
      (D.ne _ _) (D.ne _ _) (D.ne _ _) (D.ne _ _)
    rw [← D.lift_mul_swap, ← D.lift_mul_swap', ← r.tgt_eq] at h
    have h1 := hT r.src e
    have h2 := hT r.tgt e
    rw [hf r.src e] at h1
    rw [hf r.tgt e] at h2
    have h3 := hT' (x * swap i.castSucc i.succ) r
    have h4 := hT' x r
    rw [← D.lift_eq'] at h3 h4
    change f r.src x * f r.src (x * swap i.castSucc i.succ) * (T 1).sign e =
      s (D.lift x r.src) (D.col i.castSucc) (D.col i.succ) at h1
    change f r.tgt x * f r.tgt (x * swap i.castSucc i.succ) * (T 1).sign e =
      s (D.lift x r.tgt) (D.col i.castSucc) (D.col i.succ) at h2
    rw [← h1, ← h2, ← h3, ← h4] at h
    show f r.src _ * f r.tgt _ * _ = -(f r.src _ * f r.tgt _ * _)
    generalize f r.src x = a, f r.src (x * swap i.castSucc i.succ) = a',
      f r.tgt x = b, f r.tgt (x * swap i.castSucc i.succ) = b', (T 1).sign e = t,
      (T' x).sign r = m, (T' (x * swap i.castSucc i.succ)).sign r = m' at h ⊢
    revert a a' b b' t m m'
    decide
  -- the second grid's assignment
  obtain ⟨T₂, hT₂⟩ : ∃ T₂ : SignAssignment (p + 1), ∀ r, T₂.sign r = σ 1 r :=
    (T' 1).exists_regauge fun u => f u 1
  refine ⟨T 1, T₂, fun x u => g (D.lift x u) * f u x, fun x x' u u' => ?_⟩
  -- change to the spin signs
  have hS : weightedMatrix S w (D.lift x u) (D.lift x' u') =
      ((g (D.lift x u) * g (D.lift x' u') : ℤˣ) : ℤ) •
        weightedMatrix S₀ w (D.lift x u) (D.lift x' u') := by
    simp only [weightedMatrix, rectMatrix_apply, smul_sum]
    refine sum_congr rfl fun r hr => ?_
    split_ifs with h
    · rw [hg, (mem_filter.1 hr).2, h, Units.val_mul, mul_smul]
    · simp
  rw [hS, smul_smul, ← Units.val_mul]
  have hgg : g (D.lift x u) * f u x * (g (D.lift x' u') * f u' x') *
      (g (D.lift x u) * g (D.lift x' u')) = f u x * f u' x' := by
    calc _ = (f u x * f u' x') * ((g (D.lift x u) * g (D.lift x u)) *
          (g (D.lift x' u') * g (D.lift x' u'))) := by ac_rfl
      _ = _ := by simp [Int.units_mul_self]
  rw [hgg]
  rcases eq_or_ne u u' with rfl | hu
  · -- the first grid moves
    have hfirst : weightedMatrix S₀ w (D.lift x u) (D.lift x' u) =
        weightedMatrix (T u) (fuseWeight D.col D.row w) x x' :=
      weightedMatrix_fuse (D.base_right u) w (fun c hc => by
        obtain ⟨j, rfl⟩ := (D.notMem_range_iff c).1 hc
        rw [fuseLift_apply D.base_col']
        exact hw u j) S₀ hS₀ (T u) (hT u) x x'
    rw [hfirst, if_pos rfl]
    have hdiag : weightedMatrix T₂ (fuseWeight D.col' D.row' w) u u = 0 := by
      rw [weightedMatrix, rectMatrix_apply]
      exact sum_eq_zero fun r hr => if_neg fun h =>
        r.tgt_ne_src (h.trans (mem_filter.1 hr).2.symm)
    rw [hdiag, smul_zero, ite_self, add_zero]
    simp only [weightedMatrix, rectMatrix_apply, smul_sum]
    refine sum_congr rfl fun r hr => ?_
    split_ifs with h
    · rw [hf u r, (mem_filter.1 hr).2, h, smul_smul, ← Units.val_mul, ← mul_assoc,
        Int.units_mul_self, one_mul]
    · simp
  · rw [if_neg hu, zero_add]
    rcases eq_or_ne x x' with rfl | hx
    · -- the second grid moves
      have hsecond : weightedMatrix S₀ w (D.lift x u) (D.lift x u') =
          weightedMatrix (T' x) (fuseWeight D.col' D.row' w) u u' := by
        rw [D.lift_eq', D.lift_eq']
        refine weightedMatrix_fuse (D.base_left x) w (fun c hc => ?_) S₀ hS₀ (T' x) (hT' x) u u'
        obtain ⟨i, rfl⟩ : c ∈ Set.range D.col :=
          (D.cover c).resolve_right hc
        rw [fuseLift_apply D.base_col]
        exact hw' x i
      rw [hsecond, if_pos rfl]
      simp only [weightedMatrix, rectMatrix_apply, smul_sum]
      refine sum_congr rfl fun r hr => ?_
      split_ifs with h
      · obtain rfl := (mem_filter.1 hr).2
        subst h
        rw [smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul, hT₂, ← hσ r x]
      · simp
    · rw [if_neg hx]
      convert smul_zero _
      rw [weightedMatrix, rectMatrix_apply]
      exact sum_eq_zero fun r hr => if_neg fun h => (D.eq_or_eq_of_mul_swap
        ((mem_filter.1 hr).2 ▸ r.tgt_eq.symm.trans h)).elim hx hu

end Grid
