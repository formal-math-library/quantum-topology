import Canon.Lemmas.Links2.Morse.Separable
import Canon.Published2.BirthDeath.Unfolding

/-!
# The critical points of the standard birth–death family

For a positive parameter the standard function has no critical point, for the parameter `0` one
degenerate critical point, and for a negative parameter two non-degenerate ones, of the indices `k`
and `k + 1`.
-/

open scoped Manifold ContDiff

namespace Published2.BirthDeath

variable {n k : ℕ}

/-- The family is smooth in the variables and the parameter together. -/
theorem contDiff_unfolding : ContDiff ℝ ∞
    fun q : ℝ × EuclideanSpace ℝ (Fin (n + 1)) => unfolding n k q.1 q.2 := by
  have h (i : Fin (n + 1)) : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin (n + 1)) => q.2 i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
  refine (((h 0).pow 3).add (contDiff_fst.mul (h 0))).add (ContDiff.sum fun i _ => ?_)
  split_ifs
  · exact ((h _).pow 2).neg
  · exact (h _).pow 2

/-- The summands of the family, one for each coordinate. -/
private noncomputable def term (n k : ℕ) (s : ℝ) : Fin (n + 1) → ℝ → ℝ :=
  Fin.cons (fun t => t ^ 3 + s * t) fun i t => if (i : ℕ) < k then -t ^ 2 else t ^ 2

private noncomputable def term' (n k : ℕ) (s : ℝ) : Fin (n + 1) → ℝ → ℝ :=
  Fin.cons (fun t => 3 * t ^ 2 + s) fun i t => if (i : ℕ) < k then -(2 * t) else 2 * t

private noncomputable def term'' (n k : ℕ) : Fin (n + 1) → ℝ → ℝ :=
  Fin.cons (fun t => 6 * t) fun i _ => if (i : ℕ) < k then -2 else 2

private theorem unfolding_eq (s : ℝ) : unfolding n k s = fun x => ∑ i, term n k s i (x i) := by
  funext x
  simp [unfolding, term, Fin.sum_univ_succ]

private theorem hasDerivAt_term (s : ℝ) (i : Fin (n + 1)) (t : ℝ) :
    HasDerivAt (term n k s i) (term' n k s i t) t := by
  refine Fin.cases ?_ (fun i => ?_) i
  · simpa [term, term'] using (hasDerivAt_pow 3 t).fun_add ((hasDerivAt_id' t).const_mul s)
  · have := hasDerivAt_pow 2 t
    simp only [term, term', Fin.cons_succ]
    split_ifs
    · simpa using this.fun_neg
    · simpa using this

private theorem hasDerivAt_term' (s : ℝ) (i : Fin (n + 1)) (t : ℝ) :
    HasDerivAt (term' n k s i) (term'' n k i t) t := by
  refine Fin.cases ?_ (fun i => ?_) i
  · refine (((hasDerivAt_pow 2 t).const_mul 3).add_const s).congr_deriv ?_
    simp only [term'', Fin.cons_zero]
    norm_num
    ring
  · have := (hasDerivAt_id' t).const_mul 2
    simp only [term', term'', Fin.cons_succ]
    split_ifs
    · simpa using this.fun_neg
    · simpa using this

/-- The critical points of the members of the family. -/
theorem isCriticalPoint_unfolding_iff {s : ℝ} {x : EuclideanSpace ℝ (Fin (n + 1))} :
    Manifold.IsCriticalPoint (𝓡 (n + 1)) (unfolding n k s) x ↔
      3 * x 0 ^ 2 + s = 0 ∧ ∀ i : Fin n, x i.succ = 0 := by
  rw [unfolding_eq, Morse.isCriticalPoint_sum_coord_iff fun i => hasDerivAt_term s i _,
    Fin.forall_fin_succ]
  refine and_congr (by simp [term']) (forall_congr' fun i => ?_)
  simp only [term', Fin.cons_succ]
  split_ifs <;> simp

/-- For a positive parameter there is no critical point. -/
theorem not_isCriticalPoint_unfolding {s : ℝ} (hs : 0 < s) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ¬ Manifold.IsCriticalPoint (𝓡 (n + 1)) (unfolding n k s) x := fun h => by
  nlinarith [(isCriticalPoint_unfolding_iff.1 h).1, sq_nonneg (x 0)]

/-- For the parameter `0` the origin is the only critical point. -/
theorem isCriticalPoint_unfolding_zero_iff {x : EuclideanSpace ℝ (Fin (n + 1))} :
    Manifold.IsCriticalPoint (𝓡 (n + 1)) (unfolding n k 0) x ↔ x = 0 := by
  rw [isCriticalPoint_unfolding_iff]
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  ext i
  refine Fin.cases ?_ (fun i => h.2 i) i
  simpa using h.1

/-- It is degenerate. -/
theorem not_isNondegenerateCriticalPointB_unfolding_zero :
    ¬ Manifold.IsNondegenerateCriticalPointB (𝓡 (n + 1)) (unfolding n k 0) 0 := fun h => by
  rw [unfolding_eq, Morse.isNondegenerateCriticalPointB_sum_coord_iff (hasDerivAt_term 0)
    (hasDerivAt_term' 0)] at h
  simpa [term''] using (h 0).2

/-- For the negative parameter `-3 r²` there are exactly two critical points, at the distance `r`
from the origin on the first axis. -/
theorem isCriticalPoint_unfolding_neg_iff {r : ℝ} {x : EuclideanSpace ℝ (Fin (n + 1))} :
    Manifold.IsCriticalPoint (𝓡 (n + 1)) (unfolding n k (-(3 * r ^ 2))) x ↔
      x = EuclideanSpace.single 0 r ∨ x = EuclideanSpace.single 0 (-r) := by
  rw [isCriticalPoint_unfolding_iff]
  refine ⟨fun h => ?_, ?_⟩
  · have h4 : x 0 ^ 2 = r ^ 2 := by linarith [h.1]
    refine (sq_eq_sq_iff_eq_or_eq_neg.1 h4).imp (fun h5 => ?_) fun h5 => ?_ <;>
    · ext i
      refine Fin.cases (by simp [h5]) (fun i => by simp [h.2 i]) i
  · rintro (rfl | rfl) <;> simp

/-- Both are non-degenerate. -/
theorem isNondegenerateCriticalPointB_unfolding {s : ℝ} (hs : s ≠ 0)
    {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : Manifold.IsCriticalPoint (𝓡 (n + 1)) (unfolding n k s) x) :
    Manifold.IsNondegenerateCriticalPointB (𝓡 (n + 1)) (unfolding n k s) x := by
  have h0 : x 0 ≠ 0 := fun h => by
    have := (isCriticalPoint_unfolding_iff.1 hx).1
    simp [h, hs] at this
  rw [unfolding_eq, Morse.isCriticalPoint_sum_coord_iff fun i => hasDerivAt_term s i _] at hx
  rw [unfolding_eq, Morse.isNondegenerateCriticalPointB_sum_coord_iff (hasDerivAt_term s)
    (hasDerivAt_term' s)]
  refine fun i => ⟨hx i, ?_⟩
  refine Fin.cases (by simpa [term''] using h0) (fun i => ?_) i
  simp only [term'', Fin.cons_succ]
  split_ifs <;> norm_num

private theorem ncard_term'' (hk : k ≤ n) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    {i | term'' n k i (x i) < 0}.ncard = k + if x 0 < 0 then 1 else 0 := by
  have h1 : (Finset.univ.filter fun i : Fin n => (i : ℕ) < k).card = k := by
    rw [Fin.card_filter_val_lt, min_eq_right hk]
  have h2 (i : Fin n) : term'' n k i.succ (x i.succ) < 0 ↔ (i : ℕ) < k := by
    simp only [term'', Fin.cons_succ]
    split_ifs with h <;> simp [h]
  have h3 : 6 * x 0 < 0 ↔ x 0 < 0 := ⟨fun h => by linarith, fun h => by linarith⟩
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Fin.card_filter_univ_succ']
  simp only [h2, h1]
  simp [term'', h3, add_comm]

/-- At the origin the index of the Hessian is `k`. -/
theorem morseIndexB_unfolding_zero (hk : k ≤ n) (s : ℝ) :
    Manifold.morseIndexB (𝓡 (n + 1)) (unfolding n k s) 0 = k := by
  rw [unfolding_eq, Morse.morseIndexB_sum_coord (hasDerivAt_term s) (hasDerivAt_term' s),
    ncard_term'' hk, if_neg (by simp), add_zero]

/-- The point with the smaller value has the index `k`. -/
theorem morseIndexB_unfolding (hk : k ≤ n) (s : ℝ) {r : ℝ} (hr : 0 < r) :
    Manifold.morseIndexB (𝓡 (n + 1)) (unfolding n k s) (EuclideanSpace.single 0 r) = k := by
  rw [unfolding_eq, Morse.morseIndexB_sum_coord (hasDerivAt_term s) (hasDerivAt_term' s),
    ncard_term'' hk, if_neg (by simpa using hr.le), add_zero]

/-- The point with the larger value has the index `k + 1`. -/
theorem morseIndexB_unfolding_neg (hk : k ≤ n) (s : ℝ) {r : ℝ} (hr : 0 < r) :
    Manifold.morseIndexB (𝓡 (n + 1)) (unfolding n k s) (EuclideanSpace.single 0 (-r)) = k + 1 := by
  rw [unfolding_eq, Morse.morseIndexB_sum_coord (hasDerivAt_term s) (hasDerivAt_term' s),
    ncard_term'' hk, if_pos (by simpa using hr)]

end Published2.BirthDeath
