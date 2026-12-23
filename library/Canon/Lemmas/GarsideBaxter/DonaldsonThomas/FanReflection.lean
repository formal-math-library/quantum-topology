/-
The multiples of a reflected frame along the level of a fan.
-/
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.ReflectedFlag
import Canon.Lemmas.FockGoncharov.DualFlag

/-!
# Reflecting the centre of a fan

A fan is a frame `A` with frames `R 0, R 1, …` round it, the triangles being `A, R s, R (s + 1)`.
The multiples that a reflection of `A` puts on the minors of its level, read along the fan, form
one sequence: its gaps are proportional by the vertex functions inside the triangles and by the
edge functions on the sides through `A`.  If a transformation `M` fixes both flags and moves the
fan on by `N` steps, the sequence is multiplied after a period by the ratio of the two eigenvalues
of the level.

Reflecting multiplies each vertex and edge function by the factors of the triangles at it, which
are quotients of neighbouring terms of the sequence.  The reflected flags are those in relative
position `swap j (j + 1)` to the flag of `A`.

## Main definitions

* `fanRatio A R j t`: the sequence of the multiples.
* `fanFactor r j w s a b c`: the factor of the triangle `s` at its vertex `(a, b, c)`.

## Main statements

* `fanRatio_gap_vertex`, `fanRatio_gap_edge`: the proportions.
* `fanRatio_period`: the period.
* `frameVertexRatio_fan_reflect`, `frameEdgeFraction_fan_reflect`,
  `frameEdgeFraction_fan_far`: the functions of the reflected fan.
* `exists_reflectFrame_of_hasRelativePosition`: the flags in that position.
-/

open Matrix FockGoncharov HigherTeichmuller
open scoped MatrixGroups

namespace GarsideBaxter.DonaldsonThomas

variable {K : Type*} [Field K] {m : ℕ}

/-- The multiples on the level `j + 1` read along the fan of `A` and `R`. -/
def fanRatio (A : Matrix (Fin m) (Fin m) K) (R : ℕ → Matrix (Fin m) (Fin m) K) (j : ℕ) (t : K)
    (n : ℕ) : K :=
  reflectRatio ![A, R (n / (m - 1 - j)), R (n / (m - 1 - j) + 1)] j t
    (m - 1 - j - n % (m - 1 - j)) (n % (m - 1 - j))

variable {A M U U' : Matrix (Fin m) (Fin m) K} {R : ℕ → Matrix (Fin m) (Fin m) K} {j w N : ℕ}
  {t : K}

/-- The sequence inside the triangle `s`, its two ends included. -/
theorem fanRatio_eq (hw : j + w + 1 = m) (hw0 : 0 < w) (s : ℕ) {b c : ℕ} (h : b + c = w) :
    fanRatio A R j t (s * w + c) = reflectRatio ![A, R s, R (s + 1)] j t b c := by
  simp only [fanRatio, show m - 1 - j = w by omega]
  rcases (show c ≤ w by omega).lt_or_eq with hc | rfl
  · rw [show (s * w + c) / w = s by rw [add_comm, Nat.add_mul_div_right _ _ hw0,
        Nat.div_eq_of_lt hc, zero_add],
      show (s * w + c) % w = c by rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc],
      show w - c = b by omega]
  · obtain rfl : b = 0 := by omega
    rw [show (s * c + c) / c = s + 1 by rw [← Nat.succ_mul, Nat.mul_div_cancel _ hw0],
      show (s * c + c) % c = 0 by rw [← Nat.succ_mul, Nat.mul_mod_left], Nat.sub_zero,
      reflectRatio_side A (R s) (R (s + 1)) (R (s + 1 + 1)) j t c]

variable (hgen : ∀ s, IsGenericFrames ![A, R s, R (s + 1)])

include hgen in
/-- **Inside a triangle** the gaps are proportional by the vertex function. -/
theorem fanRatio_gap_vertex (hw : j + w + 1 = m) (s : ℕ) {b c : ℕ} (h : b + c + 2 = w) :
    fanRatio A R j t (s * w + c) - fanRatio A R j t (s * w + c + 1) =
      frameVertexRatio ![A, R s, R (s + 1)] (j + 1) (b + 1) (c + 1) *
        (fanRatio A R j t (s * w + c + 1) - fanRatio A R j t (s * w + c + 2)) := by
  rw [show s * w + c + 1 = s * w + (c + 1) by ring, show s * w + c + 2 = s * w + (c + 2) by ring,
    fanRatio_eq hw (by omega) s (show b + 2 + c = w by omega),
    fanRatio_eq hw (by omega) s (show b + 1 + (c + 1) = w by omega),
    fanRatio_eq hw (by omega) s (show b + (c + 2) = w by omega)]
  exact reflectRatio_gap_vertex (hgen s) (by omega)

include hgen in
/-- **On a side through the centre** the gaps are proportional by the edge function. -/
theorem fanRatio_gap_edge {k : ℕ} (hw : j + k + 2 = m) (s : ℕ) :
    fanRatio A R j t (s * (k + 1) + k) - fanRatio A R j t ((s + 1) * (k + 1)) =
      frameEdgeFraction A (R s) (R (s + 1)) (R (s + 2)) (j + 1) (k + 1) *
        (fanRatio A R j t ((s + 1) * (k + 1)) - fanRatio A R j t ((s + 1) * (k + 1) + 1)) := by
  have hw' : j + (k + 1) + 1 = m := by omega
  have e := reflectRatio_gap_edge (t := t) (hgen s) (hgen (s + 1)) (k := k) (by omega)
  rw [show s + 1 + 1 = s + 2 from rfl] at e
  rw [fanRatio_eq hw' (by omega) s (show 1 + k = k + 1 by omega),
    fanRatio_eq hw' (by omega) (s + 1) (show k + 1 = k + 1 from rfl),
    ← add_zero ((s + 1) * (k + 1)),
    fanRatio_eq hw' (by omega) (s + 1) (show k + 1 + 0 = k + 1 from rfl), show s + 1 + 1 = s + 2
      from rfl, ← e, reflectRatio_side A (R s) (R (s + 1)) (R (s + 2)) j t (k + 1)]

include hgen in
/-- No gap vanishes. -/
theorem fanRatio_gap_ne_zero (hw : j + w + 1 = m) (hw0 : 0 < w) (n : ℕ) :
    fanRatio A R j t n - fanRatio A R j t (n + 1) ≠ 0 := by
  obtain ⟨b, hb⟩ : ∃ b, b + n % w + 1 = w := ⟨w - n % w - 1, by
    have := Nat.mod_lt n hw0
    omega⟩
  rw [← Nat.div_add_mod' n w, add_assoc, fanRatio_eq hw hw0 _ (show b + 1 + n % w = w by omega),
    fanRatio_eq hw hw0 _ (show b + (n % w + 1) = w by omega),
    reflectRatio_gap (hgen _) (by omega)]
  exact div_ne_zero (neg_ne_zero.2 (mul_ne_zero (hgen _ _ _ _ (by omega))
    (hgen _ _ _ _ (by omega)))) (mul_ne_zero (hgen _ _ _ _ (by omega)) (hgen _ _ _ _ (by omega)))

/-! ### The functions of the reflected fan -/

/-- The factor of the triangle `s` at the vertex with the weights `a` at the centre and `b`, `c`
at the two other corners, for a sequence `r` with `w` terms to a triangle. -/
def fanFactor (r : ℕ → K) (j w s a b c : ℕ) : K :=
  if a = j + 2 then r (s * w + c) / r (s * w + c + 1)
  else if a = j + 1 then (if c = 0 then 1 else r (s * w + c) / r (s * w + c - 1)) *
    (if b = 0 then 1 else r (s * w + c + 1) / r (s * w + c))
  else if a = j ∧ b ≠ 0 ∧ c ≠ 0 then r (s * w + c - 1) / r (s * w + c) else 1

/-- The factors do not change over a period. -/
theorem fanFactor_add_period {r : ℕ → K} {a₀ : K} (ha : a₀ ≠ 0)
    (hr : ∀ n, r (n + N * w) = a₀ * r n) (s a b c : ℕ) :
    fanFactor r j w (s + N) a b c = fanFactor r j w s a b c := by
  simp only [fanFactor, show (s + N) * w + c = s * w + c + N * w by ring]
  rw [show s * w + c + N * w + 1 = s * w + c + 1 + N * w by omega, hr, hr,
    mul_div_mul_left _ _ ha, mul_div_mul_left _ _ ha]
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  · rw [show s * w + c + N * w - 1 = s * w + c - 1 + N * w by omega, hr,
      mul_div_mul_left _ _ ha, mul_div_mul_left _ _ ha]

include hgen in
/-- The reflected fan is generic when no multiple vanishes. -/
theorem isGenericFrames_fan_reflect (hw : j + w + 1 = m) (hw0 : 0 < w)
    (hr : ∀ n, fanRatio A R j t n ≠ 0) (s : ℕ) :
    IsGenericFrames ![reflectFrame A j t, R s, R (s + 1)] := by
  intro a b c h
  rw [← reflectTriple_vec]
  rcases lt_trichotomy a (j + 1) with ha | rfl | ha
  · rw [frameMinor_reflect_of_le (by omega) (by omega)]
    exact hgen s a b c h
  · rw [frameMinor_reflect_self (hgen s) (by omega), ← fanRatio_eq hw hw0 s (by omega)]
    exact mul_ne_zero (hr _) (hgen s _ b c h)
  · rw [frameMinor_reflect_of_gt (by omega) (by omega) (by omega)]
    exact neg_ne_zero.2 (hgen s a b c h)

variable (hr : ∀ n, fanRatio A R j t n ≠ 0) {a b c : ℕ}

include hgen hr in
/-- **Inside a triangle** the new vertex function is the old one times the factor. -/
theorem frameVertexRatio_fan_reflect (hw : j + w + 1 = m) (hw0 : 0 < w) (s : ℕ) (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) (h : a + b + c = m) :
    frameVertexRatio ![reflectFrame A j t, R s, R (s + 1)] a b c =
      frameVertexRatio ![A, R s, R (s + 1)] a b c *
        fanFactor (fanRatio A R j t) j w s a b c := by
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  rw [← reflectTriple_vec, fanFactor, show s * w + (c + 1) - 1 = s * w + c by omega]
  by_cases h2 : a = j + 2
  · subst h2
    rw [if_pos rfl, frameVertexRatio_reflect_above (hgen s) (by omega),
      show s * w + (c + 1) + 1 = s * w + (c + 2) by omega,
      fanRatio_eq hw hw0 s (show b + 2 + (c + 1) = w by omega),
      fanRatio_eq hw hw0 s (show b + 1 + (c + 2) = w by omega)]
  rw [if_neg h2]
  by_cases h1 : a = j + 1
  · subst h1
    rw [if_pos rfl, if_neg (by omega), if_neg (by omega),
      frameVertexRatio_reflect_self (hgen s) (by omega),
      mul_comm (_ / fanRatio A R j t (s * w + c)), div_mul_div_cancel₀ (hr _),
      show s * w + (c + 1) + 1 = s * w + (c + 2) by omega,
      fanRatio_eq hw hw0 s (show b + (c + 2) = w by omega),
      fanRatio_eq hw hw0 s (show b + 2 + c = w by omega)]
  rw [if_neg h1]
  by_cases h0 : a = j
  · subst h0
    rw [if_pos ⟨rfl, by omega, by omega⟩, frameVertexRatio_reflect_below (hgen s) (by omega)
      (by omega), fanRatio_eq hw hw0 s (show b + 1 + c = w by omega),
      fanRatio_eq hw hw0 s (show b + (c + 1) = w by omega)]
  · rw [if_neg fun h => h0 h.1, mul_one,
      frameVertexRatio_reflect_of_far (by omega) (by omega) (by omega)]

include hgen hr in
/-- **On a side through the centre** the new edge function is the old one times the factors of
the two triangles. -/
theorem frameEdgeFraction_fan_reflect (hw : j + w + 1 = m) (hw0 : 0 < w) (s : ℕ) (ha : 0 < a)
    (hb : 0 < b) (h : a + b = m) :
    frameEdgeFraction (reflectFrame A j t) (R s) (R (s + 1)) (R (s + 2)) a b =
      frameEdgeFraction A (R s) (R (s + 1)) (R (s + 2)) a b *
        (fanFactor (fanRatio A R j t) j w (s + 1) a b 0 *
          fanFactor (fanRatio A R j t) j w s a 0 b) := by
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  simp only [fanFactor, Nat.add_zero]
  by_cases h2 : a = j + 2
  · subst h2
    obtain rfl : w = b + 2 := by omega
    rw [if_pos rfl, if_pos rfl, frameEdgeFraction_reflect_above (hgen s) (hgen (s + 1)) (by omega),
      show s * (b + 2) + (b + 1) + 1 = (s + 1) * (b + 2) by ring,
      mul_comm (_ / fanRatio A R j t ((s + 1) * (b + 2) + 1)), div_mul_div_cancel₀ (hr _),
      fanRatio_eq hw hw0 s (show 1 + (b + 1) = b + 2 by omega),
      fanRatio_eq hw hw0 (s + 1) (show b + 1 + 1 = b + 2 by omega)]
  rw [if_neg h2, if_neg h2]
  by_cases h1 : a = j + 1
  · subst h1
    obtain rfl : w = b + 1 := by omega
    simp only [if_true, one_mul, Nat.succ_ne_zero, if_false, mul_one]
    rw [frameEdgeFraction_reflect_self (hgen s) (hgen (s + 1)) (by omega),
      show s * (b + 1) + (b + 1) - 1 = s * (b + 1) + b by omega,
      show s * (b + 1) + (b + 1) = (s + 1) * (b + 1) by ring, div_mul_div_cancel₀ (hr _),
      fanRatio_eq hw hw0 s (show 1 + b = b + 1 by omega),
      fanRatio_eq hw hw0 (s + 1) (show b + 1 = b + 1 from rfl)]
  · rw [if_neg h1, if_neg h1, if_neg fun h => h.2.2 rfl, if_neg fun h => h.2.1 rfl, mul_one,
      mul_one, frameEdgeFraction_reflect_of_far (by omega) (by omega) (by omega)]

include hgen in
/-- **On a side opposite to the centre** a triangle contributes its factor. -/
theorem frameEdgeFraction_fan_far (hw : j + w + 1 = m) (hw0 : 0 < w) (s : ℕ)
    (Y : Matrix (Fin m) (Fin m) K) (hb : 0 < b) (hc : 0 < c) (h : b + c = m) :
    frameEdgeFraction (R s) Y (R (s + 1)) (reflectFrame A j t) b c =
      frameEdgeFraction (R s) Y (R (s + 1)) A b c *
        fanFactor (fanRatio A R j t) j w s 0 b c := by
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  rw [fanFactor, if_neg (show ¬0 = j + 2 by omega), if_neg (show ¬0 = j + 1 by omega)]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [if_pos ⟨rfl, by omega, by omega⟩, frameEdgeFraction_reflect_fourth (hgen s) (by omega),
      show s * w + (c + 1) - 1 = s * w + c by omega,
      fanRatio_eq hw hw0 s (show b + 1 + c = w by omega),
      fanRatio_eq hw hw0 s (show b + (c + 1) = w by omega)]
  · rw [if_neg fun h => hj.ne h.1, mul_one]
    simp only [frameEdgeFraction, Nat.add_sub_cancel]
    rw [frameMinor_turn (reflectFrame A j t) (R s) (R (s + 1)) (by omega : 1 + (b + 1) + c = m),
      frameMinor_turn (reflectFrame A j t) (R s) (R (s + 1)) (by omega : 1 + b + (c + 1) = m),
      frameMinor_turn A (R s) (R (s + 1)) (by omega : 1 + (b + 1) + c = m),
      frameMinor_turn A (R s) (R (s + 1)) (by omega : 1 + b + (c + 1) = m), ← reflectTriple_vec,
      frameMinor_reflect_of_le (by omega) hj, frameMinor_reflect_of_le (by omega) hj]

/-! ### A transformation that moves the fan on -/

variable (hM : M.det ≠ 0) (hU : U.IsUpperTriangular) (hMA : M * A = A * U)
  (hR : ∀ s, R (s + N) = M * R s)

include hM hU hMA hR in
/-- **After a period** the sequence is multiplied by the ratio of the two eigenvalues. -/
theorem fanRatio_period (hA : A.det ≠ 0) (hU' : U'.IsUpperTriangular)
    (hMA' : M * reflectFrame A j t = reflectFrame A j t * U') (hw : j + w + 1 = m) (hw0 : 0 < w)
    (n : ℕ) :
    U ⟨j + 1, by omega⟩ ⟨j + 1, by omega⟩ * fanRatio A R j t (n + N * w) =
      U ⟨j, by omega⟩ ⟨j, by omega⟩ * fanRatio A R j t n := by
  set c := n % w with hc
  obtain ⟨b, hb⟩ : ∃ b, b + c = w := ⟨w - c, by have := Nat.mod_lt n hw0; omega⟩
  have hn : n = n / w * w + c := (Nat.div_add_mod' n w).symm
  rw [hn, show n / w * w + c + N * w = (n / w + N) * w + c by ring, fanRatio_eq hw hw0 _ hb,
    fanRatio_eq hw hw0 _ hb, show n / w + N + 1 = n / w + 1 + N by omega, hR, hR]
  exact reflectRatio_translate hU hU' hA hM (by omega) hMA hMA' (by omega)

/-! ### Flags in the position of a simple transposition -/

/-- Reflecting a frame is a transvection followed by the exchange of the columns `j`, `j + 1`. -/
theorem reflectFrame_eq_transvection (hj : j + 1 < m) (A : Matrix (Fin m) (Fin m) K) (t : K) :
    reflectFrame A j t =
      (A * transvection (⟨j, by omega⟩ : Fin m) (⟨j + 1, hj⟩ : Fin m) t).submatrix id
        (Equiv.swap (⟨j, by omega⟩ : Fin m) ⟨j + 1, hj⟩) := by
  have hj' : j < m := by omega
  ext r s
  simp only [reflectFrame, Matrix.of_apply, Matrix.submatrix_apply, id, colVec, dif_pos hj,
    dif_pos hj', Matrix.transpose_apply]
  rcases eq_or_ne (s : ℕ) j with hs | hs
  · obtain rfl : s = ⟨j, hj'⟩ := Fin.ext hs
    rw [if_pos rfl, Equiv.swap_apply_left, mul_transvection_apply_same]
    ring
  rcases eq_or_ne (s : ℕ) (j + 1) with hs' | hs'
  · obtain rfl : s = ⟨j + 1, hj⟩ := Fin.ext hs'
    rw [if_neg hs, if_pos rfl, Equiv.swap_apply_right,
      mul_transvection_apply_of_ne _ _ _ _ (by simp [Fin.ext_iff])]
  · rw [if_neg hs, if_neg hs', Equiv.swap_apply_of_ne_of_ne (fun h => hs (congrArg Fin.val h))
      (fun h => hs' (congrArg Fin.val h)),
      mul_transvection_apply_of_ne _ _ _ _ (fun h => hs' (congrArg Fin.val h))]

/-- A triangular matrix stays so after exchanging two neighbours if the entry between them is
zero. -/
theorem isUpperTriangular_submatrix_swap {V : Matrix (Fin m) (Fin m) K} (hV : V.IsUpperTriangular)
    (hj : j + 1 < m) (h0 : V ⟨j, by omega⟩ ⟨j + 1, hj⟩ = 0) :
    (V.submatrix (Equiv.swap (⟨j, by omega⟩ : Fin m) ⟨j + 1, hj⟩)
      (Equiv.swap (⟨j, by omega⟩ : Fin m) ⟨j + 1, hj⟩)).IsUpperTriangular := by
  have hj' : j < m := by omega
  intro a b (hab : b < a)
  rw [Matrix.submatrix_apply]
  by_cases h : (a : ℕ) = j + 1 ∧ (b : ℕ) = j
  · obtain rfl : a = ⟨j + 1, hj⟩ := Fin.ext h.1
    obtain rfl : b = ⟨j, hj'⟩ := Fin.ext h.2
    rw [Equiv.swap_apply_right, Equiv.swap_apply_left, h0]
  · refine hV ?_
    simp only [id, Equiv.swap_apply_def, Fin.ext_iff, Fin.lt_def] at hab ⊢
    split_ifs <;> (try simp only []) <;> omega

/-- **A flag in the position `swap j (j + 1)`** is the flag of a reflected frame. -/
theorem exists_reflectFrame_of_hasRelativePosition (g : GL (Fin m) K) {F : Flag K m}
    (hj : j + 1 < m)
    (h : HasRelativePosition (g : Flag K m) F (Equiv.swap ⟨j, by omega⟩ ⟨j + 1, hj⟩)) :
    ∃ (t : K) (g' : GL (Fin m) K), (g' : Flag K m) = F ∧
      (g' : Matrix (Fin m) (Fin m) K) = reflectFrame (g : Matrix (Fin m) (Fin m) K) j t := by
  obtain ⟨u, u', hu, rfl, he⟩ := h
  set σ := Equiv.swap (⟨j, by omega⟩ : Fin m) ⟨j + 1, hj⟩
  obtain rfl : u' = u * permGL σ := Units.ext (he.trans (mul_permGL u σ).symm)
  have hb : g⁻¹ * u ∈ borelUpper m K := QuotientGroup.eq.1 hu.symm
  set b := g⁻¹ * u with hbdef
  set p : Fin m := ⟨j, by omega⟩
  set q : Fin m := ⟨j + 1, hj⟩
  have hpq : p ≠ q := by simp [p, q, Fin.ext_iff]
  have hq : (b : Matrix (Fin m) (Fin m) K) q q ≠ 0 :=
    Finset.prod_ne_zero_iff.1 ((det_of_isUpperTriangular hb).symm.trans_ne
      ((Matrix.isUnit_iff_isUnit_det _).1 b.isUnit).ne_zero) q (Finset.mem_univ _)
  set t := (b : Matrix (Fin m) (Fin m) K) p q / (b : Matrix (Fin m) (Fin m) K) q q
  let e : GL (Fin m) K := GeneralLinearGroup.mkOfDetNeZero (transvection p q t)
    (by rw [det_transvection_of_ne _ _ hpq]; exact one_ne_zero)
  have he' : e ∈ borelUpper m K := fun a b' (hab : b' < a) => by
    show transvection p q t a b' = 0
    have : p < q := by simp [p, q, Fin.lt_def]
    rw [transvection, Matrix.add_apply, Matrix.one_apply_ne hab.ne', zero_add,
      Matrix.single_apply_of_ne]
    rintro ⟨rfl, rfl⟩
    exact lt_asymm this hab
  refine ⟨t, g * e * permGL σ, QuotientGroup.eq.2 ?_, ?_⟩
  · rw [show (g * e * permGL σ)⁻¹ * (u * permGL σ) = (permGL σ)⁻¹ * (e⁻¹ * b) * permGL σ by
      rw [hbdef]; group]
    show Matrix.BlockTriangular _ id
    have hV : e⁻¹ * b ∈ borelUpper m K := mul_mem (inv_mem he') hb
    have h0 : ((e⁻¹ * b : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) p q = 0 := by
      have hz : transvection p q t * ((e⁻¹ * b : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) =
          (b : Matrix (Fin m) (Fin m) K) := congrArg Units.val (mul_inv_cancel_left e b)
      have h1 := congrFun (congrFun hz p) q
      have h2 := congrFun (congrFun hz q) q
      rw [transvection_mul_apply_same] at h1
      rw [transvection_mul_apply_of_ne _ _ _ _ hpq.symm] at h2
      rw [h2, show t * (b : Matrix (Fin m) (Fin m) K) q q = (b : Matrix (Fin m) (Fin m) K) p q from
        div_mul_cancel₀ _ hq] at h1
      exact add_eq_right.1 h1
    rw [show (((permGL σ)⁻¹ * (e⁻¹ * b) * permGL σ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) =
        ((e⁻¹ * b : GL (Fin m) K) : Matrix (Fin m) (Fin m) K).submatrix σ σ by
      ext a b'
      simp [permGL, Matrix.mul_apply, Matrix.one_apply]]
    exact isUpperTriangular_submatrix_swap hV hj h0
  · rw [mul_permGL, reflectFrame_eq_transvection hj]
    simp [e, p, q, σ]

end GarsideBaxter.DonaldsonThomas
