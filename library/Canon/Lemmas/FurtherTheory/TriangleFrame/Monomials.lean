/-
The elements of the quantum torus frame of the triangle are monomials.
-/
import Canon.Lemmas.FurtherTheory.TriangleFrame.Minors
import Canon.Lemmas.FurtherTheory.TriangleFrame.Paths

/-!
# The monomials of the quantum torus frame

Lê and Yu's element of a small vertex of the triangle is, up to a power of `q`, the product of arcs
with equal states at one corner and of a quantum minor of the reverse arcs at the next.  Read in the
torus of the triangle it is the monomial of a row of their matrix `K`.

## Main results

* `SLnTriangle.prod_equalStates`: the products of arcs with equal states.
* `SLnTriangle.mul_qdet_bottomMatrix`: the elements of the frame in the lattice.
* `FurtherTheory.TriangleFrame.qdet_mul_qdet`: the elements of the frame in the torus.
-/

open Finset Surface

namespace SLnTriangle

variable {n : ℕ}

/-! ### The exponent of the minors -/

/-- The number of `c < k` with `j ≤ m + c`. -/
theorem sum_indicator_le_add (j m : ℕ) : ∀ k : ℕ,
    ∑ c : Fin k, (if j ≤ m + c then (1 : ℤ) else 0) = ((k - (j - m) : ℕ) : ℤ)
  | 0 => by simp
  | k + 1 => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [sum_indicator_le_add j m k]
    split_ifs <;> omega

/-- The exponent of the paths that do not intersect. -/
theorem pathExponent_framePath {i k M j : ℕ} (hik : i + k ≤ n) (hj : j ≤ M) (hM : M ≤ n) :
    pathExponent n (∑ c : Fin k, pathWeight n n (framePath n i k c)) M j =
      n * ((k - (j - max i (M - k)) : ℕ) : ℤ) - k * ((n : ℤ) - j) := by
  have hc : ∀ c : Fin k, pathExponent n (pathWeight n n (framePath n i k c)) M j =
      n * (if j ≤ max i (M - k) + c then 1 else 0) - ((n : ℤ) - j) := fun c => by
    have h0 : lineState n 0 (framePath n i k c 0) = 1 := by
      rw [lineState_framePath hik c.2 (Nat.zero_le n), if_pos (Nat.zero_le _)]
    have h1 : j < lineState n M (framePath n i k c M) ↔ j ≤ max i (M - k) + c := by
      rw [lineState_framePath hik c.2 hM]
      have := c.2
      split_ifs <;> omega
    rw [pathExponent_pathWeight _ hM, pathVec, prefixVec, if_congr h1 rfl rfl, h0]
    push_cast
    ring
  rw [map_sum, Finset.sum_apply, Finset.sum_apply, sum_congr rfl fun c _ => hc c, sum_sub_distrib,
    ← mul_sum, sum_indicator_le_add, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ### The form -/

/-- The form of a function of the lines with any function, on one strip. -/
theorem strip_line_left (g : ℕ → ℤ) (f : ℕ → ℕ → ℤ) (m : ℕ) :
    strip n (fun M _ => g M) f m =
      lineWeight n m * (g (m + 1) * (f (m + 1) 0 - f (m + 1) (m + 1))) +
        g m * (f (m + 1) (m + 1) - f (m + 1) 0) + g (m + 1) * (f m m - f m 0) := by
  have h : strip n (fun M _ => g M) f m = ∑ j ∈ range (m + 1),
      (lineWeight n m * (g (m + 1) * (f (m + 1) j - f (m + 1) (j + 1))) +
        bottomWeight m j * (g m * f (m + 1) (j + 1) - g (m + 1) * f m j) +
        leftWeight j * (g (m + 1) * f m j - g m * f (m + 1) j)) :=
    sum_congr rfl fun j _ => by ring
  rw [h, strip_sum, ← mul_sum, sum_range_sub', sum_sub_distrib, sum_sub_distrib]
  simp only [← mul_sum]
  have h' : ∑ j ∈ range (m + 1), f (m + 1) (j + 1) =
      ∑ j ∈ range (m + 1), f (m + 1) j + f (m + 1) (m + 1) - f (m + 1) 0 := by
    rw [← sum_range_succ, sum_range_succ' _ (m + 1)]
    ring
  rw [h']
  ring

/-- The form of two functions of the lines is zero. -/
theorem form_line_line (g f : ℕ → ℤ) : form n (fun M _ => g M) (fun M _ => f M) = 0 :=
  sum_eq_zero fun m _ => by
    rw [strip_line_left]
    ring

/-- **The form of the exponent of a side** only sees the two points of its line on the other
sides. -/
theorem form_min_left {f : ℕ → ℕ → ℤ} (hf : VanishesAtCorners n f) {l : ℕ} (hl : l ≤ n) :
    form n (fun M _ => n * min (l : ℤ) (n - M) - l * (n - M)) f =
      n * (f (n - l) 0 - f (n - l) (n - l)) := by
  obtain ⟨h0, h1, h2⟩ := hf
  let g : ℕ → ℤ := fun M => n * min (l : ℤ) (n - M) - l * (n - M)
  let F : ℕ → ℤ := fun M => f M 0 - f M M
  have hF0 : F 0 = 0 := sub_self _
  have hFn : F n = 0 := by simp only [F, h1, h2, sub_zero]
  let H : ℕ → ℤ := fun M => g M * F M + if M ≤ n - l then l * F M else
    l * F (n - l) + (l - n) * (F M - F (n - l))
  have hstep : ∀ m ∈ range n, strip n (fun M _ => g M) f m = H (m + 1) - H m := fun m hm => by
    rw [mem_range] at hm
    have hw : lineWeight n m * F (m + 1) = 2 * F (m + 1) := by
      unfold lineWeight
      split_ifs with h
      · rw [h, hFn, mul_zero, mul_zero]
      · rfl
    have hs : strip n (fun M _ => g M) f m =
        (g (m + 1) - g m) * (F (m + 1) - F m) + (g (m + 1) * F (m + 1) - g m * F m) := by
      rw [strip_line_left]
      linear_combination g (m + 1) * hw
    rw [hs]
    simp only [H]
    rcases Nat.lt_or_ge m (n - l) with h | h
    · rw [if_pos (by omega), if_pos (by omega)]
      have hg : g (m + 1) - g m = l := by
        simp only [g]
        rw [min_eq_left (by omega), min_eq_left (by omega)]
        push_cast
        ring
      rw [hg]
      ring
    · have hg : g (m + 1) - g m = l - n := by
        simp only [g]
        rw [min_eq_right (by omega), min_eq_right (by omega)]
        push_cast
        ring
      rw [hg, if_neg (by omega)]
      split_ifs with h'
      · rw [show m = n - l by omega]
        ring
      · ring
  show form n (fun M _ => g M) f = _
  rw [form, sum_congr rfl hstep, sum_range_sub]
  simp only [H, hF0, hFn, mul_zero, Nat.zero_le, if_true, zero_add, zero_sub]
  split_ifs with h
  · obtain rfl : l = 0 := by omega
    simp [h1, h2]
  · simp only [F]
    ring

/-! ### The frame -/

section Frame

variable {R : Type*} [CommRing R] {B : Type*} [Ring B] [Algebra R B] {ω : Rˣ}
  {y : (Point n → ℤ) → B}

/-- **The elements of the sides**: the product of the arcs with equal states at a corner, for the
`j` highest states. -/
theorem prod_equalStates (hy : IsMonomialFamily n ω y) : ∀ {m j : ℕ}, m + j = n →
    (List.ofFn fun r : Fin j => y (onPoints n fun M _ =>
        (if M ≤ m + r then (n : ℤ) else 0) - (n - M))).prod =
      y (onPoints n fun M _ => n * min (j : ℤ) (n - M) - j * (n - M))
  | m, 0, _ => by
    rw [List.ofFn_zero, List.prod_nil, ← hy.map_zero]
    refine congrArg y (funext fun p => ?_)
    have := p.2.2
    simp [onPoints_apply, min_eq_left (show (0 : ℤ) ≤ n - p.1.1 by omega)]
  | m, j + 1, h => by
    let G : ℕ → ℕ → ℤ := fun M _ => n * min (j : ℤ) (n - M) - j * (n - M)
    let D : ℕ → ℕ → ℤ := fun M _ => (if M ≤ m then (n : ℤ) else 0) - (n - M)
    have hGv : VanishesAtCorners n G := by
      refine ⟨?_, ?_, ?_⟩
      · simp only [G, Nat.cast_zero, sub_zero, min_eq_left (show (j : ℤ) ≤ n by omega)]
        ring
      all_goals simp [G]
    have hDv : VanishesAtCorners n D := by
      refine ⟨?_, ?_, ?_⟩
      · simp [D]
      all_goals simp [D, show ¬ n ≤ m by omega]
    have hr : ∀ r : Fin j, m + (r.succ : ℕ) = m + 1 + r := fun r => by
      rw [Fin.val_succ]
      omega
    rw [List.ofFn_succ, List.prod_cons]
    simp only [Fin.val_zero, add_zero, hr]
    rw [prod_equalStates hy (by omega), hy.map_mul _ _ (vanishesAtCorners_onPoints hDv)
      (vanishesAtCorners_onPoints hGv), latticeForm_onPoints, form_line_line, zpow_zero,
      Units.val_one, one_smul, ← map_add]
    refine congrArg y (funext fun p => ?_)
    have := p.2.2
    simp only [onPoints_apply, Pi.add_apply, G, D]
    split_ifs with h'
    · rw [min_eq_left (by omega), min_eq_left (by omega)]
      push_cast
      ring
    · rw [min_eq_right (by omega), min_eq_right (by omega)]
      push_cast
      ring

/-- **The quantum torus frame of the triangle**: the monomial of the arcs with equal states at one
corner times the minor of the reverse arcs at the next is one monomial. -/
theorem mul_qdet_bottomMatrix (hy : IsMonomialFamily n ω y) (hn : 0 < n) {i j k : ℕ}
    (h : i + j + k = n) :
    y (onPoints n fun M _ => n * min (j : ℤ) (n - M) - j * (n - M)) *
        QuantumGroup.qdet (ω ^ (2 * n ^ 2))⁻¹ (fun r c : Fin k =>
          bottomMatrix n y ⟨i + r, by omega⟩ ⟨i + j + c, by omega⟩) =
      ((ω ^ (n * j * k) : Rˣ) : R) • y (onPoints n fun M x =>
        n * min (j : ℤ) (n - M) - j * (n - M) +
          (n * ((k - (x - max i (M - k)) : ℕ) : ℤ) - k * ((n : ℤ) - x))) := by
  have hik : i + k ≤ n := by omega
  let E := pathExponent n (∑ c : Fin k, pathWeight n n (framePath n i k c))
  let G : ℕ → ℕ → ℤ := fun M _ => n * min (j : ℤ) (n - M) - j * (n - M)
  have hE : ∀ {M x : ℕ}, x ≤ M → M ≤ n → E M x = _ := fun hx hM => pathExponent_framePath hik hx hM
  have hEv : VanishesAtCorners n E := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hE le_rfl (Nat.zero_le n)]
      simp
      ring
    · rw [hE (Nat.zero_le n) le_rfl]
      simp
      ring
    · rw [hE le_rfl le_rfl, show k - (n - max i (n - k)) = 0 by omega]
      simp
  have hGv : VanishesAtCorners n G := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [G, Nat.cast_zero, sub_zero, min_eq_left (show (j : ℤ) ≤ n by omega)]
      ring
    all_goals simp [G]
  have hform : (n : ℤ) * (E (n - j) 0 - E (n - j) (n - j)) = ((n * j * k : ℕ) : ℤ) := by
    rw [hE (Nat.zero_le _) (Nat.sub_le _ _), hE le_rfl (Nat.sub_le _ _),
      show k - (n - j - max i (n - j - k)) = 0 by omega, Nat.cast_sub (by omega : j ≤ n)]
    simp
    ring
  have hc : ∀ c : Fin k, (⟨i + j + c, by omega⟩ : Fin n) = ⟨n - k + c, by omega⟩ := fun c =>
    Fin.ext (by dsimp only; omega)
  simp only [hc]
  rw [qdet_bottomMatrix_minor hy hn hik, hy.map_mul _ _ (vanishesAtCorners_onPoints hGv)
    (vanishesAtCorners_onPoints hEv), latticeForm_onPoints, form_min_left hEv (by omega), hform,
    zpow_natCast, ← map_add]
  refine congrArg _ (congrArg y (funext fun p => ?_))
  simp only [onPoints_apply, Pi.add_apply, hE p.2.1 p.2.2, G]

end Frame

end SLnTriangle

namespace FurtherTheory.TriangleFrame

open SLnTriangle

variable {n : ℕ}

/-- The exponents of the arcs at one corner and of the minor at the next add up to Lê and Yu's
matrix `K`, given by its formula when the vertices `v` and `b` are rotated by `m` into the source's
position. -/
theorem add_eq_row_of_sum (a m : Fin 3) {v b : Fin 3 → ℕ} (hv : v a + v (a + 1) + v (a + 2) = n)
    (hb : b a + b (a + 1) + b (a + 2) = n) (h : b m ≤ v m) (h' : v (m + 2) ≤ b (m + 2)) :
    (n * min (v (a + 2) : ℤ) (b (a + 2)) - v (a + 2) * b (a + 2)) +
        (n * ((v (a + 1) - (b a - max (v a) (n - b (a + 2) - v (a + 1))) : ℕ) : ℤ) -
          v (a + 1) * ((n : ℤ) - b a)) =
      (v (m + 2) : ℤ) * b (m + 1) + v (m + 1) * b m + b m * v (m + 2) := by
  have hv' : (v a : ℤ) + v (a + 1) + v (a + 2) = n := by exact_mod_cast hv
  have hb' : (b a : ℤ) + b (a + 1) + b (a + 2) = n := by exact_mod_cast hb
  obtain ⟨h1, h2, h3, h4⟩ := add_one_add a
  obtain rfl | rfl | rfl := (by decide : ∀ a m : Fin 3, a = m ∨ a + 1 = m ∨ a + 2 = m) a m
  · rw [min_eq_left (by exact_mod_cast h'), show v (a + 1) -
      (b a - max (v a) (n - b (a + 2) - v (a + 1))) = v (a + 1) by omega]
    linear_combination (-(v (a + 2) : ℤ)) * hb'
  · rw [h2] at h'
    rw [h1, h2]
    rcases le_total (v (a + 2)) (b (a + 2)) with h0 | h0
    · rw [min_eq_left (by exact_mod_cast h0), show v (a + 1) -
        (b a - max (v a) (n - b (a + 2) - v (a + 1))) = v (a + 1) + v a - b a by omega,
        Nat.cast_sub (by omega)]
      push_cast
      linear_combination (b a : ℤ) * hv' - (v (a + 2) + v a : ℤ) * hb'
    · rw [min_eq_right (by exact_mod_cast h0), show v (a + 1) -
        (b a - max (v a) (n - b (a + 2) - v (a + 1))) = b (a + 1) by omega]
      linear_combination (v (a + 1) : ℤ) * hb' - (b (a + 1) + b (a + 2) : ℤ) * hv'
  · rw [h4] at h'
    rw [h3, h4, min_eq_right (by exact_mod_cast h), show v (a + 1) -
      (b a - max (v a) (n - b (a + 2) - v (a + 1))) = v (a + 1) by omega]
    linear_combination (-(b (a + 2) : ℤ)) * hv'

/-- Two vertices can be rotated into the position of the formula for `K`. -/
theorem exists_rotation_of_sum (a : Fin 3) {v b : Fin 3 → ℕ} (hv : v a + v (a + 1) + v (a + 2) = n)
    (hb : b a + b (a + 1) + b (a + 2) = n) : ∃ m : Fin 3, b m ≤ v m ∧ v (m + 2) ≤ b (m + 2) := by
  by_contra! h
  have h0 := h a
  have h1 := h (a + 1)
  have h2 := h (a + 2)
  obtain ⟨-, e2, -, e4⟩ := add_one_add a
  rw [e2] at h1
  rw [e4] at h2
  omega

/-- The formula for the matrix `K` at the small vertices. -/
theorem add_eq_row (a m : Fin 3) (v b : SmallVertex n) (h : b.1 m ≤ v.1 m)
    (h' : v.1 (m + 2) ≤ b.1 (m + 2)) :
    (n * min (v.1 (a + 2) : ℤ) (b.1 (a + 2)) - v.1 (a + 2) * b.1 (a + 2)) +
        (n * (((v.1 (a + 1) : ℕ) -
            ((b.1 a : ℕ) - max (v.1 a : ℕ) (n - b.1 (a + 2) - v.1 (a + 1))) : ℕ) : ℤ) -
          v.1 (a + 1) * ((n : ℤ) - b.1 a)) =
      (v.1 (m + 2) : ℤ) * b.1 (m + 1) + v.1 (m + 1) * b.1 m + b.1 m * v.1 (m + 2) :=
  add_eq_row_of_sum (v := fun m => v.1 m) (b := fun m => b.1 m) a m (coord_sum a v) (coord_sum a b)
    h h'

/-- Two small vertices can be rotated into the position of the formula for `K`. -/
theorem exists_rotation (v b : SmallVertex n) :
    ∃ m : Fin 3, b.1 m ≤ v.1 m ∧ v.1 (m + 2) ≤ b.1 (m + 2) :=
  exists_rotation_of_sum (v := fun m => v.1 m) (b := fun m => b.1 m) 0 (coord_sum 0 v)
    (coord_sum 0 b)

section Values

variable {D : Type*} [TopologicalSpace D] {F E : Type*} [Fintype F] {τ : IdealTriangulation D F E}
  {R : Type*} [CommRing R]

/-- The value on an arc with equal states is one monomial. -/
theorem slnCornerValue_diag (w : Rˣ) (f : F) (a : Fin 3) (s : Fin n) :
    Skein.slnCornerValue w τ f a s s = Skein.QuantumTorus.e w (τ.nForm n)
      (Skein.triangleExponent τ f fun b =>
        (if n ≤ (s : ℕ) + b.1 a then (n : ℤ) else 0) - b.1 a) := by
  have h : Skein.climbingPaths (n := n) (s + 1) (s + 1) true = {fun _ => ⟨0, s.pos⟩} := by
    ext p
    have hd : ∀ d : Fin n, ¬ ((s : ℕ) + 1 ≤ d ∧ (d : ℕ) < s + 1) := fun d => by omega
    simp only [Skein.climbingPaths, mem_filter, mem_univ, true_and, if_neg (hd _), mem_singleton,
      funext_iff, Fin.ext_iff]
  have hW : ∀ (p : Fin n → Fin n) (b : SmallVertex n), ¬ Skein.IsWestOfPath (s + 1) (s + 1) p a b :=
    fun p b ⟨d, _, h1, h2, _⟩ => by omega
  rw [Skein.slnCornerValue, if_pos le_rfl, h, sum_singleton]
  simp only [hW, or_false]

/-- **The quantum torus frame of the triangle**: on a surface none of whose sides are glued, the
minor of the values on the arcs at one corner with the highest states times the minor of those on
the reverse arcs at the next is the monomial of a row of `K`. -/
theorem qdet_mul_qdet_eq (w : Rˣ) (hinj : Function.Injective fun p : F × Fin 3 => τ.side p.1 p.2)
    (f : F) (a : Fin 3) {v : Fin 3 → ℕ} {K : SmallVertex n → ℤ}
    (hK : ∀ (b : SmallVertex n) (m : Fin 3), b.1 m ≤ v m → v (m + 2) ≤ b.1 (m + 2) →
      K b = v (m + 2) * b.1 (m + 1) + v (m + 1) * b.1 m + b.1 m * v (m + 2))
    {i j k : ℕ} (hi : i = v a) (hj : j = v (a + 2)) (hk : k = v (a + 1)) (h : i + j + k = n) :
    QuantumGroup.qdet (w ^ (2 * n ^ 2))⁻¹ (fun r c : Fin j =>
        Skein.slnCornerValue w τ f (a + 2) ⟨i + k + r, by omega⟩ ⟨i + k + c, by omega⟩) *
      QuantumGroup.qdet (w ^ (2 * n ^ 2))⁻¹ (fun r c : Fin k =>
        Skein.slnReverseCornerValue w τ f a ⟨i + j + c, by omega⟩ ⟨i + r, by omega⟩) =
      ((w ^ (n * j * k) : Rˣ) : R) •
        Skein.QuantumTorus.e w (τ.nForm n) (Skein.triangleExponent τ f K) := by
  obtain rfl | hn := n.eq_zero_or_pos
  · obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (i = 0 ∧ j = 0) ∧ k = 0 := by omega
    have hK0 : Skein.triangleExponent τ f K = 0 :=
      funext fun _ => Finset.sum_eq_zero fun b _ => (b.1 0).elim0
    simp [QuantumGroup.qdet, hK0, Skein.QuantumTorus.e_zero, QuantumGroup.inversions]
  have hy := isMonomialFamily_faceMonomial (n := n) w hinj f a
  have hrev : ∀ s t : Fin n, Skein.slnReverseCornerValue w τ f a s t =
      bottomMatrix n (faceMonomial w τ f a) t s := fun s t => (bottomMatrix_apply
    (fun k => Skein.QuantumTorus.e w (τ.nForm n) (Skein.triangleExponent τ f k)) a s t).symm
  have hdiag : ∀ r : Fin j, Skein.slnCornerValue w τ f (a + 2) ⟨i + k + r, by omega⟩
      ⟨i + k + r, by omega⟩ = faceMonomial w τ f a (onPoints n fun M _ =>
        (if M ≤ i + k + r then (n : ℤ) else 0) - (n - M)) := fun r => by
    rw [slnCornerValue_diag]
    refine congrArg (fun k => Skein.QuantumTorus.e w _ (Skein.triangleExponent τ f k))
      (funext fun b => ?_)
    have := (b.1 (a + 2)).2
    simp only [onPoints_apply, sidePoint]
    exact congrArg₂ (· - ·) (if_congr (by omega) rfl rfl) (by omega)
  rw [QuantumGroup.qdet_of_triangular (Or.inl fun r c hrc => by
    rw [Skein.slnCornerValue, if_neg (by rw [not_le, Fin.lt_def]; dsimp only; omega)])]
  simp only [hdiag, hrev]
  rw [prod_equalStates hy (show i + k + j = n by omega), mul_qdet_bottomMatrix hy hn h]
  refine congrArg (fun k => _ • Skein.QuantumTorus.e w _ (Skein.triangleExponent τ f k))
    (funext fun b => ?_)
  subst hi hj hk
  have hv : v a + v (a + 1) + v (a + 2) = n := by omega
  have hb := coord_sum a b
  obtain ⟨m, h1, h2⟩ := exists_rotation_of_sum (b := fun m => b.1 m) a hv hb
  rw [hK b m h1 h2, ← add_eq_row_of_sum (b := fun m => b.1 m) a m hv hb h1 h2]
  simp only [onPoints_apply, sidePoint]
  rw [Nat.cast_sub (by omega), sub_sub_cancel]

/-- The quantum torus frame of the triangle for the small vertices. -/
theorem qdet_mul_qdet (w : Rˣ) (hinj : Function.Injective fun p : F × Fin 3 => τ.side p.1 p.2)
    (f : F) (a : Fin 3) (v : SmallVertex n) {K : SmallVertex n → ℤ}
    (hK : ∀ (b : SmallVertex n) (m : Fin 3), b.1 m ≤ v.1 m → v.1 (m + 2) ≤ b.1 (m + 2) →
      K b = v.1 (m + 2) * b.1 (m + 1) + v.1 (m + 1) * b.1 m + b.1 m * v.1 (m + 2))
    {i j k : ℕ} (hi : i = v.1 a) (hj : j = v.1 (a + 2)) (hk : k = v.1 (a + 1)) (h : i + j + k = n) :
    QuantumGroup.qdet (w ^ (2 * n ^ 2))⁻¹ (fun r c : Fin j =>
        Skein.slnCornerValue w τ f (a + 2) ⟨i + k + r, by omega⟩ ⟨i + k + c, by omega⟩) *
      QuantumGroup.qdet (w ^ (2 * n ^ 2))⁻¹ (fun r c : Fin k =>
        Skein.slnReverseCornerValue w τ f a ⟨i + j + c, by omega⟩ ⟨i + r, by omega⟩) =
      ((w ^ (n * j * k) : Rˣ) : R) •
        Skein.QuantumTorus.e w (τ.nForm n) (Skein.triangleExponent τ f K) :=
  qdet_mul_qdet_eq w hinj f a (v := fun m => v.1 m) hK hi hj hk h

end Values

end FurtherTheory.TriangleFrame
