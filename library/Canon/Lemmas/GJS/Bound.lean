/-
The left multiplications by boxes are bounded.
-/
import Canon.Lemmas.GJS.Form
import Canon.Lemmas.GJS.AlgebraWords

/-!
# The left multiplication by a box is bounded

For the inner product of formal combinations of boxes, each term of the left multiplication by
a box is bounded: the square of the norm of `x ⋆ᵢ v` is the trace of `A⋆ x⋆ x A` for a
combination `A` built from `v`, the element `x⋆ x` of a finite-dimensional level is bounded by
a scalar, and `A A⋆` is `v` with nested cups and caps in the middle, which is bounded by
`δ ^ i` times the square of the norm of `v`.

## Main results

* `PlanarAlgebraB.GJS.null_loops`: nested loops may be removed at the price of powers of `δ`.
* `PlanarAlgebraB.GJS.exists_bound_tauL_mul`: a self-adjoint combination of tangles is bounded
  with respect to the trace.
* `PlanarAlgebraB.GJS.tauL_mul_cupsDown_le`: joining `i` pairs of points by cups multiplies the
  trace of `a a⋆` by at most `δ ^ i`.
* `PlanarAlgebraB.GJS.exists_bound_lmulTerm`, `PlanarAlgebraB.GJS.exists_bound_lmul`: the terms
  of the left multiplication by a box, and the left multiplication itself, are bounded.
-/

open scoped ComplexConjugate ComplexOrder

namespace PlanarAlgebraB.GJS

universe u v

variable {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, Algebra ℂ (P k)]
  {incl : ∀ k, P k →ₐ[ℂ] P (k + 1)} {Φ : Presentation ℂ L P incl}
  [∀ k, InvolutiveStar (L k)] [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] {δ : ℝ}

/-! ### Nested loops -/

/-- Nested loops may be removed at the price of powers of the loop parameter. -/
theorem null_loops (h : Std Φ δ) {p q m i : ℕ} {u w : List (Slice L)}
    (hv : Valid false p (u ++ (capsN m i ++ cupsDown (m + i) i) ++ w) q) :
    (WordCalc.wd (u ++ (capsN m i ++ cupsDown (m + i) i) ++ w) -
      (δ : ℂ) ^ i • WordCalc.wd (u ++ w) : V L) ∈ Null Φ p q := by
  induction i with
  | zero =>
    have e : u ++ ((capsN m 0 : List (Slice L)) ++ cupsDown (m + 0) 0) ++ w = u ++ w := by
      simp [capsN, cupsDown]
    rw [e, pow_zero, one_smul, sub_self]
    exact zero_mem _
  | succ i ih =>
    have e : u ++ ((capsN m (i + 1) : List (Slice L)) ++ cupsDown (m + (i + 1)) (i + 1)) ++ w =
        (u ++ capsN m i) ++ [Slice.cap (m + i), Slice.cup (m + i)] ++
          (cupsDown (m + i) i ++ w) := by
      have e₁ : (capsN m (i + 1) : List (Slice L)) = capsN m i ++ [Slice.cap (m + i)] := by
        rw [capsN, capsN, List.range_succ, List.map_append]
        rfl
      have e₂ : (cupsDown (m + i + 1) (i + 1) : List (Slice L)) =
          Slice.cup (m + i) :: cupsDown (m + i) i := by
        rw [cupsDown, cupsDown, List.range_succ_eq_map, List.map_cons, List.map_map]
        refine congrArg₂ _ rfl (List.map_congr_left fun j _ => ?_)
        change Slice.cup (m + i + 1 - 1 - (j + 1)) = Slice.cup (m + i - 1 - j)
        congr 1
        omega
      rw [e₁, ← Nat.add_assoc, e₂]
      simp
    rw [e] at hv ⊢
    have hv' : Valid false p ((u ++ capsN m i) ++ [] ++ (cupsDown (m + i) i ++ w)) q := by
      refine hv.context fun c c' hl => ?_
      obtain ⟨-, -, h₃⟩ := hl
      have h₃' : c - 0 + 2 - 2 + 0 = c' := h₃
      change c = c'
      omega
    have e' : (u ++ capsN m i) ++ ([] : List (Slice L)) ++ (cupsDown (m + i) i ++ w) =
        u ++ (capsN m i ++ cupsDown (m + i) i) ++ w := by
      simp
    have e'' : (u ++ capsN m i) ++ (cupsDown (m + i) i ++ w) =
        u ++ (capsN m i ++ cupsDown (m + i) i) ++ w := by
      simp
    rw [e'] at hv'
    have h₁ := null_loop h hv
    have h₂ := ih hv'
    rw [e''] at h₁
    have h₃ := add_mem h₁ (Submodule.smul_mem _ (δ : ℂ) h₂)
    have e₃ : (WordCalc.wd ((u ++ capsN m i) ++ [Slice.cap (m + i), Slice.cup (m + i)] ++
          (cupsDown (m + i) i ++ w)) -
          (δ : ℂ) • WordCalc.wd (u ++ (capsN m i ++ cupsDown (m + i) i) ++ w) +
        (δ : ℂ) • (WordCalc.wd (u ++ (capsN m i ++ cupsDown (m + i) i) ++ w) -
          (δ : ℂ) ^ i • WordCalc.wd (u ++ w)) : V L) =
        WordCalc.wd ((u ++ capsN m i) ++ [Slice.cap (m + i), Slice.cup (m + i)] ++
          (cupsDown (m + i) i ++ w)) - (δ : ℂ) ^ (i + 1) • WordCalc.wd (u ++ w) := by
      rw [smul_sub, smul_smul, pow_succ']
      abel
    rw [e₃] at h₃
    exact h₃

/-! ### Positivity of the trace on a level -/

omit [∀ k, InvolutiveStar (L k)] in
/-- A typed combination is typed for equal numbers of points. -/
theorem mem_hom_of_eq_of_eq {p q p' q' : ℕ} (hp : p = p') (hq : q = q') {a : V L}
    (ha : a ∈ Hom p q) : a ∈ Hom p' q' := by
  subst hp hq
  exact ha

/-- The trace is cyclic on the combinations of tangles on `q` strings. -/
theorem tauL_mul_comm_of_mem_hom_self (h : Std Φ δ) {q : ℕ} {a b : V L} (ha : a ∈ Hom q q)
    (hb : b ∈ Hom q q) : tauL Φ (a * b) = tauL Φ (b * a) :=
  mul_left_cancel₀ (pow_ne_zero q (Complex.ofReal_ne_zero.2 h.pos.ne')) (tauL_mul_comm h ha hb)

/-- The trace of `c⋆ c A A⋆` is not negative. -/
theorem tauL_star_mul_self_mul_nonneg (h : Std Φ δ) {q r : ℕ} {c A : V L} (hc : c ∈ Hom q q)
    (hA : A ∈ Hom q r) : 0 ≤ tauL Φ (starL c * c * (A * starL A)) := by
  have h₁ : tauL Φ (starL c * (c * (A * starL A))) = tauL Φ (c * (A * starL A) * starL c) :=
    tauL_mul_comm_of_mem_hom_self h (starL_mem_hom hc)
      (mul_mem_hom hc (mul_mem_hom hA (starL_mem_hom hA)))
  have h₂ : c * (A * starL A) * starL c = c * A * starL (c * A) := by
    rw [starL_mul]
    simp only [mul_assoc]
  rw [mul_assoc, h₁, h₂]
  exact tauL_mul_starL_nonneg h (mul_mem_hom hc hA)

/-- A self-adjoint combination `Y` of tangles on `q₀` strings is bounded: the trace of
`Y A A⋆` is at most a constant times the trace of `A A⋆`, for every typed combination `A` that
starts from `q₀` or more strings. -/
theorem exists_bound_tauL_mul (h : Std Φ δ) {q₀ : ℕ} {Y : V L} (hY : Y ∈ Hom q₀ q₀)
    (hYs : starL Y = Y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t r : ℕ) (A : V L), A ∈ Hom (q₀ + t) r →
      (tauL Φ (Y * (A * starL A))).re ≤ C * (tauL Φ (A * starL A)).re := by
  obtain ⟨C', c, hC', hc, hev⟩ := exists_bound_hom h hY
  refine ⟨(1 + C') / 2, by positivity, fun t r A hA => ?_⟩
  have hZm : (C' : ℂ) • (1 : V L) - starL Y * Y - starL c * c ∈ Hom q₀ q₀ :=
    sub_mem (sub_mem (Submodule.smul_mem _ _ (one_mem_hom q₀))
      (mul_mem_hom (starL_mem_hom hY) hY)) (mul_mem_hom (starL_mem_hom hc) hc)
  have hZt : ∀ t : ℕ,
      evL Φ (q₀ + t) ((C' : ℂ) • (1 : V L) - starL Y * Y - starL c * c) = 0 := by
    intro t
    induction t with
    | zero => rw [Nat.add_zero, map_sub, hev, sub_self]
    | succ t ih =>
      have e : q₀ + (t + 1) = q₀ + t + 1 := rfl
      rw [e, evL_succ Φ (hom_le_add q₀ q₀ t hZm), ih, map_zero]
  have hZn := null_of_evL_eq_zero h (hom_le_add q₀ q₀ t hZm) (hZt t)
  have hB : A * starL A ∈ Hom (q₀ + t) (q₀ + t) := mul_mem_hom hA (starL_mem_hom hA)
  have hYt : Y ∈ Hom (q₀ + t) (q₀ + t) := hom_le_add q₀ q₀ t hY
  have h₁ : tauL Φ (((C' : ℂ) • (1 : V L) - starL Y * Y - starL c * c) * (A * starL A)) = 0 :=
    hZn.2 _ hB
  have h₂ : 0 ≤ tauL Φ (starL (1 - Y) * (1 - Y) * (A * starL A)) :=
    tauL_star_mul_self_mul_nonneg h (sub_mem (one_mem_hom _) hYt) hA
  have h₃ : 0 ≤ tauL Φ (starL c * c * (A * starL A)) :=
    tauL_star_mul_self_mul_nonneg h (hom_le_add q₀ q₀ t hc) hA
  have hid : ((1 + C' : ℝ) : ℂ) • (A * starL A) - (Y * (A * starL A) + Y * (A * starL A)) =
      starL (1 - Y) * (1 - Y) * (A * starL A) + starL c * c * (A * starL A) +
        ((C' : ℂ) • (1 : V L) - starL Y * Y - starL c * c) * (A * starL A) := by
    rw [starL_sub, starL_one, hYs]
    simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_assoc,
      Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul]
    abel
  have h₄ := congrArg (tauL Φ) hid
  rw [map_sub, map_smul, map_add, map_add, map_add, h₁, add_zero, smul_eq_mul] at h₄
  have h₅ : 0 ≤ ((1 + C' : ℝ) : ℂ) * tauL Φ (A * starL A) -
      (tauL Φ (Y * (A * starL A)) + tauL Φ (Y * (A * starL A))) := by
    rw [h₄]
    exact add_nonneg h₂ h₃
  have h₆ := (Complex.nonneg_iff.1 h₅).1
  rw [Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul] at h₆
  linarith

/-! ### Joining points by cups -/

omit [∀ k, InvolutiveStar (L k)] in
/-- A list of slices between equal numbers of points. -/
theorem valid_of_eq_of_eq {s : Bool} {a b a' b' : ℕ} {w : List (Slice L)} (h : Valid s a w b)
    (ha : a = a') (hb : b = b') : Valid s a' w b' := by
  subst ha hb
  exact h

/-- The cups that join the points on either side of a place, above their reflection, are
bounded by a power of the loop parameter: joining `i` pairs of points of a typed combination
multiplies the trace of `a a⋆` by at most `δ ^ i`. -/
theorem tauL_mul_cupsDown_le (h : Std Φ δ) {d i q s : ℕ} (hi : i ≤ d) (hs : d + i ≤ s)
    {a : V L} (ha : a ∈ Hom q s) :
    (tauL Φ (a * WordCalc.wd (cupsDown d i) * starL (a * WordCalc.wd (cupsDown d i)))).re ≤
      δ ^ i * (tauL Φ (a * starL a)).re := by
  have hCu : (WordCalc.wd (cupsDown d i) : V L) ∈ Hom s (s - 2 * i) :=
    wd_mem_hom (valid_cupsDown false hi hs)
  have hCu' := starL_mem_hom hCu
  have hcap : Valid (L := L) false (s - 2 * i) (capsN (d - i) i) s :=
    valid_of_eq_of_eq (valid_capsN false (d - i) i (s - d - i)) (by omega) (by omega)
  -- the nested loops
  have hN : starL (WordCalc.wd (cupsDown d i) : V L) * WordCalc.wd (cupsDown d i) -
      ((δ ^ i : ℝ) : ℂ) • (1 : V L) ∈ Null Φ (s - 2 * i) (s - 2 * i) := by
    have hv : Valid (L := L) false (s - 2 * i)
        ([] ++ (capsN (d - i) i ++ cupsDown (d - i + i) i) ++ []) (s - 2 * i) := by
      rw [Nat.sub_add_cancel hi, List.nil_append, List.append_nil]
      exact hcap.append (valid_cupsDown false hi hs)
    have h₁ := null_loops h hv
    rw [Nat.sub_add_cancel hi, List.nil_append, List.append_nil, List.nil_append,
      WordCalc.wd_append, WordCalc.wd_nil, ← Complex.ofReal_pow] at h₁
    rw [starL_wd, starWord_cupsDown hi]
    exact h₁
  -- the self-adjoint combination `δ ^ i - Q`
  have hD : ((δ ^ i : ℝ) : ℂ) • (1 : V L) -
      WordCalc.wd (cupsDown d i) * starL (WordCalc.wd (cupsDown d i)) ∈ Hom s s :=
    sub_mem (Submodule.smul_mem _ _ (one_mem_hom s)) (mul_mem_hom hCu hCu')
  have hDs : starL (((δ ^ i : ℝ) : ℂ) • (1 : V L) -
      WordCalc.wd (cupsDown d i) * starL (WordCalc.wd (cupsDown d i))) =
      ((δ ^ i : ℝ) : ℂ) • (1 : V L) -
        WordCalc.wd (cupsDown d i) * starL (WordCalc.wd (cupsDown d i)) := by
    rw [starL_sub, starL_smul, starL_one, starL_mul, starL_starL, Complex.conj_ofReal]
  have haC : a * WordCalc.wd (cupsDown d i) ∈ Hom q (s - 2 * i) := mul_mem_hom ha hCu
  have h₁ := tauL_mul_starL_nonneg h (mul_mem_hom ha hD)
  have hN₁ := Null.mul_right h (Null.mul_left h haC hN) (starL_mem_hom haC)
  have h₂ : tauL Φ (a * WordCalc.wd (cupsDown d i) *
      (starL (WordCalc.wd (cupsDown d i) : V L) * WordCalc.wd (cupsDown d i) -
        ((δ ^ i : ℝ) : ℂ) • (1 : V L)) * starL (a * WordCalc.wd (cupsDown d i))) = 0 := by
    have := hN₁.2 1 (one_mem_hom q)
    rwa [mul_one] at this
  have hid : a * (((δ ^ i : ℝ) : ℂ) • (1 : V L) -
        WordCalc.wd (cupsDown d i) * starL (WordCalc.wd (cupsDown d i))) *
      starL (a * (((δ ^ i : ℝ) : ℂ) • (1 : V L) -
        WordCalc.wd (cupsDown d i) * starL (WordCalc.wd (cupsDown d i)))) =
      ((δ ^ i : ℝ) : ℂ) • (((δ ^ i : ℝ) : ℂ) • (a * starL a) -
        a * WordCalc.wd (cupsDown d i) * starL (a * WordCalc.wd (cupsDown d i))) +
      a * WordCalc.wd (cupsDown d i) *
        (starL (WordCalc.wd (cupsDown d i) : V L) * WordCalc.wd (cupsDown d i) -
          ((δ ^ i : ℝ) : ℂ) • (1 : V L)) * starL (a * WordCalc.wd (cupsDown d i)) := by
    rw [starL_mul a, hDs, starL_mul a]
    simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, mul_assoc,
      smul_sub, smul_smul]
    abel
  rw [hid, map_add, h₂, add_zero, map_smul, map_sub, map_smul, smul_eq_mul, smul_eq_mul] at h₁
  have h₃ := (Complex.nonneg_iff.1 h₁).1
  rw [Complex.re_ofReal_mul, Complex.sub_re, Complex.re_ofReal_mul] at h₃
  have h₄ := (mul_nonneg_iff_of_pos_left (pow_pos h.pos i)).1 h₃
  linarith

/-! ### The terms of the left multiplication on typed combinations -/

omit [∀ k, InvolutiveStar (L k)] in
/-- The cut keeps the typed combinations of boxes with enough top points. -/
theorem cut_eq_self_of_mem_hom {K d i : ℕ} (hid : i ≤ d) {v : V L} (hv : v ∈ Hom K (d + K)) :
    cut i v = v := by
  have h : Set.EqOn (cut (L := L) i) (LinearMap.id : V L →ₗ[ℂ] V L)
      (Hom (L := L) K (d + K) : Set (V L)) := by
    refine LinearMap.eqOn_span ?_
    rintro _ ⟨w, hw, rfl⟩
    have hd : deg w = d := by rw [deg_of_valid hw, Nat.add_sub_cancel]
    rw [cut_wd, if_pos ⟨⟨K, isAt_of_valid hw (Nat.le_add_left K d)⟩, hd ▸ hid⟩,
      LinearMap.id_apply]
  exact h hv

omit [∀ k, InvolutiveStar (L k)] in
/-- The cut kills the typed combinations of boxes with too few top points. -/
theorem cut_eq_zero_of_mem_hom {K d i : ℕ} (hid : d < i) {v : V L} (hv : v ∈ Hom K (d + K)) :
    cut i v = 0 := by
  have h : Set.EqOn (cut (L := L) i) (0 : V L →ₗ[ℂ] V L)
      (Hom (L := L) K (d + K) : Set (V L)) := by
    refine LinearMap.eqOn_span ?_
    rintro _ ⟨w, hw, rfl⟩
    have hd : deg w = d := by rw [deg_of_valid hw, Nat.add_sub_cancel]
    rw [cut_wd, if_neg fun h' => absurd (hd ▸ h'.2) (Nat.not_le.2 hid), LinearMap.zero_apply]
  exact h hv

omit [∀ k, InvolutiveStar (L k)] in
/-- The terms of the left multiplication only see the boxes of a formal combination. -/
theorem lmulTerm_cut_zero (i : ℕ) (x : List (Slice L)) (v : V L) :
    lmulTerm i x (cut 0 v) = lmulTerm i x v := by
  have h : (cut (L := L) i).comp (cut 0) = cut i := by
    refine WordCalc.ext_wd fun w => ?_
    rw [LinearMap.comp_apply, cut_wd 0]
    by_cases hw : IsGJS w
    · rw [if_pos ⟨hw, Nat.zero_le _⟩]
    · rw [if_neg fun h' => hw h'.1, map_zero, cut_wd, if_neg fun h' => hw h'.1]
  have h' : cut i (cut 0 v) = cut i v := LinearMap.congr_fun h v
  simp only [lmulTerm, LinearMap.comp_apply, h']

omit [∀ k, InvolutiveStar (L k)] in
/-- The term of the left multiplication on a typed combination of boxes with enough top
points. -/
theorem lmulTerm_of_mem_hom {K d i : ℕ} (hid : i ≤ d) (x : List (Slice L)) {v : V L}
    (hv : v ∈ Hom K (d + K)) :
    lmulTerm i x v =
      WordCalc.wd x * (shiftL (deg x) v * WordCalc.wd (cupsDown (deg x) i)) := by
  simp only [lmulTerm, LinearMap.comp_apply, cut_eq_self_of_mem_hom hid hv, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply]

omit [∀ k, InvolutiveStar (L k)] in
/-- The term of the left multiplication kills the typed combinations of boxes with too few
top points. -/
theorem lmulTerm_of_mem_hom_of_lt {K d i : ℕ} (hid : d < i) (x : List (Slice L)) {v : V L}
    (hv : v ∈ Hom K (d + K)) : lmulTerm i x v = 0 := by
  simp only [lmulTerm, LinearMap.comp_apply, cut_eq_zero_of_mem_hom hid hv, map_zero]

omit [∀ k, InvolutiveStar (L k)] in
/-- The term of the left multiplication by a box of level `K` maps typed combinations of boxes
of level `K` to typed combinations of boxes of level `K`. -/
theorem lmulTerm_mem_hom {K d i : ℕ} {x : List (Slice L)} (hx : IsAt K x) (hi : i ≤ deg x)
    (hid : i ≤ d) {v : V L} (hv : v ∈ Hom K (d + K)) :
    lmulTerm i x v ∈ Hom K (deg x + d - 2 * i + K) := by
  rw [lmulTerm_of_mem_hom hid x hv]
  have h₁ : (WordCalc.wd x : V L) ∈ Hom K (deg x + K) := wd_mem_hom hx
  have h₂ : shiftL (deg x) v ∈ Hom (deg x + K) (deg x + (d + K)) :=
    shiftL_mem_hom (IsGJS.even_deg ⟨K, hx⟩) hv
  have h₃ : (WordCalc.wd (cupsDown (deg x) i) : V L) ∈
      Hom (deg x + (d + K)) (deg x + (d + K) - 2 * i) :=
    wd_mem_hom (valid_cupsDown false hi (by omega))
  exact mem_hom_of_eq_of_eq rfl (by omega) (mul_mem_hom h₁ (mul_mem_hom h₂ h₃))

/-- **The terms of the left multiplication are bounded on typed combinations.**  For a box `x`
of level `K₀` there is a constant which bounds the square of the norm of `x ⋆ᵢ v` by the square
of the norm of `v`, for all typed combinations `v` of boxes of a level `K₀ + t`. -/
theorem exists_bound_lmulTerm_of_mem_hom (h : Std Φ δ) {K₀ : ℕ} {x : List (Slice L)}
    (hx : IsAt K₀ x) {i : ℕ} (hi : i ≤ deg x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t d : ℕ) (v : V L), v ∈ Hom (K₀ + t) (d + (K₀ + t)) →
      (gram Φ (lmulTerm i x v) (lmulTerm i x v)).re ≤ C * (gram Φ v v).re := by
  have hX : (WordCalc.wd x : V L) ∈ Hom K₀ (deg x + K₀) := wd_mem_hom hx
  have hY : starL (WordCalc.wd x : V L) * WordCalc.wd x ∈ Hom (deg x + K₀) (deg x + K₀) :=
    mul_mem_hom (starL_mem_hom hX) hX
  have hYs : starL (starL (WordCalc.wd x : V L) * WordCalc.wd x) =
      starL (WordCalc.wd x) * WordCalc.wd x := by
    rw [starL_mul, starL_starL]
  obtain ⟨C₁, hC₁, hb⟩ := exists_bound_tauL_mul h hY hYs
  have hδ : ∀ n : ℕ, 0 ≤ δ ^ n := fun n => pow_nonneg h.pos.le n
  refine ⟨δ ^ deg x * C₁ * δ ^ i, mul_nonneg (mul_nonneg (hδ _) hC₁) (hδ _), fun t d v hv => ?_⟩
  have hvv : 0 ≤ (gram Φ v v).re := (Complex.nonneg_iff.1 (gram_self_nonneg h v)).1
  rcases Nat.lt_or_ge d i with hid | hid
  · -- too few top points: the term vanishes
    rw [lmulTerm_of_mem_hom_of_lt hid x hv]
    have h0 : gram Φ (0 : V L) 0 = 0 := by
      have := gram_smul_left (Φ := Φ) 0 (0 : V L) 0
      rwa [zero_smul, map_zero, zero_mul] at this
    rw [h0, Complex.zero_re]
    exact mul_nonneg (mul_nonneg (mul_nonneg (hδ _) hC₁) (hδ _)) hvv
  · have hev : Even (deg x) := IsGJS.even_deg ⟨K₀, hx⟩
    have hXt : (WordCalc.wd x : V L) ∈ Hom (K₀ + t) (deg x + (K₀ + t)) :=
      mem_hom_of_eq_of_eq rfl (by omega) (hom_le_add _ _ t hX)
    have hV : shiftL (deg x) v ∈ Hom (deg x + (K₀ + t)) (deg x + (d + (K₀ + t))) :=
      shiftL_mem_hom hev hv
    have hs : deg x + i ≤ deg x + (d + (K₀ + t)) := by omega
    have hCu : (WordCalc.wd (cupsDown (deg x) i) : V L) ∈
        Hom (deg x + (d + (K₀ + t))) (deg x + (d + (K₀ + t)) - 2 * i) :=
      wd_mem_hom (valid_cupsDown false hi hs)
    have hA := mul_mem_hom hV hCu
    have hXA := mul_mem_hom hXt hA
    have hAA := mul_mem_hom hA (starL_mem_hom hA)
    -- the square of the norm of the term is a trace
    have h₁ : gram Φ (lmulTerm i x v) (lmulTerm i x v) =
        ((δ ^ deg x : ℝ) : ℂ) * tauL Φ (starL (WordCalc.wd x) * WordCalc.wd x *
          (shiftL (deg x) v * WordCalc.wd (cupsDown (deg x) i) *
            starL (shiftL (deg x) v * WordCalc.wd (cupsDown (deg x) i)))) := by
      rw [lmulTerm_of_mem_hom hid x hv, gram_of_mem (by omega) hXA hXA, starL_mul]
      have h₂ := tauL_mul_comm h hXt (mul_mem_hom hAA (starL_mem_hom hXt))
      have h₃ := tauL_mul_comm_of_mem_hom_self h hAA (mem_hom_of_eq_of_eq (by omega) (by omega)
        (hom_le_add _ _ t hY) : starL (WordCalc.wd x : V L) * WordCalc.wd x ∈
          Hom (deg x + (K₀ + t)) (deg x + (K₀ + t)))
      have hne : ((δ : ℂ) ^ (K₀ + t)) ≠ 0 :=
        pow_ne_zero _ (Complex.ofReal_ne_zero.2 h.pos.ne')
      rw [Complex.ofReal_pow, ← h₃]
      have h₄ : tauL Φ (WordCalc.wd x * (shiftL (deg x) v * WordCalc.wd (cupsDown (deg x) i) *
          starL (shiftL (deg x) v * WordCalc.wd (cupsDown (deg x) i)) *
            starL (WordCalc.wd x))) =
          (δ : ℂ) ^ deg x * tauL Φ (shiftL (deg x) v * WordCalc.wd (cupsDown (deg x) i) *
            starL (shiftL (deg x) v * WordCalc.wd (cupsDown (deg x) i)) *
              starL (WordCalc.wd x) * WordCalc.wd x) := by
        refine mul_left_cancel₀ hne ?_
        rw [h₂, pow_add]
        ring
      simp only [mul_assoc] at h₄ ⊢
      exact h₄
    -- the norm of the shifted combination
    have h₅ : tauL Φ (shiftL (deg x) v * starL (shiftL (deg x) v)) = gram Φ v v := by
      rw [starL_shiftL, ← shiftL_mul, tauL_shiftL h hev (mul_mem_hom hv (starL_mem_hom hv)),
        gram_of_mem (Nat.le_add_left _ _) hv hv]
    have h₆ := hb t _ _ (mem_hom_of_eq_of_eq (by omega) rfl hA :
      shiftL (deg x) v * WordCalc.wd (cupsDown (deg x) i) ∈ Hom (deg x + K₀ + t) _)
    have h₇ := tauL_mul_cupsDown_le h hi hs hV
    rw [h₅] at h₇
    rw [h₁, Complex.re_ofReal_mul]
    calc δ ^ deg x * (tauL Φ (starL (WordCalc.wd x) * WordCalc.wd x *
            (shiftL (deg x) v * WordCalc.wd (cupsDown (deg x) i) *
              starL (shiftL (deg x) v * WordCalc.wd (cupsDown (deg x) i))))).re
        ≤ δ ^ deg x * (C₁ * (tauL Φ (shiftL (deg x) v * WordCalc.wd (cupsDown (deg x) i) *
              starL (shiftL (deg x) v * WordCalc.wd (cupsDown (deg x) i)))).re) :=
          mul_le_mul_of_nonneg_left h₆ (hδ _)
      _ ≤ δ ^ deg x * (C₁ * (δ ^ i * (gram Φ v v).re)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₇ hC₁) (hδ _)
      _ = δ ^ deg x * C₁ * δ ^ i * (gram Φ v v).re := by ring

/-! ### The bounds -/

omit [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] in
/-- Typed combinations of boxes of one level with different numbers of top points are
orthogonal. -/
theorem gram_eq_zero_of_mem_hom_of_ne {K e e' : ℕ} (hne : e ≠ e') {a b : V L}
    (ha : a ∈ Hom K (e + K)) (hb : b ∈ Hom K (e' + K)) : gram Φ a b = 0 := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨w, hw, rfl⟩ := ha
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨w', hw', rfl⟩ := hb
      refine gram_wd_eq_zero_of_deg_ne ?_
      rw [deg_of_valid hw, deg_of_valid hw', Nat.add_sub_cancel, Nat.add_sub_cancel]
      exact hne
    | zero =>
      have := gram_smul_right (Φ := Φ) 0 (WordCalc.wd w) (0 : V L)
      rwa [zero_smul, zero_mul] at this
    | add b c _ _ hb hc => rw [gram_add_right, hb, hc, add_zero]
    | smul c b _ hb => rw [gram_smul_right, hb, mul_zero]
  | zero =>
    have := gram_smul_left (Φ := Φ) 0 (0 : V L) b
    rwa [zero_smul, map_zero, zero_mul] at this
  | add a c _ _ ha hc => rw [gram_add_left, ha, hc, add_zero]
  | smul c a _ ha => rw [gram_smul_left, ha, mul_zero]

omit [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] in
/-- The images under a term of the left multiplication of typed combinations of boxes with
different numbers of top points are orthogonal: the square of the norm of their sum is the sum
of the squares of their norms. -/
theorem gram_sum_lmulTerm_self {K n i : ℕ} {x : List (Slice L)} (hx : IsAt K x)
    (hi : i ≤ deg x) {f : ℕ → V L} (hf : ∀ d, f d ∈ Hom K (d + K)) :
    gram Φ (∑ d ∈ Finset.range n, lmulTerm i x (f d))
        (∑ d ∈ Finset.range n, lmulTerm i x (f d)) =
      ∑ d ∈ Finset.range n, gram Φ (lmulTerm i x (f d)) (lmulTerm i x (f d)) := by
  have h0l : ∀ v : V L, gram Φ 0 v = 0 := by
    intro v
    have := gram_smul_left (Φ := Φ) 0 (0 : V L) v
    rwa [zero_smul, map_zero, zero_mul] at this
  have h0r : ∀ a : V L, gram Φ a 0 = 0 := by
    intro a
    have := gram_smul_right (Φ := Φ) 0 a (0 : V L)
    rwa [zero_smul, zero_mul] at this
  have hsl : ∀ (s : Finset ℕ) (g : ℕ → V L) (v : V L),
      gram Φ (∑ d ∈ s, g d) v = ∑ d ∈ s, gram Φ (g d) v := by
    intro s g v
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty, h0l]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, gram_add_left, ih]
  have hsr : ∀ (s : Finset ℕ) (g : ℕ → V L) (a : V L),
      gram Φ a (∑ d ∈ s, g d) = ∑ d ∈ s, gram Φ a (g d) := by
    intro s g a
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty, h0r]
    | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, gram_add_right, ih]
  rw [hsl]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [hsr]
  refine Finset.sum_eq_single d (fun d' _ hne => ?_) fun hd' => absurd hd hd'
  rcases Nat.lt_or_ge d i with h₁ | h₁
  · rw [lmulTerm_of_mem_hom_of_lt h₁ x (hf d), h0l]
  rcases Nat.lt_or_ge d' i with h₂ | h₂
  · rw [lmulTerm_of_mem_hom_of_lt h₂ x (hf d'), h0r]
  exact gram_eq_zero_of_mem_hom_of_ne (by omega) (lmulTerm_mem_hom hx hi h₁ (hf d))
    (lmulTerm_mem_hom hx hi h₂ (hf d'))

/-- The terms of the left multiplication by a box are bounded. -/
theorem exists_bound_lmulTerm (h : Std Φ δ) {x : List (Slice L)} (hx : IsGJS x) {i : ℕ}
    (hi : i ≤ deg x) :
    ∃ C : ℝ, ∀ v : V L, (gram Φ (lmulTerm i x v) (lmulTerm i x v)).re ≤ C * (gram Φ v v).re := by
  obtain ⟨K₀, hx₀⟩ := hx
  obtain ⟨C, -, hb⟩ := exists_bound_lmulTerm_of_mem_hom h hx₀ hi
  refine ⟨C, fun v => ?_⟩
  obtain ⟨K₁, n, f, hf, hsum⟩ := exists_cut_eq_sum v
  have hf' : ∀ d, f d ∈ Hom (K₀ + K₁) (d + (K₀ + K₁)) := fun d =>
    mem_hom_of_eq_of_eq (Nat.add_comm _ _) (by omega) (hom_le_add _ _ K₀ (hf d))
  have hxK : IsAt (K₀ + K₁) x := hx₀.mono (Nat.le_add_right _ _)
  have h₁ : lmulTerm i x v = ∑ d ∈ Finset.range n, lmulTerm i x (f d) := by
    rw [← lmulTerm_cut_zero, hsum, map_sum]
  have h₂ : gram Φ v v = ∑ d ∈ Finset.range n, gram Φ (f d) (f d) := by
    rw [← gram_cut_left v v, ← gram_cut_right (cut 0 v) v, hsum, gram_sum_sum hf' hf']
  rw [h₁, gram_sum_lmulTerm_self hxK hi hf', h₂, Complex.re_sum, Complex.re_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun d _ => hb K₁ d (f d) (hf' d)

/-- The left multiplication by a box is bounded. -/
theorem exists_bound_lmul (h : Std Φ δ) {x : List (Slice L)} (hx : IsGJS x) :
    ∃ C : ℝ, ∀ v : V L, (gram Φ (lmul x v) (lmul x v)).re ≤ C * (gram Φ v v).re := by
  -- the square of the norm of a sum is at most twice the sum of the squares of the norms
  have hpar : ∀ a b : V L, (gram Φ (a + b) (a + b)).re ≤
      2 * (gram Φ a a).re + 2 * (gram Φ b b).re := by
    intro a b
    have h₁ : gram Φ (a + b) (a + b) + gram Φ (a + (-1 : ℂ) • b) (a + (-1 : ℂ) • b) =
        gram Φ a a + gram Φ a a + (gram Φ b b + gram Φ b b) := by
      simp only [gram_add_left, gram_add_right, gram_smul_left, gram_smul_right, map_neg,
        map_one]
      ring
    have h₂ := (Complex.nonneg_iff.1 (gram_self_nonneg h (a + (-1 : ℂ) • b))).1
    have h₃ := congrArg Complex.re h₁
    rw [Complex.add_re, Complex.add_re, Complex.add_re, Complex.add_re] at h₃
    linarith
  have hsum : ∀ m : ℕ, m ≤ deg x + 1 → ∃ C : ℝ, ∀ v : V L,
      (gram Φ (∑ i ∈ Finset.range m, lmulTerm i x v)
        (∑ i ∈ Finset.range m, lmulTerm i x v)).re ≤ C * (gram Φ v v).re := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨0, fun v => ?_⟩
      have h0 : gram Φ (0 : V L) 0 = 0 := by
        have := gram_smul_left (Φ := Φ) 0 (0 : V L) 0
        rwa [zero_smul, map_zero, zero_mul] at this
      rw [Finset.range_zero, Finset.sum_empty, h0, Complex.zero_re, zero_mul]
    | succ m ih =>
      intro hm
      obtain ⟨C₁, hC₁⟩ := ih (by omega)
      obtain ⟨C₂, hC₂⟩ := exists_bound_lmulTerm h hx (i := m) (by omega)
      refine ⟨2 * C₁ + 2 * C₂, fun v => ?_⟩
      rw [Finset.sum_range_succ]
      have h₁ := hpar (∑ i ∈ Finset.range m, lmulTerm i x v) (lmulTerm m x v)
      have h₂ := hC₁ v
      have h₃ := hC₂ v
      linarith
  obtain ⟨C, hC⟩ := hsum (deg x + 1) le_rfl
  refine ⟨C, fun v => ?_⟩
  have e : lmul x v = ∑ i ∈ Finset.range (deg x + 1), lmulTerm i x v := by
    rw [lmul, LinearMap.sum_apply]
  rw [e]
  exact hC v

end PlanarAlgebraB.GJS
