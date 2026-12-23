/-
Vectors that commute with the cup and the double cup are vectors of tangles.
-/
import Canon.Lemmas.GJS.CentralOps

/-!
# Vectors that commute with the cup and the double cup

A vector of the closed span of the rows of cups followed by tangles on `k` strings that is
central for the double cup `[cap 0, cap 1]` is the vector of a combination of tangles on `k`
strings, when the loop parameter is greater than `1`: the commutator of the double cup with a
row of `a` cups is the sum of two differences `dcupDiff a` and `dcupDiff (a - 1)`, whose norms
are computed by counting loops.  Together with the result on the cup this identifies the
vectors of level `k` that are central for level `0`.

## Main definitions

* `PlanarAlgebraB.GJS.dcupDiff`: the difference of a double cup on the left and on the right of
  a row of cups, followed by a combination of tangles.

## Main results

* `PlanarAlgebraB.GJS.IsRep.exists_eq_vec_of_central`: the central vectors.
-/

open scoped ComplexConjugate ComplexOrder InnerProductSpace

namespace PlanarAlgebraB.GJS

universe u v

variable {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, Algebra ℂ (P k)]
  {incl : ∀ k, P k →ₐ[ℂ] P (k + 1)} {Φ : Presentation ℂ L P incl}
  [∀ k, InvolutiveStar (L k)] [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] {δ : ℝ}
  {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {vec : V L →ₗ[ℂ] K} {π : List (Slice L) → K →L[ℂ] K}

/-- The difference of a double cup on the left and a double cup on the right of a row of `b`
cups, followed by a combination of tangles. -/
noncomputable def dcupDiff (b : ℕ) (c : V L) : V L :=
  WordCalc.wd (dcupL b) * shiftL (2 * b + 4) c - WordCalc.wd (dcupR b) * shiftL (2 * b + 4) c

omit [∀ k, InvolutiveStar (L k)] in
/-- A linear map that sends the lists of slices from `p` points to `q` points into a submodule
sends every typed combination from `p` points to `q` points into it. -/
theorem map_mem_of_wd_mem {M : Type*} [AddCommMonoid M] [Module ℂ M] (f : V L →ₗ[ℂ] M)
    (N : Submodule ℂ M) {p q : ℕ}
    (hf : ∀ w : List (Slice L), Valid false p w q → f (WordCalc.wd w) ∈ N) {a : V L}
    (ha : a ∈ Hom p q) : f a ∈ N := by
  have h : Hom (L := L) p q ≤ N.comap f := by
    unfold Hom
    rw [Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    exact hf w hw
  exact h ha

omit [∀ k, InvolutiveStar (L k)] in
/-- Two linear maps that agree on the lists of slices from `p` points to `q` points agree on
every typed combination from `p` points to `q` points. -/
theorem eq_of_eq_on_wd {M : Type*} [AddCommGroup M] [Module ℂ M] (f g : V L →ₗ[ℂ] M) {p q : ℕ}
    (hfg : ∀ w : List (Slice L), Valid false p w q → f (WordCalc.wd w) = g (WordCalc.wd w))
    {a : V L} (ha : a ∈ Hom p q) : f a = g a := by
  have key := map_mem_of_wd_mem (f - g) ⊥ (fun w hw => ?_) ha
  · exact sub_eq_zero.1 ((Submodule.mem_bot ℂ).1 key)
  · rw [Submodule.mem_bot, LinearMap.sub_apply, hfg w hw, sub_self]

omit [∀ k, InvolutiveStar (L k)] in
/-- The number of points of a list of slices from no point is even. -/
theorem even_of_valid_zero {m : ℕ} {A : List (Slice L)} (hA : Valid false 0 A m) : Even m := by
  have h := even_deg A
  rwa [deg_of_valid hA, Nat.sub_zero] at h

omit [∀ k, InvolutiveStar (L k)] in
/-- A list of slices from no point to `m` points is a list of slices from `k` points to `m + k`
points. -/
theorem valid_add_of_valid_zero {m : ℕ} {A : List (Slice L)} (hA : Valid false 0 A m) (k : ℕ) :
    Valid false k A (m + k) := by
  have h := hA.add_right k
  rwa [Nat.zero_add] at h

omit [∀ k, InvolutiveStar (L k)] in
/-- The difference of the two double cups is a combination of boxes of level `k` with
`2 b + 4` top points. -/
theorem dcupDiff_mem_hom {k : ℕ} (b : ℕ) {c : V L} (hc : c ∈ Hom k k) :
    dcupDiff b c ∈ Hom k (2 * b + 4 + k) := by
  have hs : shiftL (2 * b + 4) c ∈ Hom (2 * b + 4 + k) (2 * b + 4 + k) :=
    shiftL_mem_hom ⟨b + 2, by omega⟩ hc
  exact Submodule.sub_mem _ (mul_mem_hom (wd_mem_hom (valid_dcupL false b k)) hs)
    (mul_mem_hom (wd_mem_hom (valid_dcupR false b k)) hs)

omit [∀ k, InvolutiveStar (L k)] in
/-- Without cups the two double cups agree. -/
theorem dcupDiff_zero (c : V L) : dcupDiff 0 c = 0 :=
  sub_self _

omit [∀ k, InvolutiveStar (L k)] in
/-- No cups in front of a combination: the combination itself. -/
theorem rowBox_zero (c : V L) : rowBox 0 c = c := by
  show (1 : V L) * shiftL (2 * 0) c = c
  rw [one_mul, Nat.mul_zero, shiftL_zero]

omit [∀ k, InvolutiveStar (L k)] in
/-- The difference of the two double cups is additive in the combination of tangles. -/
theorem dcupDiff_add (b : ℕ) (c c' : V L) :
    dcupDiff b (c + c') = dcupDiff b c + dcupDiff b c' := by
  rw [dcupDiff, dcupDiff, dcupDiff, map_add, mul_add, mul_add]
  abel

/-- A list of slices from no point and a combination of tangles on its right may exchange
heights, up to a negligible combination. -/
theorem wd_mul_shiftL_sub_mem_null (h : Std Φ δ) {k m : ℕ} {B : List (Slice L)}
    (hB : Valid false 0 B m) {T : V L} (hT : T ∈ Hom k k) :
    (WordCalc.wd B * shiftL m T - T * WordCalc.wd B : V L) ∈ Null Φ k (m + k) := by
  have key := map_mem_of_wd_mem
    ((LinearMap.mulLeft ℂ (WordCalc.wd B : V L)).comp (shiftL m) -
      LinearMap.mulRight ℂ (WordCalc.wd B : V L)) (Null Φ k (m + k)) (fun w hw => ?_) hT
  · exact key
  · rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, shiftL_wd, ← WordCalc.wd_append, ← WordCalc.wd_append]
    have hv : Valid false k (B ++ w.map (Slice.shift m)) (m + k) :=
      (valid_add_of_valid_zero hB k).append (valid_shift_even (even_of_valid_zero hB) hw)
    have hi := IsotopicB.block_up_list B hB w [] []
      (by rwa [List.nil_append, List.append_nil] : Valid false k
        ([] ++ (B ++ w.map (Slice.shift m)) ++ []) (m + k))
    rw [List.nil_append, List.append_nil, List.nil_append, List.append_nil, map_shift_zero] at hi
    exact null_of_isotopic h hi hv

/-- A closed network is its trace times the empty list, up to a negligible combination on any
number of strings. -/
theorem wd_sub_tau_smul_one_mem_null (h : Std Φ δ) {N : List (Slice L)}
    (hN : Valid false 0 N 0) (k : ℕ) :
    (WordCalc.wd N - tau Φ N • (1 : V L) : V L) ∈ Null Φ k k := by
  have hfin : Module.finrank ℂ (P 0) = 1 := h.cstar.1.1
  have h1 : (1 : P 0) ≠ 0 := by
    intro h0
    have hs : Subsingleton (P 0) := subsingleton_of_zero_eq_one h0.symm
    rw [Module.finrank_zero_of_subsingleton] at hfin
    exact zero_ne_one hfin
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (1 : P 0) h1).1 hfin (ev Φ 0 N)
  have hz : (WordCalc.wd N - c • (1 : V L) : V L) ∈ Hom 0 0 :=
    Submodule.sub_mem _ (wd_mem_hom hN) (Submodule.smul_mem _ _ (one_mem_hom 0))
  have h0 : evL Φ 0 (WordCalc.wd N - c • (1 : V L)) = 0 := by
    rw [map_sub, map_smul, evL_wd, ← WordCalc.wd_nil, evL_wd, ev_nil, hc, sub_self]
  have hnull := null_of_evL_eq_zero h hz h0
  have hc' : tau Φ N = c := by
    have h2 := hnull.2 1 (one_mem_hom 0)
    rwa [mul_one, map_sub, map_smul, tauL_wd, tauL_one h, smul_eq_mul, mul_one,
      sub_eq_zero] at h2
  rw [hc']
  have h3 := Null.add h hnull k
  rwa [Nat.zero_add] at h3

/-- The trace of a combination of tangles above a closed network is the trace of the network
times the trace of the combination. -/
theorem tauL_mul_wd_closed (h : Std Φ δ) {N : List (Slice L)} (hN : Valid false 0 N 0) {k : ℕ}
    {b : V L} (hb : b ∈ Hom k k) : tauL Φ (b * WordCalc.wd N) = tau Φ N * tauL Φ b := by
  have h1 := (wd_sub_tau_smul_one_mem_null h hN k).2 b hb
  rw [sub_mul, smul_mul_assoc, one_mul, map_sub, map_smul, sub_eq_zero, smul_eq_mul] at h1
  have hNk : Valid false k N k := by
    have h3 := hN.add_right k
    rwa [Nat.zero_add] at h3
  have h2 := tauL_mul_comm h hb (wd_mem_hom hNk)
  rw [← h1]
  exact mul_left_cancel₀ (pow_ne_zero k (Complex.ofReal_ne_zero.2 h.pos.ne')) h2

/-- The inner product of two boxes of level `0` followed by combinations of tangles is the
trace of the closed network of the two boxes times the inner product of the combinations. -/
theorem gram_tens (h : Std Φ δ) {k m : ℕ} {A B : List (Slice L)} (hA : Valid false 0 A m)
    (hB : Valid false 0 B m) {c c' : V L} (hc : c ∈ Hom k k) (hc' : c' ∈ Hom k k) :
    gram Φ (WordCalc.wd A * shiftL m c) (WordCalc.wd B * shiftL m c') =
      tau Φ (B ++ starWord A) * gram Φ c c' := by
  have hm : Even m := even_of_valid_zero hA
  have hAk : Valid false k A (m + k) := valid_add_of_valid_zero hA k
  have hBk : Valid false k B (m + k) := valid_add_of_valid_zero hB k
  have hu : WordCalc.wd A * shiftL m c ∈ Hom k (m + k) :=
    mul_mem_hom (wd_mem_hom hAk) (shiftL_mem_hom hm hc)
  have hv : WordCalc.wd B * shiftL m c' ∈ Hom k (m + k) :=
    mul_mem_hom (wd_mem_hom hBk) (shiftL_mem_hom hm hc')
  have hT : c' * starL c ∈ Hom k k := mul_mem_hom hc' (starL_mem_hom hc)
  have e : WordCalc.wd B * shiftL m c' * (shiftL m (starL c) * WordCalc.wd (starWord A)) =
      (WordCalc.wd B * shiftL m (c' * starL c) - c' * starL c * WordCalc.wd B) *
          WordCalc.wd (starWord A) + c' * starL c * WordCalc.wd (B ++ starWord A) := by
    rw [shiftL_mul, WordCalc.wd_append]
    noncomm_ring
  rw [gram_of_mem (Nat.le_add_left k m) hu hv, gram_of_mem (Nat.le_refl k) hc hc', starL_mul,
    starL_wd, starL_shiftL, e, map_add,
    (wd_mul_shiftL_sub_mem_null h hB hT).2 _ (wd_mem_hom hAk.star), zero_add,
    tauL_mul_wd_closed h (hB.append hA.star) hT]

/-- The trace of the empty list is `1`. -/
theorem tau_nil (h : Std Φ δ) : tau Φ ([] : List (Slice L)) = 1 := by
  have h1 := tauL_one (Φ := Φ) h
  rwa [← WordCalc.wd_nil, tauL_wd] at h1

/-- A closed loop may be removed from a tangle: the trace is multiplied by the loop
parameter. -/
theorem tau_loop (h : Std Φ δ) {p i : ℕ} {u w : List (Slice L)}
    (hv : Valid false p (u ++ [Slice.cap i, Slice.cup i] ++ w) p) :
    tau Φ (u ++ [Slice.cap i, Slice.cup i] ++ w) = (δ : ℂ) * tau Φ (u ++ w) := by
  have h1 := (null_loop h hv).2 1 (one_mem_hom p)
  rwa [mul_one, map_sub, map_smul, tauL_wd, tauL_wd, sub_eq_zero, smul_eq_mul] at h1

/-- A zigzag may be removed from a tangle without changing the trace. -/
theorem tau_snake (h : Std Φ δ) {p : ℕ} {u l w : List (Slice L)} (hl : Snake l)
    (hv : Valid false p (u ++ l ++ w) p) : tau Φ (u ++ l ++ w) = tau Φ (u ++ w) :=
  tau_isotopic h (IsotopicB.of_snake hl hv) hv

omit [∀ k, InvolutiveStar (L k)] in
/-- A double cup on the left of a row of cups, one by one. -/
theorem dcupL_succ (b : ℕ) :
    (dcupL (b + 1) : List (Slice L)) = dcupL b ++ [Slice.cap (2 * b + 4)] := by
  rw [dcupL, cupPow_succ_right, List.map_append, ← List.append_assoc]
  show dcupL b ++ [Slice.cap (4 + 2 * b)] = _
  rw [Nat.add_comm]

/-- The reflection of a list of slices with a cap below it is a cup above the reflection. -/
theorem starWord_append_cap (w : List (Slice L)) (i : ℕ) :
    starWord (w ++ [Slice.cap i]) = Slice.cup i :: starWord w := by
  rw [starWord_append]
  rfl

/-- The reflection of a double cup on the right of a row of cups. -/
theorem starWord_dcupR (b : ℕ) :
    starWord (dcupR b : List (Slice L)) =
      Slice.cup (2 * b + 1) :: Slice.cup (2 * b) :: starWord (cupPow b) := by
  rw [dcupR, starWord_append]
  rfl

/-- A row of `a` cups against itself: `a` loops. -/
theorem tau_cupPow (h : Std Φ δ) (a : ℕ) :
    tau Φ (cupPow a ++ starWord (cupPow a)) = (δ : ℂ) ^ a := by
  induction a with
  | zero => exact (tau_nil h).trans (pow_zero _).symm
  | succ a ih =>
    have hv : Valid (L := L) false 0 (cupPow (a + 1) ++ starWord (cupPow (a + 1))) 0 :=
      (valid_cupPow false (a + 1) 0).append (valid_cupPow false (a + 1) 0).star
    have e : (cupPow (a + 1) ++ starWord (cupPow (a + 1)) : List (Slice L)) =
        cupPow a ++ [Slice.cap (2 * a), Slice.cup (2 * a)] ++ starWord (cupPow a) := by
      rw [cupPow_succ_right, starWord_append_cap]
      simp
    rw [e] at hv ⊢
    rw [tau_loop h hv, ih, pow_succ']

/-- A double cup on the left of `b` cups against itself: `b + 2` loops. -/
theorem tau_dcupL_dcupL (h : Std Φ δ) (b : ℕ) :
    tau Φ (dcupL b ++ starWord (dcupL b)) = (δ : ℂ) ^ (b + 2) := by
  induction b with
  | zero =>
    have h1 := tau_loop (Φ := Φ) (p := 0) (i := 1) (u := [Slice.cap 0]) (w := [Slice.cup 0]) h
      ⟨Nat.le_refl 0, Nat.le_succ 1, Nat.le_succ 3, Nat.le_refl 2, rfl⟩
    have h2 := tau_loop (Φ := Φ) (p := 0) (i := 0) (u := []) (w := []) h
      ⟨Nat.le_refl 0, Nat.le_refl 2, rfl⟩
    have h3 : tau Φ (dcupL 0 ++ starWord (dcupL 0)) =
        (δ : ℂ) * ((δ : ℂ) * tau Φ ([] : List (Slice L))) :=
      h1.trans (congrArg (fun z => (δ : ℂ) * z) h2)
    rw [h3, tau_nil h]
    ring
  | succ b ih =>
    have hv : Valid (L := L) false 0 (dcupL (b + 1) ++ starWord (dcupL (b + 1))) 0 :=
      (valid_dcupL false (b + 1) 0).append (valid_dcupL false (b + 1) 0).star
    have e : (dcupL (b + 1) ++ starWord (dcupL (b + 1)) : List (Slice L)) =
        dcupL b ++ [Slice.cap (2 * b + 4), Slice.cup (2 * b + 4)] ++ starWord (dcupL b) := by
      rw [dcupL_succ, starWord_append_cap]
      simp
    rw [e] at hv ⊢
    rw [tau_loop h hv, ih, ← pow_succ']

/-- A double cup on the right of `b` cups against itself: `b + 2` loops. -/
theorem tau_dcupR_dcupR (h : Std Φ δ) (b : ℕ) :
    tau Φ (dcupR b ++ starWord (dcupR b)) = (δ : ℂ) ^ (b + 2) := by
  have hv : Valid (L := L) false 0 (dcupR b ++ starWord (dcupR b)) 0 :=
    (valid_dcupR false b 0).append (valid_dcupR false b 0).star
  have e : (dcupR b ++ starWord (dcupR b) : List (Slice L)) =
      (cupPow b ++ [Slice.cap (2 * b)]) ++ [Slice.cap (2 * b + 1), Slice.cup (2 * b + 1)] ++
        (Slice.cup (2 * b) :: starWord (cupPow b)) := by
    rw [starWord_dcupR, dcupR]
    simp
  rw [e] at hv ⊢
  rw [tau_loop h hv]
  have e' : (cupPow b ++ [Slice.cap (2 * b)]) ++ (Slice.cup (2 * b) :: starWord (cupPow b)) =
      (cupPow b ++ [Slice.cap (2 * b), Slice.cup (2 * b)] ++ starWord (cupPow b) :
        List (Slice L)) := by
    simp
  have hv' : Valid (L := L) false 0
      ((cupPow b ++ [Slice.cap (2 * b)]) ++ (Slice.cup (2 * b) :: starWord (cupPow b))) 0 := by
    rw [← cupPow_succ_right, ← starWord_append_cap, ← cupPow_succ_right]
    exact (valid_cupPow false (b + 1) 0).append (valid_cupPow false (b + 1) 0).star
  rw [e'] at hv' ⊢
  rw [tau_loop h hv', tau_cupPow h]
  ring

/-- A double cup on the left of `b` cups against a row of `b + 2` cups: `b + 1` loops. -/
theorem tau_dcupL_cupPow (h : Std Φ δ) (b : ℕ) :
    tau Φ (dcupL b ++ starWord (cupPow (b + 2))) = (δ : ℂ) ^ (b + 1) := by
  have hval : ∀ b : ℕ, Valid (L := L) false 0 (dcupL b ++ starWord (cupPow (b + 2))) 0 := by
    intro b
    have h1 := (valid_cupPow (L := L) false (b + 2) 0).star
    rw [show 2 * (b + 2) + 0 = 2 * b + 4 + 0 by omega] at h1
    exact (valid_dcupL false b 0).append h1
  induction b with
  | zero =>
    have h1 := tau_snake (Φ := Φ) (p := 0) (u := [Slice.cap 0])
      (l := [Slice.cap 1, Slice.cup (1 + 1)]) (w := [Slice.cup 0]) h ⟨1, Or.inl rfl⟩
      ⟨Nat.le_refl 0, Nat.le_succ 1, Nat.le_refl 4, Nat.le_refl 2, rfl⟩
    have h2 := tau_loop (Φ := Φ) (p := 0) (i := 0) (u := []) (w := []) h
      ⟨Nat.le_refl 0, Nat.le_refl 2, rfl⟩
    have h3 : tau Φ (dcupL 0 ++ starWord (cupPow (0 + 2))) =
        (δ : ℂ) * tau Φ ([] : List (Slice L)) := h1.trans h2
    rw [h3, tau_nil h]
    ring
  | succ b ih =>
    have hv := hval (b + 1)
    have e : (dcupL (b + 1) ++ starWord (cupPow (b + 1 + 2)) : List (Slice L)) =
        dcupL b ++ [Slice.cap (2 * b + 4), Slice.cup (2 * b + 4)] ++
          starWord (cupPow (b + 2)) := by
      rw [dcupL_succ, cupPow_succ_right (b + 2), starWord_append_cap,
        show 2 * (b + 2) = 2 * b + 4 by omega]
      simp
    rw [e] at hv ⊢
    rw [tau_loop h hv, ih, ← pow_succ']

/-- A double cup on the left of `b + 1` cups against a double cup on their right: `b + 1`
loops. -/
theorem tau_dcupL_dcupR (h : Std Φ δ) (b : ℕ) :
    tau Φ (dcupL (b + 1) ++ starWord (dcupR (b + 1))) = (δ : ℂ) ^ (b + 1) := by
  have hv : Valid (L := L) false 0 (dcupL (b + 1) ++ starWord (dcupR (b + 1))) 0 :=
    (valid_dcupL false (b + 1) 0).append (valid_dcupR false (b + 1) 0).star
  have e : (dcupL (b + 1) ++ starWord (dcupR (b + 1)) : List (Slice L)) =
      dcupL b ++ [Slice.cap (2 * b + 3 + 1), Slice.cup (2 * b + 3)] ++
        starWord (cupPow (b + 2)) := by
    rw [dcupL_succ, starWord_dcupR, cupPow_succ_right (b + 1), starWord_append_cap,
      show 2 * (b + 1) + 1 = 2 * b + 3 by omega]
    simp
  rw [e] at hv ⊢
  rw [tau_snake h ⟨2 * b + 3, Or.inr rfl⟩ hv, tau_dcupL_cupPow h]

/-- A double cup on the right of `b + 1` cups against a double cup on their left: `b + 1`
loops. -/
theorem tau_dcupR_dcupL (h : Std Φ δ) (b : ℕ) :
    tau Φ (dcupR (b + 1) ++ starWord (dcupL (b + 1))) = (δ : ℂ) ^ (b + 1) := by
  have e : (dcupR (b + 1) ++ starWord (dcupL (b + 1)) : List (Slice L)) =
      starWord (dcupL (b + 1) ++ starWord (dcupR (b + 1))) := by
    rw [starWord_append, starWord_starWord_eq]
  rw [e, tau_starWord h, tau_dcupL_dcupR h, map_pow, Complex.conj_ofReal]

/-- The inner product of rows of cups followed by combinations of tangles. -/
theorem gram_rowBox (h : Std Φ δ) {k : ℕ} (a : ℕ) {c c' : V L} (hc : c ∈ Hom k k)
    (hc' : c' ∈ Hom k k) : gram Φ (rowBox a c) (rowBox a c') = (δ : ℂ) ^ a * gram Φ c c' := by
  have hv : Valid (L := L) false 0 (cupPow a) (2 * a) := valid_cupPow false a 0
  rw [rowBox, rowBox, gram_tens h hv hv hc hc', tau_cupPow h]

omit [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] in
/-- The form is additive in differences, in both arguments. -/
theorem gram_sub_sub (u u' v v' : V L) :
    gram Φ (u - u') (v - v') = gram Φ u v - gram Φ u v' - gram Φ u' v + gram Φ u' v' := by
  have e : ∀ x y : V L, x - y = x + (-1 : ℂ) • y := fun x y => by
    rw [neg_one_smul, sub_eq_add_neg]
  simp only [e u u', e v v', gram_add_left, gram_add_right, gram_smul_left, gram_smul_right,
    map_neg, map_one]
  ring

/-- The norm of the difference of the two double cups next to at least one cup. -/
theorem gram_dcupDiff (h : Std Φ δ) {k : ℕ} (b : ℕ) {c : V L} (hc : c ∈ Hom k k) :
    gram Φ (dcupDiff (b + 1) c) (dcupDiff (b + 1) c) =
      ((2 * δ ^ (b + 1) * (δ ^ 2 - 1) : ℝ) : ℂ) * gram Φ c c := by
  have hl : Valid (L := L) false 0 (dcupL (b + 1)) (2 * (b + 1) + 4) := valid_dcupL false (b + 1) 0
  have hr : Valid (L := L) false 0 (dcupR (b + 1)) (2 * (b + 1) + 4) := valid_dcupR false (b + 1) 0
  rw [dcupDiff, gram_sub_sub, gram_tens h hl hl hc hc, gram_tens h hl hr hc hc,
    gram_tens h hr hl hc hc, gram_tens h hr hr hc hc, tau_dcupL_dcupL h, tau_dcupR_dcupL h,
    tau_dcupL_dcupR h, tau_dcupR_dcupR h]
  push_cast
  ring

omit [∀ k, InvolutiveStar (L k)] in
/-- The double cup is a box of level `0` with four top points. -/
theorem isAt_dcup : IsAt 0 ([Slice.cap 0, Slice.cap 1] : List (Slice L)) :=
  ⟨Nat.le_refl 0, Nat.le_succ 1, rfl⟩

omit [∀ k, InvolutiveStar (L k)] in
/-- A row of cups is a box of level `0`. -/
theorem isAt_cupPow (a : ℕ) : IsAt 0 (cupPow a : List (Slice L)) := by
  rw [IsAt, deg_cupPow]
  exact valid_cupPow false a 0

omit [∀ k, InvolutiveStar (L k)] in
/-- A row of cups followed by a tangle on `k` strings leads from `k` points to `2 a + k`
points. -/
theorem valid_cupPow_append {k : ℕ} (a : ℕ) {w : List (Slice L)} (hw : Valid false k w k) :
    Valid false k (cupPow a ++ w.map (Slice.shift (2 * a))) (2 * a + k) :=
  (valid_cupPow false a k).append (valid_shift_even ⟨a, by omega⟩ hw)

omit [∀ k, InvolutiveStar (L k)] in
/-- The first term of the product of the double cup with a row of cups. -/
theorem mulW_zero_dcup_cupPow (a : ℕ) :
    mulW 0 [Slice.cap 0, Slice.cap 1] (cupPow a : List (Slice L)) = dcupL a := by
  rw [mulW, cupsDown, List.range_zero, List.map_nil, List.append_nil]
  rfl

omit [∀ k, InvolutiveStar (L k)] in
/-- The first term of the product of a row of cups with the double cup. -/
theorem mulW_zero_cupPow_dcup (a : ℕ) :
    mulW 0 (cupPow a : List (Slice L)) [Slice.cap 0, Slice.cap 1] = dcupR a := by
  rw [mulW, cupsDown, List.range_zero, List.map_nil, List.append_nil, deg_cupPow]
  rfl

/-- A vector in the closure of the span of a sequence of pairwise orthogonal finite-dimensional
subspaces of a Hilbert space is the sum of a sequence of vectors of these subspaces, and the
squares of their norms are summable. -/
theorem exists_hasSum_of_mem_iSup_topologicalClosure (E : ℕ → Submodule ℂ K)
    (hfin : ∀ a, FiniteDimensional ℂ (E a))
    (hE : ∀ a a', a ≠ a' → ∀ x ∈ E a, ∀ y ∈ E a', ⟪x, y⟫_ℂ = 0) {ζ : K}
    (hζ : ζ ∈ (⨆ a, E a).topologicalClosure) :
    ∃ ξ : ℕ → K, (∀ a, ξ a ∈ E a) ∧ HasSum ξ ζ ∧ Summable fun a => ‖ξ a‖ ^ 2 := by
  have hV : OrthogonalFamily ℂ (fun a => E a) (fun a => (E a).subtypeₗᵢ) :=
    fun a a' haa' x y => hE a a' haa' x x.2 y y.2
  have hr := hV.range_linearIsometry
  have hmem : ζ ∈ LinearMap.range hV.linearIsometry.toLinearMap := by
    rw [hr]
    simpa using hζ
  obtain ⟨f, rfl⟩ := hmem
  refine ⟨fun a => (f a : K), fun a => (f a).2, hV.hasSum_linearIsometry f, ?_⟩
  have := (lp.memℓp f).summable (by norm_num)
  simpa using this

namespace IsRep

/-- Isotopic boxes of level `0` followed by the same combination of tangles have the same
vector. -/
theorem vec_tens_eq_of_isotopic (R : IsRep Φ vec π) (h : Std Φ δ) {k n : ℕ}
    {Z Z' : List (Slice L)} (hi : IsotopicB false 0 n Z Z') (hv : Valid false 0 Z n) {c : V L}
    (hc : c ∈ Hom k k) :
    vec (WordCalc.wd Z * shiftL n c) = vec (WordCalc.wd Z' * shiftL n c) := by
  have h1 := Null.mul_right h (Null.add h (null_of_isotopic h hi hv) k)
    (shiftL_mem_hom (even_of_valid_zero hv) hc)
  rw [← sub_eq_zero, ← map_sub, ← sub_mul]
  exact R.vec_null h (by omega) h1

/-- The double cup commutes with the combinations of tangles, on the vacuum vector. -/
theorem vec_comm_dcup_zero (R : IsRep Φ vec π) (h : Std Φ δ) {k : ℕ} {c : V L}
    (hc : c ∈ Hom k k) :
    (π [Slice.cap 0, Slice.cap 1] * piL π c) (vec 1) =
      (piL π c * π [Slice.cap 0, Slice.cap 1]) (vec 1) := by
  have hD : Valid (L := L) false 0 [Slice.cap 0, Slice.cap 1] 4 :=
    ⟨Nat.le_refl 0, Nat.le_succ 1, rfl⟩
  have hDk : (WordCalc.wd [Slice.cap 0, Slice.cap 1] : V L) ∈ Hom k (4 + k) :=
    wd_mem_hom (valid_add_of_valid_zero hD k)
  have hle : k ≤ 4 + k := Nat.le_add_left k 4
  have h1 : WordCalc.wd [Slice.cap 0, Slice.cap 1] * shiftL 4 c ∈ Hom k (4 + k) :=
    mul_mem_hom hDk (shiftL_mem_hom ⟨2, rfl⟩ hc)
  have h2 : c * WordCalc.wd [Slice.cap 0, Slice.cap 1] ∈ Hom k (4 + k) := mul_mem_hom hc hDk
  rw [← piL_wd π [Slice.cap 0, Slice.cap 1], R.piL_mul_right h hDk hc,
    R.piL_mul_left h hc (hom_le_boxes hle hDk), R.piL_vec_one (hom_le_boxes hle h1),
    R.piL_vec_one (hom_le_boxes hle h2), ← sub_eq_zero, ← map_sub]
  exact R.vec_null h hle (wd_mul_shiftL_sub_mem_null h hD hc)

/-- The product of the operators of two boxes of the same level, on the vacuum vector: the sum
of the vectors of the terms of their product. -/
theorem pi_mul_apply_one (R : IsRep Φ vec π) (h : Std Φ δ) {k : ℕ} {x y : List (Slice L)}
    (hx : IsAt k x) (hy : IsAt k y) :
    (π x * π y) (vec 1) =
      ∑ i ∈ Finset.range (min (deg x) (deg y) + 1), vec (WordCalc.wd (mulW i x y)) := by
  rw [R.pi_mul h hx hy, sum_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  exact R.pi_vec_one ⟨k, isAt_mulW hx hy (by omega) (by omega)⟩

/-- The vector of a term of the product of the double cup with a row of cups followed by a
tangle: the term of the product with the row of cups, followed by the tangle. -/
theorem vec_mulW_dcup_left (R : IsRep Φ vec π) (h : Std Φ δ) {k : ℕ} {w : List (Slice L)}
    (hw : Valid false k w k) {a i n : ℕ} (hi : i ≤ 4) (hia : i ≤ 2 * a)
    (hn : n + 2 * i = 2 * a + 4) {Z : List (Slice L)}
    (hZ : IsotopicB false 0 n (mulW i [Slice.cap 0, Slice.cap 1] (cupPow a)) Z) :
    vec (WordCalc.wd (mulW i [Slice.cap 0, Slice.cap 1]
        (cupPow a ++ w.map (Slice.shift (2 * a))))) =
      vec (WordCalc.wd Z * shiftL n (WordCalc.wd w)) := by
  have hdD : deg ([Slice.cap 0, Slice.cap 1] : List (Slice L)) = 4 := rfl
  have hdt : deg (cupPow a : List (Slice L)) = 2 * a := deg_cupPow a
  have hy := valid_cupPow_append a hw
  have hdy : deg (cupPow a ++ w.map (Slice.shift (2 * a))) = 2 * a := by
    rw [deg_of_valid hy, Nat.add_sub_cancel]
  have h1 := isotopic_mulW_tens_left (i := i) isAt_dcup (isAt_cupPow a) hw
    (by rw [hdD]; exact hi) (by rw [hdt]; exact hia)
  have h2 := valid_mulW (i := i) (isAt_dcup.mono (Nat.zero_le k))
    (isAt_of_valid hy (Nat.le_add_left k _)) (by rw [hdD]; exact hi) (by rw [hdy]; exact hia)
  have h3 := valid_mulW (L := L) (i := i) isAt_dcup (isAt_cupPow a) (by rw [hdD]; exact hi)
    (by rw [hdt]; exact hia)
  have e : 4 + 2 * a - 2 * i = n := by omega
  rw [hdD, hdt, e] at h1 h3
  rw [hdD, hdy, e] at h2
  rw [Nat.add_zero] at h3
  rw [R.vec_wd_eq_of_isotopic h (Nat.le_add_left k n) h1 h2, WordCalc.wd_append, ← shiftL_wd]
  exact R.vec_tens_eq_of_isotopic h hZ h3 (wd_mem_hom hw)

/-- The vector of a term of the product of a row of cups followed by a tangle with the double
cup: the term of the product of the row of cups, followed by the tangle. -/
theorem vec_mulW_dcup_right (R : IsRep Φ vec π) (h : Std Φ δ) {k : ℕ} {w : List (Slice L)}
    (hw : Valid false k w k) {a i n : ℕ} (hi : i ≤ 4) (hia : i ≤ 2 * a)
    (hn : n + 2 * i = 2 * a + 4) {Z : List (Slice L)}
    (hZ : IsotopicB false 0 n (mulW i (cupPow a) [Slice.cap 0, Slice.cap 1]) Z) :
    vec (WordCalc.wd (mulW i (cupPow a ++ w.map (Slice.shift (2 * a)))
        [Slice.cap 0, Slice.cap 1])) =
      vec (WordCalc.wd Z * shiftL n (WordCalc.wd w)) := by
  have hdD : deg ([Slice.cap 0, Slice.cap 1] : List (Slice L)) = 4 := rfl
  have hdt : deg (cupPow a : List (Slice L)) = 2 * a := deg_cupPow a
  have hy := valid_cupPow_append a hw
  have hdy : deg (cupPow a ++ w.map (Slice.shift (2 * a))) = 2 * a := by
    rw [deg_of_valid hy, Nat.add_sub_cancel]
  have h1 := isotopic_mulW_tens_right (i := i) isAt_dcup (isAt_cupPow a) hw
    (by rw [hdD]; exact hi) (by rw [hdt]; exact hia)
  have h2 := valid_mulW (i := i) (isAt_of_valid hy (Nat.le_add_left k _))
    (isAt_dcup.mono (Nat.zero_le k)) (by rw [hdy]; exact hia) (by rw [hdD]; exact hi)
  have h3 := valid_mulW (L := L) (i := i) (isAt_cupPow a) isAt_dcup (by rw [hdt]; exact hia)
    (by rw [hdD]; exact hi)
  have e : 2 * a + 4 - 2 * i = n := by omega
  rw [hdD, hdt, e] at h1 h3
  rw [hdD, hdy, e] at h2
  rw [Nat.add_zero] at h3
  rw [R.vec_wd_eq_of_isotopic h (Nat.le_add_left k n) h1 h2, WordCalc.wd_append, ← shiftL_wd]
  exact R.vec_tens_eq_of_isotopic h hZ h3 (wd_mem_hom hw)

/-- The commutator of the double cup with a row of at least one cup followed by a tangle,
applied to the vacuum vector. -/
theorem vec_comm_dcup_wd (R : IsRep Φ vec π) (h : Std Φ δ) {k : ℕ} (a : ℕ)
    {w : List (Slice L)} (hw : Valid false k w k) :
    (π [Slice.cap 0, Slice.cap 1] *
          π (cupPow (a + 1) ++ w.map (Slice.shift (2 * (a + 1))))) (vec 1) -
        (π (cupPow (a + 1) ++ w.map (Slice.shift (2 * (a + 1)))) *
          π [Slice.cap 0, Slice.cap 1]) (vec 1) =
      vec (dcupDiff (a + 1) (WordCalc.wd w)) + vec (dcupDiff a (WordCalc.wd w)) := by
  have hy := valid_cupPow_append (a + 1) hw
  have hyk := isAt_of_valid hy (Nat.le_add_left k _)
  have hDk : IsAt k ([Slice.cap 0, Slice.cap 1] : List (Slice L)) :=
    isAt_dcup.mono (Nat.zero_le k)
  have hdy : deg (cupPow (a + 1) ++ w.map (Slice.shift (2 * (a + 1)))) = 2 * (a + 1) := by
    rw [deg_of_valid hy, Nat.add_sub_cancel]
  have hdD : deg ([Slice.cap 0, Slice.cap 1] : List (Slice L)) = 4 := rfl
  rw [R.pi_mul_apply_one h hDk hyk, R.pi_mul_apply_one h hyk hDk, hdy, hdD,
    Nat.min_comm (2 * (a + 1)) 4, ← Finset.sum_sub_distrib]
  have d0 : vec (WordCalc.wd (mulW 0 [Slice.cap 0, Slice.cap 1]
        (cupPow (a + 1) ++ w.map (Slice.shift (2 * (a + 1)))))) -
      vec (WordCalc.wd (mulW 0 (cupPow (a + 1) ++ w.map (Slice.shift (2 * (a + 1))))
        [Slice.cap 0, Slice.cap 1])) = vec (dcupDiff (a + 1) (WordCalc.wd w)) := by
    rw [R.vec_mulW_dcup_left h hw (a := a + 1) (i := 0) (n := 2 * (a + 1) + 4) (by omega)
        (by omega) (by omega) (Z := dcupL (a + 1))
        (by rw [mulW_zero_dcup_cupPow]; exact IsotopicB.refl _ _ _ _),
      R.vec_mulW_dcup_right h hw (a := a + 1) (i := 0) (n := 2 * (a + 1) + 4) (by omega)
        (by omega) (by omega) (Z := dcupR (a + 1))
        (by rw [mulW_zero_cupPow_dcup]; exact IsotopicB.refl _ _ _ _), ← map_sub]
    rfl
  have d1 : vec (WordCalc.wd (mulW 1 [Slice.cap 0, Slice.cap 1]
        (cupPow (a + 1) ++ w.map (Slice.shift (2 * (a + 1)))))) -
      vec (WordCalc.wd (mulW 1 (cupPow (a + 1) ++ w.map (Slice.shift (2 * (a + 1))))
        [Slice.cap 0, Slice.cap 1])) = vec (dcupDiff a (WordCalc.wd w)) := by
    rw [R.vec_mulW_dcup_left h hw (a := a + 1) (i := 1) (n := 2 * a + 4) (by omega)
        (by omega) (by omega) (isotopic_dcup_left_one a),
      R.vec_mulW_dcup_right h hw (a := a + 1) (i := 1) (n := 2 * a + 4) (by omega)
        (by omega) (by omega) (isotopic_dcup_right_one a), ← map_sub]
    rfl
  have d2 : vec (WordCalc.wd (mulW 2 [Slice.cap 0, Slice.cap 1]
        (cupPow (a + 1) ++ w.map (Slice.shift (2 * (a + 1)))))) -
      vec (WordCalc.wd (mulW 2 (cupPow (a + 1) ++ w.map (Slice.shift (2 * (a + 1))))
        [Slice.cap 0, Slice.cap 1])) = 0 := by
    rw [R.vec_mulW_dcup_left h hw (a := a + 1) (i := 2) (n := 2 * a + 2) (by omega)
        (by omega) (by omega) (isotopic_dcup_left_two a),
      R.vec_mulW_dcup_right h hw (a := a + 1) (i := 2) (n := 2 * a + 2) (by omega)
        (by omega) (by omega) (isotopic_dcup_right_two a), sub_self]
  rcases a with _ | a
  · rw [show min 4 (2 * (0 + 1)) + 1 = 3 from rfl, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, d0, d1, d2, add_zero]
  · have d3 : vec (WordCalc.wd (mulW 3 [Slice.cap 0, Slice.cap 1]
          (cupPow (a + 1 + 1) ++ w.map (Slice.shift (2 * (a + 1 + 1)))))) -
        vec (WordCalc.wd (mulW 3 (cupPow (a + 1 + 1) ++ w.map (Slice.shift (2 * (a + 1 + 1))))
          [Slice.cap 0, Slice.cap 1])) = 0 := by
      rw [R.vec_mulW_dcup_left h hw (a := a + 1 + 1) (i := 3) (n := 2 * a + 2) (by omega)
          (by omega) (by omega) (isotopic_dcup_left_three a),
        R.vec_mulW_dcup_right h hw (a := a + 1 + 1) (i := 3) (n := 2 * a + 2) (by omega)
          (by omega) (by omega) (isotopic_dcup_right_three a), sub_self]
    have d4 : vec (WordCalc.wd (mulW 4 [Slice.cap 0, Slice.cap 1]
          (cupPow (a + 1 + 1) ++ w.map (Slice.shift (2 * (a + 1 + 1)))))) -
        vec (WordCalc.wd (mulW 4 (cupPow (a + 1 + 1) ++ w.map (Slice.shift (2 * (a + 1 + 1))))
          [Slice.cap 0, Slice.cap 1])) = 0 := by
      rw [R.vec_mulW_dcup_left h hw (a := a + 1 + 1) (i := 4) (n := 2 * a) (by omega)
          (by omega) (by omega) (isotopic_dcup_left_four a),
        R.vec_mulW_dcup_right h hw (a := a + 1 + 1) (i := 4) (n := 2 * a) (by omega)
          (by omega) (by omega) (isotopic_dcup_right_four a), sub_self]
    rw [show min 4 (2 * (a + 1 + 1)) + 1 = 5 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, d0, d1, d2, d3, d4, add_zero, add_zero, add_zero]

/-- The commutator of the double cup with a row of at least one cup followed by a combination
of tangles, applied to the vacuum vector. -/
theorem vec_comm_dcup_succ (R : IsRep Φ vec π) (h : Std Φ δ) {k : ℕ} (a : ℕ) {c : V L}
    (hc : c ∈ Hom k k) :
    (π [Slice.cap 0, Slice.cap 1] * piL π (rowBox (a + 1) c)) (vec 1) -
        (piL π (rowBox (a + 1) c) * π [Slice.cap 0, Slice.cap 1]) (vec 1) =
      vec (dcupDiff (a + 1) c) + vec (dcupDiff a c) := by
  let A : (K →L[ℂ] K) →ₗ[ℂ] K :=
    (π [Slice.cap 0, Slice.cap 1] : K →ₗ[ℂ] K) ∘ₗ
        (ContinuousLinearMap.apply ℂ K (vec 1)).toLinearMap -
      (ContinuousLinearMap.apply ℂ K (π [Slice.cap 0, Slice.cap 1] (vec 1))).toLinearMap
  let f : V L →ₗ[ℂ] K :=
    A ∘ₗ piL π ∘ₗ LinearMap.mulLeft ℂ (WordCalc.wd (cupPow (a + 1)) : V L) ∘ₗ
      shiftL (2 * (a + 1))
  let g : V L →ₗ[ℂ] K :=
    vec ∘ₗ (LinearMap.mulLeft ℂ (WordCalc.wd (dcupL (a + 1)) : V L) -
        LinearMap.mulLeft ℂ (WordCalc.wd (dcupR (a + 1)) : V L)) ∘ₗ shiftL (2 * (a + 1) + 4) +
      vec ∘ₗ (LinearMap.mulLeft ℂ (WordCalc.wd (dcupL a) : V L) -
        LinearMap.mulLeft ℂ (WordCalc.wd (dcupR a) : V L)) ∘ₗ shiftL (2 * a + 4)
  have key := eq_of_eq_on_wd f g (fun w hw => ?_) hc
  · simp only [f, g, A, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply,
      ContinuousLinearMap.coe_coe, ContinuousLinearMap.apply_apply,
      LinearMap.mulLeft_apply] at key
    exact key
  · simp only [f, g, A, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply,
      ContinuousLinearMap.coe_coe, ContinuousLinearMap.apply_apply, LinearMap.mulLeft_apply]
    rw [shiftL_wd, ← WordCalc.wd_append, piL_wd]
    exact R.vec_comm_dcup_wd h a hw

omit [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] in
/-- The vectors of typed combinations of boxes of one level with different numbers of top
points are orthogonal. -/
theorem inner_vec_eq_zero_of_ne (R : IsRep Φ vec π) {k d d' : ℕ} (hdd : d ≠ d') {u v : V L}
    (hu : u ∈ Hom k (d + k)) (hv : v ∈ Hom k (d' + k)) : ⟪vec u, vec v⟫_ℂ = 0 := by
  induction hv using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨y, hy, rfl⟩ := hy
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨x, hx, rfl⟩ := hx
      refine R.inner_vec_wd_eq_zero ?_
      rw [deg_of_valid hx, deg_of_valid hy, Nat.add_sub_cancel, Nat.add_sub_cancel]
      exact hdd
    | zero => rw [map_zero, inner_zero_left]
    | add x z _ _ hx hz => rw [map_add, inner_add_left, hx, hz, add_zero]
    | smul c x _ hx => rw [map_smul, inner_smul_left, hx, mul_zero]
  | zero => rw [map_zero, inner_zero_right]
  | add x z _ _ hx hz => rw [map_add, inner_add_right, hx, hz, add_zero]
  | smul c x _ hx => rw [map_smul, inner_smul_right, hx, mul_zero]

/-- The operator of the double cup is self-adjoint. -/
theorem star_pi_dcup (R : IsRep Φ vec π) (h : Std Φ δ) :
    star (π [Slice.cap 0, Slice.cap 1]) = π [Slice.cap 0, Slice.cap 1] := by
  rw [R.star_pi _ ⟨0, isAt_dcup⟩]
  refine R.pi_isotopic h (k := 0) (isAt_starW isAt_dcup) ?_
  rw [deg_starW isAt_dcup]
  exact isotopic_starW_dcup

/-- The commutator with the double cup may be moved to the other side of the inner product,
on the vectors of the algebra of all boxes: the vacuum vector is a trace vector. -/
theorem inner_comm_dcup (R : IsRep Φ vec π) (h : Std Φ δ) {X : K →L[ℂ] K} (hX : X ∈ allAlg π)
    {k : ℕ} {w : List (Slice L)} (hw : IsAt k w) :
    ⟪X (vec 1), (π [Slice.cap 0, Slice.cap 1] * π w) (vec 1)⟫_ℂ -
        ⟪X (vec 1), (π w * π [Slice.cap 0, Slice.cap 1]) (vec 1)⟫_ℂ =
      ⟪(π [Slice.cap 0, Slice.cap 1] * X) (vec 1) - (X * π [Slice.cap 0, Slice.cap 1]) (vec 1),
        vec (WordCalc.wd w)⟫_ℂ := by
  have hD : π [Slice.cap 0, Slice.cap 1] ∈ allAlg π :=
    StarAlgebra.subset_adjoin ℂ _ ⟨_, ⟨0, isAt_dcup⟩, rfl⟩
  have hW : π w ∈ allAlg π := StarAlgebra.subset_adjoin ℂ _ ⟨w, ⟨k, hw⟩, rfl⟩
  have hs : ContinuousLinearMap.adjoint (π [Slice.cap 0, Slice.cap 1]) =
      π [Slice.cap 0, Slice.cap 1] := by
    rw [← ContinuousLinearMap.star_eq_adjoint, R.star_pi_dcup h]
  have h1 : ⟪X (vec 1), (π [Slice.cap 0, Slice.cap 1] * π w) (vec 1)⟫_ℂ =
      ⟪(π [Slice.cap 0, Slice.cap 1] * X) (vec 1), vec (WordCalc.wd w)⟫_ℂ := by
    rw [← R.pi_vec_one ⟨k, hw⟩]
    calc ⟪X (vec 1), (π [Slice.cap 0, Slice.cap 1] * π w) (vec 1)⟫_ℂ
        = ⟪ContinuousLinearMap.adjoint (π [Slice.cap 0, Slice.cap 1]) (X (vec 1)),
            π w (vec 1)⟫_ℂ :=
          (ContinuousLinearMap.adjoint_inner_left (π [Slice.cap 0, Slice.cap 1])
            (π w (vec 1)) (X (vec 1))).symm
      _ = ⟪(π [Slice.cap 0, Slice.cap 1] * X) (vec 1), π w (vec 1)⟫_ℂ := by
          rw [hs]
          rfl
  have h3 : ⟪vec 1, (ContinuousLinearMap.adjoint X * π w * π [Slice.cap 0, Slice.cap 1])
        (vec 1)⟫_ℂ =
      ⟪vec 1, (π [Slice.cap 0, Slice.cap 1] * (ContinuousLinearMap.adjoint X * π w))
        (vec 1)⟫_ℂ :=
    R.inner_one_mul_comm h _ (mul_mem (star_mem hX) hW) _ hD
  have h2 : ⟪X (vec 1), (π w * π [Slice.cap 0, Slice.cap 1]) (vec 1)⟫_ℂ =
      ⟪(X * π [Slice.cap 0, Slice.cap 1]) (vec 1), vec (WordCalc.wd w)⟫_ℂ := by
    rw [← R.pi_vec_one ⟨k, hw⟩]
    calc ⟪X (vec 1), (π w * π [Slice.cap 0, Slice.cap 1]) (vec 1)⟫_ℂ
        = ⟪vec 1, (ContinuousLinearMap.adjoint X * π w * π [Slice.cap 0, Slice.cap 1])
            (vec 1)⟫_ℂ :=
          (ContinuousLinearMap.adjoint_inner_right X (vec 1) _).symm
      _ = ⟪vec 1, (π [Slice.cap 0, Slice.cap 1] * (ContinuousLinearMap.adjoint X * π w))
            (vec 1)⟫_ℂ := h3
      _ = ⟪ContinuousLinearMap.adjoint (π [Slice.cap 0, Slice.cap 1]) (vec 1),
            ContinuousLinearMap.adjoint X (π w (vec 1))⟫_ℂ :=
          (ContinuousLinearMap.adjoint_inner_left (π [Slice.cap 0, Slice.cap 1]) _
            (vec 1)).symm
      _ = ⟪π [Slice.cap 0, Slice.cap 1] (vec 1),
            ContinuousLinearMap.adjoint X (π w (vec 1))⟫_ℂ := by
          rw [hs]
      _ = ⟪(X * π [Slice.cap 0, Slice.cap 1]) (vec 1), π w (vec 1)⟫_ℂ :=
          ContinuousLinearMap.adjoint_inner_right X _ _
  rw [h1, h2, inner_sub_left]

/-- The commutator of the double cup with a row of cups followed by a combination of tangles,
applied to the vacuum vector. -/
theorem vec_comm_dcup (R : IsRep Φ vec π) (h : Std Φ δ) {k : ℕ} (a : ℕ) {c : V L}
    (hc : c ∈ Hom k k) :
    (π [Slice.cap 0, Slice.cap 1] * piL π (rowBox a c)) (vec 1) -
        (piL π (rowBox a c) * π [Slice.cap 0, Slice.cap 1]) (vec 1) =
      vec (dcupDiff a c) + vec (dcupDiff (a - 1) c) := by
  rcases a with _ | a
  · rw [rowBox_zero, R.vec_comm_dcup_zero h hc, sub_self, Nat.zero_sub, dcupDiff_zero,
      map_zero, add_zero]
  · rw [Nat.add_sub_cancel]
    exact R.vec_comm_dcup_succ h a hc

/-- The commutator with the double cup against the vector of a row of cups followed by a
combination of tangles. -/
theorem inner_vec_rowBox_comm (R : IsRep Φ vec π) (h : Std Φ δ) {k : ℕ} (a : ℕ) {c : V L}
    (hc : c ∈ Hom k k) {w : List (Slice L)} (hw : IsAt k w) :
    ⟪vec (rowBox a c), (π [Slice.cap 0, Slice.cap 1] * π w) (vec 1)⟫_ℂ -
        ⟪vec (rowBox a c), (π w * π [Slice.cap 0, Slice.cap 1]) (vec 1)⟫_ℂ =
      ⟪vec (dcupDiff a c) + vec (dcupDiff (a - 1) c), vec (WordCalc.wd w)⟫_ℂ := by
  have hb : rowBox a c ∈ boxes k := hom_le_boxes (Nat.le_add_left k _) (rowBox_mem_hom a hc)
  have hX : piL π (rowBox a c) ∈ allAlg π :=
    levelAlg_le_allAlg π k ((R.mem_levelAlg_iff h).2 ⟨_, hb, rfl⟩)
  have h1 := R.inner_comm_dcup h hX hw
  rwa [R.piL_vec_one hb, R.vec_comm_dcup h a hc] at h1

/-- The vectors of the rows of `a` cups followed by combinations of tangles on `k` strings span
a finite-dimensional space. -/
theorem finiteDimensional_rowBox (R : IsRep Φ vec π) (h : Std Φ δ) (k a : ℕ) :
    FiniteDimensional ℂ (Submodule.map
      (vec ∘ₗ (LinearMap.mulLeft ℂ (WordCalc.wd (cupPow a) : V L) ∘ₗ shiftL (2 * a)))
      (Hom k k)) := by
  refine R.finiteDimensional_map_vec h k _ fun c hc h0 => ?_
  refine R.vec_eq_zero (u := rowBox a c) ?_
  rw [gram_rowBox h a hc hc, gram_self_of_null h (Nat.le_refl k) (null_of_evL_eq_zero h hc h0),
    mul_zero]

/-- The squared norm of the vector of a row of `a` cups followed by a combination of
tangles. -/
theorem norm_vec_rowBox_sq (R : IsRep Φ vec π) (h : Std Φ δ) {k : ℕ} (a : ℕ) {c : V L}
    (hc : c ∈ Hom k k) : ‖vec (rowBox a c)‖ ^ 2 = δ ^ a * ‖vec c‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [R.norm_vec_sq, gram_rowBox h a hc hc, ← R.norm_vec_sq]
  push_cast
  rfl

/-- For a loop parameter greater than `1`, a combination of tangles whose difference of the
two double cups next to at least one cup has vector zero has vector zero. -/
theorem vec_eq_zero_of_dcupDiff (R : IsRep Φ vec π) (h : Std Φ δ) (hδ : 1 < δ) {k : ℕ} (b : ℕ)
    {c : V L} (hc : c ∈ Hom k k) (h0 : vec (dcupDiff (b + 1) c) = 0) : vec c = 0 := by
  have h1 := R.gram_eq_zero h0
  rw [gram_dcupDiff h b hc] at h1
  have hpos : 0 < 2 * δ ^ (b + 1) * (δ ^ 2 - 1) := by
    have h2 : 0 < δ ^ (b + 1) := pow_pos h.pos _
    have h3 : 1 < δ ^ 2 := one_lt_pow₀ hδ (by norm_num)
    have h4 : 0 < δ ^ 2 - 1 := by linarith
    positivity
  exact R.vec_eq_zero
    ((mul_eq_zero.1 h1).resolve_left (Complex.ofReal_ne_zero.2 hpos.ne'))

/-- A vector of the closed span of the rows of cups followed by tangles on `k` strings is the
sum of the vectors of a sequence of rows of `a` cups followed by combinations of tangles, and
the squares of the norms of these vectors are summable. -/
theorem exists_hasSum_rowBox (R : IsRep Φ vec π) (h : Std Φ δ) (k : ℕ) {ζ : K}
    (hζ : ζ ∈ (Submodule.span ℂ
      {η : K | ∃ (a : ℕ) (c : V L), c ∈ Hom k k ∧ η = vec (rowBox a c)}).topologicalClosure) :
    ∃ c : ℕ → V L, (∀ a, c a ∈ Hom k k) ∧ HasSum (fun a => vec (rowBox a (c a))) ζ ∧
      Summable fun a => ‖vec (rowBox a (c a))‖ ^ 2 := by
  have hE : ∀ a : ℕ, ∃ E : Submodule ℂ K, FiniteDimensional ℂ E ∧
      ∀ x, x ∈ E ↔ ∃ c ∈ Hom (L := L) k k, vec (rowBox a c) = x := fun a =>
    ⟨_, R.finiteDimensional_rowBox h k a, fun _ => Iff.rfl⟩
  choose E hfin hmem using hE
  have horth : ∀ a a', a ≠ a' → ∀ x ∈ E a, ∀ y ∈ E a', ⟪x, y⟫_ℂ = 0 := by
    intro a a' haa' x hx y hy
    obtain ⟨c, hc, rfl⟩ := (hmem a x).1 hx
    obtain ⟨c', hc', rfl⟩ := (hmem a' y).1 hy
    exact R.inner_vec_eq_zero_of_ne (by omega) (rowBox_mem_hom a hc) (rowBox_mem_hom a' hc')
  have hle : Submodule.span ℂ
      {η : K | ∃ (a : ℕ) (c : V L), c ∈ Hom k k ∧ η = vec (rowBox a c)} ≤ ⨆ a, E a := by
    rw [Submodule.span_le]
    rintro _ ⟨a, c, hc, rfl⟩
    exact Submodule.mem_iSup_of_mem a ((hmem a _).2 ⟨c, hc, rfl⟩)
  obtain ⟨ξ, hξ, hsum, hsq⟩ := exists_hasSum_of_mem_iSup_topologicalClosure E hfin horth
    (Submodule.topologicalClosure_mono hle hζ)
  choose c hc hcξ using fun a => (hmem a (ξ a)).1 (hξ a)
  have e : (fun a => vec (rowBox a (c a))) = ξ := funext hcξ
  refine ⟨c, hc, ?_, ?_⟩
  · rw [e]
    exact hsum
  · simp only [hcξ]
    exact hsq

/-- The centrality of a sum of vectors of rows of cups followed by combinations of tangles for
the double cup, read against a box with `2 (b + 1) + 4` top points: the terms with `b + 1`
and with `b + 2` cups give differences of double cups that cancel. -/
theorem inner_vec_dcupDiff_eq_zero (R : IsRep Φ vec π) (h : Std Φ δ) {k : ℕ} {ζ : K}
    {c : ℕ → V L} (hcm : ∀ a, c a ∈ Hom k k)
    (hsum : HasSum (fun a => vec (rowBox a (c a))) ζ) (b : ℕ) {w : List (Slice L)}
    (hw : Valid false k w (2 * (b + 1) + 4 + k))
    (hc : ⟪ζ, (π [Slice.cap 0, Slice.cap 1] * π w) (vec 1)⟫_ℂ =
      ⟪ζ, (π w * π [Slice.cap 0, Slice.cap 1]) (vec 1)⟫_ℂ) :
    ⟪vec (dcupDiff (b + 1) (c (b + 1) + c (b + 1 + 1))), vec (WordCalc.wd w)⟫_ℂ = 0 := by
  have hwk : IsAt k w := isAt_of_valid hw (by omega)
  have hwd : WordCalc.wd w ∈ Hom (L := L) k (2 * (b + 1) + 4 + k) :=
    Submodule.subset_span ⟨w, hw, rfl⟩
  have hP : ∀ (a : ℕ) (c' : V L), c' ∈ Hom k k → a ≠ b + 1 →
      ⟪vec (dcupDiff a c'), vec (WordCalc.wd w)⟫_ℂ = 0 := fun a c' hc' ha =>
    R.inner_vec_eq_zero_of_ne (by omega) (dcupDiff_mem_hom a hc') hwd
  have hs := (((innerSL ℂ).flip ((π [Slice.cap 0, Slice.cap 1] * π w) (vec 1))).hasSum hsum).sub
    (((innerSL ℂ).flip ((π w * π [Slice.cap 0, Slice.cap 1]) (vec 1))).hasSum hsum)
  simp only [ContinuousLinearMap.flip_apply, innerSL_apply_apply] at hs
  rw [hc, sub_self] at hs
  simp only [fun a => R.inner_vec_rowBox_comm h a (hcm a) hwk] at hs
  have hzero : ∀ a ∉ ({b + 1, b + 1 + 1} : Finset ℕ),
      ⟪vec (dcupDiff a (c a)) + vec (dcupDiff (a - 1) (c a)), vec (WordCalc.wd w)⟫_ℂ = 0 := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    rw [inner_add_left, hP a _ (hcm a) ha.1, zero_add]
    rcases Nat.eq_zero_or_pos a with rfl | hpos
    · rw [Nat.zero_sub, dcupDiff_zero, map_zero, inner_zero_left]
    · exact hP (a - 1) _ (hcm a) (by omega)
  have key := (hasSum_sum_of_ne_finset_zero hzero).unique hs
  rw [Finset.sum_pair (by omega), inner_add_left, inner_add_left, Nat.add_sub_cancel,
    Nat.add_sub_cancel, hP b _ (hcm _) (by omega), hP (b + 1 + 1) _ (hcm _) (by omega),
    add_zero, zero_add] at key
  rw [dcupDiff_add, map_add, inner_add_left]
  exact key

/-- For a loop parameter greater than `1`, the combinations of tangles that follow `b + 1` and
`b + 2` cups in a sum that is central for the double cup have opposite vectors. -/
theorem vec_add_eq_zero_of_comm_dcup (R : IsRep Φ vec π) (h : Std Φ δ) (hδ : 1 < δ) {k : ℕ}
    {ζ : K} {c : ℕ → V L} (hcm : ∀ a, c a ∈ Hom k k)
    (hsum : HasSum (fun a => vec (rowBox a (c a))) ζ)
    (hc : ∀ w, IsAt k w →
      ⟪ζ, (π [Slice.cap 0, Slice.cap 1] * π w) (vec 1)⟫_ℂ =
        ⟪ζ, (π w * π [Slice.cap 0, Slice.cap 1]) (vec 1)⟫_ℂ) (b : ℕ) :
    vec (c (b + 1) + c (b + 1 + 1)) = 0 := by
  have hcc : c (b + 1) + c (b + 1 + 1) ∈ Hom (L := L) k k := add_mem (hcm _) (hcm _)
  have hall : ∀ u ∈ Hom (L := L) k (2 * (b + 1) + 4 + k),
      ⟪vec (dcupDiff (b + 1) (c (b + 1) + c (b + 1 + 1))), vec u⟫_ℂ = 0 := by
    intro u hu
    unfold Hom at hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, hw, rfl⟩ := hx
      exact R.inner_vec_dcupDiff_eq_zero h hcm hsum b hw (hc w (isAt_of_valid hw (by omega)))
    | zero => rw [map_zero, inner_zero_right]
    | add x y _ _ hx hy => rw [map_add, inner_add_right, hx, hy, add_zero]
    | smul t x _ hx => rw [map_smul, inner_smul_right, hx, mul_zero]
  exact R.vec_eq_zero_of_dcupDiff h hδ b hcc
    (inner_self_eq_zero.1 (hall _ (dcupDiff_mem_hom (b + 1) hcc)))

/-- **Vectors that commute with the double cup.** For a loop parameter greater than `1`, a
vector of the closed span of the rows of cups followed by tangles on `k` strings that is
central for the double cup is the vector of a combination of tangles on `k` strings. -/
theorem exists_eq_vec_of_comm_dcup (R : IsRep Φ vec π) (h : Std Φ δ) (hδ : 1 < δ) (k : ℕ)
    (ζ : K)
    (hζ : ζ ∈ (Submodule.span ℂ
      {η : K | ∃ (a : ℕ) (c : V L), c ∈ Hom k k ∧ η = vec (rowBox a c)}).topologicalClosure)
    (hc : ∀ w, IsAt k w →
      ⟪ζ, (π [Slice.cap 0, Slice.cap 1] * π w) (vec 1)⟫_ℂ =
        ⟪ζ, (π w * π [Slice.cap 0, Slice.cap 1]) (vec 1)⟫_ℂ) :
    ∃ c ∈ Hom (L := L) k k, ζ = vec c := by
  obtain ⟨c, hcm, hsum, hsq⟩ := R.exists_hasSum_rowBox h k hζ
  have hz := R.vec_add_eq_zero_of_comm_dcup h hδ hcm hsum hc
  have hnorm : ∀ a, ‖vec (c (a + 1))‖ = ‖vec (c 1)‖ := by
    intro a
    induction a with
    | zero => rfl
    | succ a ih =>
      have := hz a
      rw [map_add, add_eq_zero_iff_neg_eq] at this
      rw [← this, norm_neg, ih]
  have hr : ‖vec (c 1)‖ ^ 2 ≤ 0 := by
    refine ge_of_tendsto hsq.tendsto_atTop_zero ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with a ha
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' ha
    rw [R.norm_vec_rowBox_sq h (a + 1) (hcm _), hnorm a]
    have h1 : 1 ≤ δ ^ (a + 1) := one_le_pow₀ hδ.le
    nlinarith [sq_nonneg ‖vec (c 1)‖]
  have hr0 : ‖vec (c 1)‖ ^ 2 = 0 := le_antisymm hr (sq_nonneg _)
  have hξ : ∀ a, a ≠ 0 → vec (rowBox a (c a)) = 0 := by
    intro a ha
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
    have := R.norm_vec_rowBox_sq h (a + 1) (hcm (a + 1))
    rw [hnorm a, hr0, mul_zero] at this
    exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 this)
  refine ⟨c 0, hcm 0, ?_⟩
  rw [← rowBox_zero (c 0)]
  exact hsum.unique (hasSum_single 0 hξ)

/-- **The central vectors.** For a loop parameter greater than `1`, a vector in the closure of
the vectors of the boxes of level `k` that is central for the boxes of level `0` is the vector
of a combination of tangles on `k` strings. -/
theorem exists_eq_vec_of_central (R : IsRep Φ vec π) (h : Std Φ δ) (hδ : 1 < δ) (k : ℕ)
    (ζ : K) (hζ : ζ ∈ closure {η : K | ∃ b ∈ levelAlg π k, η = b (vec 1)})
    (hc : ∀ a ∈ levelAlg π 0, ∀ b ∈ levelAlg π k,
      ⟪ζ, (a * b) (vec 1)⟫_ℂ = ⟪ζ, (b * a) (vec 1)⟫_ℂ) :
    ∃ c ∈ Hom (L := L) k k, ζ = vec c := by
  rw [R.setOf_levelAlg_apply_one h k] at hζ
  have hcup : π [Slice.cap 0] ∈ levelAlg π 0 :=
    StarAlgebra.subset_adjoin ℂ _ ⟨_, isAt_cupPow 1, rfl⟩
  have hdcup : π [Slice.cap 0, Slice.cap 1] ∈ levelAlg π 0 :=
    StarAlgebra.subset_adjoin ℂ _ ⟨_, isAt_dcup, rfl⟩
  have hw : ∀ w, IsAt k w → π w ∈ levelAlg π k := fun w hw =>
    StarAlgebra.subset_adjoin ℂ _ ⟨w, hw, rfl⟩
  exact R.exists_eq_vec_of_comm_dcup h hδ k ζ
    (R.mem_closure_of_comm_cup h k ζ hζ fun w hw' => hc _ hcup _ (hw w hw'))
    fun w hw' => hc _ hdcup _ (hw w hw')

end IsRep

end PlanarAlgebraB.GJS
