/-
The Jones projections of the tower of the algebras of boxes.
-/
import Canon.Lemmas.GJS.Levels
import Canon.Lemmas.GJS.TowerWords

/-!
# The Jones projections of the tower of boxes

In the tracial data of a representation of the boxes of a spherical C*-planar algebra with loop
parameter `δ`, the element `δ⁻¹ [cup k, cap k]` of level `k + 2` is a projection that commutes
with the boxes of level `k`, implements the conditional expectation of level `k + 1` onto level
`k`, which closes the last string and divides by `δ`, has the Markov property with the constant
`δ⁻²`, and pulls every box of level `k + 2` down to level `k + 1`.  These are the hypotheses of
`TracialData.isJonesTower_subAlg` for the chain of the levels.

## Main definitions

* `PlanarAlgebraB.GJS.IsRep.jones`: the Jones projections.
* `PlanarAlgebraB.GJS.closeL`, `PlanarAlgebraB.GJS.pullL`: the closure of the last string and the
  pull-down, on combinations of boxes.
* `PlanarAlgebraB.GJS.capRow`: the boxes of level `0` with `2 n` top points joined in pairs,
  whose vectors are orthogonal and not zero.
-/

open scoped ComplexConjugate ComplexOrder InnerProductSpace

namespace PlanarAlgebraB.GJS

universe u v

variable {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, Algebra ℂ (P k)]
  {incl : ∀ k, P k →ₐ[ℂ] P (k + 1)} {Φ : Presentation ℂ L P incl}
  [∀ k, InvolutiveStar (L k)] [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] {δ : ℝ}
  {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {vec : V L →ₗ[ℂ] K} {π : List (Slice L) → K →L[ℂ] K}

omit [∀ k, InvolutiveStar (L k)] in
/-- The tangle `[cup k, cap k]` is a tangle on `k + 2` strings. -/
theorem valid_jonesTangle (k : ℕ) :
    Valid (L := L) false (k + 2) [Slice.cup k, Slice.cap k] (k + 2) :=
  valid_cup_cap false le_rfl

omit [∀ k, InvolutiveStar (L k)] in
/-- The combination of the tangle `[cup k, cap k]` is a combination of tangles on `k + 2`
strings. -/
theorem wd_cup_cap_mem_hom (k : ℕ) :
    (WordCalc.wd [Slice.cup k, Slice.cap k] : V L) ∈ Hom (k + 2) (k + 2) :=
  wd_mem_hom (valid_jonesTangle k)

omit [∀ k, InvolutiveStar (L k)] in
/-- A list of slices that leads from `p` points to `d + p` points is a box of level `p` with
`d` top points. -/
theorem isAt_of_valid_add {p d : ℕ} {w : List (Slice L)} (hw : Valid false p w (d + p)) :
    IsAt p w ∧ deg w = d := by
  have e : deg w = d := by
    rw [deg_of_valid hw]
    omega
  exact ⟨by unfold IsAt; rwa [e], e⟩

omit [∀ k, InvolutiveStar (L k)] in
/-- A box of level `k + 2` followed by the tangle `[cup k, cap k]`, moved to the right of its
top points, is a box of level `k + 2` with the same number of top points. -/
theorem isAt_append_cup_cap {k : ℕ} {x : List (Slice L)} (hx : IsAt (k + 2) x) :
    IsAt (k + 2) (x ++ [Slice.cup (deg x + k), Slice.cap (deg x + k)]) ∧
      deg (x ++ [Slice.cup (deg x + k), Slice.cap (deg x + k)]) = deg x :=
  isAt_of_valid_add (Valid.append hx (valid_jonesTangle (deg x + k)))

omit [∀ k, InvolutiveStar (L k)] in
/-- The combination of a box of level `k` is a combination of boxes of level `k`. -/
theorem wd_mem_boxes {k : ℕ} {x : List (Slice L)} (hx : IsAt k x) :
    (WordCalc.wd x : V L) ∈ boxes k :=
  Submodule.subset_span ⟨x, hx, rfl⟩

/-- The loop parameter, as a complex number, is not zero. -/
theorem delta_ne_zero (h : Std Φ δ) : (δ : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 h.pos.ne'

/-- The combination of boxes with the last string of every box closed around the right. -/
noncomputable def closeL (k : ℕ) : V L →ₗ[ℂ] V L :=
  ofWords fun w => WordCalc.wd (closeW k w)

omit [∀ k, InvolutiveStar (L k)] in
/-- The combination of a box with its last string closed. -/
theorem closeL_wd (k : ℕ) (w : List (Slice L)) :
    closeL k (WordCalc.wd w : V L) = WordCalc.wd (closeW k w) :=
  ofWords_wd _ _

omit [∀ k, InvolutiveStar (L k)] in
/-- Closing the last string sends the combinations of boxes of level `k + 1` to combinations
of boxes of level `k`. -/
theorem closeL_mem_boxes {k : ℕ} {u : V L} (hu : u ∈ boxes (k + 1)) : closeL k u ∈ boxes k := by
  induction hu using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨w, hw, rfl⟩ := hv
    rw [closeL_wd]
    exact wd_mem_boxes (isAt_closeW hw).1
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha

omit [∀ k, InvolutiveStar (L k)] in
/-- On combinations of tangles on `k + 1` strings, closing the last string is the product with
a cap above and a cup below. -/
theorem closeL_of_mem_hom {k : ℕ} {a : V L} (ha : a ∈ Hom (k + 1) (k + 1)) :
    closeL k a = WordCalc.wd [Slice.cap k] * a * WordCalc.wd [Slice.cup k] := by
  induction ha using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨w, hw, rfl⟩ := hv
    have hd : deg w = 0 := by
      rw [deg_of_valid hw]
      omega
    rw [closeL_wd, closeW, hd, zero_add, WordCalc.wd_cons, WordCalc.wd_append, mul_assoc]
  | zero => rw [map_zero, mul_zero, zero_mul]
  | add a b _ _ ha hb => rw [map_add, mul_add, add_mul, ha, hb]
  | smul c a _ ha => rw [map_smul, mul_smul_comm, smul_mul_assoc, ha]

/-- The combination of boxes of level `k + 1` that replaces a combination of boxes of level
`k + 2` in front of the tangle `[cup k, cap k]`. -/
noncomputable def pullL (k : ℕ) : V L →ₗ[ℂ] V L :=
  ofWords fun z => WordCalc.wd (Slice.cap (k + 1) :: (z ++ [Slice.cup (deg z + k)]))

omit [∀ k, InvolutiveStar (L k)] in
/-- The box that replaces a box of level `k + 2` in front of the tangle `[cup k, cap k]`. -/
theorem pullL_wd (k : ℕ) (z : List (Slice L)) :
    pullL k (WordCalc.wd z : V L) =
      WordCalc.wd (Slice.cap (k + 1) :: (z ++ [Slice.cup (deg z + k)])) :=
  ofWords_wd _ _

omit [∀ k, InvolutiveStar (L k)] in
/-- The pull-down sends the combinations of boxes of level `k + 2` to combinations of boxes of
level `k + 1`. -/
theorem pullL_mem_boxes {k : ℕ} {u : V L} (hu : u ∈ boxes (k + 2)) :
    pullL k u ∈ boxes (k + 1) := by
  induction hu using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨z, hz, rfl⟩ := hv
    rw [pullL_wd]
    exact wd_mem_boxes (isAt_pull hz).1
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha

/-- The box of level `0` with `2 n` top points joined in neighbouring pairs. -/
def capRow (n : ℕ) : List (Slice L) :=
  (List.range n).map fun j => Slice.cap (2 * j)

omit [∀ k, InvolutiveStar (L k)] in
/-- The box with `2 n + 2` top points joined in pairs is the box with `2 n` top points
followed by one more cap. -/
theorem capRow_succ (n : ℕ) :
    (capRow (n + 1) : List (Slice L)) = capRow n ++ [Slice.cap (2 * n)] := by
  simp [capRow, List.range_succ]

omit [∀ k, InvolutiveStar (L k)] in
/-- The box with `2 n` top points joined in pairs leads from no point to `2 n` points. -/
theorem valid_capRow (n : ℕ) : Valid (L := L) false 0 (capRow n) (2 * n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [capRow_succ]
    refine ih.append ?_
    simp only [Valid, Slice.Fits, Slice.cap, Slice.top, Slice.bot]
    omega

omit [∀ k, InvolutiveStar (L k)] in
/-- The box with `2 n` top points joined in pairs is a box of level `0` with `2 n` top
points. -/
theorem isAt_capRow (n : ℕ) :
    IsAt 0 (capRow n : List (Slice L)) ∧ deg (capRow n : List (Slice L)) = 2 * n :=
  isAt_of_valid_add (valid_capRow n)

omit [∀ k, InvolutiveStar (L k)] in
/-- A closed loop on the right of `i` strings is a tangle on `i` strings. -/
theorem valid_cap_cup (i : ℕ) : Valid (L := L) false i [Slice.cap i, Slice.cup i] i := by
  simp only [Valid, Slice.Fits, Slice.cap, Slice.cup, Slice.top, Slice.bot]
  omega

/-- The box with `2 n` top points joined in pairs, followed by its reflection, has trace
`δ ^ n`: it consists of `n` closed loops. -/
theorem tau_capRow (h : Std Φ δ) (n : ℕ) :
    tau Φ (capRow n ++ starWord (capRow n)) = (δ : ℂ) ^ n := by
  induction n with
  | zero =>
    have e : tau Φ ([] : List (Slice L)) = 1 := by
      rw [← tauL_wd, WordCalc.wd_nil]
      exact tauL_one h
    rw [pow_zero, ← e]
    rfl
  | succ n ih =>
    have e : (capRow (n + 1) ++ starWord (capRow (n + 1)) : List (Slice L)) =
        capRow n ++ [Slice.cap (2 * n), Slice.cup (2 * n)] ++ starWord (capRow n) := by
      rw [capRow_succ]
      simp [starWord, Slice.star, Slice.cap, Slice.cup]
    have hv : Valid (L := L) false 0
        (capRow n ++ [Slice.cap (2 * n), Slice.cup (2 * n)] ++ starWord (capRow n)) 0 :=
      ((valid_capRow n).append (valid_cap_cup (2 * n))).append (valid_capRow n).star
    have hn := (null_loop h hv).2 1 (one_mem_hom 0)
    rw [mul_one, map_sub, map_smul, tauL_wd, tauL_wd, sub_eq_zero, smul_eq_mul] at hn
    rw [e, hn, ih, pow_succ, mul_comm]

namespace IsRep

/-- The Jones projection of index `k`: the tangle `[cup k, cap k]` on `k + 2` strings divided
by the loop parameter. -/
noncomputable def jones (R : IsRep Φ vec π) (h : Std Φ δ) (k : ℕ) : (R.data h).alg :=
  (δ : ℂ)⁻¹ • R.elt h (WordCalc.wd [Slice.cup k, Slice.cap k])

/-- The levels increase. -/
theorem lev_mono (R : IsRep Φ vec π) (h : Std Φ δ) (k : ℕ) : R.lev h k ≤ R.lev h (k + 1) :=
  fun _ ha => levelAlg_mono π k ha

/-- The Jones projection of index `k` lies in level `k + 2`. -/
theorem jones_mem (R : IsRep Φ vec π) (h : Std Φ δ) (k : ℕ) : R.jones h k ∈ R.lev h (k + 2) :=
  Subalgebra.smul_mem (R.lev h (k + 2)).toSubalgebra
    ((R.mem_lev_iff h).2 ⟨_, hom_le_boxes le_rfl (wd_cup_cap_mem_hom k), rfl⟩) _

/-- The element of a negligible combination of tangles on `k` strings is zero. -/
theorem elt_null (R : IsRep Φ vec π) (h : Std Φ δ) {k : ℕ} {a : V L} (ha : a ∈ Null Φ k k) :
    R.elt h a = 0 :=
  (R.elt_eq_zero_iff h (Null.mem_hom ha)).2 (evL_eq_zero_of_null h ha)

/-- The Jones projections are projections. -/
theorem isStarProjection_jones (R : IsRep Φ vec π) (h : Std Φ δ) (k : ℕ) :
    IsStarProjection (R.jones h k) := by
  have hδ : (δ : ℂ) ≠ 0 := delta_ne_zero h
  have hE := wd_cup_cap_mem_hom (L := L) k
  have hEb : (WordCalc.wd [Slice.cup k, Slice.cap k] : V L) ∈ boxes (k + 2) :=
    hom_le_boxes le_rfl hE
  have hsq : R.elt h (WordCalc.wd [Slice.cup k, Slice.cap k]) *
      R.elt h (WordCalc.wd [Slice.cup k, Slice.cap k]) =
      (δ : ℂ) • R.elt h (WordCalc.wd [Slice.cup k, Slice.cap k]) := by
    have hv : Valid (L := L) false (k + 2)
        ([Slice.cup k] ++ [Slice.cap k, Slice.cup k] ++ [Slice.cap k]) (k + 2) :=
      (valid_jonesTangle k).append (valid_jonesTangle k)
    have e : (WordCalc.wd ([Slice.cup k] ++ [Slice.cap k, Slice.cup k] ++ [Slice.cap k]) : V L) =
        WordCalc.wd [Slice.cup k, Slice.cap k] * WordCalc.wd [Slice.cup k, Slice.cap k] := by
      rw [← WordCalc.wd_append]
      rfl
    have h0 : R.elt h (WordCalc.wd [Slice.cup k, Slice.cap k] *
        WordCalc.wd [Slice.cup k, Slice.cap k] -
        (δ : ℂ) • WordCalc.wd [Slice.cup k, Slice.cap k]) = 0 := by
      rw [← e]
      exact R.elt_null h (null_loop h hv)
    rw [sub_eq_add_neg, ← neg_smul,
      R.elt_add h (hom_le_boxes le_rfl (mul_mem_hom hE hE)) (Submodule.smul_mem _ _ hEb),
      R.elt_mul h hE hE, R.elt_smul h _ hEb, neg_smul, ← sub_eq_add_neg, sub_eq_zero] at h0
    exact h0
  refine ⟨?_, ?_⟩
  · show R.jones h k * R.jones h k = R.jones h k
    rw [jones, smul_mul_smul_comm, hsq, smul_smul, mul_assoc, inv_mul_cancel₀ hδ, mul_one]
  · show star (R.jones h k) = R.jones h k
    rw [jones, star_smul, R.star_elt h hE, starL_wd]
    congr 1
    rw [← Complex.ofReal_inv]
    exact Complex.conj_ofReal _

/-- The trace of the tracial data is the vacuum expectation. -/
theorem tr_apply (R : IsRep Φ vec π) (h : Std Φ δ) (a : (R.data h).alg) :
    (R.data h).tr a = ⟪vec (1 : V L), (a : K →L[ℂ] K) (vec 1)⟫_ℂ :=
  rfl

/-- The operator of the Jones projection. -/
theorem coe_jones (R : IsRep Φ vec π) (h : Std Φ δ) (k : ℕ) :
    ((R.jones h k : (R.data h).alg) : K →L[ℂ] K) =
      (δ : ℂ)⁻¹ • π [Slice.cup k, Slice.cap k] := by
  rw [jones, SetLike.val_smul,
    R.coe_elt h (hom_le_boxes le_rfl (wd_cup_cap_mem_hom k)), piL_wd]

/-- The product of the operator of a box of level `k` with the operator of a tangle on `k`
strings: the tangle is put below the box, moved to the right of its top points. -/
theorem pi_mul_tangle (R : IsRep Φ vec π) (h : Std Φ δ) {k : ℕ} {x c : List (Slice L)}
    (hx : IsAt k x) (hc : Valid false k c k) :
    π x * π c = π (x ++ c.map (Slice.shift (deg x))) := by
  have e := R.piL_mul_right h (d := deg x) (wd_mem_hom hx) (wd_mem_hom hc)
  rwa [piL_wd, piL_wd, shiftL_wd, ← WordCalc.wd_append, piL_wd] at e

/-- The product of the operator of a tangle on `k` strings with the operator of a box of level
`k`: the tangle is put above the box. -/
theorem pi_tangle_mul (R : IsRep Φ vec π) (h : Std Φ δ) {k : ℕ} {c x : List (Slice L)}
    (hc : Valid false k c k) (hx : IsAt k x) : π c * π x = π (c ++ x) := by
  have e := R.piL_mul_left h (wd_mem_hom hc) (wd_mem_boxes hx)
  rwa [piL_wd, piL_wd, ← WordCalc.wd_append, piL_wd] at e

/-- The product of the operator of a box of level `k + 2` with the operator of the tangle
`[cup k, cap k]`. -/
theorem pi_mul_cup_cap (R : IsRep Φ vec π) (h : Std Φ δ) {k : ℕ} {x : List (Slice L)}
    (hx : IsAt (k + 2) x) :
    π x * π [Slice.cup k, Slice.cap k] =
      π (x ++ [Slice.cup (deg x + k), Slice.cap (deg x + k)]) :=
  R.pi_mul_tangle h hx (valid_jonesTangle k)

/-- The vacuum expectation of the product of the operators of two boxes of the same level: the
trace of the top term of their product when they have the same number of top points, and zero
otherwise. -/
theorem inner_one_pi_mul (R : IsRep Φ vec π) (h : Std Φ δ) {k : ℕ} {x y : List (Slice L)}
    (hx : IsAt k x) (hy : IsAt k y) :
    ⟪vec (1 : V L), (π x * π y) (vec 1)⟫_ℂ =
      if deg x = deg y then tau Φ (mulW (deg x) x y) else 0 := by
  rw [R.pi_mul h hx hy, sum_apply, inner_sum]
  have hterm : ∀ i ∈ Finset.range (min (deg x) (deg y) + 1), i ≠ deg x ∨ deg x ≠ deg y →
      ⟪vec (1 : V L), π (mulW i x y) (vec 1)⟫_ℂ = 0 := by
    intro i hi hne
    have hi' : i ≤ min (deg x) (deg y) := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hix := hi'.trans (min_le_left _ _)
    have hiy := hi'.trans (min_le_right _ _)
    refine R.inner_one_pi_eq_zero ⟨k, isAt_mulW hx hy hix hiy⟩ ?_
    rw [deg_mulW hx hy hix hiy]
    omega
  split_ifs with hd
  · rw [Finset.sum_eq_single (deg x)]
    · refine R.inner_one_pi h (k := k) ?_
      have hv := valid_mulW hx hy le_rfl hd.le
      have e : deg x + deg y - 2 * deg x + k = k := by omega
      rwa [e] at hv
    · exact fun i hi hne => hterm i hi (Or.inl hne)
    · intro hnot
      refine absurd (Finset.mem_range.2 ?_) hnot
      rw [← hd, min_self]
      exact Nat.lt_succ_self _
  · exact Finset.sum_eq_zero fun i hi => hterm i hi (Or.inr hd)

/-- The operator of the tangle `[cup k, cap k]` commutes with the operators of the combinations
of boxes of level `k`. -/
theorem pi_cup_cap_comm (R : IsRep Φ vec π) (h : Std Φ δ) {k : ℕ} {u : V L}
    (hu : u ∈ boxes k) :
    π [Slice.cup k, Slice.cap k] * piL π u = piL π u * π [Slice.cup k, Slice.cap k] := by
  induction hu using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨w, hw, rfl⟩ := hv
    have hw2 : IsAt (k + 2) w := hw.mono (by omega)
    have hcw := isAt_of_valid_add (Valid.append (valid_jonesTangle k) hw2)
    rw [piL_wd, R.pi_tangle_mul h (valid_jonesTangle k) hw2, R.pi_mul_cup_cap h hw2]
    refine R.pi_isotopic h hcw.1 ?_
    rw [hcw.2]
    exact isotopic_jones_comm hw
  | zero => rw [map_zero, mul_zero, zero_mul]
  | add a b _ _ ha hb => rw [map_add, mul_add, add_mul, ha, hb]
  | smul c a _ ha => rw [map_smul, mul_smul_comm, smul_mul_assoc, ha]

/-- The Jones projection of index `k` commutes with level `k`. -/
theorem jones_comm (R : IsRep Φ vec π) (h : Std Φ δ) (k : ℕ) :
    ∀ x ∈ R.lev h k, R.jones h k * x = x * R.jones h k := by
  intro x hx
  obtain ⟨u, hu, rfl⟩ := (R.mem_lev_iff h).1 hx
  apply Subtype.ext
  rw [MulMemClass.coe_mul, MulMemClass.coe_mul, R.coe_jones h, R.coe_elt h hu,
    smul_mul_assoc, mul_smul_comm, R.pi_cup_cap_comm h hu]

/-- The vacuum expectation of the product of a box of level `k + 1` with its last string closed
and a box of level `k` is `δ` times the vacuum expectation of the product of the two boxes. -/
theorem inner_one_pi_closeW_mul (R : IsRep Φ vec π) (h : Std Φ δ) {k : ℕ}
    {x b : List (Slice L)} (hx : IsAt (k + 1) x) (hb : IsAt k b) :
    ⟪vec (1 : V L), (π (closeW k x) * π b) (vec 1)⟫_ℂ =
      (δ : ℂ) * ⟪vec (1 : V L), (π x * π b) (vec 1)⟫_ℂ := by
  obtain ⟨hc, hdc⟩ := isAt_closeW hx
  have hb1 : IsAt (k + 1) b := hb.mono (Nat.le_succ k)
  rw [R.inner_one_pi_mul h hc hb, R.inner_one_pi_mul h hx hb1, hdc]
  split_ifs with hd
  · have hiso := isotopic_closeW_mulW hx hb rfl hd.symm
    have hv : Valid false (k + 1) (mulW (deg x) x b) (k + 1) := by
      have hv := valid_mulW hx hb1 le_rfl hd.le
      have e : deg x + deg b - 2 * deg x + (k + 1) = k + 1 := by omega
      rwa [e] at hv
    have hvc : Valid false k (mulW (deg x) (closeW k x) b) k := by
      have hv := valid_mulW hc hb hdc.ge hd.le
      have e : deg (closeW k x) + deg b - 2 * deg x + k = k := by omega
      rwa [e] at hv
    rw [tau_isotopic h hiso hvc, tau_closeRight h hv]
  · rw [mul_zero]

/-- The vacuum expectation of the product of a combination of boxes of level `k + 1` with the
last strings closed and a combination of boxes of level `k` is `δ` times the vacuum expectation
of the product of the two combinations. -/
theorem inner_one_piL_closeL_mul (R : IsRep Φ vec π) (h : Std Φ δ) {k : ℕ} {u v : V L}
    (hu : u ∈ boxes (k + 1)) (hv : v ∈ boxes k) :
    ⟪vec (1 : V L), (piL π (closeL k u) * piL π v) (vec 1)⟫_ℂ =
      (δ : ℂ) * ⟪vec (1 : V L), (piL π u * piL π v) (vec 1)⟫_ℂ := by
  induction hu using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨x, hx, rfl⟩ := ha
    induction hv using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨y, hy, rfl⟩ := hb
      rw [closeL_wd, piL_wd, piL_wd, piL_wd]
      exact R.inner_one_pi_closeW_mul h hx hy
    | zero => simp
    | add b c _ _ hb hc =>
      simp only [map_add, mul_add, add_apply, inner_add_right, hb, hc]
    | smul c b _ hb =>
      simp only [map_smul, mul_smul_comm, smul_apply, inner_smul_right, hb]
      ring
  | zero => simp
  | add a b _ _ ha hb =>
    simp only [map_add, add_mul, add_apply, inner_add_right, ha, hb, mul_add]
  | smul c a _ ha =>
    simp only [map_smul, smul_mul_assoc, smul_apply, inner_smul_right, ha]
    ring

/-- The element of a combination of tangles on `k + 1` strings with the last string closed,
divided by `δ`, has the same traces against level `k` as the element of the combination. -/
theorem tr_closeRight_mul (R : IsRep Φ vec π) (h : Std Φ δ) {k : ℕ} {a : V L}
    (ha : a ∈ Hom (k + 1) (k + 1)) :
    ∀ b ∈ R.lev h k,
      (R.data h).tr (((δ : ℂ)⁻¹ •
        R.elt h (WordCalc.wd [Slice.cap k] * a * WordCalc.wd [Slice.cup k])) * b) =
        (R.data h).tr (R.elt h a * b) := by
  intro b hb
  obtain ⟨v, hv, rfl⟩ := (R.mem_lev_iff h).1 hb
  have hab : a ∈ boxes (k + 1) := hom_le_boxes le_rfl ha
  rw [tr_apply, tr_apply, MulMemClass.coe_mul, MulMemClass.coe_mul, SetLike.val_smul,
    ← closeL_of_mem_hom ha, R.coe_elt h (closeL_mem_boxes hab), R.coe_elt h hv,
    R.coe_elt h hab, smul_mul_assoc, smul_apply, inner_smul_right,
    R.inner_one_piL_closeL_mul h hab hv, ← mul_assoc, inv_mul_cancel₀ (delta_ne_zero h),
    one_mul]

/-- A combination of boxes of level `k + 1` between two copies of the operator of the tangle
`[cup k, cap k]`: the last strings are closed. -/
theorem pi_cup_cap_mul_mul (R : IsRep Φ vec π) (h : Std Φ δ) {k : ℕ} {u : V L}
    (hu : u ∈ boxes (k + 1)) :
    π [Slice.cup k, Slice.cap k] * piL π u * π [Slice.cup k, Slice.cap k] =
      piL π (closeL k u) * π [Slice.cup k, Slice.cap k] := by
  induction hu using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨x, hx, rfl⟩ := hv
    have hx2 : IsAt (k + 2) x := hx.mono (Nat.le_succ _)
    have hEx := isAt_of_valid_add (Valid.append (valid_jonesTangle k) hx2)
    have hEx' := isAt_append_cup_cap hEx.1
    rw [hEx.2] at hEx'
    obtain ⟨hc, hdc⟩ := isAt_closeW hx
    have e₁ := R.pi_mul_cup_cap h hEx.1
    rw [hEx.2] at e₁
    have e₂ := R.pi_mul_cup_cap h (hc.mono (by omega : k ≤ k + 2))
    rw [hdc] at e₂
    rw [closeL_wd, piL_wd, piL_wd, R.pi_tangle_mul h (valid_jonesTangle k) hx2, e₁, e₂]
    refine R.pi_isotopic h hEx'.1 ?_
    rw [hEx'.2]
    exact isotopic_jones_exp hx
  | zero => simp only [map_zero, mul_zero, zero_mul]
  | add a b _ _ ha hb => simp only [map_add, mul_add, add_mul, ha, hb]
  | smul c a _ ha => simp only [map_smul, mul_smul_comm, smul_mul_assoc, ha]

/-- The Jones projection of index `k` implements the conditional expectation of level `k + 1`
onto level `k`. -/
theorem jones_exp (R : IsRep Φ vec π) (h : Std Φ δ) (k : ℕ) :
    ∀ x ∈ R.lev h (k + 1), ∃ y ∈ R.lev h k,
      (∀ b ∈ R.lev h k, (R.data h).tr (y * b) = (R.data h).tr (x * b)) ∧
        R.jones h k * x * R.jones h k = y * R.jones h k := by
  intro x hx
  obtain ⟨u, hu, rfl⟩ := (R.mem_lev_iff h).1 hx
  have hcu := closeL_mem_boxes hu
  refine ⟨(δ : ℂ)⁻¹ • R.elt h (closeL k u), Subalgebra.smul_mem (R.lev h k).toSubalgebra
    ((R.mem_lev_iff h).2 ⟨_, hcu, rfl⟩) _, fun b hb => ?_, ?_⟩
  · obtain ⟨v, hv, rfl⟩ := (R.mem_lev_iff h).1 hb
    rw [tr_apply, tr_apply, MulMemClass.coe_mul, MulMemClass.coe_mul, SetLike.val_smul,
      R.coe_elt h hcu, R.coe_elt h hv, R.coe_elt h hu, smul_mul_assoc, smul_apply,
      inner_smul_right, R.inner_one_piL_closeL_mul h hu hv, ← mul_assoc,
      inv_mul_cancel₀ (delta_ne_zero h), one_mul]
  · apply Subtype.ext
    rw [MulMemClass.coe_mul, MulMemClass.coe_mul, MulMemClass.coe_mul, SetLike.val_smul,
      R.coe_jones h, R.coe_elt h hu, R.coe_elt h hcu, smul_mul_assoc, smul_mul_assoc,
      mul_smul_comm, smul_mul_assoc, mul_smul_comm, R.pi_cup_cap_mul_mul h hu]

/-- The vacuum expectation of the operator of a combination of boxes of level `k + 1` followed
by the operator of the tangle `[cup k, cap k]` is the vacuum expectation of the operator of the
combination, divided by `δ`. -/
theorem inner_one_piL_mul_cup_cap (R : IsRep Φ vec π) (h : Std Φ δ) {k : ℕ} {u : V L}
    (hu : u ∈ boxes (k + 1)) :
    ⟪vec (1 : V L), (piL π u * π [Slice.cup k, Slice.cap k]) (vec 1)⟫_ℂ =
      (δ : ℂ)⁻¹ * ⟪vec (1 : V L), piL π u (vec 1)⟫_ℂ := by
  induction hu using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨x, hx, rfl⟩ := hv
    have hx2 : IsAt (k + 2) x := hx.mono (Nat.le_succ _)
    have hxe := isAt_append_cup_cap hx2
    rw [piL_wd, R.pi_mul_cup_cap h hx2]
    by_cases hd : deg x = 0
    · have hv1 : Valid false (k + 1) x (k + 1) := by
        have hv := hx
        unfold IsAt at hv
        rwa [hd, zero_add] at hv
      have hv2 : Valid false (k + 2) (x ++ [Slice.cup k, Slice.cap k]) (k + 2) := by
        have hv := hx2
        unfold IsAt at hv
        rw [hd, zero_add] at hv
        exact hv.append (valid_jonesTangle k)
      have hiso := isotopic_jones_markov hv1
      have e₁ := tau_closeRight h hv2
      have e₂ := tau_isotopic h hiso (hiso.valid_iff.2 hv1)
      rw [hd, zero_add, R.inner_one_pi h hv2, R.inner_one_pi h hv1, ← e₂, e₁, ← mul_assoc,
        inv_mul_cancel₀ (delta_ne_zero h), one_mul]
    · rw [R.inner_one_pi_eq_zero ⟨k + 2, hxe.1⟩ (by rw [hxe.2]; exact hd),
        R.inner_one_pi_eq_zero ⟨k + 1, hx⟩ hd, mul_zero]
  | zero => simp
  | add a b _ _ ha hb =>
    simp only [map_add, add_mul, add_apply, inner_add_right, ha, hb, mul_add]
  | smul c a _ ha =>
    simp only [map_smul, smul_mul_assoc, smul_apply, inner_smul_right, ha]
    ring

/-- The Markov property of the trace. -/
theorem jones_markov (R : IsRep Φ vec π) (h : Std Φ δ) (k : ℕ) :
    ∀ x ∈ R.lev h (k + 1),
      (R.data h).tr (x * R.jones h k) = ((δ⁻¹ ^ 2 : ℝ) : ℂ) * (R.data h).tr x := by
  intro x hx
  obtain ⟨u, hu, rfl⟩ := (R.mem_lev_iff h).1 hx
  rw [tr_apply, tr_apply, MulMemClass.coe_mul, R.coe_jones h, R.coe_elt h hu, mul_smul_comm,
    smul_apply, inner_smul_right, R.inner_one_piL_mul_cup_cap h hu, ← mul_assoc]
  congr 1
  push_cast
  ring

/-- The operator of a combination of boxes of level `k + 2` in front of the operator of the
tangle `[cup k, cap k]` may be replaced by the operator of its pull-down. -/
theorem piL_pullL_mul (R : IsRep Φ vec π) (h : Std Φ δ) {k : ℕ} {u : V L}
    (hu : u ∈ boxes (k + 2)) :
    piL π (pullL k u) * π [Slice.cup k, Slice.cap k] =
      piL π u * π [Slice.cup k, Slice.cap k] := by
  induction hu using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨z, hz, rfl⟩ := hv
    obtain ⟨hy, hdy⟩ := isAt_pull hz
    have hy2 : IsAt (k + 2) (Slice.cap (k + 1) :: (z ++ [Slice.cup (deg z + k)])) :=
      hy.mono (Nat.le_succ _)
    have hye := isAt_append_cup_cap hy2
    rw [hdy] at hye
    have e₁ := R.pi_mul_cup_cap h hy2
    rw [hdy] at e₁
    rw [pullL_wd, piL_wd, piL_wd, e₁, R.pi_mul_cup_cap h hz]
    refine R.pi_isotopic h hye.1 ?_
    rw [hye.2]
    exact isotopic_jones_pull hz
  | zero => simp only [map_zero, zero_mul]
  | add a b _ _ ha hb => simp only [map_add, add_mul, ha, hb]
  | smul c a _ ha => simp only [map_smul, smul_mul_assoc, ha]

/-- Every element of level `k + 2` in front of the Jones projection of index `k` may be
replaced by an element of level `k + 1`. -/
theorem jones_pull (R : IsRep Φ vec π) (h : Std Φ δ) (k : ℕ) :
    ∀ z ∈ R.lev h (k + 2), ∃ y ∈ R.lev h (k + 1), z * R.jones h k = y * R.jones h k := by
  intro z hz
  obtain ⟨u, hu, rfl⟩ := (R.mem_lev_iff h).1 hz
  refine ⟨R.elt h (pullL k u), (R.mem_lev_iff h).2 ⟨_, pullL_mem_boxes hu, rfl⟩, ?_⟩
  apply Subtype.ext
  rw [MulMemClass.coe_mul, MulMemClass.coe_mul, R.coe_jones h, R.coe_elt h hu,
    R.coe_elt h (pullL_mem_boxes hu), mul_smul_comm, mul_smul_comm, R.piL_pullL_mul h hu]

/-- The vector of the box with `2 n` top points joined in pairs is not zero. -/
theorem vec_capRow_ne_zero (R : IsRep Φ vec π) (h : Std Φ δ) (n : ℕ) :
    vec (WordCalc.wd (capRow n) : V L) ≠ 0 := by
  intro h0
  have hm : (WordCalc.wd (capRow n) : V L) ∈ Hom 0 (2 * n) := wd_mem_hom (valid_capRow n)
  have e := R.norm_vec_sq (WordCalc.wd (capRow n))
  rw [h0, norm_zero, gram_of_mem (Nat.zero_le _) hm hm, starL_wd, ← WordCalc.wd_append,
    tauL_wd, tau_capRow h] at e
  refine pow_ne_zero n (delta_ne_zero h) ?_
  rw [← e]
  simp

/-- The von Neumann algebra of level `0` is infinite-dimensional. -/
theorem not_finiteDimensional_lev_zero (R : IsRep Φ vec π) (h : Std Φ δ) :
    ¬ FiniteDimensional ℂ ((R.data h).subAlg (R.lev h 0)).toStarSubalgebra := by
  refine TracialData.not_finiteDimensional_subAlg (R.lev h 0) (fun b hb h0 => ?_) fun hfin => ?_
  · obtain ⟨u, hu, rfl⟩ := (R.mem_lev_iff h).1 hb
    have h1 : ⟪vec (1 : V L), (star (piL π u) * piL π u) (vec 1)⟫_ℂ = 0 := by
      rw [← R.coe_elt h hu]
      exact h0
    rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, R.piL_vec_one hu, inner_self_eq_zero] at h1
    apply Subtype.ext
    rw [R.coe_elt h hu, (R.piL_eq_zero_iff h hu).2 h1]
    rfl
  · have hmem : ∀ n : ℕ, R.elt h (WordCalc.wd (capRow n)) ∈ R.lev h 0 := fun n =>
      (R.mem_lev_iff h).2 ⟨_, wd_mem_boxes (isAt_capRow n).1, rfl⟩
    let T : R.lev h 0 →ₗ[ℂ] K :=
      { toFun := fun b => ((b : (R.data h).alg) : K →L[ℂ] K) (vec 1)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hli : LinearIndependent ℂ fun n : ℕ =>
        (⟨R.elt h (WordCalc.wd (capRow n)), hmem n⟩ : R.lev h 0) := by
      refine LinearIndependent.of_comp T ?_
      have e : (T ∘ fun n : ℕ => (⟨R.elt h (WordCalc.wd (capRow n)), hmem n⟩ : R.lev h 0)) =
          fun n : ℕ => vec (WordCalc.wd (capRow n) : V L) := by
        funext n
        show ((R.elt h (WordCalc.wd (capRow n)) : (R.data h).alg) : K →L[ℂ] K) (vec 1) = _
        rw [R.coe_elt h (wd_mem_boxes (isAt_capRow n).1),
          R.piL_vec_one (wd_mem_boxes (isAt_capRow n).1)]
      rw [e]
      refine linearIndependent_of_ne_zero_of_inner_eq_zero (fun n => R.vec_capRow_ne_zero h n)
        fun m n hmn => R.inner_vec_wd_eq_zero ?_
      rw [(isAt_capRow m).2, (isAt_capRow n).2]
      omega
    have := hli.finite
    exact not_finite ℕ

end IsRep

end PlanarAlgebraB.GJS
