/-
Root data of Lie superalgebras with a frame: the shape of `osp(2m | 2n)`.
-/
import Canon.Lemmas.LieSuper.Kac.RootDatumBasic

/-!
# Root data with a frame

Let `D` be a root datum of a Lie superalgebra all of whose odd roots have length zero, and let
`x` be an orthogonal family of vectors of one non-zero length, a frame, such that the even
roots that are not orthogonal to the frame are the combinations of the frame with coefficients
in a set `Λ`.  Let an odd root pair with the frame like a combination with coefficients in a
set `M`.  Under conditions on `Λ` and `M` that say that `M` behaves like an orbit of the
reflections in `Λ` (`LieSuperalgebraB.SuperRootDatum.IsFrameSystem`), the odd roots are the sums
of a combination of the frame with coefficients in `M` and of a vector of a set `framePerp` of
vectors orthogonal to the frame, and the even roots are the combinations with coefficients in
`Λ` and the differences of two members of `framePerp`.

For the frame of the even roots `±x i ± x j` and `M` the coefficients of the `±x i`, the set
`framePerp` is an orthogonal frame and its opposite, and the root datum is that of
`osp(2m | 2n)`.

## Main statements

* `LieSuperalgebraB.SuperRootDatum.IsFrameSystem.mem_even_iff`, `mem_odd_iff`: the even and the
  odd roots of a root datum with a frame system.
* `LieSuperalgebraB.SuperRootDatum.isFrameSystem_signPair`: the frame system of the even roots
  `±x i ± x j`.
* `LieSuperalgebraB.SuperRootDatum.exists_isTypeD_of_frame`: a root datum with odd roots of
  length zero only, a frame of even roots `±x i ± x j` and an odd root pairing with the frame
  like some `±x i₀` is of type `osp(2m | 2n)`.
-/

namespace LieSuperalgebraB

namespace SuperRootDatum

open Matrix

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
  {ι : Type*} [Fintype ι]

/-- The combination `∑ k, μ k • x k` of a finite family of vectors. -/
abbrev lc (x : ι → V) (μ : ι → K) : V :=
  Fintype.linearCombination K x μ

/-- The combination of a family of vectors is additive in the coefficients. -/
theorem lc_add (x : ι → V) (μ ν : ι → K) : lc x (μ + ν) = lc x μ + lc x ν :=
  map_add _ _ _

/-- The combination of a family of vectors respects differences of coefficients. -/
theorem lc_sub (x : ι → V) (μ ν : ι → K) : lc x (μ - ν) = lc x μ - lc x ν :=
  map_sub _ _ _

/-- The combination of a family of vectors respects negation of the coefficients. -/
theorem lc_neg (x : ι → V) (μ : ι → K) : lc x (-μ) = -lc x μ :=
  map_neg _ _

/-- The combination of a family of vectors is homogeneous in the coefficients. -/
theorem lc_smul (x : ι → V) (a : K) (μ : ι → K) : lc x (a • μ) = a • lc x μ :=
  map_smul _ _ _

/-- A **frame system** of a root datum: an orthogonal family `x` of vectors of length `c ≠ 0`
and two sets `Λ`, `M` of coefficient vectors such that

* the combinations of the frame with coefficients in `Λ` are even roots, and every even root
  that is not orthogonal to the frame is one of them;
* `M` is stable under `μ ↦ -μ`, its members have the same square sum `q ≠ 0`, and they separate
  the coefficient vectors;
* `M` is connected by the steps `μ ↦ μ - l` with `l ∈ Λ` and `2 μ ⬝ l = l ⬝ l`, and
  `μ + l ∈ M` for `μ ∈ M` and `l ∈ Λ` with `2 μ ⬝ l + l ⬝ l = 0`;
* no `2 μ` with `μ ∈ M` lies in `Λ`, and `M` has two members that are neither equal nor
  opposite, with scalar product different from `q`. -/
structure IsFrameSystem [DecidableEq ι] (D : SuperRootDatum K V) (x : ι → V) (c : K)
    (Λ M : Set (ι → K)) (q : K) : Prop where
  ne_zero : c ≠ 0
  form_x : ∀ i j, D.form (x i) (x j) = if i = j then c else 0
  mem_even : ∀ l ∈ Λ, lc x l ∈ D.even
  exists_of_mem_even : ∀ v ∈ D.even, (∃ k, D.form v (x k) ≠ 0) → ∃ l ∈ Λ, v = lc x l
  neg_mem : ∀ μ ∈ M, -μ ∈ M
  dot_self : ∀ μ ∈ M, μ ⬝ᵥ μ = q
  q_ne_zero : q ≠ 0
  separating : ∀ β : ι → K, (∀ μ ∈ M, μ ⬝ᵥ β = 0) → β = 0
  step : ∀ N : Set (ι → K), (∃ μ ∈ M, μ ∈ N) →
    (∀ μ ∈ M, μ ∈ N → ∀ l ∈ Λ, 2 * (μ ⬝ᵥ l) = l ⬝ᵥ l → μ - l ∈ N) → ∀ μ ∈ M, μ ∈ N
  add_mem : ∀ μ ∈ M, ∀ l ∈ Λ, 2 * (μ ⬝ᵥ l) + l ⬝ᵥ l = 0 → μ + l ∈ M
  two_smul_notMem : ∀ μ ∈ M, (2 : K) • μ ∉ Λ
  exists_pair : ∃ μ ∈ M, ∃ μ' ∈ M, μ' ≠ μ ∧ μ' ≠ -μ ∧ μ ⬝ᵥ μ' ≠ q

/-- The vectors orthogonal to a frame `x` that, added to a combination of the frame with
coefficients in `M`, give an odd root. -/
def framePerp (D : SuperRootDatum K V) (x : ι → V) (M : Set (ι → K)) : Set V :=
  {w | (∀ k, D.form w (x k) = 0) ∧ ∃ μ ∈ M, lc x μ + w ∈ D.odd}

/-- In a root datum all of whose odd roots have length zero, an odd root `b` and an even root
`v` that are not orthogonal have `2 (b, v) = ± (v, v)`, and `b ∓ v` is an odd root. -/
theorem sub_mem_odd_or_add_mem_odd [CharZero K] (D : SuperRootDatum K V)
    (h : ∀ a ∈ D.odd, D.form a a = 0) {b v : V} (hb : b ∈ D.odd) (hv : v ∈ D.even)
    (hbv : D.form b v ≠ 0) :
    (b - v ∈ D.odd ∧ 2 * D.form b v = D.form v v) ∨
      (b + v ∈ D.odd ∧ 2 * D.form b v = -D.form v v) := by
  obtain ⟨n, hn, hmem⟩ := D.exists_int_odd hv hb
  obtain ⟨n', hn', hlo, hhi⟩ := D.exists_int_isotropic hb (h b hb) hv
  obtain rfl : n = n' := D.int_eq_of_mul_form_eq hv (hn.symm.trans hn')
  have hvv := D.form_self_ne_zero v hv
  interval_cases n
  · exfalso
    have h1 : D.form b (-v) = D.form (-v) (-v) := by
      simp only [map_neg, LinearMap.neg_apply, neg_neg]
      have h2 : (2 : K) * D.form b v = 2 * -D.form v v := by
        rw [hn]
        push_cast
        ring
      exact neg_eq_iff_eq_neg.mpr (mul_left_cancel₀ two_ne_zero h2)
    have h3 := D.sub_mem_odd_of_form_eq hb (h b hb) (D.neg_mem_even v hv) h1
    have h4 := h3.2.1
    rw [h _ h3.1] at h4
    simp only [map_neg, LinearMap.neg_apply, neg_neg] at h4
    exact hvv (neg_eq_zero.mp h4.symm)
  · refine Or.inr ⟨?_, by rw [hn]; push_cast; ring⟩
    rwa [neg_smul, one_smul, sub_neg_eq_add] at hmem
  · exfalso
    rw [Int.cast_zero, zero_mul] at hn
    exact hbv ((mul_eq_zero.mp hn).resolve_left two_ne_zero)
  · refine Or.inl ⟨?_, by rw [hn]; push_cast; ring⟩
    rwa [one_smul] at hmem
  · exfalso
    have h1 : D.form b v = D.form v v := by
      have h2 : (2 : K) * D.form b v = 2 * D.form v v := by
        rw [hn]
        push_cast
        ring
      exact mul_left_cancel₀ two_ne_zero h2
    have h3 := D.sub_mem_odd_of_form_eq hb (h b hb) hv h1
    have h4 := h3.2.1
    rw [h _ h3.1] at h4
    exact hvv (neg_eq_zero.mp h4.symm)

namespace IsFrameSystem

variable {D : SuperRootDatum K V} {x : ι → V} {c q : K} {Λ M : Set (ι → K)}

/-- The pairing of a vector with a combination of the frame, term by term. -/
theorem form_left (v : V) (l : ι → K) : D.form v (lc x l) = ∑ k, l k * D.form v (x k) := by
  rw [lc, Fintype.linearCombination_apply, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul]

/-- A vector orthogonal to the frame is orthogonal to every combination of the frame. -/
theorem form_left_eq_zero {v : V} (hv : ∀ k, D.form v (x k) = 0) (l : ι → K) :
    D.form v (lc x l) = 0 := by
  rw [form_left]
  exact Finset.sum_eq_zero fun k _ => by rw [hv, mul_zero]

/-- Every combination of the frame is orthogonal to a vector orthogonal to the frame. -/
theorem form_right_eq_zero {v : V} (hv : ∀ k, D.form v (x k) = 0) (l : ι → K) :
    D.form (lc x l) v = 0 := by
  rw [D.form_symm]
  exact form_left_eq_zero hv l

variable [DecidableEq ι]

/-- The pairing of a combination of the frame with a frame vector is its coefficient there
times the length `c` of the frame. -/
theorem form_lc_x (hF : D.IsFrameSystem x c Λ M q) (l : ι → K) (k : ι) :
    D.form (lc x l) (x k) = l k * c := by
  rw [D.form_symm, form_left]
  simp only [hF.form_x, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- The pairing of two combinations of the frame is the dot product of their coefficient
vectors times the length `c` of the frame. -/
theorem form_lc_lc (hF : D.IsFrameSystem x c Λ M q) (l l' : ι → K) :
    D.form (lc x l) (lc x l') = (l ⬝ᵥ l') * c := by
  rw [form_left, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by rw [hF.form_lc_x]; ring

/-- The pairing of two sums of a combination of the frame and a vector orthogonal to it. -/
theorem form_add_add (hF : D.IsFrameSystem x c Λ M q) {w w' : V}
    (hw : ∀ k, D.form w (x k) = 0) (hw' : ∀ k, D.form w' (x k) = 0) (l l' : ι → K) :
    D.form (lc x l + w) (lc x l' + w') = (l ⬝ᵥ l') * c + D.form w w' := by
  simp only [map_add, LinearMap.add_apply]
  rw [hF.form_lc_lc, form_left_eq_zero hw, form_right_eq_zero hw', add_zero, zero_add]

/-- An even root with a non-zero part in the frame has no other part. -/
theorem eq_zero_of_add_mem_even (hF : D.IsFrameSystem x c Λ M q) {l : ι → K} {w : V}
    (hv : lc x l + w ∈ D.even) (hw : ∀ k, D.form w (x k) = 0) (hl : l ≠ 0) :
    l ∈ Λ ∧ w = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, l k ≠ 0 := Function.ne_iff.mp hl
  have hpair : ∀ k, D.form (lc x l + w) (x k) = l k * c := fun k => by
    rw [map_add, LinearMap.add_apply, hF.form_lc_x, hw, add_zero]
  obtain ⟨l', hl', hv'⟩ := hF.exists_of_mem_even _ hv
    ⟨k, by rw [hpair]; exact mul_ne_zero hk hF.ne_zero⟩
  have hll : l' = l := by
    funext k
    have h1 := hpair k
    rw [hv', hF.form_lc_x] at h1
    exact mul_right_cancel₀ hF.ne_zero h1
  rw [hll] at hl' hv'
  exact ⟨hl', by rwa [add_eq_left] at hv'⟩

variable [CharZero K]

/-- Every combination of the frame with coefficients in `M` gives an odd root with a member of
`framePerp`. -/
theorem lc_add_mem_odd (hF : D.IsFrameSystem x c Λ M q) {w : V} (hw : w ∈ D.framePerp x M)
    {μ : ι → K} (hμ : μ ∈ M) : lc x μ + w ∈ D.odd := by
  obtain ⟨hwx, μ₁, hμ₁, hw₁⟩ := hw
  refine hF.step {μ | lc x μ + w ∈ D.odd} ⟨μ₁, hμ₁, hw₁⟩ (fun ν _ hνN l hl h2 => ?_) μ hμ
  have he := hF.mem_even l hl
  have hn : 2 * D.form (lc x ν + w) (lc x l) = ((1 : ℤ) : K) * D.form (lc x l) (lc x l) := by
    rw [map_add, LinearMap.add_apply, hF.form_lc_lc, hF.form_lc_lc, form_left_eq_zero hwx,
      add_zero, Int.cast_one, one_mul, ← mul_assoc, h2]
  have h3 := D.sub_mem_odd_of_pos he hνN hn one_pos
  have e : lc x (ν - l) + w = lc x ν + w - lc x l := by
    rw [lc_sub]
    abel
  show lc x (ν - l) + w ∈ D.odd
  rw [e]
  exact h3

omit [CharZero K] in
/-- The parts orthogonal to the frame of the odd roots are closed under negation. -/
theorem neg_mem_framePerp (hF : D.IsFrameSystem x c Λ M q) {w : V}
    (hw : w ∈ D.framePerp x M) : -w ∈ D.framePerp x M := by
  obtain ⟨hwx, μ, hμ, hb⟩ := hw
  refine ⟨fun k => by rw [map_neg, LinearMap.neg_apply, hwx, neg_zero], -μ, hF.neg_mem μ hμ, ?_⟩
  have h1 := D.neg_mem_odd _ hb
  rwa [neg_add, ← lc_neg] at h1

variable (h : ∀ a ∈ D.odd, D.form a a = 0)

include h

omit [CharZero K] in
/-- When all odd roots are isotropic, the parts orthogonal to the frame of the odd roots all
have length `-(q * c)`. -/
theorem form_self_of_mem_framePerp (hF : D.IsFrameSystem x c Λ M q) {w : V}
    (hw : w ∈ D.framePerp x M) : D.form w w = -(q * c) := by
  obtain ⟨hwx, μ, hμ, hb⟩ := hw
  have h1 := h _ hb
  rw [hF.form_add_add hwx hwx, hF.dot_self μ hμ] at h1
  exact eq_neg_of_add_eq_zero_right h1

/-- Two odd roots with different, non-opposite parts in the frame that are not orthogonal have
equal or opposite parts orthogonal to the frame. -/
theorem eq_or_eq_neg_of_form_ne_zero (hF : D.IsFrameSystem x c Λ M q) {w w' : V}
    (hw : w ∈ D.framePerp x M) (hw' : w' ∈ D.framePerp x M) {μ μ' : ι → K} (hμ : μ ∈ M)
    (hμ' : μ' ∈ M) (hne : μ' ≠ μ) (hne' : μ' ≠ -μ)
    (hf : (μ ⬝ᵥ μ') * c + D.form w w' ≠ 0) : w' = w ∨ w' = -w := by
  have hb := hF.lc_add_mem_odd hw hμ
  have hb' := hF.lc_add_mem_odd hw' hμ'
  have hf' : D.form (lc x μ + w) (lc x μ' + w') ≠ 0 := by
    rwa [hF.form_add_add hw.1 hw'.1]
  rcases D.isotropic_odd _ hb (h _ hb) _ hb' hf' with ⟨hev, -⟩ | ⟨hev, -⟩
  · right
    have e : lc x μ' + w' + (lc x μ + w) = lc x (μ' + μ) + (w' + w) := by
      rw [lc_add]
      abel
    rw [e] at hev
    have h1 := (hF.eq_zero_of_add_mem_even hev
      (fun k => by rw [map_add, LinearMap.add_apply, hw'.1, hw.1, add_zero])
      (fun h0 => hne' (eq_neg_of_add_eq_zero_left h0))).2
    exact eq_neg_of_add_eq_zero_left h1
  · left
    have e : lc x μ' + w' - (lc x μ + w) = lc x (μ' - μ) + (w' - w) := by
      rw [lc_sub]
      abel
    rw [e] at hev
    have h1 := (hF.eq_zero_of_add_mem_even hev
      (fun k => by rw [map_sub, LinearMap.sub_apply, hw'.1, hw.1, sub_zero])
      (fun h0 => hne (sub_eq_zero.mp h0))).2
    exact sub_eq_zero.mp h1

/-- When all odd roots are isotropic, two different parts orthogonal to the frame of odd roots
do not pair to `-(q * c)`, the length of each of them. -/
theorem form_ne_of_ne (hF : D.IsFrameSystem x c Λ M q) {w w' : V}
    (hw : w ∈ D.framePerp x M) (hw' : w' ∈ D.framePerp x M) (hne : w' ≠ w) :
    D.form w w' ≠ -(q * c) := by
  intro hf
  obtain ⟨μ, hμ, μ', hμ', h1, h2, h3⟩ := hF.exists_pair
  have h4 : (μ ⬝ᵥ μ') * c + D.form w w' ≠ 0 := by
    rw [hf, ← sub_eq_add_neg, ← sub_mul]
    exact mul_ne_zero (sub_ne_zero.mpr h3) hF.ne_zero
  rcases hF.eq_or_eq_neg_of_form_ne_zero h hw hw' hμ hμ' h1 h2 h4 with h5 | h5
  · exact hne h5
  · rw [h5, map_neg, hF.form_self_of_mem_framePerp h hw, neg_neg] at hf
    have h6 : (2 : K) * (q * c) = 0 := by linear_combination hf
    exact mul_ne_zero hF.q_ne_zero hF.ne_zero ((mul_eq_zero.mp h6).resolve_left two_ne_zero)

/-- The difference of two members of `framePerp` is an even root. -/
theorem sub_mem_even (hF : D.IsFrameSystem x c Λ M q) {w w' : V}
    (hw : w ∈ D.framePerp x M) (hw' : w' ∈ D.framePerp x M) (hne : w' ≠ w) :
    w' - w ∈ D.even := by
  obtain ⟨μ, hμ, -⟩ := hF.exists_pair
  have hb := hF.lc_add_mem_odd hw hμ
  have hb' := hF.lc_add_mem_odd hw' hμ
  have hf' : D.form (lc x μ + w) (lc x μ + w') ≠ 0 := by
    rw [hF.form_add_add hw.1 hw'.1, hF.dot_self μ hμ]
    intro h0
    exact hF.form_ne_of_ne h hw hw' hne (eq_neg_of_add_eq_zero_right h0)
  rcases D.isotropic_odd _ hb (h _ hb) _ hb' hf' with ⟨hev, -⟩ | ⟨hev, -⟩
  · exfalso
    have e : lc x μ + w' + (lc x μ + w) = lc x ((2 : K) • μ) + (w' + w) := by
      rw [lc_smul, two_smul]
      abel
    rw [e] at hev
    have hμ0 : (2 : K) • μ ≠ 0 := by
      intro h0
      have h1 : μ = 0 := (smul_eq_zero.mp h0).resolve_left two_ne_zero
      have h2 := hF.dot_self μ hμ
      rw [h1, dotProduct_zero] at h2
      exact hF.q_ne_zero h2.symm
    exact hF.two_smul_notMem μ hμ (hF.eq_zero_of_add_mem_even hev
      (fun k => by rw [map_add, LinearMap.add_apply, hw'.1, hw.1, add_zero]) hμ0).1
  · have e : lc x μ + w' - (lc x μ + w) = w' - w := by abel
    rwa [e] at hev

/-- An even root is a combination of the frame, or a difference of two members of `framePerp`,
or it is orthogonal to the frame and to `framePerp`. -/
theorem even_cases (hF : D.IsFrameSystem x c Λ M q) {v : V} (hv : v ∈ D.even) :
    (∃ l ∈ Λ, v = lc x l) ∨
      (∃ w ∈ D.framePerp x M, ∃ w' ∈ D.framePerp x M, w' ≠ w ∧ v = w' - w) ∨
      ((∀ k, D.form v (x k) = 0) ∧ ∀ w ∈ D.framePerp x M, D.form v w = 0) := by
  by_cases hk : ∃ k, D.form v (x k) ≠ 0
  · exact Or.inl (hF.exists_of_mem_even v hv hk)
  push Not at hk
  by_cases hT : ∃ w ∈ D.framePerp x M, D.form v w ≠ 0
  · obtain ⟨w, hw, hvw⟩ := hT
    refine Or.inr (Or.inl ?_)
    obtain ⟨μ, hμ, -⟩ := hF.exists_pair
    have hb := hF.lc_add_mem_odd hw hμ
    have hbv0 : D.form (lc x μ + w) v ≠ 0 := by
      rwa [map_add, LinearMap.add_apply, form_right_eq_zero hk, zero_add, D.form_symm]
    have hv0 : v ≠ 0 := D.ne_zero_of_mem_even hv
    rcases D.sub_mem_odd_or_add_mem_odd h hb hv hbv0 with ⟨h1, -⟩ | ⟨h1, -⟩
    · have hw' : w - v ∈ D.framePerp x M :=
        ⟨fun k => by rw [map_sub, LinearMap.sub_apply, hw.1, hk, sub_zero], μ, hμ, by
          rwa [← add_sub_assoc]⟩
      exact ⟨w - v, hw', w, hw, fun h0 => hv0 (by rw [← sub_eq_zero.mpr h0]; abel), by abel⟩
    · have hw' : w + v ∈ D.framePerp x M :=
        ⟨fun k => by rw [map_add, LinearMap.add_apply, hw.1, hk, add_zero], μ, hμ, by
          rwa [← add_assoc]⟩
      exact ⟨w, hw, w + v, hw', fun h0 => hv0 (by rw [← sub_eq_zero.mpr h0]; abel), by abel⟩
  · push Not at hT
    exact Or.inr (Or.inr ⟨hk, hT⟩)

/-- The sum of an even root and of an odd root with a part in the frame, if it is an odd root,
has a part in the frame. -/
theorem exists_eq_of_add_mem_odd (hF : D.IsFrameSystem x c Λ M q) {e : V} (he : e ∈ D.even)
    {μ : ι → K} (hμ : μ ∈ M) {w : V} (hw : w ∈ D.framePerp x M)
    (hb : e + (lc x μ + w) ∈ D.odd) :
    ∃ μ' ∈ M, ∃ w' ∈ D.framePerp x M, e + (lc x μ + w) = lc x μ' + w' := by
  rcases hF.even_cases h he with ⟨l, hl, rfl⟩ | ⟨w₁, hw₁, w₂, hw₂, -, rfl⟩ | ⟨hex, heT⟩
  · have e1 : lc x l + (lc x μ + w) = lc x (μ + l) + w := by
      rw [lc_add]
      abel
    rw [e1] at hb ⊢
    have h1 := h _ hb
    rw [hF.form_add_add hw.1 hw.1, hF.form_self_of_mem_framePerp h hw] at h1
    have h3 : (μ + l) ⬝ᵥ (μ + l) = q := by
      have h4 : ((μ + l) ⬝ᵥ (μ + l) - q) * c = 0 := by linear_combination h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_right hF.ne_zero)
    have h2 : 2 * (μ ⬝ᵥ l) + l ⬝ᵥ l = 0 := by
      rw [add_dotProduct, dotProduct_add, dotProduct_add, hF.dot_self μ hμ,
        dotProduct_comm l μ] at h3
      linear_combination h3
    exact ⟨μ + l, hF.add_mem μ hμ l hl h2, w, hw, rfl⟩
  · have e1 : w₂ - w₁ + (lc x μ + w) = lc x μ + (w + w₂ - w₁) := by abel
    rw [e1] at hb ⊢
    refine ⟨μ, hμ, w + w₂ - w₁, ⟨fun k => ?_, μ, hμ, hb⟩, rfl⟩
    rw [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, hw.1, hw₁.1, hw₂.1, add_zero,
      sub_zero]
  · exfalso
    have ha₁ := hF.lc_add_mem_odd hw hμ
    have h2 : D.form e (lc x μ + w) = 0 := by
      rw [map_add, form_left_eq_zero hex, heT w hw, add_zero]
    have h1 := h _ hb
    simp only [map_add, LinearMap.add_apply] at h1 h2
    have h3 := h _ ha₁
    simp only [map_add, LinearMap.add_apply] at h3
    have h4 : D.form (lc x μ) e + D.form w e = 0 := by
      rw [D.form_symm (lc x μ) e, D.form_symm w e]
      exact h2
    exact D.form_self_ne_zero e he (by linear_combination h1 - h2 - h3 - h4)

/-- An odd root has a part in the frame, or it is orthogonal to the frame and to
`framePerp`. -/
theorem odd_cases (hF : D.IsFrameSystem x c Λ M q) (hne : (D.framePerp x M).Nonempty) {b : V}
    (hb : b ∈ D.odd) :
    (∃ μ ∈ M, ∃ w ∈ D.framePerp x M, b = lc x μ + w) ∨
      ((∀ k, D.form b (x k) = 0) ∧ ∀ w ∈ D.framePerp x M, D.form b w = 0) := by
  by_cases hO : ∃ μ ∈ M, ∃ w ∈ D.framePerp x M, D.form (lc x μ + w) b ≠ 0
  · obtain ⟨μ, hμ, w, hw, hbw⟩ := hO
    left
    have ha₁ := hF.lc_add_mem_odd hw hμ
    rcases D.isotropic_odd _ ha₁ (h _ ha₁) b hb hbw with ⟨hev, -⟩ | ⟨hev, -⟩
    · have e1 : b = (b + (lc x μ + w)) + (lc x (-μ) + -w) := by
        rw [lc_neg]
        abel
      rw [e1]
      exact hF.exists_eq_of_add_mem_odd h hev (hF.neg_mem μ hμ) (hF.neg_mem_framePerp hw)
        (e1 ▸ hb)
    · have e1 : b = (b - (lc x μ + w)) + (lc x μ + w) := by abel
      rw [e1]
      exact hF.exists_eq_of_add_mem_odd h hev hμ hw (e1 ▸ hb)
  · push Not at hO
    right
    have hT : ∀ w ∈ D.framePerp x M, D.form b w = 0 := by
      intro w hw
      obtain ⟨μ, hμ, -⟩ := hF.exists_pair
      have h1 := hO μ hμ w hw
      have h2 := hO (-μ) (hF.neg_mem μ hμ) w hw
      rw [lc_neg] at h2
      simp only [map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply] at h1 h2
      have h3 : (2 : K) * D.form w b = 0 := by linear_combination h1 + h2
      rw [D.form_symm]
      exact (mul_eq_zero.mp h3).resolve_left two_ne_zero
    refine ⟨fun k => ?_, hT⟩
    obtain ⟨w₀, hw₀⟩ := hne
    have hβ := hF.separating (fun k => D.form b (x k)) fun μ hμ => by
      have h1 := hO μ hμ w₀ hw₀
      rw [map_add, LinearMap.add_apply, D.form_symm w₀ b, hT w₀ hw₀, add_zero, D.form_symm,
        form_left] at h1
      exact h1
    exact congrFun hβ k

/-- Every root is a combination of the frame with coefficients in `Λ`, a difference of two
members of `framePerp`, or the sum of a combination of the frame with coefficients in `M` and
of a member of `framePerp`. -/
theorem cases_of_mem (hF : D.IsFrameSystem x c Λ M q) (hne : (D.framePerp x M).Nonempty)
    {b : V} (hb : b ∈ D.even ∪ D.odd) :
    (∃ l ∈ Λ, b = lc x l) ∨
      (∃ w ∈ D.framePerp x M, ∃ w' ∈ D.framePerp x M, w' ≠ w ∧ b = w' - w) ∨
      ∃ μ ∈ M, ∃ w ∈ D.framePerp x M, b = lc x μ + w := by
  obtain ⟨w₀, hw₀⟩ := hne
  obtain ⟨μ₀, hμ₀, -⟩ := hF.exists_pair
  have ha₀ := hF.lc_add_mem_odd hw₀ hμ₀
  refine D.mem_of_orthogonal {v | (∃ l ∈ Λ, v = lc x l) ∨
      (∃ w ∈ D.framePerp x M, ∃ w' ∈ D.framePerp x M, w' ≠ w ∧ v = w' - w) ∨
      ∃ μ ∈ M, ∃ w ∈ D.framePerp x M, v = lc x μ + w} (fun a haS _ b' hb'S hb' => ?_)
    (lc x μ₀ + w₀) (Or.inr (Or.inr ⟨μ₀, hμ₀, w₀, hw₀, rfl⟩)) (Or.inr ha₀) b hb
  have hperp : (∀ k, D.form b' (x k) = 0) ∧ ∀ w ∈ D.framePerp x M, D.form b' w = 0 := by
    rcases hb' with hb' | hb'
    · rcases hF.even_cases h hb' with h1 | h1 | h1
      · exact absurd (Or.inl h1) hb'S
      · exact absurd (Or.inr (Or.inl h1)) hb'S
      · exact h1
    · rcases hF.odd_cases h ⟨w₀, hw₀⟩ hb' with h1 | h1
      · exact absurd (Or.inr (Or.inr h1)) hb'S
      · exact h1
  rw [D.form_symm]
  rcases haS with ⟨l, -, rfl⟩ | ⟨w, hw, w', hw', -, rfl⟩ | ⟨μ, -, w, hw, rfl⟩
  · exact form_left_eq_zero hperp.1 l
  · rw [map_sub, hperp.2 w' hw', hperp.2 w hw, sub_zero]
  · rw [map_add, form_left_eq_zero hperp.1, hperp.2 w hw, add_zero]

/-- The even roots of a root datum with a frame system. -/
theorem mem_even_iff (hF : D.IsFrameSystem x c Λ M q) (hne : (D.framePerp x M).Nonempty)
    (v : V) : v ∈ D.even ↔ (∃ l ∈ Λ, v = lc x l) ∨
      ∃ w ∈ D.framePerp x M, ∃ w' ∈ D.framePerp x M, w' ≠ w ∧ v = w' - w := by
  refine ⟨fun hv => ?_, fun hv => ?_⟩
  · rcases hF.cases_of_mem h hne (Or.inl hv) with h1 | h1 | ⟨μ, hμ, w, hw, rfl⟩
    · exact Or.inl h1
    · exact Or.inr h1
    · exact absurd (hF.lc_add_mem_odd hw hμ) (D.notMem_odd _ hv)
  · rcases hv with ⟨l, hl, rfl⟩ | ⟨w, hw, w', hw', hne', rfl⟩
    · exact hF.mem_even l hl
    · exact hF.sub_mem_even h hw hw' hne'

/-- The odd roots of a root datum with a frame system. -/
theorem mem_odd_iff (hF : D.IsFrameSystem x c Λ M q) (hne : (D.framePerp x M).Nonempty)
    (v : V) : v ∈ D.odd ↔ ∃ μ ∈ M, ∃ w ∈ D.framePerp x M, v = lc x μ + w := by
  refine ⟨fun hv => ?_, fun hv => ?_⟩
  · rcases hF.cases_of_mem h hne (Or.inr hv) with ⟨l, hl, rfl⟩ | ⟨w, hw, w', hw', hne', rfl⟩ | h1
    · exact absurd hv (D.notMem_odd _ (hF.mem_even l hl))
    · exact absurd hv (D.notMem_odd _ (hF.sub_mem_even h hw hw' hne'))
    · exact h1
  · obtain ⟨μ, hμ, w, hw, rfl⟩ := hv
    exact hF.lc_add_mem_odd hw hμ

omit h in
/-- The set `framePerp` is finite. -/
theorem finite_framePerp (hF : D.IsFrameSystem x c Λ M q) : (D.framePerp x M).Finite := by
  obtain ⟨μ, hμ, -⟩ := hF.exists_pair
  refine Set.Finite.of_finite_image (D.finite_odd.subset ?_)
    (add_right_injective (lc x μ)).injOn
  rintro _ ⟨w, hw, rfl⟩
  exact hF.lc_add_mem_odd hw hμ

/-- The pairing of two members of `framePerp` that are neither equal nor opposite. -/
theorem form_eq_of_ne_of_ne_neg (hF : D.IsFrameSystem x c Λ M q) {w w' : V}
    (hw : w ∈ D.framePerp x M) (hw' : w' ∈ D.framePerp x M) (hne : w' ≠ w) (hne' : w' ≠ -w)
    {μ μ' : ι → K} (hμ : μ ∈ M) (hμ' : μ' ∈ M) (hμμ' : μ' ≠ μ) (hμμ'' : μ' ≠ -μ) :
    D.form w w' = -((μ ⬝ᵥ μ') * c) := by
  by_contra hf
  rcases hF.eq_or_eq_neg_of_form_ne_zero h hw hw' hμ hμ' hμμ' hμμ''
    (fun h0 => hf (eq_neg_of_add_eq_zero_right h0)) with h1 | h1
  · exact hne h1
  · exact hne' h1

end IsFrameSystem

/-! ### The frame of the even roots `±x i ± x j` -/

/-- A finite set `T` none of whose members is its own opposite has a finite subset `S` without
opposite members such that every member of `T` or its opposite is in `S`. -/
theorem _root_.Set.Finite.exists_finset_neg_notMem {α : Type*} [InvolutiveNeg α] {T : Set α}
    (hT : T.Finite) (h0 : ∀ w ∈ T, w ≠ -w) :
    ∃ S : Finset α, (∀ w ∈ S, w ∈ T) ∧ (∀ w ∈ S, -w ∉ S) ∧ ∀ w ∈ T, w ∈ S ∨ -w ∈ S := by
  classical
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image
    (hT.toFinset.powerset.filter fun S => ∀ w ∈ S, -w ∉ S) Finset.card ⟨∅, by simp⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hS
  refine ⟨S, fun w hw => hT.mem_toFinset.mp (hS.1 hw), hS.2, fun w hw => ?_⟩
  by_contra hcon
  push Not at hcon
  have h1 : insert w S ∈ hT.toFinset.powerset.filter fun S => ∀ w ∈ S, -w ∉ S := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.insert_subset (hT.mem_toFinset.mpr hw) hS.1, fun v hv => ?_⟩
    rw [Finset.mem_insert] at hv ⊢
    rcases hv with rfl | hv
    · rintro (h2 | h2)
      · exact h0 v hw h2.symm
      · exact hcon.2 h2
    · rintro (h2 | h2)
      · exact hcon.2 (by rw [← h2, neg_neg]; exact hv)
      · exact hS.2 v hv h2
  have h2 := hmax _ h1
  rw [Finset.card_insert_of_notMem hcon.1] at h2
  omega

variable [DecidableEq ι]

/-- The combination of the frame with a single non-zero coefficient is a multiple of a frame
vector. -/
theorem lc_single (x : ι → V) (i : ι) (s : K) : lc x (Pi.single i s) = s • x i :=
  Fintype.linearCombination_apply_single K x i s

/-- The dot product of two coefficient vectors with a single non-zero coefficient each. -/
theorem single_dotProduct_single (i j : ι) (s t : K) :
    Pi.single i s ⬝ᵥ Pi.single j t = if i = j then s * t else 0 := by
  rw [single_dotProduct, Pi.single_apply, mul_ite, mul_zero]

variable (K ι) in
/-- The coefficient vectors with one coefficient `1` or `-1` and the others zero. -/
def signSingle : Set (ι → K) :=
  {μ | ∃ i, ∃ s : K, IsSign s ∧ μ = Pi.single i s}

variable (K ι) in
/-- The coefficient vectors with two coefficients `1` or `-1` and the others zero. -/
def signPair : Set (ι → K) :=
  {l | ∃ i j, ∃ s t : K, i ≠ j ∧ IsSign s ∧ IsSign t ∧ l = Pi.single i s + Pi.single j t}

/-- The opposite of a sign is a sign. -/
private theorem isSign_neg {s : K} (hs : IsSign s) : IsSign (-s) :=
  hs.elim (fun h => Or.inr (by rw [h])) fun h => Or.inl (by rw [h, neg_neg])

/-- The square of a sign is `1`. -/
private theorem isSign_mul_self {s : K} (hs : IsSign s) : s * s = 1 := by
  rcases hs with rfl | rfl <;> ring

/-- An orthogonal frame `x` of at least two vectors of a non-zero length such that the even
roots not orthogonal to it are the `±x i ± x j` is a frame system with the coefficient vectors
of the `±x i`. -/
theorem isFrameSystem_signPair [CharZero K] (D : SuperRootDatum K V) {x : ι → V} {c : K}
    (hc : c ≠ 0) (hxx : ∀ i j, D.form (x i) (x j) = if i = j then c else 0)
    (hmem : ∀ i j, i ≠ j → ∀ s t : K, IsSign s → IsSign t → s • x i + t • x j ∈ D.even)
    (hPhi : ∀ v ∈ D.even, (∃ i, D.form v (x i) ≠ 0) →
      ∃ i j, ∃ s t : K, i ≠ j ∧ IsSign s ∧ IsSign t ∧ v = s • x i + t • x j)
    {i₀ i₁ : ι} (h01 : i₀ ≠ i₁) :
    D.IsFrameSystem x c (signPair K ι) (signSingle K ι) 1 where
  ne_zero := hc
  form_x := hxx
  mem_even := by
    rintro l ⟨i, j, s, t, hij, hs, ht, rfl⟩
    rw [lc_add, lc_single, lc_single]
    exact hmem i j hij s t hs ht
  exists_of_mem_even := fun v hv hk => by
    obtain ⟨i, j, s, t, hij, hs, ht, rfl⟩ := hPhi v hv hk
    exact ⟨_, ⟨i, j, s, t, hij, hs, ht, rfl⟩, by rw [lc_add, lc_single, lc_single]⟩
  neg_mem := by
    rintro μ ⟨i, s, hs, rfl⟩
    exact ⟨i, -s, isSign_neg hs, by rw [Pi.single_neg]⟩
  dot_self := by
    rintro μ ⟨i, s, hs, rfl⟩
    rw [single_dotProduct_single, if_pos rfl]
    exact isSign_mul_self hs
  q_ne_zero := one_ne_zero
  separating := fun β hβ => by
    funext i
    have h1 := hβ (Pi.single i 1) ⟨i, 1, Or.inl rfl, rfl⟩
    rwa [single_one_dotProduct] at h1
  step := by
    rintro N ⟨μ₀, hμ₀, hμ₀N⟩ hN
    have key : ∀ i j (s t : K), i ≠ j → IsSign s → IsSign t → Pi.single i s ∈ N →
        Pi.single j t ∈ N := by
      intro i j s t hij hs ht hi
      have h1 := hN _ ⟨i, s, hs, rfl⟩ hi _ ⟨i, j, s, -t, hij, hs, isSign_neg ht, rfl⟩ (by
        simp only [dotProduct_add, add_dotProduct, single_dotProduct_single, ↓reduceIte,
          if_neg hij, if_neg (Ne.symm hij)]
        linear_combination isSign_mul_self hs - isSign_mul_self ht)
      have e : Pi.single i s - (Pi.single i s + Pi.single j (-t)) = (Pi.single j t : ι → K) := by
        rw [Pi.single_neg]
        abel
      rwa [e] at h1
    rintro μ ⟨j, t, ht, rfl⟩
    obtain ⟨i, s, hs, rfl⟩ := hμ₀
    by_cases hij : i = j
    · subst hij
      obtain ⟨k, hk⟩ : ∃ k, i ≠ k := by
        by_cases hi : i = i₀
        · exact ⟨i₁, hi ▸ h01⟩
        · exact ⟨i₀, hi⟩
      exact key k i 1 t hk.symm (Or.inl rfl) ht (key i k s 1 hk hs (Or.inl rfl) hμ₀N)
    · exact key i j s t hij hs ht hμ₀N
  add_mem := by
    rintro μ ⟨i, s, hs, rfl⟩ l ⟨j, k, t, u, hjk, ht, hu, rfl⟩ h2
    simp only [dotProduct_add, add_dotProduct, single_dotProduct_single, ↓reduceIte,
      if_neg hjk, if_neg (Ne.symm hjk)] at h2
    have hs2 := isSign_mul_self hs
    have ht2 := isSign_mul_self ht
    have hu2 := isSign_mul_self hu
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, if_neg hjk] at h2
      have hts : t = -s := by
        have h3 : (2 : K) * (t + s) = 0 := by
          linear_combination s * h2 - 2 * t * hs2 - s * ht2 - s * hu2
        exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h3).resolve_left two_ne_zero)
      subst hts
      refine ⟨k, u, hu, ?_⟩
      rw [Pi.single_neg]
      abel
    · by_cases hik : i = k
      · subst hik
        rw [if_neg hij, if_pos rfl] at h2
        have hus : u = -s := by
          have h3 : (2 : K) * (u + s) = 0 := by
            linear_combination s * h2 - 2 * u * hs2 - s * ht2 - s * hu2
          exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h3).resolve_left two_ne_zero)
        subst hus
        refine ⟨j, t, ht, ?_⟩
        rw [Pi.single_neg]
        abel
      · exfalso
        rw [if_neg hij, if_neg hik] at h2
        have h3 : (2 : K) = 0 := by linear_combination h2 - ht2 - hu2
        exact two_ne_zero h3
  two_smul_notMem := by
    rintro μ ⟨i, s, hs, rfl⟩ ⟨j, k, t, u, hjk, ht, hu, e⟩
    have hj := congrFun e j
    simp only [Pi.smul_apply, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hjk,
      smul_eq_mul, add_zero] at hj
    by_cases hij : j = i
    · subst hij
      rw [Pi.single_eq_same] at hj
      rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> norm_num at hj
    · rw [Pi.single_eq_of_ne hij, mul_zero] at hj
      rcases ht with rfl | rfl <;> norm_num at hj
  exists_pair := by
    refine ⟨Pi.single i₀ 1, ⟨i₀, 1, Or.inl rfl, rfl⟩, Pi.single i₁ 1, ⟨i₁, 1, Or.inl rfl, rfl⟩,
      fun e => ?_, fun e => ?_, ?_⟩
    · have h1 := congrFun e i₁
      rw [Pi.single_eq_same, Pi.single_eq_of_ne h01.symm] at h1
      exact one_ne_zero h1
    · have h1 := congrFun e i₁
      rw [Pi.neg_apply, Pi.single_eq_same, Pi.single_eq_of_ne h01.symm, neg_zero] at h1
      exact one_ne_zero h1
    · rw [single_dotProduct_single, if_neg h01]
      exact zero_ne_one

/-- Two coefficient vectors with one coefficient `1` or `-1` that are neither equal nor opposite
have scalar product zero. -/
theorem dotProduct_eq_zero_of_mem_signSingle {μ μ' : ι → K} (hμ : μ ∈ signSingle K ι)
    (hμ' : μ' ∈ signSingle K ι) (hne : μ' ≠ μ) (hne' : μ' ≠ -μ) : μ ⬝ᵥ μ' = 0 := by
  obtain ⟨i, s, hs, rfl⟩ := hμ
  obtain ⟨j, t, ht, rfl⟩ := hμ'
  rw [single_dotProduct_single]
  refine if_neg fun hij => ?_
  subst hij
  rw [← Pi.single_neg] at hne'
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · exact hne rfl
  · exact hne' rfl
  · exact hne' (by rw [neg_neg])
  · exact hne rfl

/-- A root datum all of whose odd roots have length zero, with an orthogonal frame `x` of at
least two vectors of a non-zero length `c` such that the even roots not orthogonal to the frame
are the `±x i ± x j`, and with an odd root that pairs with the frame like a vector `±x i₀`, is
that of `osp(2m | 2n)` with `n ≥ 1`. -/
theorem exists_isTypeD_of_frame [CharZero K] (D : SuperRootDatum K V)
    (h : ∀ a ∈ D.odd, D.form a a = 0) {m : ℕ} (hm : 2 ≤ m) (x : Fin m → V) (c : K) (hc : c ≠ 0)
    (hxx : ∀ i j, D.form (x i) (x j) = if i = j then c else 0)
    (hmem : ∀ i j, i ≠ j → ∀ s t : K, IsSign s → IsSign t → s • x i + t • x j ∈ D.even)
    (hPhi : ∀ v ∈ D.even, (∃ i, D.form v (x i) ≠ 0) →
      ∃ i j, ∃ s t : K, i ≠ j ∧ IsSign s ∧ IsSign t ∧ v = s • x i + t • x j)
    {a : V} (ha : a ∈ D.odd) (i₀ : Fin m) (s₀ : K) (hs₀ : IsSign s₀)
    (hax : ∀ i, D.form a (x i) = if i = i₀ then s₀ * c else 0) :
    ∃ n δ, 0 < n ∧ D.IsTypeD m n x δ c := by
  obtain ⟨i₁, h01⟩ : ∃ i₁ : Fin m, i₀ ≠ i₁ := by
    by_cases h0 : i₀ = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, fun e => by rw [h0, Fin.mk.injEq] at e; omega⟩
    · exact ⟨⟨0, by omega⟩, h0⟩
  have hF := D.isFrameSystem_signPair hc hxx hmem hPhi h01
  have hw₀ : a - s₀ • x i₀ ∈ D.framePerp x (signSingle K (Fin m)) := by
    refine ⟨fun k => ?_, Pi.single i₀ s₀, ⟨i₀, s₀, hs₀, rfl⟩, ?_⟩
    · rw [map_sub, LinearMap.sub_apply, hax, map_smul, LinearMap.smul_apply, hxx, smul_eq_mul]
      by_cases hk : k = i₀
      · rw [if_pos hk, if_pos hk.symm, sub_self]
      · rw [if_neg hk, if_neg (Ne.symm hk), mul_zero, sub_zero]
    · rw [lc_single, add_sub_cancel]
      exact ha
  have hne : (D.framePerp x (signSingle K (Fin m))).Nonempty := ⟨_, hw₀⟩
  have hself : ∀ w ∈ D.framePerp x (signSingle K (Fin m)), D.form w w = -c := fun w hw => by
    rw [hF.form_self_of_mem_framePerp h hw, one_mul]
  have hw0 : ∀ w ∈ D.framePerp x (signSingle K (Fin m)), w ≠ -w := fun w hw e => by
    have h1 := hself w hw
    have h2 : (2 : K) • w = 0 := by
      rw [two_smul]
      nth_rewrite 2 [e]
      exact add_neg_cancel w
    rw [(smul_eq_zero.mp h2).resolve_left two_ne_zero, map_zero] at h1
    exact hc (neg_eq_zero.mp h1.symm)
  obtain ⟨S, hST, hSneg, hTS⟩ := hF.finite_framePerp.exists_finset_neg_notMem hw0
  let δ : Fin S.card → V := fun j => (S.equivFin.symm j : V)
  have hδS : ∀ j, δ j ∈ S := fun j => (S.equivFin.symm j).2
  have hδinj : Function.Injective δ := Subtype.val_injective.comp S.equivFin.symm.injective
  have hδsurj : ∀ w ∈ S, ∃ j, δ j = w := fun w hw =>
    ⟨S.equivFin ⟨w, hw⟩, by simp only [δ, Equiv.symm_apply_apply]⟩
  have hTiff : ∀ w, w ∈ D.framePerp x (signSingle K (Fin m)) ↔
      ∃ j, ∃ t : K, IsSign t ∧ w = t • δ j := by
    intro w
    constructor
    · intro hw
      rcases hTS w hw with h1 | h1
      · obtain ⟨j, rfl⟩ := hδsurj w h1
        exact ⟨j, 1, Or.inl rfl, (one_smul _ _).symm⟩
      · obtain ⟨j, hj⟩ := hδsurj _ h1
        exact ⟨j, -1, Or.inr rfl, by rw [hj, neg_one_smul, neg_neg]⟩
    · rintro ⟨j, t, rfl | rfl, rfl⟩
      · rw [one_smul]
        exact hST _ (hδS j)
      · rw [neg_one_smul]
        exact hF.neg_mem_framePerp (hST _ (hδS j))
  have hδδ : ∀ j l, D.form (δ j) (δ l) = if j = l then -c else 0 := by
    intro j l
    by_cases hjl : j = l
    · rw [if_pos hjl, hjl]
      exact hself _ (hST _ (hδS l))
    · rw [if_neg hjl]
      obtain ⟨μ, hμ, μ', hμ', h1, h2, -⟩ := hF.exists_pair
      rw [hF.form_eq_of_ne_of_ne_neg h (hST _ (hδS j)) (hST _ (hδS l))
        (fun e => hjl (hδinj e).symm) (fun e => hSneg _ (hδS j) (by rw [← e]; exact hδS l))
        hμ hμ' h1 h2, dotProduct_eq_zero_of_mem_signSingle hμ hμ' h1 h2, zero_mul, neg_zero]
  have hS0 : 0 < S.card := by
    rcases hTS _ hw₀ with h1 | h1
    · exact Finset.card_pos.mpr ⟨_, h1⟩
    · exact Finset.card_pos.mpr ⟨_, h1⟩
  refine ⟨S.card, δ, hS0, ⟨hc, hxx, hδδ, fun i j => ?_, fun v => ?_, fun v => ?_⟩⟩
  · rw [D.form_symm]
    exact (hST _ (hδS j)).1 i
  · rw [hF.mem_even_iff h hne v]
    constructor
    · rintro (⟨l, ⟨i, k, s, t, hik, hs, ht, rfl⟩, rfl⟩ | ⟨w, hw, w', hw', hne', rfl⟩)
      · exact Or.inl ⟨i, k, s, t, hik, hs, ht, by rw [lc_add, lc_single, lc_single]⟩
      · obtain ⟨j, σ, hσ, rfl⟩ := (hTiff w).mp hw
        obtain ⟨l, τ, hτ, rfl⟩ := (hTiff w').mp hw'
        by_cases hjl : j = l
        · subst hjl
          refine Or.inr (Or.inr ⟨j, τ, hτ, ?_⟩)
          rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl
          · exact absurd rfl hne'
          · module
          · module
          · exact absurd rfl hne'
        · exact Or.inr (Or.inl ⟨j, l, -σ, τ, hjl, isSign_neg hσ, hτ, by rw [neg_smul]; abel⟩)
    · rintro (⟨i, k, s, t, hik, hs, ht, rfl⟩ | ⟨j, l, s, t, hjl, hs, ht, rfl⟩ | ⟨j, s, hs, rfl⟩)
      · exact Or.inl ⟨_, ⟨i, k, s, t, hik, hs, ht, rfl⟩, by rw [lc_add, lc_single, lc_single]⟩
      · refine Or.inr ⟨(-t) • δ l, (hTiff _).mpr ⟨l, -t, isSign_neg ht, rfl⟩, s • δ j,
          (hTiff _).mpr ⟨j, s, hs, rfl⟩, fun e => ?_, by rw [neg_smul]; abel⟩
        have h1 := congrArg (fun v => D.form v (δ j)) e
        simp only [map_smul, LinearMap.smul_apply, hδδ, if_pos, if_neg (Ne.symm hjl),
          smul_eq_mul, mul_zero] at h1
        have h2 := isSign_mul_self hs
        exact hc (by linear_combination -s * h1 - c * h2)
      · refine Or.inr ⟨(-s) • δ j, (hTiff _).mpr ⟨j, -s, isSign_neg hs, rfl⟩, s • δ j,
          (hTiff _).mpr ⟨j, s, hs, rfl⟩, fun e => ?_, by rw [neg_smul, two_mul, add_smul]; abel⟩
        have h1 := congrArg (fun v => D.form v (δ j)) e
        simp only [map_smul, LinearMap.smul_apply, hδδ, if_pos, smul_eq_mul] at h1
        have h2 := isSign_mul_self hs
        have h3 : (2 : K) * c = 0 := by linear_combination -s * h1 - 2 * c * h2
        exact hc ((mul_eq_zero.mp h3).resolve_left two_ne_zero)
  · rw [hF.mem_odd_iff h hne v]
    constructor
    · rintro ⟨μ, ⟨i, s, hs, rfl⟩, w, hw, rfl⟩
      obtain ⟨j, t, ht, rfl⟩ := (hTiff w).mp hw
      exact ⟨i, j, s, t, hs, ht, by rw [lc_single]⟩
    · rintro ⟨i, j, s, t, hs, ht, rfl⟩
      exact ⟨Pi.single i s, ⟨i, s, hs, rfl⟩, t • δ j, (hTiff _).mpr ⟨j, t, ht, rfl⟩, by
        rw [lc_single]⟩

end SuperRootDatum

end LieSuperalgebraB
