/-
The representation of the boxes of a planar algebra on the Hilbert space of the inner product.
-/
import Canon.Lemmas.GJS.Product
import Canon.Lemmas.GJS.Bound
import Canon.Lemmas.VonNeumann.SmallRepresentation
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# The representation of the boxes on a Hilbert space

The formal combinations of boxes with their inner product complete to a Hilbert space on which
every box acts by the closure of its left multiplication.  This file constructs the
representation and derives its rules: the unit, the product of two boxes of the same level,
invariance under isotopy, the action on the vacuum vector and the trace property of that vector.

## Main definitions

* `PlanarAlgebraB.GJS.IsRep`: a representation of the boxes: a dense linear map `vec` from the
  formal combinations to a Hilbert space that carries the inner product, and bounded operators
  `π x` that act as the left multiplications and whose adjoints are the operators of the
  adjoint boxes.

## Main results

* `PlanarAlgebraB.GJS.exists_isRep`: a representation exists, on a Hilbert space in the lowest
  universe.
* `PlanarAlgebraB.GJS.IsRep.pi_mul`: the product of the operators of two boxes.
* `PlanarAlgebraB.GJS.IsRep.inner_one_pi_comm`: the vacuum vector is a trace vector.
-/

open scoped ComplexConjugate ComplexOrder InnerProductSpace

namespace PlanarAlgebraB.GJS

universe u v

variable {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, Algebra ℂ (P k)]
  {incl : ∀ k, P k →ₐ[ℂ] P (k + 1)} {Φ : Presentation ℂ L P incl}
  [∀ k, InvolutiveStar (L k)] [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] {δ : ℝ}

/-- A representation of the boxes of a planar algebra: a linear map `vec` with dense range from
the formal combinations of lists of slices to a Hilbert space, which carries the inner product
of boxes, and bounded operators `π x` that act on the image of `vec` as the left multiplication
by the box `x` and whose adjoint is the operator of the adjoint box. -/
structure IsRep (Φ : Presentation ℂ L P incl) {K : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (vec : V L →ₗ[ℂ] K)
    (π : List (Slice L) → K →L[ℂ] K) : Prop where
  /-- The vectors of the formal combinations are dense. -/
  dense : DenseRange vec
  /-- The inner product of the vectors is the inner product of boxes. -/
  inner_vec : ∀ u v, ⟪vec u, vec v⟫_ℂ = gram Φ u v
  /-- The operator of a box acts as its left multiplication. -/
  pi_vec : ∀ x, IsGJS x → ∀ v, π x (vec v) = vec (lmul x v)
  /-- The adjoint of the operator of a box is the operator of the adjoint box. -/
  star_pi : ∀ x, IsGJS x → star (π x) = π (starW x)

omit [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] in
/-- The adjoint of a box is a box. -/
theorem isGJS_starW {x : List (Slice L)} (hx : IsGJS x) : IsGJS (starW x) := by
  obtain ⟨k, hk⟩ := hx
  exact ⟨k, isAt_starW hk⟩

/-- **The representation of the boxes exists**, on a Hilbert space in the lowest universe. -/
theorem exists_isRep (h : Std Φ δ) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (vec : V L →ₗ[ℂ] K) (π : List (Slice L) → K →L[ℂ] K), IsRep Φ vec π := by
  classical
  obtain ⟨K, i₁, i₂, i₃, vec, π, hd, hi, hp, hs⟩ :=
    exists_small_rep_of_action (gramCore h)
      (fun x : {x : List (Slice L) // IsGJS x} => lmul x.1)
      (fun x => ⟨starW x.1, isGJS_starW x.2⟩)
      (fun x u v => gram_lmul h x.2 u v) (fun x => exists_bound_lmul h x.2) (exists_seq_gram h)
  refine ⟨K, i₁, i₂, i₃, vec, fun x => if hx : IsGJS x then π ⟨x, hx⟩ else 0, hd, hi, ?_, ?_⟩
  · intro x hx v
    rw [dif_pos hx]
    exact hp ⟨x, hx⟩ v
  · intro x hx
    rw [dif_pos hx, dif_pos (isGJS_starW hx)]
    exact hs ⟨x, hx⟩

namespace IsRep

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {vec : V L →ₗ[ℂ] K} {π : List (Slice L) → K →L[ℂ] K}

omit [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] in
/-- The squared norm of a vector is the inner product of boxes. -/
theorem norm_vec_sq (R : IsRep Φ vec π) (u : V L) : ((‖vec u‖ ^ 2 : ℝ) : ℂ) = gram Φ u u := by
  rw [← R.inner_vec, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
  rfl

omit [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] in
/-- A combination of norm zero has vector zero. -/
theorem vec_eq_zero (R : IsRep Φ vec π) {u : V L} (h0 : gram Φ u u = 0) : vec u = 0 := by
  exact inner_self_eq_zero.1 ((R.inner_vec u u).trans h0)

omit [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] in
/-- A combination with vector zero has norm zero. -/
theorem gram_eq_zero (R : IsRep Φ vec π) {u : V L} (h0 : vec u = 0) : gram Φ u u = 0 := by
  rw [← R.inner_vec, h0, inner_zero_left]

omit [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] in
/-- The vector of a combination only depends on its boxes. -/
theorem vec_cut (R : IsRep Φ vec π) (v : V L) : vec (cut 0 v) = vec v := by
  have e : ⟪vec (cut 0 v) - vec v, vec (cut 0 v) - vec v⟫_ℂ = 0 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, R.inner_vec, R.inner_vec, R.inner_vec,
      R.inner_vec, gram_cut_left, gram_cut_right, gram_cut_left, sub_self]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 e)

/-- Negligible combinations of boxes have vector zero. -/
theorem vec_null (R : IsRep Φ vec π) (h : Std Φ δ) {p q : ℕ} (hpq : p ≤ q) {u : V L}
    (hu : u ∈ Null Φ p q) : vec u = 0 := by
  exact R.vec_eq_zero (gram_self_of_null h hpq hu)

/-- A typed combination of boxes with vector zero is negligible. -/
theorem null_of_vec_eq_zero (R : IsRep Φ vec π) (h : Std Φ δ) {p q : ℕ} (hpq : p ≤ q) {u : V L}
    (hu : u ∈ Hom p q) (h0 : vec u = 0) : u ∈ Null Φ p q := by
  exact null_of_gram_self h hpq hu (R.gram_eq_zero h0)

omit [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] in
/-- The vectors of the boxes of level `k` with `d` top points are orthogonal to those with a
different number of top points. -/
theorem inner_vec_wd_eq_zero (R : IsRep Φ vec π) {x y : List (Slice L)} (hxy : deg x ≠ deg y) :
    ⟪vec (WordCalc.wd x), vec (WordCalc.wd y)⟫_ℂ = 0 := by
  exact (R.inner_vec _ _).trans (gram_wd_eq_zero_of_deg_ne hxy)

/-- The vacuum vector has norm `1`. -/
theorem norm_vec_one (R : IsRep Φ vec π) (h : Std Φ δ) : ‖vec (1 : V L)‖ = 1 := by
  have e := R.norm_vec_sq (1 : V L)
  rw [gram_one h] at e
  have e' : ‖vec (1 : V L)‖ ^ 2 = 1 := by exact_mod_cast e
  have h0 : 0 ≤ ‖vec (1 : V L)‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖vec (1 : V L)‖ - 1)]

/-! ### Operators through their values on the vectors -/

omit [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] in
/-- Two bounded operators that agree on the vectors of the formal combinations are equal. -/
theorem ext_of_forall_vec (R : IsRep Φ vec π) {F' G' : K →L[ℂ] K}
    (hFG : ∀ v, F' (vec v) = G' (vec v)) : F' = G' :=
  ContinuousLinearMap.ext fun ξ =>
    congrFun (R.dense.equalizer F'.continuous G'.continuous (funext hFG)) ξ

omit [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] in
/-- A list of slices that is not a box has vector zero. -/
theorem vec_wd_eq_zero_of_not (R : IsRep Φ vec π) {w : List (Slice L)} (hw : ¬ IsGJS w) :
    vec (WordCalc.wd w) = 0 := by
  classical
  rw [← R.vec_cut, cut_wd, if_neg fun h' => hw h'.1, map_zero]

omit [∀ k, Ring (P k)] [∀ k, Algebra ℂ (P k)] [∀ k, InvolutiveStar (L k)] [∀ k, StarRing (P k)]
  [∀ k, StarModule ℂ (P k)] in
/-- The left multiplication by a box kills the lists of slices that are not boxes. -/
theorem lmul_wd_eq_zero_of_not (x : List (Slice L)) {w : List (Slice L)} (hw : ¬ IsGJS w) :
    lmul x (WordCalc.wd w : V L) = 0 := by
  rw [lmul, LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun i _ => lmulTerm_wd_of_not x fun h' => hw h'.1

/-- If two boxes of level `k` with the same number of top points differ, up to a factor, by a
negligible combination, then the vectors of their left multiplications differ by that factor. -/
theorem vec_lmul_eq_smul_of_null (R : IsRep Φ vec π) (h : Std Φ δ) {k : ℕ} {x x' : List (Slice L)}
    (hd : deg x' = deg x) (c : ℂ)
    (hn : (WordCalc.wd x - c • WordCalc.wd x' : V L) ∈ Null Φ k (deg x + k)) (v : V L) :
    vec (lmul x v) = c • vec (lmul x' v) := by
  refine WordCalc.induction_wd (motive := fun v => vec (lmul x v) = c • vec (lmul x' v)) v ?_ ?_ ?_
  · rw [map_zero, map_zero, map_zero, map_zero, smul_zero]
  · intro f g hf hg
    rw [map_add, map_add, map_add, map_add, hf, hg, smul_add]
  · intro c' a
    rw [map_smul, map_smul, map_smul, map_smul, smul_comm c c']
    congr 1
    by_cases ha : IsGJS a
    swap
    · rw [lmul_wd_eq_zero_of_not x ha, lmul_wd_eq_zero_of_not x' ha, map_zero, smul_zero]
    obtain ⟨K₁, ha⟩ := ha
    rw [lmul_wd x ⟨K₁, ha⟩, lmul_wd x' ⟨K₁, ha⟩, hd, map_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have e₁ : (WordCalc.wd (mulW i x a) : V L) =
        WordCalc.wd x * (shiftL (deg x) (WordCalc.wd a) * WordCalc.wd (cupsDown (deg x) i)) := by
      unfold mulW
      rw [WordCalc.wd_append, WordCalc.wd_append, shiftL_wd, mul_assoc]
    have e₂ : (WordCalc.wd (mulW i x' a) : V L) =
        WordCalc.wd x' * (shiftL (deg x) (WordCalc.wd a) * WordCalc.wd (cupsDown (deg x) i)) := by
      unfold mulW
      rw [hd, WordCalc.wd_append, WordCalc.wd_append, shiftL_wd, mul_assoc]
    have ha' : IsAt (k + K₁) a := ha.mono (Nat.le_add_left K₁ k)
    have h₁ : shiftL (deg x) (WordCalc.wd a : V L) ∈
        Hom (deg x + (k + K₁)) (deg x + (deg a + (k + K₁))) :=
      shiftL_mem_hom (even_deg x) (wd_mem_hom ha')
    have h₂ : (WordCalc.wd (cupsDown (deg x) i) : V L) ∈
        Hom (deg x + (deg a + (k + K₁))) (deg x + (deg a + (k + K₁)) - 2 * i) :=
      wd_mem_hom (valid_cupsDown false (by omega) (by omega))
    have hn' : (WordCalc.wd x - c • WordCalc.wd x' : V L) ∈
        Null Φ (k + K₁) (deg x + (k + K₁)) := by
      have h' := Null.add h hn K₁
      rwa [Nat.add_assoc] at h'
    have h₃ := R.vec_null h (by omega) (Null.mul_right h hn' (mul_mem_hom h₁ h₂))
    rw [sub_mul, smul_mul_assoc, map_sub, map_smul, ← e₁, ← e₂] at h₃
    exact sub_eq_zero.mp h₃

/-- If two boxes of level `k` with the same number of top points differ, up to a factor, by a
negligible combination, then their operators differ by that factor. -/
theorem pi_eq_smul_of_null (R : IsRep Φ vec π) (h : Std Φ δ) {k : ℕ} {x x' : List (Slice L)}
    (hx : IsAt k x) (hx' : IsAt k x') (hd : deg x' = deg x) (c : ℂ)
    (hn : (WordCalc.wd x - c • WordCalc.wd x' : V L) ∈ Null Φ k (deg x + k)) :
    π x = c • π x' := by
  refine R.ext_of_forall_vec fun v => ?_
  rw [R.pi_vec x ⟨k, hx⟩, _root_.smul_apply, R.pi_vec x' ⟨k, hx'⟩]
  exact R.vec_lmul_eq_smul_of_null h hd c hn v

/-! ### The rules of the operators -/

omit [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] in
/-- The operator of the empty box is the identity. -/
theorem pi_nil (R : IsRep Φ vec π) : π [] = 1 := by
  refine R.ext_of_forall_vec fun v => ?_
  rw [R.pi_vec [] ⟨0, isAt_nil 0⟩, lmul_nil, R.vec_cut, one_apply_eq_self]

omit [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] in
/-- The operator of a box applied to the vacuum vector is the vector of the box. -/
theorem pi_vec_one (R : IsRep Φ vec π) {x : List (Slice L)} (hx : IsGJS x) :
    π x (vec 1) = vec (WordCalc.wd x) := by
  have e : lmul x (1 : V L) = WordCalc.wd x := by
    have h₁ := lmul_wd x (w := []) ⟨0, isAt_nil 0⟩
    have hd : deg ([] : List (Slice L)) = 0 := rfl
    have h₂ : mulW 0 x [] = x := by simp [mulW, cupsDown]
    rw [hd, Nat.min_zero, zero_add, Finset.range_one, Finset.sum_singleton, h₂] at h₁
    exact h₁
  rw [R.pi_vec x hx, e]

/-- **The product of the operators of two boxes of the same level** is the sum of the
operators of the terms of their product. -/
theorem pi_mul (R : IsRep Φ vec π) (h : Std Φ δ) {k : ℕ} {x y : List (Slice L)} (hx : IsAt k x)
    (hy : IsAt k y) :
    π x * π y = ∑ i ∈ Finset.range (min (deg x) (deg y) + 1), π (mulW i x y) := by
  refine R.ext_of_forall_vec fun v => ?_
  have h₁ : ∀ i ∈ Finset.range (min (deg x) (deg y) + 1),
      π (mulW i x y) (vec v) = vec (lmul (mulW i x y) v) := fun i hi => by
    rw [Finset.mem_range] at hi
    exact R.pi_vec _ ⟨k, isAt_mulW hx hy (by omega) (by omega)⟩ v
  rw [mul_apply_eq_comp, R.pi_vec y ⟨k, hy⟩, R.pi_vec x ⟨k, hx⟩, _root_.sum_apply,
    Finset.sum_congr rfl h₁, ← map_sum]
  have h₀ := R.vec_eq_zero (gram_lmul_lmul_sub h hx hy v)
  rw [map_sub] at h₀
  exact sub_eq_zero.mp h₀

/-- Isotopic boxes have the same operator. -/
theorem pi_isotopic (R : IsRep Φ vec π) (h : Std Φ δ) {k : ℕ} {w w' : List (Slice L)}
    (hw : IsAt k w) (hiso : IsotopicB false k (deg w + k) w w') : π w = π w' := by
  have hv' : Valid false k w' (deg w + k) := hiso.valid_iff.1 hw
  have hd : deg w' = deg w := by rw [deg_of_valid hv', Nat.add_sub_cancel]
  have hw' : IsAt k w' := by
    unfold IsAt
    rw [hd]
    exact hv'
  have h₁ := R.pi_eq_smul_of_null h hw hw' hd 1 (by rw [one_smul]; exact null_of_isotopic h hiso hw)
  rwa [one_smul] at h₁

/-- The vacuum expectation of the operator of a tangle is its trace. -/
theorem inner_one_pi (R : IsRep Φ vec π) (_h : Std Φ δ) {k : ℕ} {x : List (Slice L)}
    (hx : Valid false k x k) : ⟪vec 1, π x (vec 1)⟫_ℂ = tau Φ x := by
  rw [R.pi_vec_one ⟨k, isAt_of_valid hx le_rfl⟩, R.inner_vec,
    gram_of_mem le_rfl (one_mem_hom k) (wd_mem_hom hx), starL_one, mul_one, tauL_wd]

omit [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] in
/-- The vacuum expectation of the operator of a box with top points is zero. -/
theorem inner_one_pi_eq_zero (R : IsRep Φ vec π) {x : List (Slice L)} (hx : IsGJS x)
    (hd : deg x ≠ 0) : ⟪vec 1, π x (vec 1)⟫_ℂ = 0 := by
  rw [R.pi_vec_one hx]
  exact R.inner_vec_wd_eq_zero (x := []) (y := x) fun e => hd e.symm

/-- **The vacuum vector is a trace vector** for the operators of the boxes of one level. -/
theorem inner_one_pi_comm (R : IsRep Φ vec π) (h : Std Φ δ) {k : ℕ} {x y : List (Slice L)}
    (hx : IsAt k x) (hy : IsAt k y) :
    ⟪vec 1, (π x * π y) (vec 1)⟫_ℂ = ⟪vec 1, (π y * π x) (vec 1)⟫_ℂ := by
  have key : ∀ {a b : List (Slice L)}, IsAt k a → IsAt k b →
      ⟪vec 1, (π a * π b) (vec 1)⟫_ℂ = gram Φ (WordCalc.wd (starW a)) (WordCalc.wd b) := by
    intro a b ha hb
    have e : ⟪vec 1, π a (π b (vec 1))⟫_ℂ = ⟪star (π a) (vec 1), π b (vec 1)⟫_ℂ := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    rw [mul_apply_eq_comp, e, R.star_pi a ⟨k, ha⟩, R.pi_vec_one ⟨k, isAt_starW ha⟩,
      R.pi_vec_one ⟨k, hb⟩, R.inner_vec]
  rw [key hx hy, key hy hx, gram_starW_comm h ⟨k, hx⟩ ⟨k, hy⟩]

/-! ### Bounded operators from bounded linear maps -/

omit [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] in
/-- A linear map on formal combinations that is bounded for the inner product of boxes extends
to a bounded operator. -/
theorem exists_clm_of_bound (R : IsRep Φ vec π) (F : V L →ₗ[ℂ] V L) (C : ℝ)
    (hF : ∀ v, (gram Φ (F v) (F v)).re ≤ C * (gram Φ v v).re) :
    ∃ F' : K →L[ℂ] K, ∀ v, F' (vec v) = vec (F v) := by
  have hsq : ∀ u : V L, (gram Φ u u).re = ‖vec u‖ ^ 2 := fun u => by
    rw [← R.norm_vec_sq u, Complex.ofReal_re]
  have hb : ∃ C' : ℝ, ∀ v, ‖(vec ∘ₗ F) v‖ ≤ C' * ‖vec v‖ := by
    refine ⟨Real.sqrt (max C 0), fun v => ?_⟩
    have h₁ : ‖vec (F v)‖ ^ 2 ≤ (Real.sqrt (max C 0) * ‖vec v‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (le_max_right _ _), ← hsq, ← hsq]
      refine (hF v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_)
      rw [hsq]
      positivity
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h₁
  exact ⟨(vec ∘ₗ F).extendOfNorm vec, fun v => LinearMap.extendOfNorm_eq R.dense hb v⟩

omit [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] in
/-- Two bounded operators that agree on the vectors of the boxes are equal. -/
theorem ext_vec_wd (R : IsRep Φ vec π) {F' G' : K →L[ℂ] K}
    (hFG : ∀ w, IsGJS w → F' (vec (WordCalc.wd w)) = G' (vec (WordCalc.wd w))) : F' = G' := by
  refine R.ext_of_forall_vec fun v => ?_
  refine WordCalc.induction_wd (motive := fun v => F' (vec v) = G' (vec v)) v ?_ ?_ ?_
  · rw [map_zero, map_zero, map_zero]
  · intro f g hf hg
    rw [map_add, map_add, map_add, hf, hg]
  · intro c w
    rw [map_smul, map_smul, map_smul]
    by_cases hw : IsGJS w
    · rw [hFG w hw]
    · rw [R.vec_wd_eq_zero_of_not hw, map_zero, map_zero]

end IsRep

end PlanarAlgebraB.GJS
