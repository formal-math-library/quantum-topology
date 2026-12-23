import Canon.Lemmas.FurtherNotions.FredholmK.Compression
import Canon.Lemmas.FurtherNotions.FredholmK.TwistedOp
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-!
# Isometric maps from a band

A family of maps from a band to a twisted Hilbert bundle that are injective on the band becomes
isometric on it after an automorphism of the band, the inverse root of the Gram matrix.

## Main results

* `FurtherNotions.TwistedHilbertBundle.IsBandHom.exists_isometric`: the isometric family.
-/

noncomputable section

open KTheory Matrix Bundle
open scoped ComplexOrder InnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace FurtherNotions

namespace TwistedHilbertBundle

open FreeFermion (cj cjVec sgn)

variable {τ : EquivariantTwist} {n m : Type} [Fintype n] [DecidableEq n] [Fintype m]
  [DecidableEq m] {H : TwistedHilbertBundle τ}

omit [DecidableEq n] [DecidableEq m] in
/-- Combinations of combinations have the product of the coefficients. -/
lemma sum_smul_sum_smul {E k : Type*} [AddCommGroup E] [Module ℂ E] (A : Matrix n m ℂ)
    (C : Matrix m k ℂ) (v : n → E) (j : k) :
    ∑ l, C l j • ∑ i, A i l • v i = ∑ i, (A * C) i j • v i := by
  simp only [Finset.smul_sum, smul_smul, mul_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by rw [mul_comm]

namespace IsBandHom

variable {B : BandFrame τ n} {s : τ.space → Matrix n n ℂ} {v : τ.space → n → H.fiber}

/-- Maps from a band composed with an intertwiner. -/
lemma comp (h : H.IsBandHom B s v) {B' : BandFrame τ m} {s' : τ.space → Matrix m m ℂ}
    {W : τ.space → Matrix n m ℂ} (hW : B'.Intertwines B W) (hs : B'.IsSign s')
    (hc : ∀ x, s x * W x = W x * s' x) :
    H.IsBandHom B' s' fun x j => ∑ i, W x i j • v x i where
  sign := hs
  continuous := continuous_pi fun j => continuous_finsetSum _ fun i _ =>
    ((continuous_apply_apply i j).comp hW.continuous).smul
      ((continuous_apply i).comp h.continuous)
  proj x j := by rw [sum_smul_sum_smul, hW.mul_proj]
  equivariant e x j := by
    have hj : ∀ b (A : Matrix n m ℂ) i j, cjNum b (A i j) = cj b A i j := fun b A i j => by
      cases b <;> rfl
    rw [sum_smul_sum_smul, ← hW.equiv, ← sum_smul_sum_smul, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [H.op_smul, h.equivariant, hj]
  graded x j := by
    rw [sum_smul_sum_smul, ← hc, ← sum_smul_sum_smul, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, h.graded]

omit [DecidableEq n] [Fintype m] [DecidableEq m] in
/-- The Gram matrix of combinations. -/
lemma _root_.FurtherNotions.TwistedHilbertBundle.gram_sum {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (k : E →L[ℂ] E) (v : n → E) (W : Matrix n m ℂ) :
    gram k (fun j => ∑ i, W i j • v i) = Wᴴ * gram k v * W := by
  ext i j
  simp only [gram, Matrix.of_apply, map_sum, map_smul, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, mul_apply, conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
    rw [RCLike.star_def]; ring

/-- The coefficients of a vector in the images of the basis vectors lie in the band. -/
lemma proj_mulVec_inner (h : H.IsBandHom B s v) (x : τ.space) (w : H.fiber) :
    B.P x *ᵥ (fun j => ⟪v x j, w⟫_ℂ) = fun j => ⟪v x j, w⟫_ℂ := funext fun i => by
  conv_rhs => rw [← h.proj x i, sum_inner]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_smul_left]
  exact congrArg (· * _) ((B.herm x).apply i k).symm

/-- The orthogonal projection to the images of an isometric family. -/
lemma inner_sub_sum (h : H.IsBandHom B s v) {x : τ.space} (hv : gram 1 (v x) = B.P x)
    (w : H.fiber) (i : n) : ⟪v x i, w - ∑ j, ⟪v x j, w⟫_ℂ • v x j⟫_ℂ = 0 := by
  have h1 := congrFun (h.proj_mulVec_inner x w) i
  rw [← hv, gram_mulVec] at h1
  rw [inner_sub_right, sub_eq_zero]
  exact h1.symm

/-- An isometric family is a family of contractions. -/
lemma isBandMap (h : H.IsBandHom B s v) (hv : ∀ x, gram 1 (v x) = B.P x) : H.IsBandMap B s v where
  toIsBandHom := h
  contraction x w := by
    set y := ∑ j, ⟪v x j, w⟫_ℂ • v x j with hy
    have h0 : ⟪y, w - y⟫_ℂ = 0 := by
      conv_lhs => arg 2; rw [hy]
      rw [sum_inner]
      exact Finset.sum_eq_zero fun j _ => by rw [inner_smul_left, h.inner_sub_sum (hv x), mul_zero]
    have h1 : ⟪y, w⟫_ℂ = ((∑ j, ‖⟪v x j, w⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [hy, sum_inner, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun j _ => by
        rw [inner_smul_left, Complex.conj_mul', Complex.ofReal_pow]
    have h2 : ⟪y, y⟫_ℂ = ⟪y, w⟫_ℂ := by rw [inner_sub_right, sub_eq_zero] at h0; exact h0.symm
    have h3 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero y (w - y) h0
    rw [add_sub_cancel] at h3
    have h4 : ‖y‖ ^ 2 = ∑ j, ‖⟪v x j, w⟫_ℂ‖ ^ 2 := by
      rw [h1, inner_self_eq_norm_sq_to_K] at h2
      exact Complex.ofReal_injective (by push_cast at h2 ⊢; exact h2)
    nlinarith [sq_nonneg ‖w - y‖]

variable (B) in
/-- The complement of a band is idempotent. -/
lemma compl_mul_compl (x : τ.space) : (1 - B.P x)ᴴ * (1 - B.P x) = 1 - B.P x := by
  rw [(isHermitian_one.sub (B.herm x)).eq, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
    B.idem, Matrix.mul_one, sub_self, sub_zero]

variable (B v) in
/-- The Gram matrix of a family, completed by the complement of the band. -/
def metric (x : τ.space) : Matrix n n ℂ := gram 1 (v x) + (1 - B.P x)

/-- The completed Gram matrix is positive if the maps are injective on the band. -/
lemma posDef_metric {x : τ.space}
    (hi : ∀ z : n → ℂ, B.P x *ᵥ z = z → ∑ j, z j • v x j = 0 → z = 0) :
    (metric B v x).PosDef := by
  refine posDef_iff_dotProduct_mulVec.2 ⟨IsHermitian.add (Matrix.ext fun i j => ?_)
    (isHermitian_one.sub (B.herm x)), fun z hz => ?_⟩
  · exact inner_conj_symm _ _
  · have h1 : star z ⬝ᵥ (gram 1 (v x) *ᵥ z) = ((‖∑ j, z j • v x j‖ ^ 2 : ℝ) : ℂ) := by
      have h2 : ⟪∑ j, z j • v x j, ∑ j, z j • v x j⟫_ℂ = star z ⬝ᵥ (gram 1 (v x) *ᵥ z) := by
        conv_lhs => rw [sum_inner]
        exact Finset.sum_congr rfl fun i _ => by
          rw [inner_smul_left, gram_mulVec]; rfl
      rw [← h2, inner_self_eq_norm_sq_to_K]
      simp
    have h3 : star z ⬝ᵥ ((1 - B.P x) *ᵥ z) =
        ((∑ i, ‖((1 - B.P x) *ᵥ z) i‖ ^ 2 : ℝ) : ℂ) := by
      rw [← star_dotProduct_self, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, compl_mul_compl]
    rw [metric, add_mulVec, dotProduct_add, h1, h3, ← Complex.ofReal_add, Complex.zero_lt_real]
    refine lt_of_le_of_ne (by positivity) fun h0 => hz ?_
    have h4 := (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).1 h0.symm
    refine hi z ?_ (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4.1))
    have h5 : (1 - B.P x) *ᵥ z = 0 := funext fun i => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h4.2 i (Finset.mem_univ i)
      simpa using this
    rw [sub_mulVec, one_mulVec, sub_eq_zero] at h5
    exact h5.symm

/-- The Gram matrix of a family that is injective on the band has a root. -/
lemma exists_root (h : H.IsBandHom B s v) (hpos : ∀ x, (metric B v x).PosDef) :
    ∃ K : τ.space → Matrix n n ℂ, B.IsEvenField K ∧ (∀ x, (K x).IsHermitian) ∧
      (∀ x, K x * K x = gram 1 (v x)) ∧ ∀ x, s x * K x = K x * s x := by
  set g := metric B v with hg
  set R : τ.space → Matrix n n ℂ := fun x => CFC.sqrt (g x) with hR
  have hRR : ∀ x, R x * R x = g x := fun x => CFC.sqrt_mul_sqrt_self _ (hpos x).posSemidef.nonneg
  have hGP : ∀ x, gram 1 (v x) * B.P x = gram 1 (v x) := fun x => h.gram_mul_proj x 1
  have hPG : ∀ x, B.P x * gram 1 (v x) = gram 1 (v x) := fun x => h.proj_mul_gram x 1
  have hgP : ∀ x, g x * B.P x = gram 1 (v x) := fun x => by
    rw [hg, metric, Matrix.add_mul, hGP, Matrix.sub_mul, Matrix.one_mul, B.idem, sub_self, add_zero]
  have hPg : ∀ x, B.P x * g x = gram 1 (v x) := fun x => by
    rw [hg, metric, Matrix.mul_add, hPG, Matrix.mul_sub, Matrix.mul_one, B.idem, sub_self, add_zero]
  have hcomm : ∀ x (A : Matrix n n ℂ), g x * A = A * g x → R x * A = A * R x := fun x A hA =>
    Commute.cfcₙ_nnreal hA _
  have hRP : ∀ x, R x * B.P x = B.P x * R x := fun x => hcomm x _ (by rw [hgP, hPg])
  have hRs : ∀ x, R x * s x = s x * R x := fun x => hcomm x _ (by
    have h1 : gram (H.grading x) (v x) = gram 1 (v x) * s x := gram_eq_mul (h.graded x)
    have h2 : (gram (H.grading x) (v x))ᴴ = gram (H.grading x) (v x) := by
      ext i j
      have h3 := (H.isSelfAdjoint_grading x).isSymmetric (v x i) (v x j)
      exact (inner_conj_symm _ _).trans h3
    have h4 : (gram 1 (v x))ᴴ = gram 1 (v x) := Matrix.ext fun i j => inner_conj_symm _ _
    rw [h1, conjTranspose_mul, (h.sign.herm x).eq, h4] at h2
    rw [hg, metric, Matrix.add_mul, Matrix.mul_add, h2, Matrix.sub_mul, Matrix.mul_sub,
      h.sign.odd.proj_mul, h.sign.odd.mul_proj, Matrix.one_mul, Matrix.mul_one])
  have hRc : Continuous R := CFC.continuousOn_sqrt.comp_continuous
    ((h.continuous_gram continuous_const).add (continuous_const.sub B.P.continuous))
    fun x => (hpos x).posSemidef.nonneg
  have hRh : ∀ x, (R x)ᴴ = R x := fun x => (CFC.sqrt_nonneg (g x)).posSemidef.1
  have hRU : ∀ e x, B.U e x * cj (τ.antiFlag e) (R x) = R (τ.liftAct e x) * B.U e x := by
    intro e x
    set y := τ.liftAct e x
    have hUP : (B.U e x)ᴴ * B.P y = (B.U e x)ᴴ := by
      have := congrArg conjTranspose (B.proj_mul e x)
      rwa [conjTranspose_mul, (B.herm _).eq] at this
    have hUU : B.U e x * cj (τ.antiFlag e) (R x) * cj (τ.antiFlag e) (B.P x) =
        B.U e x * cj (τ.antiFlag e) (R x) := by
      rw [Matrix.mul_assoc, ← FreeFermion.cj_mul, hRP, FreeFermion.cj_mul, ← Matrix.mul_assoc,
        B.mul_proj]
    have hX : R y = B.U e x * cj (τ.antiFlag e) (R x) * (B.U e x)ᴴ + (1 - B.P y) := by
      refine CFC.sqrt_unique ?_ (add_nonneg (PosSemidef.nonneg ?_) (PosSemidef.nonneg ?_))
      · have h1 : B.U e x * cj (τ.antiFlag e) (R x) * (B.U e x)ᴴ * (1 - B.P y) = 0 := by
          rw [Matrix.mul_assoc, Matrix.mul_sub, hUP, Matrix.mul_one, sub_self, Matrix.mul_zero]
        have h2 : (1 - B.P y) * (B.U e x * cj (τ.antiFlag e) (R x) * (B.U e x)ᴴ) = 0 := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.sub_mul, B.proj_mul, Matrix.one_mul,
            sub_self, Matrix.zero_mul, Matrix.zero_mul]
        have h3 : B.U e x * cj (τ.antiFlag e) (R x) * (B.U e x)ᴴ *
            (B.U e x * cj (τ.antiFlag e) (R x) * (B.U e x)ᴴ) = gram 1 (v y) := by
          calc _ = B.U e x * cj (τ.antiFlag e) (R x) * ((B.U e x)ᴴ * B.U e x) *
                cj (τ.antiFlag e) (R x) * (B.U e x)ᴴ := by simp only [Matrix.mul_assoc]
            _ = B.U e x * cj (τ.antiFlag e) (g x) * (B.U e x)ᴴ := by
              rw [B.isometry, hUU, Matrix.mul_assoc (B.U e x), ← FreeFermion.cj_mul, hRR]
            _ = B.U e x * cj (τ.antiFlag e) (gram 1 (v x)) * (B.U e x)ᴴ := by
              rw [← hPg, FreeFermion.cj_mul, ← Matrix.mul_assoc (B.U e x), B.mul_proj]
            _ = _ := by
              rw [h.gram_equiv e x (k' := 1) (c := 1) fun w => (one_smul ℂ _).symm, one_smul,
                Matrix.mul_assoc, B.coisometry, h.gram_mul_proj]
        have h4 := compl_mul_compl B y
        rw [(isHermitian_one.sub (B.herm y)).eq] at h4
        rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h1, h2, h3, h4, add_zero, zero_add]
        rfl
      · refine PosSemidef.mul_mul_conjTranspose_same ?_ _
        have h0 := (CFC.sqrt_nonneg (g x)).posSemidef
        cases τ.antiFlag e
        · exact h0
        · have h1 : (R x).map (starRingEnd ℂ) = (R x)ᵀ := by
            conv_rhs => rw [← hRh x]
            rfl
          rw [FreeFermion.cj_true, h1]
          exact h0.transpose
      · rw [← compl_mul_compl]
        exact posSemidef_conjTranspose_mul_self _
    rw [hX, Matrix.add_mul, Matrix.mul_assoc _ (B.U e x)ᴴ, B.isometry, hUU, Matrix.sub_mul,
      B.proj_mul, Matrix.one_mul, sub_self, add_zero]
  refine ⟨fun x => R x * B.P x, ⟨hRc.matrix_mul B.P.continuous,
    fun x => by rw [← Matrix.mul_assoc, ← hRP, Matrix.mul_assoc, B.idem],
    fun x => by rw [Matrix.mul_assoc, B.idem],
    fun e x => by rw [FreeFermion.cj_mul, ← Matrix.mul_assoc, hRU, Matrix.mul_assoc, B.mul_proj,
      Matrix.mul_assoc, B.proj_mul]⟩, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · rw [IsHermitian, conjTranspose_mul, hRh, (B.herm x).eq]
    exact (hRP x).symm
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (B.P x), ← hRP, Matrix.mul_assoc (R x) (B.P x), B.idem,
      ← Matrix.mul_assoc, hRR, hgP]
  · rw [← Matrix.mul_assoc, ← hRs, Matrix.mul_assoc, Matrix.mul_assoc, h.sign.odd.proj_mul,
      h.sign.odd.mul_proj]

/-- **Maps that are injective on a band are made isometric by an automorphism of the band.** -/
theorem exists_isometric (h : H.IsBandHom B s v)
    (hi : ∀ x (z : n → ℂ), B.P x *ᵥ z = z → ∑ j, z j • v x j = 0 → z = 0) :
    ∃ r r' : τ.space → Matrix n n ℂ, B.Intertwines B r ∧ B.Intertwines B r' ∧
      (∀ x, r' x * r x = B.P x) ∧ (∀ x, r x * r' x = B.P x) ∧ (∀ x, s x * r x = r x * s x) ∧
      ∀ x, gram 1 (fun j => ∑ i, r x i j • v x i) = B.P x := by
  have hpos : ∀ x, (metric B v x).PosDef := fun x => posDef_metric (hi x)
  obtain ⟨K, hK, hKh, hKK, hKs⟩ := h.exists_root hpos
  have hu : ∀ x, IsUnit (K x + (1 - B.P x)) := fun x => by
    refine (isUnit_pow_iff two_ne_zero).1 ?_
    have e : (K x + (1 - B.P x)) ^ 2 = metric B v x := by
      rw [sq, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hKK, Matrix.mul_sub, hK.mul_proj,
        Matrix.sub_mul, hK.proj_mul, Matrix.mul_sub, Matrix.sub_mul 1 (B.P x) (B.P x), B.idem,
        metric]
      simp
    rw [e]
    exact (hpos x).isUnit
  obtain ⟨r, hr, hl, hr'⟩ : ∃ r, B.Intertwines B r ∧ (∀ x, r x * K x = B.P x) ∧
    ∀ x, K x * r x = B.P x := ⟨_, B.intertwines_inv hK hu⟩
  refine ⟨r, K, hr, hK.intertwines, hr', hl, fun x => ?_, fun x => ?_⟩
  · calc s x * r x = r x * K x * (s x * r x) := by
          rw [hl, ← Matrix.mul_assoc, h.sign.odd.proj_mul]
      _ = r x * s x * (K x * r x) := by
          rw [Matrix.mul_assoc (r x), ← Matrix.mul_assoc (K x), ← hKs]
          simp only [Matrix.mul_assoc]
      _ = r x * s x := by rw [hr', Matrix.mul_assoc, h.sign.odd.mul_proj]
  · have hrh : (r x)ᴴ = r x := by
      have h1 : K x * (r x)ᴴ = B.P x := by
        conv_lhs => rw [← (hKh x).eq, ← conjTranspose_mul, hl, (B.herm x).eq]
      have h2 : B.P x * (r x)ᴴ = (r x)ᴴ := by
        simpa [(B.herm x).eq] using congrArg conjTranspose (hr.mul_proj x)
      rw [← h2, ← hl, Matrix.mul_assoc, h1, hr.mul_proj]
    rw [gram_sum, hrh, ← hKK, ← Matrix.mul_assoc, hl, Matrix.mul_assoc, hr', B.idem]

end IsBandHom

end TwistedHilbertBundle

end FurtherNotions

end
