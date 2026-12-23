import Canon.Lemmas.FurtherNotions.FredholmK.Compression
import Canon.Lemmas.FurtherNotions.FredholmK.FiniteCapture
import Canon.Lemmas.FurtherNotions.FredholmK.TwistedOp

/-!
# Captured second gradations

Over a compact space a path of second gradations that differ from the first one by compact operators
is captured by one band of finite rank: the frame induced from finitely many orthonormal vectors.

## Main results

* `FurtherNotions.TwistedHilbertBundle.exists_isCaptured`: the band.
-/

noncomputable section

open KTheory Matrix Bundle
open scoped InnerProductSpace unitInterval

namespace FurtherNotions

namespace TwistedHilbertBundle

open FreeFermion (cj cjVec sgn)

variable {τ : EquivariantTwist} (H : TwistedHilbertBundle τ)

/-- The projection onto the even or odd vectors over a point. -/
def half (b : ℤˣ) (x : τ.space) : H.fiber →L[ℂ] H.fiber :=
  (1 / 2 : ℂ) • (1 + sgn b • H.grading x)

/-- The values of the projection. -/
lemma half_apply (b : ℤˣ) (x : τ.space) (v : H.fiber) :
    H.half b x v = (1 / 2 : ℂ) • (v + sgn b • H.grading x v) := rfl

/-- The projection depends continuously on the point. -/
lemma continuous_half (b : ℤˣ) : Continuous (H.half b) :=
  (((continuous_const (y := (1 : H.fiber →L[ℂ] H.fiber))).add
    (H.grading.continuous.const_smul (sgn b))).const_smul (1 / 2 : ℂ) :)

/-- The gradation of an even or odd vector. -/
lemma grading_half (b : ℤˣ) (x : τ.space) (v : H.fiber) :
    H.grading x (H.half b x v) = sgn b • H.half b x v := by
  rw [half_apply, map_smul, map_add, map_smul, H.grading_grading]
  rcases Int.units_eq_one_or b with rfl | rfl <;> simp <;> module

/-- The projection is self-adjoint. -/
lemma inner_half (b : ℤˣ) (x : τ.space) (v w : H.fiber) :
    ⟪H.half b x v, w⟫_ℂ = ⟪v, H.half b x w⟫_ℂ := by
  have h : ⟪H.grading x v, w⟫_ℂ = ⟪v, H.grading x w⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, (H.isSelfAdjoint_grading x).adjoint_eq]
  have hb : (starRingEnd ℂ) (sgn b) = sgn b := FreeFermion.conj_sgn b
  simp only [half_apply, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, h, hb]
  simp [map_ofNat]

/-- The squares of the norms of the even and the odd part add up. -/
lemma norm_half_sq (x : τ.space) (v : H.fiber) :
    ‖H.half 1 x v‖ ^ 2 + ‖H.half (-1) x v‖ ^ 2 = ‖v‖ ^ 2 := by
  have h := parallelogram_law_with_norm ℂ v (H.grading x v)
  have hg : ‖H.grading x v‖ = ‖v‖ := H.gradingAsSecond.norm_toFun x v
  simp only [half_apply, norm_smul, FreeFermion.sgn_one, one_smul, FreeFermion.sgn_neg_one,
    neg_one_smul, ← sub_eq_add_neg, mul_pow]
  rw [hg] at h
  norm_num
  nlinarith

variable [Fintype (τ.sym ⧸ τ.kernel)]

/-- The inverse root of the number of blocks. -/
def blockScale (τ : EquivariantTwist) [Fintype (τ.sym ⧸ τ.kernel)] : ℝ :=
  (Real.sqrt (Fintype.card (τ.sym ⧸ τ.kernel)))⁻¹

/-- The vectors of the frame induced from a family of vectors: the even and odd parts of the family,
moved from the base points of the blocks. -/
def inducedVectors {r : ℕ} (f : Fin r → H.fiber) (x : τ.space)
    (j : (τ.sym ⧸ τ.kernel) × (Fin r × ℤˣ)) : H.fiber :=
  (blockScale τ : ℂ) •
    H.op (cosetSec τ j.1) (basePoint τ j.1 x) (H.half j.2.2 (basePoint τ j.1 x) (f j.2.1))

/-- A vector moved to the base point of a block. -/
def toBase (q : τ.sym ⧸ τ.kernel) (x : τ.space) (w : H.fiber) : H.fiber :=
  H.op (cosetSec τ q)⁻¹ x w

omit [Fintype (τ.sym ⧸ τ.kernel)] in
/-- Moving to the base point and back. -/
lemma op_toBase (q : τ.sym ⧸ τ.kernel) (x : τ.space) (w : H.fiber) :
    H.op (cosetSec τ q) (basePoint τ q x) (H.toBase q x w) = w := by
  conv_rhs => rw [← H.op_one x w, ← mul_inv_cancel (cosetSec τ q), H.op_mul]
  rfl

/-- The sum of the squared pairings with the induced vectors. -/
lemma sum_inducedVectors {r : ℕ} (f : Fin r → H.fiber) (x : τ.space) (w : H.fiber) :
    ∑ j, ‖⟪H.inducedVectors f x j, w⟫_ℂ‖ ^ 2 =
      (Fintype.card (τ.sym ⧸ τ.kernel) : ℝ)⁻¹ * ∑ q,
        (∑ i, ‖⟪f i, H.half 1 (basePoint τ q x) (H.toBase q x w)⟫_ℂ‖ ^ 2 +
          ∑ i, ‖⟪f i, H.half (-1) (basePoint τ q x) (H.toBase q x w)⟫_ℂ‖ ^ 2) := by
  have h : ∀ q i b, ‖⟪H.inducedVectors f x (q, i, b), w⟫_ℂ‖ ^ 2 =
      (Fintype.card (τ.sym ⧸ τ.kernel) : ℝ)⁻¹ *
        ‖⟪f i, H.half b (basePoint τ q x) (H.toBase q x w)⟫_ℂ‖ ^ 2 := fun q i b => by
    have hs : ∀ (e : τ.extension.carrier) (z : ℂ),
        ‖signConj (τ.antilinearSign (τ.extension.ext.rightHom e)) z‖ = ‖z‖ := fun e z => by
      rw [τ.signConj_apply]
      cases τ.antiFlag e <;> simp
    conv_lhs => rw [← H.op_toBase q x w]
    rw [inducedVectors, inner_smul_left, H.inner_op, norm_mul, hs, H.inner_half, RCLike.norm_conj,
      Complex.norm_real, mul_pow, blockScale, norm_inv, inv_pow,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
  simp only [Fintype.sum_prod_type, h, ← Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [UnitsInt.univ, Finset.sum_pair (by decide)]

omit [Fintype (τ.sym ⧸ τ.kernel)] in
/-- The norm of a vector moved to the base point. -/
lemma norm_toBase (q : τ.sym ⧸ τ.kernel) (x : τ.space) (w : H.fiber) : ‖H.toBase q x w‖ = ‖w‖ :=
  H.norm_op _ _ _

variable [DecidableEq (τ.sym ⧸ τ.kernel)]

omit [Fintype (τ.sym ⧸ τ.kernel)] [DecidableEq (τ.sym ⧸ τ.kernel)] in
/-- The lift of a coset moves its base point back. -/
lemma act_basePoint (q : τ.sym ⧸ τ.kernel) (x : τ.space) :
    τ.act (τ.extension.ext.rightHom (cosetSec τ q)) (basePoint τ q x) = x := by
  refine (τ.liftAct_mul _ _ _).symm.trans ?_
  rw [mul_inv_cancel]
  simp [EquivariantTwist.liftAct, τ.act_one]

omit [Fintype (τ.sym ⧸ τ.kernel)] [DecidableEq (τ.sym ⧸ τ.kernel)] in
/-- Real multiples pass through the action. -/
lemma op_ofReal_smul (e : τ.extension.carrier) (x : τ.space) (r : ℝ) (v : H.fiber) :
    H.op e x ((r : ℂ) • v) = (r : ℂ) • H.op e x v := by
  rw [Complex.coe_smul, Complex.coe_smul, map_smul]

/-- The induced vectors of a family are equivariant maps from the induced frame. -/
lemma isBandHom_inducedVectors {r : ℕ} (f : Fin r → H.fiber) :
    H.IsBandHom (inducedFrame τ (Fin r × ℤˣ)).fullBand
      (fun _ => inducedSign τ (Fin r × ℤˣ) Prod.snd) (H.inducedVectors f) where
  sign := by
    have h : (inducedFrame τ (Fin r × ℤˣ)).IsSign
        fun _ => inducedSign τ (Fin r × ℤˣ) Prod.snd :=
      ⟨isOdd_inducedSign τ _ _, fun _ => isHermitian_inducedSign τ _ _,
        fun _ => inducedSign_mul_self τ _ _⟩
    exact ⟨h.isOddField, h.herm, h.sq_band⟩
  continuous := continuous_pi fun j => ((((H.op _).continuous.comp
    (basePoint τ j.1).continuous).clm_apply (((H.continuous_half j.2.2).comp
      (basePoint τ j.1).continuous).clm_apply continuous_const)).const_smul (blockScale τ : ℂ) :)
  proj x j := by
    show ∑ i, (1 : Matrix _ _ ℂ) i j • H.inducedVectors f x i = _
    simp [Matrix.one_apply]
  equivariant e x j := by
    obtain ⟨q, i, b⟩ := j
    have hU : (inducedFrame τ (Fin r × ℤˣ)).fullBand.U e x =
        monoMat (blockPerm τ _ e) (blockPhase τ _ e x) := by
      simp [TwistFrame.fullBand, TwistFrame.band, inducedFrame]
    have hs : ∑ k, (inducedFrame τ (Fin r × ℤˣ)).fullBand.U e x k (q, i, b) •
        H.inducedVectors f (τ.liftAct e x) k = blockPhase τ _ e x (q, i, b) •
          H.inducedVectors f (τ.liftAct e x) (coset τ e * q, i, b) := by
      rw [hU, Finset.sum_eq_single (coset τ e * q, i, b) (fun k _ hk => ?_)
        fun hk => absurd (Finset.mem_univ _) hk]
      · simp [monoMat, blockPerm]
      · simp [monoMat, blockPerm, hk]
    have he : e * cosetSec τ q = cosetSec τ (coset τ e * q) * cosetStep τ q e := by
      simp [cosetStep, mul_assoc]
    have h1 : ∀ a, H.op e x (H.op (cosetSec τ q) (basePoint τ q x) a) =
        H.op (e * cosetSec τ q) (basePoint τ q x) a := fun a => by
      rw [H.op_mul, act_basePoint]
    rw [hs, inducedVectors, op_ofReal_smul, h1, he, H.op_mul,
      τ.act_kernel _ (cosetStep_mem τ q e), H.op_kernel (cosetStep_mem τ q e), H.op_smul,
      inducedVectors, basePoint_step, smul_comm]
    rfl
  graded x j := by
    obtain ⟨q, i, b⟩ := j
    have hs : ∑ k, inducedSign τ (Fin r × ℤˣ) Prod.snd k (q, i, b) • H.inducedVectors f x k =
        sgn (τ.parity (cosetSec τ q) * b) • H.inducedVectors f x (q, i, b) := by
      simp [inducedSign, diagonal_apply, ite_smul]
    have h1 := H.op_grading (cosetSec τ q) (basePoint τ q x) (H.half b (basePoint τ q x) (f i))
    rw [act_basePoint, H.grading_half] at h1
    change _ = sgn (τ.parity (cosetSec τ q)) • _ at h1
    have h2 : ∀ v, H.op (cosetSec τ q) (basePoint τ q x) (sgn b • v) =
        sgn b • H.op (cosetSec τ q) (basePoint τ q x) v := fun v => by
      rcases Int.units_eq_one_or b with rfl | rfl <;> simp
    rw [hs, inducedVectors, map_smul, FreeFermion.sgn_mul, smul_comm (sgn _ * sgn _), mul_smul,
      ← h2, h1, smul_smul (sgn _) (sgn _), FreeFermion.sgn_mul_self, one_smul]

/-- The induced vectors of an orthonormal family are a band map of the induced frame. -/
lemma isBandMap_inducedVectors {r : ℕ} {f : Fin r → H.fiber} (hf : Orthonormal ℂ f) :
    H.IsBandMap (inducedFrame τ (Fin r × ℤˣ)).fullBand
      (fun _ => inducedSign τ (Fin r × ℤˣ) Prod.snd) (H.inducedVectors f) where
  toIsBandHom := H.isBandHom_inducedVectors f
  contraction x w := by
    have hb : ∀ v, ∑ i, ‖⟪f i, v⟫_ℂ‖ ^ 2 ≤ ‖v‖ ^ 2 := fun v => hf.sum_inner_products_le v
    have hc : (0 : ℝ) < Fintype.card (τ.sym ⧸ τ.kernel) := by
      exact_mod_cast Fintype.card_pos
    rw [sum_inducedVectors, inv_mul_le_iff₀ hc]
    refine (Finset.sum_le_sum fun q _ => add_le_add (hb _) (hb _)).trans ?_
    simp [norm_half_sq, norm_toBase]

omit [DecidableEq (τ.sym ⧸ τ.kernel)] in
/-- **One frame captures a path of second gradations with compact differences.** -/
theorem exists_isCaptured [CompactSpace τ.space] {F : I → H.SecondGradation}
    (hc : Continuous fun p : I × τ.space => (F p.1).toFun p.2)
    (hk : ∀ t x, IsCompactOperator ((F t).diff x)) :
    ∃ (r : ℕ) (f : Fin r → H.fiber), Orthonormal ℂ f ∧
      ∀ t, (F t).IsCaptured (H.inducedVectors f) := by
  have hd : Continuous fun p : I × τ.space => (F p.1).diff p.2 :=
    hc.sub (H.grading.continuous.comp continuous_snd)
  let K : ℤˣ → I × τ.space → H.fiber →L[ℂ] H.fiber := fun b p =>
    (H.half b p.2).comp ((F p.1).diff p.2)
  have hK : ∀ b, Continuous (K b) := fun b =>
    ((H.continuous_half b).comp continuous_snd).clm_comp hd
  have hKk : ∀ b p, IsCompactOperator (K b p) := fun b p =>
    show IsCompactOperator (H.half b p.2 ∘ (F p.1).diff p.2) from (hk p.1 p.2).clm_comp _
  obtain ⟨r, f, hf, hfK⟩ := exists_orthonormal_capture (K := Sum.elim (K 1) (K (-1)))
    ((hK 1).sumElim (hK (-1))) (by rintro (p | p); exacts [hKk _ _, hKk _ _])
    (by norm_num : (0 : ℝ) < 1 / 4)
  refine ⟨r, f, hf, fun t x v => ?_⟩
  have hq : ∀ q, ‖(F t).diff x v‖ ^ 2 - 1 / 2 * ‖v‖ ^ 2 ≤
      ∑ i, ‖⟪f i, H.half 1 (basePoint τ q x) (H.toBase q x ((F t).diff x v))⟫_ℂ‖ ^ 2 +
        ∑ i, ‖⟪f i, H.half (-1) (basePoint τ q x) (H.toBase q x ((F t).diff x v))⟫_ℂ‖ ^ 2 := by
    intro q
    set y := basePoint τ q x
    set w := H.toBase q x v
    have h1 : H.toBase q x ((F t).diff x v) =
        sgn (τ.parity (cosetSec τ q)⁻¹) • (F t).diff y w := (F t).op_diff _ _ _
    have hs : ∀ i b, ‖⟪f i, H.half b y (H.toBase q x ((F t).diff x v))⟫_ℂ‖ =
        ‖⟪f i, K b (t, y) w⟫_ℂ‖ := fun i b => by
      rw [h1, map_smul, inner_smul_right, norm_mul]
      rcases Int.units_eq_one_or (τ.parity (cosetSec τ q)⁻¹) with h | h <;> simp [h, K]
    simp only [hs]
    have e1 := hfK (Sum.inl (t, y)) w
    have e2 := hfK (Sum.inr (t, y)) w
    have e3 := H.norm_half_sq y ((F t).diff y w)
    have e4 : ‖(F t).diff y w‖ = ‖(F t).diff x v‖ := by
      rw [← H.norm_toBase q x ((F t).diff x v), h1, norm_smul]
      rcases Int.units_eq_one_or (τ.parity (cosetSec τ q)⁻¹) with h | h <;> simp [h]
    have e5 : ‖w‖ = ‖v‖ := H.norm_toBase q x v
    simp only [Sum.elim_inl, Sum.elim_inr] at e1 e2
    rw [e4] at e3
    rw [e5] at e1 e2
    have e6 : ∀ b, K b (t, y) w = H.half b y ((F t).diff y w) := fun _ => rfl
    rw [← e6, ← e6] at e3
    linarith
  have hn : (0 : ℝ) < Fintype.card (τ.sym ⧸ τ.kernel) := by exact_mod_cast Fintype.card_pos
  have key := Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) => hq q
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
  rw [sum_inducedVectors]
  linarith [(le_inv_mul_iff₀ hn).2 key]

end TwistedHilbertBundle

end FurtherNotions

end
