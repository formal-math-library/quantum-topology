import Canon.Lemmas.FurtherTheory.BandInsulator.FieldHamiltonian
import Canon.Lemmas.BandInsulator.FreeBand

/-!
# Cancellation of gapped systems

The double of a system is the sum of the system and of the one on the same space in which an
element over `g` acts with the extra sign `φ g * c g`. On it `H ⊕ -H` turns, through gapped
Hamiltonians, into one that does not depend on `H`.

## Main definitions

* `FurtherTheory.BandInsulator.conjugate`: the system with the extra sign.
* `FurtherTheory.BandInsulator.double`: the double of a system.
* `FurtherTheory.BandInsulator.turned`: the turned Hamiltonians on the double.

## Main results

* `FurtherTheory.BandInsulator.homotopic_turned`: `H ⊕ -H` is homotopic to the common system.
* `FurtherTheory.BandInsulator.mk_add_mk_negated`,
  `FurtherTheory.BandInsulator.mk_add_mk_negatedPair`: the phases cancel.
* `FurtherTheory.BandInsulator.mk_eq_zero_of_anticommuting`: an anticommuting flat Hamiltonian
  makes the phase vanish modulo odd involutions.
-/

noncomputable section

open KTheory Matrix AltlandZirnbauer
open scoped InnerProductSpace

namespace FurtherTheory.BandInsulator

open FreeFermion (cj sgn)

/-- A gapped field with renamed basis is gapped. -/
lemma isGapped_reindex {τ : EquivariantTwist} {n m : Type} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] {B : BandFrame τ n} {h : τ.space → Matrix n n ℂ} (hh : B.IsGapped h)
    (e : n ≃ m) : (B.reindex e).IsGapped fun x => (h x).submatrix e.symm e.symm where
  odd := hh.odd.reindex e
  herm x := (hh.herm x).submatrix _
  unit x := by
    show IsUnit ((h x).submatrix e.symm e.symm + (1 - (B.P x).submatrix e.symm e.symm))
    rw [← submatrix_one_equiv e.symm]
    exact (isUnit_submatrix_equiv (A := h x + (1 - B.P x)) e.symm e.symm).2 (hh.unit x)

/-- A sign field with renamed basis is a sign field. -/
lemma isSign_reindex {τ : EquivariantTwist} {n m : Type} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] {B : BandFrame τ n} {h : τ.space → Matrix n n ℂ} (hh : B.IsSign h)
    (e : n ≃ m) : (B.reindex e).IsSign fun x => (h x).submatrix e.symm e.symm where
  odd := hh.odd.reindex e
  herm x := (hh.herm x).submatrix _
  sq x := by
    rw [submatrix_mul_equiv, hh.sq]
    rfl

/-- Two anticommuting sign fields: the second is an odd automorphism for the first. -/
lemma hasOddInvolution_of_anticommuting {τ : EquivariantTwist} {n : Type} [Fintype n]
    [DecidableEq n] {B : BandFrame τ n} {A q : τ.space → Matrix n n ℂ} (hA : B.IsSign A)
    (hq : B.IsSign q) (h : ∀ x, q x * A x = -(A x * q x)) :
    (B.graded hA.odd hA.sq).HasOddInvolution := by
  refine Supplements.hasOddInvolution_of_gradation (B.gradation hq.odd hq.sq)
    fun x v => Subtype.ext ?_
  show q x *ᵥ (A x *ᵥ v.1) = -(A x *ᵥ (q x *ᵥ v.1))
  rw [mulVec_mulVec, mulVec_mulVec, h, neg_mulVec]

variable {d : ℕ} {σ : LatticeSymmetry d}

variable (σ) in
/-- The sign `φ c` of an element of the extended group. -/
def turn : σ.extension.carrier →* ℤˣ :=
  (σ.antiunitary * σ.hamiltonian).comp σ.extension.ext.rightHom

/-- The sign `φ c` is one on scalars. -/
lemma turn_inl (z : Circle) : turn σ (σ.extension.ext.inl z) = 1 := by
  simp [turn, σ.extension.ext.rightHom_inl]

/-- The sign `φ c` is one on translations. -/
lemma turn_splitting (n : σ.translations) : turn σ (σ.splitting n) = 1 := by
  simp [turn, σ.rightHom_splitting, σ.antiunitary_translation _ n.2,
    σ.hamiltonian_translation _ n.2]

/-- An element acting with the sign `φ c`, read in the frame. -/
lemma frame_turn (S : LatticeSystem σ) (e : σ.extension.carrier) (f : σ.LatticeSpace S.rank) :
    S.frame (((turn σ e : ℤ) • S.rep e) (S.toSpace f)) =
      σ.symbolOp (σ.extension.ext.rightHom e) (sgn (turn σ e) • S.repMatrix e) f := by
  have h : σ.symbolOp (σ.extension.ext.rightHom e) (sgn (turn σ e) • S.repMatrix e) f =
      sgn (turn σ e) • σ.symbolOp (σ.extension.ext.rightHom e) (S.repMatrix e) f :=
    DFunLike.congr_fun (σ.mulOp_smul (sgn (turn σ e))
      ((S.repMatrix e).comp (σ.momentumAct (σ.extension.ext.rightHom e)⁻¹)))
      (σ.twistOp (σ.extension.ext.rightHom e) f)
  rw [h, ← S.inFrame_rep]
  rcases Int.units_eq_one_or (turn σ e) with h | h <;> simp [h, sgn]

/-- An element acting with the sign `φ c` anticommutes with a negated Hamiltonian as the element
commutes with the Hamiltonian. -/
lemma turn_rep_neg_op {S : LatticeSystem σ} (H : S.Hamiltonian) (e : σ.extension.carrier)
    (v : S.space) : (turn σ e : ℤ) • S.rep e (-H.op v) =
      ((σ.hamiltonian (σ.extension.ext.rightHom e) : ℤ) : ℂ) •
        -H.op ((turn σ e : ℤ) • S.rep e v) := by
  rcases Int.units_eq_one_or (turn σ e) with h | h <;> simp [h, H.rep_comm]

/-- A negated Hamiltonian read in the frame. -/
lemma frame_neg_op {S : LatticeSystem σ} (H : S.Hamiltonian) (f : σ.LatticeSpace S.rank) :
    S.frame (-H.op (S.toSpace f)) = σ.mulOp (-H.field) f := by
  rw [← neg_one_smul ℂ H.field, σ.mulOp_smul, map_neg, H.inFrame_op]
  simp

/-- The system on the same space and band in which an element over `g` acts with the extra
sign `φ g * c g`. -/
@[reducible]
def conjugate (S : LatticeSystem σ) : LatticeSystem σ where
  space := S.space
  rep :=
    { toFun := fun e => (turn σ e : ℤ) • S.rep e
      map_one' := by simp
      map_mul' := fun e e' => by
        rcases Int.units_eq_one_or (turn σ e) with h | h <;>
          rcases Int.units_eq_one_or (turn σ e') with h' | h' <;> simp [h, h'] }
  rep_inl z v := by simp [turn_inl, S.rep_inl]
  rep_inner e v w := by
    rcases Int.units_eq_one_or (turn σ e) with h | h <;> simp [h, S.rep_inner]
  rank := S.rank
  proj := S.proj
  proj_isProjection := S.proj_isProjection
  projOp := S.projOp
  projOp_symbol := S.projOp_symbol
  frame := S.frame
  frame_range := S.frame_range
  frame_translation n l v := by simp [turn_splitting, S.frame_translation]
  rep_symbol e :=
    ⟨_, (funext (frame_turn S e) : (fun f => S.frame (((turn σ e : ℤ) • S.rep e) (S.toSpace f))) =
      σ.symbolOp (σ.extension.ext.rightHom e) (sgn (turn σ e) • S.repMatrix e)) ▸
      σ.hasBlochSymbol_symbolOp _ _⟩

/-- The symbols of the conjugate system. -/
lemma conjugate_repMatrix (S : LatticeSystem σ) (e : σ.extension.carrier) (χ : σ.Torus) :
    (conjugate S).repMatrix e χ = sgn (turn σ e) • S.repMatrix e χ :=
  LatticeSystem.symbol_eq (σ.extension.ext.rightHom e)
    (K := (conjugate S).repMatrix e) (L := sgn (turn σ e) • S.repMatrix e)
    (fun f => ((conjugate S).inFrame_rep e f).symm.trans (frame_turn S e f)) χ

/-- The negative Hamiltonian on the conjugate system. -/
def negated {S : LatticeSystem σ} (H : S.Hamiltonian) : (conjugate S).Hamiltonian where
  op := -H.op
  isSymmetric v w := (inner_neg_left (H.op v) (show S.space from w)).trans
    ((congrArg Neg.neg (H.isSymmetric v w)).trans (inner_neg_right _ _).symm)
  isUnit := H.isUnit.neg
  rep_comm e v := turn_rep_neg_op H e v
  symbol := by
    refine ⟨⟨fun χ => LinearMap.toContinuousLinearMap (toEuclideanLin ((-H.field : C(σ.Torus, _)) χ)),
      (LinearMap.continuous_of_finiteDimensional
        ((toEuclideanLin (𝕜 := ℂ) (m := Fin S.rank) (n := Fin S.rank)).trans
          LinearMap.toContinuousLinearMap).toLinearMap).comp (-H.field).continuous⟩, ?_⟩
    have h' := σ.hasBlochSymbol_symbolOp 1 (-H.field)
    simp only [LatticeSymmetry.anti, map_one,
      show decide ((1 : ℤˣ) = -1) = false from rfl] at h'
    refine (?_ : (conjugate S).inFrame (-H.op : S.space →L[ℂ] S.space) =
      σ.symbolOp 1 (-H.field)) ▸ h'
    exact funext fun f => (frame_neg_op H f).trans (σ.symbolOp_one _ f).symm

/-- The field of the negative Hamiltonian. -/
lemma field_negated {S : LatticeSystem σ} (H : S.Hamiltonian) (χ : σ.Torus) :
    (negated H).field χ = -H.field χ :=
  DFunLike.congr_fun (σ.mulOp_injective (a₁ := (negated H).field) (a₂ := -H.field)
    (ContinuousLinearMap.ext fun f =>
      ((negated H).inFrame_op f).symm.trans (frame_neg_op H f))) χ

/-- The band of the double: the band and the conjugate band, side by side. -/
def doubleBand (S : LatticeSystem σ) : BandFrame σ.twist (Fin (S.rank + S.rank)) :=
  (S.bandFrame.sum (conjugate S).bandFrame).reindex finSumFinEquiv

/-- The double of a system. -/
@[reducible]
def double (S : LatticeSystem σ) : LatticeSystem σ := (doubleBand S).latticeSystem

/-- A field turned by `(a, b)` into the off-diagonal one. -/
def turnedField (S : LatticeSystem σ) (h : σ.twist.space → Matrix (Fin S.rank) (Fin S.rank) ℂ)
    (a b : ℝ) (χ : σ.twist.space) :
    Matrix (Fin S.rank ⊕ Fin S.rank) (Fin S.rank ⊕ Fin S.rank) ℂ :=
  fromBlocks ((a : ℂ) • h χ) (((b : ℂ) * Complex.I) • S.bandFrame.P χ)
    (-(((b : ℂ) * Complex.I) • S.bandFrame.P χ)) (-((a : ℂ) • h χ))

/-- The square of the sum of two positive multiples is invertible. -/
lemma isUnit_sq_add {n : Type} [Fintype n] [DecidableEq n] {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (hu : IsUnit Q) {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    IsUnit (((a : ℂ) ^ 2) • (Q * Q) + ((b : ℂ) ^ 2) • (1 : Matrix n n ℂ)) := by
  open scoped ComplexOrder in
  by_cases hb : b = 0
  · subst hb
    have ha : (a : ℂ) ^ 2 = 1 := by exact_mod_cast (by simpa using hab : a ^ 2 = 1)
    simpa [ha] using hu.mul hu
  · refine (PosDef.posSemidef_add ?_ (PosDef.one.smul (α := ℂ) ?_)).isUnit
    · have := posSemidef_conjTranspose_mul_self ((a : ℂ) • Q)
      rwa [conjTranspose_smul, hQ.eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        show star (a : ℂ) * (a : ℂ) = (a : ℂ) ^ 2 by simp [sq]] at this
    · have : (0 : ℝ) < b ^ 2 := by positivity
      exact_mod_cast this

variable {S : LatticeSystem σ} {h : σ.twist.space → Matrix (Fin S.rank) (Fin S.rank) ℂ}

/-- The turned fields are odd. -/
lemma isOddField_turned (hh : S.bandFrame.IsOddField h) (a b : ℝ) :
    (S.bandFrame.sum (conjugate S).bandFrame).IsOddField (turnedField S h a b) := by
  have hP : ∀ χ, (conjugate S).bandFrame.P χ = S.bandFrame.P χ := fun _ => rfl
  refine ⟨?_, fun χ => ?_, fun χ => ?_, fun e χ => ?_⟩
  · exact (hh.continuous.const_smul (a : ℂ)).matrix_fromBlocks
      (S.bandFrame.P.continuous.const_smul ((b : ℂ) * Complex.I))
      (S.bandFrame.P.continuous.const_smul ((b : ℂ) * Complex.I)).neg
      (hh.continuous.const_smul (a : ℂ)).neg
  · simp only [turnedField, BandFrame.sum_P, hP, fromBlocks_multiply]
    simp [hh.proj_mul, S.bandFrame.idem]
  · simp only [turnedField, BandFrame.sum_P, hP, fromBlocks_multiply]
    simp [hh.mul_proj, S.bandFrame.idem]
  · have hU : (conjugate S).bandFrame.U e χ = sgn (turn σ e) • S.bandFrame.U e χ :=
      conjugate_repMatrix S e χ
    have h1 := hh.equiv e χ
    have h2 := S.bandFrame.mul_proj e χ
    have h3 := S.bandFrame.proj_mul e χ
    simp only [turnedField, BandFrame.sum_U, hU, FreeFermion.cj_fromBlocks, FreeFermion.cj_neg,
      FreeFermion.cj_smul, fromBlocks_multiply, fromBlocks_smul]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_neg,
      Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, h1, h2, h3, smul_smul, smul_neg]
    have ht : turn σ e = σ.antiunitary (σ.extension.ext.rightHom e) *
        σ.hamiltonian (σ.extension.ext.rightHom e) := rfl
    have hp : σ.twist.parity e = σ.hamiltonian (σ.extension.ext.rightHom e) := rfl
    have hf : σ.twist.antiFlag e =
        decide (σ.antiunitary (σ.extension.ext.rightHom e) = -1) := rfl
    rw [ht, hp, hf]
    rcases Int.units_eq_one_or (σ.antiunitary (σ.extension.ext.rightHom e)) with hφ | hφ <;>
      rcases Int.units_eq_one_or (σ.hamiltonian (σ.extension.ext.rightHom e)) with hc | hc <;>
        simp [hφ, hc, sgn]

/-- The square of a turned field. -/
lemma turnedField_sq (hh : S.bandFrame.IsOddField h) (a b : ℝ) (χ : σ.twist.space) :
    turnedField S h a b χ * turnedField S h a b χ =
      fromBlocks (((a : ℂ) ^ 2) • (h χ * h χ) + ((b : ℂ) ^ 2) • S.bandFrame.P χ) 0 0
        (((a : ℂ) ^ 2) • (h χ * h χ) + ((b : ℂ) ^ 2) • S.bandFrame.P χ) := by
  simp only [turnedField, fromBlocks_multiply, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.mul_smul, Matrix.smul_mul, hh.proj_mul, hh.mul_proj, S.bandFrame.idem, smul_smul]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  congr 1 <;> match_scalars <;>
    first | ring1 | linear_combination (-(b : ℂ) ^ 2) * hI

/-- The unturned and the fully turned field anticommute. -/
lemma turnedField_anticomm (hh : S.bandFrame.IsOddField h) (χ : σ.twist.space) :
    turnedField S h 1 0 χ * turnedField S h 0 1 χ =
      -(turnedField S h 0 1 χ * turnedField S h 1 0 χ) := by
  simp [turnedField, fromBlocks_multiply, fromBlocks_neg, hh.proj_mul, hh.mul_proj]

/-- The turned fields are gapped. -/
lemma isGapped_turned (hh : S.bandFrame.IsGapped h) {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    (S.bandFrame.sum (conjugate S).bandFrame).IsGapped (turnedField S h a b) := by
  have ho := isOddField_turned hh.odd a b
  refine ⟨ho, fun χ => ?_, fun χ => ?_⟩
  · show (fromBlocks _ _ _ _)ᴴ = fromBlocks _ _ _ _
    simp [fromBlocks_conjTranspose, conjTranspose_smul, (hh.herm χ).eq, (S.bandFrame.herm χ).eq]
  · set T := turnedField S h a b χ with hT
    set P := (S.bandFrame.sum (conjugate S).bandFrame).P χ with hP
    have hl : P * T = T := ho.proj_mul χ
    have hr : T * P = T := ho.mul_proj χ
    have hi : P * P = P := (S.bandFrame.sum (conjugate S).bandFrame).idem χ
    have hM : (T + (1 - P)) * (T + (1 - P)) = T * T + (1 - P) := by
      simp [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, hl, hr, hi]
    have hQ : (h χ + (1 - S.bandFrame.P χ)) * (h χ + (1 - S.bandFrame.P χ)) =
        h χ * h χ + (1 - S.bandFrame.P χ) := by
      simp [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, hh.odd.proj_mul,
        hh.odd.mul_proj, S.bandFrame.idem]
    have hN := isUnit_sq_add ((hh.herm χ).add (isHermitian_one.sub (S.bandFrame.herm χ)))
      (hh.unit χ) hab
    have hab' : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = 1 := by exact_mod_cast hab
    have hMu : IsUnit ((T + (1 - P)) * (T + (1 - P))) := by
      rw [hM, hT, turnedField_sq hh.odd, hP, BandFrame.sum_P, ← fromBlocks_one,
        sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, fromBlocks_add, isUnit_iff_isUnit_det]
      simp only [neg_zero, add_zero]
      rw [det_fromBlocks_zero₁₂]
      have e : ((a : ℂ) ^ 2) • ((h χ + (1 - S.bandFrame.P χ)) * (h χ + (1 - S.bandFrame.P χ))) +
          ((b : ℂ) ^ 2) • (1 : Matrix (Fin S.rank) (Fin S.rank) ℂ) =
          ((a : ℂ) ^ 2) • (h χ * h χ) + ((b : ℂ) ^ 2) • S.bandFrame.P χ +
            (1 + -S.bandFrame.P χ) := by
        rw [hQ]
        match_scalars <;>
          first | ring1 | linear_combination hab' | linear_combination -hab'
      exact ((isUnit_iff_isUnit_det _).1 (e ▸ hN)).mul ((isUnit_iff_isUnit_det _).1 (e ▸ hN))
    rw [isUnit_iff_isUnit_det, det_mul] at hMu
    exact (isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_left hMu)

/-- A turned sign field is a sign field. -/
lemma isSign_turned (hh : S.bandFrame.IsSign h) {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    (S.bandFrame.sum (conjugate S).bandFrame).IsSign (turnedField S h a b) := by
  refine ⟨isOddField_turned hh.odd a b, (isGapped_turned hh.isGapped hab).herm, fun χ => ?_⟩
  have hab' : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = 1 := by exact_mod_cast hab
  rw [turnedField_sq hh.odd, hh.sq, ← add_smul, hab', one_smul]
  rfl

/-- The turned Hamiltonians on the double: `(1, 0)` gives `H ⊕ -H`, and `(0, 1)` one that does
not depend on `H`. -/
def turned (H : S.Hamiltonian) {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) : (double S).Hamiltonian :=
  BandFrame.hamiltonianOf _ (isGapped_reindex (isGapped_turned H.isGapped_field hab) finSumFinEquiv)

/-- The field of a turned Hamiltonian. -/
lemma field_turned (H : S.Hamiltonian) {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) (χ : σ.Torus) :
    (turned H hab).field χ =
      (turnedField S H.field a b χ).submatrix finSumFinEquiv.symm finSumFinEquiv.symm :=
  BandFrame.field_hamiltonianOf _ _ χ

/-- Turned Hamiltonians depend only on the two coefficients. -/
lemma turned_congr (H : S.Hamiltonian) {a b a' b' : ℝ} {hab : a ^ 2 + b ^ 2 = 1}
    (hab' : a' ^ 2 + b' ^ 2 = 1) (ha : a = a') (hb : b = b') : turned H hab = turned H hab' := by
  subst ha hb
  rfl

/-- Turned fully, nothing is left of the Hamiltonian. -/
theorem turned_zero_one_eq (H H' : S.Hamiltonian) (hab : (0 : ℝ) ^ 2 + 1 ^ 2 = 1) :
    turned H hab = turned H' hab :=
  hamiltonian_ext_field fun χ => by simp [field_turned, turnedField]; rfl

/-- Unturned, the field of `H ⊕ -H` is block diagonal. -/
lemma field_turned_one (H : S.Hamiltonian) (hab : (1 : ℝ) ^ 2 + 0 ^ 2 = 1) (χ : σ.Torus) :
    (turned H hab).field χ = (fromBlocks (H.field χ) 0 0 (-H.field χ)).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm := by
  refine (field_turned H hab χ).trans (congrArg (fun M : Matrix (Fin S.rank ⊕ Fin S.rank)
    (Fin S.rank ⊕ Fin S.rank) ℂ => M.submatrix finSumFinEquiv.symm finSumFinEquiv.symm) ?_)
  simp [turnedField]

variable (S) in
/-- The two projections of the double. -/
def doubleSplitting : LatticeSystem.Splitting (double S) S (conjugate S) :=
  ⟨BandFrame.sumFst S.bandFrame, BandFrame.sumSnd (conjugate S).bandFrame,
    BandFrame.sumFst_mul_adjoint _, BandFrame.sumSnd_mul_adjoint _,
    BandFrame.sumFst_mul_sumSnd _ _,
    fun χ => (BandFrame.sum_adjoint_mul S.bandFrame (conjugate S).bandFrame χ).trans
      (BandFrame.latticeSystem_projMatrix _ χ).symm,
    fun e χ => (BandFrame.sumFst_equiv S.bandFrame (conjugate S).bandFrame e χ).trans
      (congrArg (_ * ·) ((doubleBand S).latticeSystem_repMatrix e χ).symm),
    fun e χ => (BandFrame.sumSnd_equiv S.bandFrame (conjugate S).bandFrame e χ).trans
      (congrArg (_ * ·) ((doubleBand S).latticeSystem_repMatrix e χ).symm)⟩

/-- On the two summands `H ⊕ -H` is `H` and the negative of `H`. -/
lemma doubleSplitting_op (H : S.Hamiltonian) (hab : (1 : ℝ) ^ 2 + 0 ^ 2 = 1)
    (v : (double S).space) :
    (doubleSplitting S).equiv ((turned H hab).op v) =
      WithLp.toLp 2 (H.op ((doubleSplitting S).equiv v).fst,
        (negated H).op ((doubleSplitting S).equiv v).snd) := by
  refine (doubleSplitting S).equiv_op (fun χ => ?_) (fun χ => ?_) v
  · rw [field_turned_one]
    exact BandFrame.sumFst_mul_block S.bandFrame χ (H.proj_mul_field χ)
      (H.field_mul_proj χ) (-H.field χ)
  · rw [field_turned_one, field_negated]
    exact BandFrame.sumSnd_mul_block (conjugate S).bandFrame χ (H.field χ)
      (h' := -H.field χ)
      ((Matrix.mul_neg _ _).trans (congrArg Neg.neg (H.proj_mul_field χ)))
      ((Matrix.neg_mul _ _).trans (congrArg Neg.neg (H.field_mul_proj χ)))

/-- `H ⊕ -H` is a sum of the system and its negative on the conjugate system. -/
theorem isDirectSum_turned (H : S.Hamiltonian) (hab : (1 : ℝ) ^ 2 + 0 ^ 2 = 1) :
    (⟨double S, turned H hab⟩ : GappedSystem σ).IsDirectSum ⟨S, H⟩
      ⟨conjugate S, negated H⟩ :=
  ⟨(doubleSplitting S).equiv, (doubleSplitting S).isSumMap, doubleSplitting_op H hab⟩

/-- Cosine and sine lie on the circle. -/
lemma cos_sq_add_sin_sq' (θ : ℝ) : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ

/-- The turned Hamiltonians vary continuously with the angle. -/
lemma continuous_turned (H : S.Hamiltonian) :
    Continuous fun t : unitInterval =>
      (turned H (cos_sq_add_sin_sq' ((t : ℝ) * (Real.pi / 2)))).op := by
  refine BandFrame.continuous_hamiltonianOf_op _ _ ?_
  have hθ : Continuous fun p : unitInterval × σ.twist.space => (p.1 : ℝ) * (Real.pi / 2) :=
    (continuous_subtype_val.comp continuous_fst).mul continuous_const
  have hc := Complex.continuous_ofReal.comp (Real.continuous_cos.comp hθ)
  have hs := (Complex.continuous_ofReal.comp (Real.continuous_sin.comp hθ)).mul
    (continuous_const (y := Complex.I))
  have hh := H.field.continuous.comp (continuous_snd (X := unitInterval) (Y := σ.twist.space))
  have hP := S.bandFrame.P.continuous.comp
    (continuous_snd (X := unitInterval) (Y := σ.twist.space))
  exact ((hc.smul hh).matrix_fromBlocks (hs.smul hP) (hs.smul hP).neg
    (hc.smul hh).neg).matrix_submatrix _ _

/-- **`H ⊕ -H` is homotopic to a system independent of `H`.** -/
theorem homotopic_turned (H H' : S.Hamiltonian) (h₁ : (1 : ℝ) ^ 2 + 0 ^ 2 = 1)
    (h₀ : (0 : ℝ) ^ 2 + 1 ^ 2 = 1) :
    (⟨double S, turned H h₁⟩ : GappedSystem σ).Homotopic ⟨double S, turned H' h₀⟩ := by
  refine ⟨_, _, continuous_turned H, congrArg (GappedSystem.mk _) ?_,
    congrArg (GappedSystem.mk _) ((turned_zero_one_eq H' H h₀).trans ?_)⟩
  · exact (turned_congr H h₁ (by simp) (by simp)).symm
  · exact (turned_congr H h₀ (by simp) (by simp)).symm

/-- A flat Hamiltonian anticommuting with another one: the graded band has an odd automorphism. -/
theorem hasOddInvolution_bandGraded (P : GappedSystem σ) (G : P.system.Hamiltonian)
    (hP : ∀ χ, P.hamiltonian.field χ * P.hamiltonian.field χ = P.system.projMatrix χ)
    (hG : ∀ χ, G.field χ * G.field χ = P.system.projMatrix χ)
    (h : ∀ χ, G.field χ * P.hamiltonian.field χ = -(P.hamiltonian.field χ * G.field χ)) :
    P.bandGraded.HasOddInvolution := by
  have hA : P.system.bandFrame.IsSign P.hamiltonian.field :=
    ⟨P.hamiltonian.isGapped_field.odd, P.hamiltonian.isGapped_field.herm, hP⟩
  have hq : P.system.bandFrame.IsSign G.field :=
    ⟨G.isGapped_field.odd, G.isGapped_field.herm, hG⟩
  refine hasOddInvolution_of_anticommuting P.hamiltonian.isSign_sign hq fun χ => ?_
  rw [show P.hamiltonian.sign = P.system.bandFrame.flatField P.hamiltonian.field from rfl,
    hA.flatField_eq]
  exact h χ

/-- A flat Hamiltonian anticommuting with another one: the phase vanishes modulo odd involutions. -/
theorem mk_eq_zero_of_anticommuting (P : GappedSystem σ) (G : P.system.Hamiltonian)
    (hP : ∀ χ, P.hamiltonian.field χ * P.hamiltonian.field χ = P.system.projMatrix χ)
    (hG : ∀ χ, G.field χ * G.field χ = P.system.projMatrix χ)
    (h : ∀ χ, G.field χ * P.hamiltonian.field χ = -(P.hamiltonian.field χ * G.field χ)) :
    PhasesModOdd.mk P = 0 :=
  PhasesModOdd.mk_of_hasOddInvolution P.isBlochTransform_bandGraded
    (hasOddInvolution_bandGraded P G hP hG h)

/-- The off-diagonal system of a double has an odd automorphism. -/
theorem hasOddInvolution_turned_zero_one (H : S.Hamiltonian) (h₀ : (0 : ℝ) ^ 2 + 1 ^ 2 = 1) :
    (⟨double S, turned H h₀⟩ : GappedSystem σ).bandGraded.HasOddInvolution := by
  have h₁ : (1 : ℝ) ^ 2 + 0 ^ 2 = 1 := by norm_num
  have hF : S.bandFrame.IsSign (flatten H).field :=
    ⟨(flatten H).isGapped_field.odd, (flatten H).isGapped_field.herm,
      field_sq_of_op (flatten_flatten_apply H)⟩
  rw [turned_zero_one_eq H (flatten H) h₀]
  refine hasOddInvolution_bandGraded _ (turned (flatten H) h₁) (fun χ => ?_) (fun χ => ?_)
    fun χ => ?_
  · rw [field_turned, show (double S).projMatrix χ = (doubleBand S).P χ from
      BandFrame.latticeSystem_projMatrix _ χ]
    exact (isSign_reindex (isSign_turned hF h₀) finSumFinEquiv).sq χ
  · rw [field_turned, show (double S).projMatrix χ = (doubleBand S).P χ from
      BandFrame.latticeSystem_projMatrix _ χ]
    exact (isSign_reindex (isSign_turned hF h₁) finSumFinEquiv).sq χ
  · refine (congrArg₂ (· * ·) (field_turned _ h₁ χ) (field_turned _ h₀ χ)).trans
      (Eq.trans ?_ (congrArg Neg.neg
        (congrArg₂ (· * ·) (field_turned _ h₀ χ) (field_turned _ h₁ χ)).symm))
    have key : ∀ M M' : Matrix (Fin S.rank ⊕ Fin S.rank) (Fin S.rank ⊕ Fin S.rank) ℂ,
        M * M' = -(M' * M) →
        M.submatrix finSumFinEquiv.symm finSumFinEquiv.symm *
            M'.submatrix finSumFinEquiv.symm finSumFinEquiv.symm =
          -(M'.submatrix finSumFinEquiv.symm finSumFinEquiv.symm *
            M.submatrix finSumFinEquiv.symm finSumFinEquiv.symm) := fun M M' hM => by
      rw [submatrix_mul_equiv, submatrix_mul_equiv, hM]
      rfl
    exact key _ _ (turnedField_anticomm hF.odd χ)

/-- The phase of the off-diagonal system of a double vanishes modulo odd involutions. -/
theorem mk_turned_zero_one (H : S.Hamiltonian) (h₀ : (0 : ℝ) ^ 2 + 1 ^ 2 = 1) :
    PhasesModOdd.mk (⟨double S, turned H h₀⟩ : GappedSystem σ) = 0 :=
  PhasesModOdd.mk_of_hasOddInvolution (GappedSystem.isBlochTransform_bandGraded _)
    (hasOddInvolution_turned_zero_one H h₀)

/-- **A gapped system and its negative on the conjugate system cancel.** -/
theorem mk_add_mk_negated (H : S.Hamiltonian) :
    PhasesModOdd.mk (⟨S, H⟩ : GappedSystem σ) +
      PhasesModOdd.mk ⟨conjugate S, negated H⟩ = 0 := by
  have h₁ : (1 : ℝ) ^ 2 + 0 ^ 2 = 1 := by norm_num
  have h₀ : (0 : ℝ) ^ 2 + 1 ^ 2 = 1 := by norm_num
  rw [← PhasesModOdd.mk_of_isDirectSum (isDirectSum_turned H h₁),
    PhasesModOdd.mk_of_homotopic (homotopic_turned H H h₁ h₀), mk_turned_zero_one]

/-- A band with a continuous orthonormal frame gives a free system. -/
theorem isFree_of_frame {M N : ℕ} (B : BandFrame σ.twist (Fin M))
    (W : C(σ.twist.space, Matrix (Fin M) (Fin N) ℂ)) (hl : ∀ χ, (W χ)ᴴ * W χ = 1)
    (hr : ∀ χ, W χ * (W χ)ᴴ = B.P χ) : B.latticeSystem.IsFree := by
  have key : ∀ (x : σ.twist.space),
      (∀ v w : EuclideanSpace ℂ (Fin N),
        ⟪toEuclideanLin (W x) v, toEuclideanLin (W x) w⟫_ℂ = ⟪v, w⟫_ℂ) ∧
      (∀ v : Fin N → ℂ, B.P x *ᵥ (W x *ᵥ v) = W x *ᵥ v) ∧
      ∀ v : Fin M → ℂ, W x *ᵥ ((W x)ᴴ *ᵥ v) = B.P x *ᵥ v := fun x => by
    refine ⟨fun v w => ?_, fun v => ?_, fun v => ?_⟩
    · rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint]
      simp [toEuclideanLin, toLpLin_apply, mulVec_mulVec, hl x]
    · rw [mulVec_mulVec, ← hr x, Matrix.mul_assoc, hl x, Matrix.mul_one]
    · rw [mulVec_mulVec, hr x]
  refine ⟨N, ⟨fun χ => LinearMap.toContinuousLinearMap (toEuclideanLin (W χ)),
    (LinearMap.continuous_of_finiteDimensional
      ((toEuclideanLin (𝕜 := ℂ) (m := Fin M) (n := Fin N)).trans
        LinearMap.toContinuousLinearMap).toLinearMap).comp W.continuous⟩,
    fun χ => ⟨(key χ).1, Set.ext fun u => ⟨?_, ?_⟩⟩⟩
  · rintro ⟨v, rfl⟩
    exact ⟨WithLp.toLp 2 (W χ *ᵥ v.ofLp), congrArg (WithLp.toLp 2) ((key χ).2.1 v.ofLp)⟩
  · rintro ⟨v, rfl⟩
    exact ⟨WithLp.toLp 2 ((W χ)ᴴ *ᵥ (v.ofLp : Fin M → ℂ)),
      congrArg (WithLp.toLp 2) ((key χ).2.2 v.ofLp)⟩

/-- The double of a free system is free. -/
theorem isFree_double (hS : S.IsFree) : (double S).IsFree := by
  obtain ⟨N, ⟨T⟩⟩ := hS.exists_trivialisation
  refine isFree_of_frame (doubleBand S)
    ⟨fun χ => (fromBlocks (T.W χ) 0 0 (T.W χ)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm,
      (T.W.continuous.matrix_fromBlocks continuous_const continuous_const
        T.W.continuous).matrix_submatrix _ _⟩ (fun χ => ?_) fun χ => ?_
  · show ((fromBlocks (T.W χ) 0 0 (T.W χ)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm)ᴴ *
      (fromBlocks (T.W χ) 0 0 (T.W χ)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm = 1
    simp [conjTranspose_submatrix, submatrix_mul_equiv, fromBlocks_conjTranspose,
      fromBlocks_multiply, T.left]
  · show (fromBlocks (T.W χ) 0 0 (T.W χ)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm *
      ((fromBlocks (T.W χ) 0 0 (T.W χ)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm)ᴴ =
      (fromBlocks (S.bandFrame.P χ) 0 0 (S.bandFrame.P χ)).submatrix finSumFinEquiv.symm
        finSumFinEquiv.symm
    simp [conjTranspose_submatrix, submatrix_mul_equiv, fromBlocks_conjTranspose,
      fromBlocks_multiply, T.right]

/-- The pair of negative Hamiltonians on the conjugate system. -/
def negatedPair (P : InsulatorPair σ) : InsulatorPair σ :=
  ⟨conjugate P.system, P.isFree, negated P.first, negated P.second⟩

/-- **A pair and the pair of negative Hamiltonians on the conjugate system cancel.** -/
theorem mk_add_mk_negatedPair (P : InsulatorPair σ) :
    TopologicalPhases.mk P + TopologicalPhases.mk (negatedPair P) = 0 := by
  have h₁ : (1 : ℝ) ^ 2 + 0 ^ 2 = 1 := by norm_num
  have h₀ : (0 : ℝ) ^ 2 + 1 ^ 2 = 1 := by norm_num
  let R : InsulatorPair σ := ⟨double P.system, isFree_double P.isFree, turned P.first h₁,
    turned P.second h₁⟩
  let R₀ : InsulatorPair σ := ⟨double P.system, isFree_double P.isFree, turned P.first h₀,
    turned P.second h₀⟩
  have hsum : R.IsDirectSum P (negatedPair P) :=
    ⟨(doubleSplitting P.system).equiv, (doubleSplitting P.system).isSumMap,
      doubleSplitting_op P.first h₁, doubleSplitting_op P.second h₁⟩
  have hpath : R.Homotopic R₀ := by
    refine ⟨_, isFree_double P.isFree, _, _, continuous_turned P.first, continuous_turned P.second,
      congrArg₂ (InsulatorPair.mk _ _) (turned_congr P.first h₁ (by simp) (by simp)).symm
        (turned_congr P.second h₁ (by simp) (by simp)).symm,
      congrArg₂ (InsulatorPair.mk _ _) (turned_congr P.first h₀ (by simp) (by simp)).symm
        (turned_congr P.second h₀ (by simp) (by simp)).symm⟩
  rw [← TopologicalPhases.mk_of_isDirectSum hsum, TopologicalPhases.mk_of_homotopic hpath]
  exact TopologicalPhases.mk_of_eq (turned_zero_one_eq P.first P.second h₀)

end FurtherTheory.BandInsulator

end
