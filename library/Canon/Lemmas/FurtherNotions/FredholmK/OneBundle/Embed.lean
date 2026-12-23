import Canon.Lemmas.FurtherNotions.FredholmK.CaptureExists
import Canon.Lemmas.FurtherNotions.FredholmK.FrameBundle
import Canon.Lemmas.FurtherNotions.FredholmK.OneBundle.Copies
import Canon.Lemmas.FurtherNotions.FredholmK.OneBundle.Parseval

/-!
# Embeddings in copies of one bundle

The fibres of a twisted Hilbert bundle with a Parseval family of sections embed equivariantly in
copies of the bundle that is induced from one even and one odd vector.  So a bundle with separable
fibre embeds in infinitely many copies.

## Main definitions

* `FurtherNotions.TwistedHilbertBundle.induced`: this bundle.
* `FurtherNotions.TwistedHilbertBundle.embedAt`: the embedding of a fibre by a Parseval family.
* `FurtherNotions.TwistedHilbertBundle.embed`: the embedding by a Parseval sequence of vectors.

## Main results

* `FurtherNotions.TwistedHilbertBundle.isEven_embed`, `FurtherNotions.TwistedHilbertBundle.norm_embed`: it
  is equivariant and even, and isometric.
-/

noncomputable section

open KTheory FreeFermion
open scoped InnerProductSpace

namespace FurtherNotions

namespace TwistedHilbertBundle

variable {τ : EquivariantTwist} (L : TwistedHilbertBundle τ)

/-- The even or odd part of a vector moved to the base point of a block. -/
def blockPart (j : (τ.sym ⧸ τ.kernel) × (Fin 1 × ℤˣ)) (x : τ.space) : L.fiber →L[ℝ] L.fiber :=
  ((L.half j.2.2 (basePoint τ j.1 x)).restrictScalars ℝ).comp (L.op (cosetSec τ j.1)⁻¹ x)

lemma continuous_blockPart (j : (τ.sym ⧸ τ.kernel) × (Fin 1 × ℤˣ)) :
    Continuous (L.blockPart j) :=
  ((ContinuousLinearMap.restrictScalarsL ℂ L.fiber L.fiber ℝ ℝ).continuous.comp
    ((L.continuous_half j.2.2).comp (basePoint τ j.1).continuous)).clm_comp (L.op _).continuous

variable [Fintype (τ.sym ⧸ τ.kernel)]

lemma inner_inducedVectors (f : L.fiber) (x : τ.space) (j : (τ.sym ⧸ τ.kernel) × (Fin 1 × ℤˣ))
    (v : L.fiber) : ⟪L.inducedVectors (fun _ : Fin 1 => f) x j, v⟫_ℂ = (blockScale τ : ℂ) *
      cjNum (τ.antiFlag (cosetSec τ j.1)) ⟪f, L.blockPart j x v⟫_ℂ := by
  conv_lhs => rw [← L.op_toBase j.1 x v]
  rw [inducedVectors, inner_smul_left, L.inner_op, L.inner_half, Complex.conj_ofReal,
    τ.signConj_apply]
  rfl

variable [DecidableEq (τ.sym ⧸ τ.kernel)]

variable (τ) in
/-- The bundle induced from one even and one odd vector. -/
def induced : TwistedHilbertBundle τ :=
  frameBundle (inducedFrame τ (Fin 1 × ℤˣ)) (s := fun _ => inducedSign τ (Fin 1 × ℤˣ) Prod.snd)
    ⟨isOdd_inducedSign τ _ _, fun _ => isHermitian_inducedSign τ _ _,
      fun _ => inducedSign_mul_self τ _ _⟩

instance : FiniteDimensional ℂ (induced τ).fiber :=
  inferInstanceAs (FiniteDimensional ℂ (EuclideanSpace ℂ ((τ.sym ⧸ τ.kernel) × (Fin 1 × ℤˣ))))

variable (τ) in
/-- A multiple of a number or its conjugate as a coordinate. -/
def blockCoord (j : (τ.sym ⧸ τ.kernel) × (Fin 1 × ℤˣ)) :
    ℂ →L[ℝ] EuclideanSpace ℂ ((τ.sym ⧸ τ.kernel) × (Fin 1 × ℤˣ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 (Pi.single j ((blockScale τ : ℂ) *
        cjNum (τ.antiFlag (cosetSec τ j.1)) z))
      map_add' := fun z w => by
        cases τ.antiFlag (cosetSec τ j.1) <;> simp [cjNum, mul_add, Pi.single_add]
      map_smul' := fun r z => by
        have e : cjNum (τ.antiFlag (cosetSec τ j.1)) (r • z) =
            r • cjNum (τ.antiFlag (cosetSec τ j.1)) z := by
          cases τ.antiFlag (cosetSec τ j.1) <;> simp [cjNum]
        rw [e, mul_smul_comm, Pi.single_smul]
        rfl }

/-- The action on copies of the induced bundle. -/
lemma eq_induced_op {ι : Type} {e : τ.extension.carrier} {x : τ.space}
    {v w : Copies ι (EuclideanSpace ℂ ((τ.sym ⧸ τ.kernel) × (Fin 1 × ℤˣ)))}
    (h : ∀ i j, w i (blockPerm τ _ e j) = blockPhase τ _ e x j * cjNum (τ.antiFlag e) (v i j)) :
    w = ((induced τ).copiesOn ι).op e x v := Copies.ext fun i => PiLp.ext fun k => by
  obtain ⟨j, rfl⟩ : ∃ j, blockPerm τ _ e j = k :=
    ⟨((coset τ e)⁻¹ * k.1, k.2), by simp [blockPerm]⟩
  refine (h i j).trans ((monoMat_mulVec (blockPerm_injective τ _ e) _ _ j).trans ?_).symm
  cases τ.antiFlag e <;> rfl

/-- The gradation of copies of the induced bundle. -/
lemma eq_induced_grading {ι : Type} {x : τ.space}
    {v w : Copies ι (EuclideanSpace ℂ ((τ.sym ⧸ τ.kernel) × (Fin 1 × ℤˣ)))}
    (h : ∀ i j, w i j = sgn (τ.parity (cosetSec τ j.1) * j.2.2) * v i j) :
    w = ((induced τ).copiesOn ι).grading x v :=
  Copies.ext fun i => PiLp.ext fun j => by
    have e : euclid (inducedSign τ (Fin 1 × ℤˣ) Prod.snd) (v i) j = _ :=
      Matrix.mulVec_diagonal _ _ _
    exact (h i j).trans e.symm

section Sections

variable {ι : Type} {f : ι → τ.space → L.fiber}
  (hf : ∀ x v, HasSum (fun i => ‖⟪f i x, v⟫_ℂ‖ ^ 2) (‖v‖ ^ 2))

/-- The pairings of a vector with the vectors induced from those of a family of sections, as a
real-linear map. -/
def embedReal (x : τ.space) : L.fiber →L[ℝ]
    Copies ι (EuclideanSpace ℂ ((τ.sym ⧸ τ.kernel) × (Fin 1 × ℤˣ))) :=
  ∑ j, (Copies.map (blockCoord τ j)).comp
    (((coords (hf (basePoint τ j.1 x))).restrictScalars ℝ).comp (L.blockPart j x))

lemma embedReal_apply (x : τ.space) (v : L.fiber) (i : ι)
    (j : (τ.sym ⧸ τ.kernel) × (Fin 1 × ℤˣ)) : L.embedReal hf x v i j =
      ⟪L.inducedVectors (fun _ : Fin 1 => f i (basePoint τ j.1 x)) x j, v⟫_ℂ := by
  have e : L.embedReal hf x v i =
      ∑ j, blockCoord τ j ⟪f i (basePoint τ j.1 x), L.blockPart j x v⟫_ℂ := by
    show Copies.eval i (L.embedReal hf x v) = _
    rw [embedReal, sum_apply, map_sum]
    rfl
  rw [e, inner_inducedVectors]
  show EuclideanSpace.proj (𝕜 := ℂ) j
    (∑ j, blockCoord τ j ⟪f i (basePoint τ j.1 x), L.blockPart j x v⟫_ℂ) = _
  rw [map_sum, Finset.sum_eq_single j (fun i _ hi => ?_) fun h => absurd (Finset.mem_univ _) h]
  · exact Pi.single_eq_same _ _
  · exact Pi.single_eq_of_ne hi.symm _

/-- The pairings of a vector with the vectors induced from those of a family of sections. -/
def embedAt (x : τ.space) : L.fiber →L[ℂ]
    Copies ι (EuclideanSpace ℂ ((τ.sym ⧸ τ.kernel) × (Fin 1 × ℤˣ))) where
  toFun := L.embedReal hf x
  map_add' := map_add _
  map_smul' := fun c v => Copies.ext fun i => PiLp.ext fun j =>
    (L.embedReal_apply hf x _ i j).trans ((inner_smul_right _ _ _).trans
      (congrArg (c * ·) (L.embedReal_apply hf x v i j).symm))
  cont := (L.embedReal hf x).continuous

/-- The pairings are equivariant. -/
lemma embedAt_op (e : τ.extension.carrier) (x : τ.space) (v : L.fiber) (i : ι)
    (j : (τ.sym ⧸ τ.kernel) × (Fin 1 × ℤˣ)) :
    L.embedAt hf (τ.act (τ.extension.ext.rightHom e) x) (L.op e x v) i (blockPerm τ _ e j) =
      blockPhase τ _ e x j * cjNum (τ.antiFlag e) (L.embedAt hf x v i j) := by
  have h : L.blockPart (blockPerm τ _ e j) (τ.liftAct e x) (L.op e x v) =
      kernelPhase τ (cosetStep τ j.1 e) (basePoint τ j.1 x) • L.blockPart j x v := by
    show L.half j.2.2 (basePoint τ (coset τ e * j.1) (τ.liftAct e x))
      (L.op (cosetSec τ (coset τ e * j.1))⁻¹ (τ.liftAct e x) (L.op e x v)) = _
    rw [basePoint_step, EquivariantTwist.liftAct, ← L.op_mul,
      show (cosetSec τ (coset τ e * j.1))⁻¹ * e = cosetStep τ j.1 e * (cosetSec τ j.1)⁻¹ by
        simp [cosetStep, mul_assoc],
      L.op_mul, L.op_kernel (cosetStep_mem τ j.1 e), map_smul]
    rfl
  refine (L.embedReal_apply hf _ _ i _).trans (Eq.trans ?_
    (congrArg (_ * cjNum _ ·) (L.embedReal_apply hf x v i j).symm))
  rw [inner_inducedVectors, inner_inducedVectors]
  have hr : cjNum (τ.antiFlag e) (blockScale τ) = blockScale τ := by
    cases τ.antiFlag e <;> simp [cjNum]
  erw [h, basePoint_step]
  rw [inner_smul_right, cjNum_mul, cjNum_mul, cjNum_cjNum, ← antiFlag_cosetSec τ, hr,
    mul_left_comm]
  rfl

/-- The pairings are even. -/
lemma embedAt_grading (x : τ.space) (v : L.fiber) (i : ι)
    (j : (τ.sym ⧸ τ.kernel) × (Fin 1 × ℤˣ)) : L.embedAt hf x (L.grading x v) i j =
      sgn (τ.parity (cosetSec τ j.1) * j.2.2) * L.embedAt hf x v i j := by
  have h : L.blockPart j x (L.grading x v) =
      sgn (τ.parity (cosetSec τ j.1) * j.2.2) • L.blockPart j x v := by
    have hp : τ.paritySign (τ.extension.ext.rightHom (cosetSec τ j.1)⁻¹) =
        τ.parity (cosetSec τ j.1) := by simp [EquivariantTwist.parity]
    have hg (b : ℤˣ) (y : τ.space) (w : L.fiber) :
        L.half b y (L.grading y w) = sgn b • L.half b y w := by
      rw [half_apply, half_apply, L.grading_grading]
      rcases Int.units_eq_one_or b with rfl | rfl <;> simp <;> module
    show L.half j.2.2 _ (L.op (cosetSec τ j.1)⁻¹ x (L.grading x v)) = _
    rw [L.op_grading, map_smul, hp, sgn_mul, mul_smul]
    exact congrArg (_ • ·) (hg _ _ _)
  refine (L.embedReal_apply hf _ _ i _).trans (Eq.trans ?_
    (congrArg (_ * ·) (L.embedReal_apply hf x v i j).symm))
  rw [inner_inducedVectors, inner_inducedVectors, h, inner_smul_right, cjNum_mul, cjNum_sgn,
    mul_left_comm]

/-- The pairings are an isometry. -/
lemma norm_embedAt (x : τ.space) (v : L.fiber) : ‖L.embedAt hf x v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  refine (Copies.hasSum_norm_sq (L.embedReal hf x v)).unique ?_
  have h (i : ι) : ‖L.embedReal hf x v i‖ ^ 2 = ∑ j, (Fintype.card (τ.sym ⧸ τ.kernel) : ℝ)⁻¹ *
      ‖⟪f i (basePoint τ j.1 x), L.blockPart j x v⟫_ℂ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [embedReal_apply, inner_inducedVectors, norm_mul, mul_pow, blockScale]
    cases τ.antiFlag (cosetSec τ j.1) <;> simp [cjNum, norm_inner_symm (L.blockPart j x v)]
  simp only [h]
  have hc : (Fintype.card (τ.sym ⧸ τ.kernel) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have e : ‖v‖ ^ 2 = ∑ j, (Fintype.card (τ.sym ⧸ τ.kernel) : ℝ)⁻¹ * ‖L.blockPart j x v‖ ^ 2 := by
    have h (q : τ.sym ⧸ τ.kernel) : ∑ i : Fin 1 × ℤˣ, ‖L.blockPart (q, i) x v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [Fintype.sum_prod_type, Fintype.sum_unique, UnitsInt.univ, Finset.sum_pair (by decide)]
      exact (L.norm_half_sq _ _).trans (by rw [← L.norm_toBase q x v]; rfl)
    rw [← Finset.mul_sum, Fintype.sum_prod_type]
    simp [h, hc]
  rw [e]
  exact hasSum_sum fun j _ => (hf _ _).mul_left _

end Sections

variable {f : ℕ → L.fiber} (hf : ∀ v, HasSum (fun n => ‖⟪f n, v⟫_ℂ‖ ^ 2) (‖v‖ ^ 2))

/-- The embedding of a Parseval sequence of constant sections, which is norm continuous. -/
def embed : C(τ.space, L.fiber →L[ℂ] (induced τ).copies.fiber) where
  toFun := L.embedAt (f := fun n _ => f n) fun _ => hf
  continuous_toFun := (ContinuousLinearMap.restrictScalarsIsometry ℂ L.fiber
    (Copies ℕ (EuclideanSpace ℂ ((τ.sym ⧸ τ.kernel) × (Fin 1 × ℤˣ)))) ℝ
      ℝ).isometry.isEmbedding.continuous_iff.2 (continuous_finsetSum _ fun j _ =>
        continuous_const.clm_comp ((continuous_const (y := (coords hf).restrictScalars ℝ)).clm_comp
          (L.continuous_blockPart j)))

/-- The embedding is equivariant and even. -/
lemma isEven_embed : L.IsEven (induced τ).copies (L.embed hf) :=
  ⟨fun e x v => eq_induced_op (L.embedAt_op _ e x v),
    fun x v => eq_induced_grading (L.embedAt_grading _ x v)⟩

/-- The embedding is isometric. -/
lemma norm_embed (x : τ.space) (v : L.fiber) : ‖L.embed hf x v‖ = ‖v‖ := L.norm_embedAt _ x v

end TwistedHilbertBundle

end FurtherNotions
