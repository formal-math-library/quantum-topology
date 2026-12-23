/-
A family of diagonal representations of the group of a torus.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TorusGenerators
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TwistedVariety.Chart
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TwistedVariety.FactoringTuples

/-!
# Diagonal representations of the group of a torus

In genus one the representations which take the generators to `diag (eˢ, e⁻ˢ)` and `diag (eᵗ, e⁻ᵗ)`,
with a fixed anticommuting last pair, are a holomorphic family of twisted representations.  The
symplectic form is `2 ds ∧ dt` at the trivial one.

## Main definitions

* `FurtherTheory.LagrangianFloer.expMatrix t`: the matrix `diag (eᵗ, e⁻ᵗ)`.
-/

open FarTopology.SkeinFloer
open scoped ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.LagrangianFloer

/-- At the identity the last pair of the chart is the anticommuting pair. -/
theorem slice_one : sliceFst 1 = pairFst ∧ sliceSnd 1 = pairSnd := by
  have h1 : torusTarget 1 = -1 := by simp [torusTarget]
  have h2 : sliceSlope 1 = 0 := by simp [sliceSlope, h1]
  have h3 : sliceFactor 1 = 1 := by simp [sliceFactor, h2]
  have h4 : sliceSnd 1 = pairSnd := by simp [sliceSnd, h2, h3]
  have h5 : sliceIntertwiner 1 = (2 : ℂ) • pairFst := by
    rw [sliceIntertwiner, h4, h1, h2, h3]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pairFst, pairSnd] <;> ring
  refine ⟨?_, h4⟩
  have h6 : (sliceIntertwiner 1).det = (4 : ℝ) := by
    simp [h5, pairFst, Matrix.det_fin_two]
    linear_combination -4 * Complex.I_mul_I
  have h7 : ((4 : ℝ) : ℂ) ^ (-(1 / 2) : ℂ) = 1 / 2 := by
    rw [show (-(1 / 2) : ℂ) = ((-(1 / 2) : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by norm_num), show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [sliceFst, h6, h5, smul_smul, h7]
  simp

/-- The matrix `diag (eᵗ, e⁻ᵗ)`. -/
def expMatrix (t : ℂ) : SL(2, ℂ) :=
  ⟨!![Complex.exp t, 0; 0, Complex.exp (-t)], by simp [← Complex.exp_add]⟩

theorem expMatrix_zero : expMatrix 0 = 1 :=
  Subtype.ext (by simp [expMatrix, Matrix.one_fin_two])

/-- The matrices `diag (eˢ, e⁻ˢ)` and `diag (eᵗ, e⁻ᵗ)` at the two generators. -/
def expPair (t : Coord 2) : Fin 1 ⊕ Fin 1 → SL(2, ℂ) :=
  Sum.elim (fun _ => expMatrix (t 0)) fun _ => expMatrix (t 1)

theorem commutatorProduct_expPair (t : Coord 2) :
    commutatorProduct (tupleArray (expPair t)) = 1 := by
  have h : ∀ s t, expMatrix s * expMatrix t = expMatrix t * expMatrix s := fun s t =>
    Subtype.ext (by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    simp [expMatrix, mul_comm])
  rw [commutatorProduct_tupleArray]
  simp [Surface.surfaceRelator, expPair, h (t 0)]

/-- The derivative of the pair at `0`. -/
theorem hasFDerivAt_expPair : HasFDerivAt (fun t => tupleArray (expPair t))
    (ContinuousLinearMap.pi fun s => .pi fun i => .pi fun j => (!![1, 0; 0, -1] i j : ℂ) •
      (.proj (s.elim (fun _ => 0) fun _ => 1) : Coord 2 →L[ℂ] ℂ)) 0 := by
  have h : ∀ (k i j : Fin 2), HasFDerivAt (fun t : Coord 2 => (expMatrix (t k)).1 i j)
      ((!![1, 0; 0, -1] i j : ℂ) • (.proj k : Coord 2 →L[ℂ] ℂ)) 0 := fun k i j => by
    have h1 : HasFDerivAt (fun t : Coord 2 => t k) (.proj k : Coord 2 →L[ℂ] ℂ) 0 :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) k).hasFDerivAt
    have h0 : HasFDerivAt (fun _ : Coord 2 => (0 : ℂ)) (0 : Coord 2 →L[ℂ] ℂ) 0 :=
      hasFDerivAt_const _ _
    fin_cases i <;> fin_cases j
    · exact h1.cexp.congr_fderiv (by ext; simp)
    · exact h0.congr_fderiv (by ext; simp)
    · exact h0.congr_fderiv (by ext; simp)
    · exact h1.neg.cexp.congr_fderiv (by ext; simp)
  exact hasFDerivAt_pi.2 (Sum.rec (fun _ => hasFDerivAt_pi.2 fun i => hasFDerivAt_pi.2 (h 0 i))
    fun _ => hasFDerivAt_pi.2 fun i => hasFDerivAt_pi.2 (h 1 i))

/-- The pair is holomorphic. -/
theorem contDiff_expPair : ContDiff ℂ ω fun t => tupleArray (expPair t) := by
  have h : ∀ (k i j : Fin 2), ContDiff ℂ ω fun t : Coord 2 => (expMatrix (t k)).1 i j :=
    fun k i j => by
    have h1 : ContDiff ℂ ω fun t : Coord 2 => t k := contDiff_apply ℂ ℂ k
    fin_cases i <;> fin_cases j
    exacts [h1.cexp, contDiff_const, contDiff_const, h1.neg.cexp]
  exact contDiff_pi.2 (Sum.rec (fun _ => contDiff_pi.2 fun i => contDiff_pi.2 (h 0 i))
    fun _ => contDiff_pi.2 fun i => contDiff_pi.2 (h 1 i))

universe u

variable {π : Type u} [Group π] {e : FreeGroup (Fin 2 ⊕ Fin 2) ≃* π}

/-- The representations with values `diag (eˢ, e⁻ˢ)` and `diag (eᵗ, e⁻ᵗ)` at the first two
generators and a fixed last pair. -/
def IsExpFamily (r : Coord 2 → TwistedRep e) : Prop :=
  ∀ t, (r t).1 (e (.of (.inl 0))) = expMatrix (t 0) ∧ (r t).1 (e (.of (.inr 0))) = expMatrix (t 1) ∧
    ((r t).1 (e (.of (.inl 1)))).1 = !![Complex.I, 0; 0, -Complex.I] ∧
    ((r t).1 (e (.of (.inr 1)))).1 = !![0, 1; -1, 0]

theorem isExpFamily_iff {r : Coord 2 → TwistedRep e} :
    IsExpFamily r ↔ ∀ t, (r t).matrices = stabilise (tupleArray (expPair t)) := by
  obtain ⟨h1, h2⟩ := slice_one
  refine forall_congr' fun t => ?_
  have h4 : ∀ s : Fin 1 ⊕ Fin 1, matrixAt (stabilise (tupleArray (expPair t)))
      (s.map Fin.castSucc Fin.castSucc) = (expPair t s).1 := fun s =>
    congrArg Matrix.of (stabilise_castSucc (tupleArray (expPair t)) s)
  have h5 : matrixAt (stabilise (tupleArray (expPair t))) (.inl (Fin.last 1)) = pairFst := by
    rw [matrixAt, stabilise, Sum.elim_inl, Fin.snoc_last, commutatorProduct_expPair, h1]
    rfl
  have h6 : matrixAt (stabilise (tupleArray (expPair t))) (.inr (Fin.last 1)) = pairSnd := by
    rw [matrixAt, stabilise, Sum.elim_inr, Fin.snoc_last, commutatorProduct_expPair, h2]
    rfl
  rw [funext_iff, Sum.forall, Fin.forall_fin_two, Fin.forall_fin_two]
  exact ⟨fun ⟨ha, hb, hc, hd⟩ =>
    ⟨⟨(congrArg Subtype.val ha).trans (h4 (.inl 0)).symm, hc.trans h5.symm⟩,
      (congrArg Subtype.val hb).trans (h4 (.inr 0)).symm, hd.trans h6.symm⟩,
    fun ⟨⟨ha, hc⟩, hb, hd⟩ => ⟨Subtype.ext (Eq.trans ha (h4 (.inl 0))),
      Subtype.ext (Eq.trans hb (h4 (.inr 0))), Eq.trans hc h5, Eq.trans hd h6⟩⟩

theorem exists_isExpFamily (e : FreeGroup (Fin 2 ⊕ Fin 2) ≃* π) :
    ∃ r : Coord 2 → TwistedRep e, IsExpFamily r := by
  choose r hr using fun t => exists_matrices_eq e (stabilise_mem_twistedRepresentations
    (fun s => (expPair t s).2) (commutatorProduct_expPair t ▸ one_mem_sliceDomain))
  exact ⟨r, isExpFamily_iff.2 hr⟩

/-- **The symplectic form** on the family is `2 ds ∧ dt` at the trivial representation. -/
theorem IsExpFamily.twistedSurfaceForm_eq_two {r : Coord 2 → TwistedRep e} (h : IsExpFamily r) :
    ContDiffAt ℂ ω (fun t => (r t).matrices) 0 ∧
      twistedSurfaceForm (fun t => (r t).matrices) 0 (Pi.single 0 1) (Pi.single 1 1) = 2 := by
  have hmat : (fun t => (r t).matrices) = stabilise ∘ fun t => tupleArray (expPair t) :=
    funext (isExpFamily_iff.1 h)
  have hst : AnalyticAt ℂ stabilise (tupleArray (expPair 0)) :=
    analyticAt_stabilise (commutatorProduct_expPair 0 ▸ one_mem_sliceDomain)
  have hD := hasFDerivAt_expPair
  rw [hmat]
  have h1 : ∀ v, fderiv ℂ (stabilise ∘ fun t => tupleArray (expPair t)) 0 v =
      fderiv ℂ stabilise (tupleArray (expPair 0))
        (fderiv ℂ (fun t => tupleArray (expPair t)) 0 v) :=
    fun v => by
      rw [fderiv_comp 0 hst.differentiableAt hD.differentiableAt]
      rfl
  have h2 : (tupleArray (expPair 0) : SurfaceTuple 1) = fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
    funext (Sum.rec (fun _ => congrArg Subtype.val expMatrix_zero) fun _ =>
      congrArg Subtype.val expMatrix_zero)
  have h3 : fderiv ℂ (fun t => tupleArray (expPair t)) 0 (Pi.single 0 1) =
      (Sum.elim (fun _ => !![1, 0; 0, -1]) 0 : SurfaceTuple 1) := by
    rw [hD.fderiv]
    funext s i j
    rcases s with s | s
    exacts [mul_one _, mul_zero _]
  have h4 : fderiv ℂ (fun t => tupleArray (expPair t)) 0 (Pi.single 1 1) =
      (Sum.elim 0 fun _ => !![1, 0; 0, -1] : SurfaceTuple 1) := by
    rw [hD.fderiv]
    funext s i j
    rcases s with s | s
    exacts [mul_zero _, mul_one _]
  refine ⟨hst.contDiffAt.comp 0 contDiff_expPair.contDiffAt,
    (congrArg₂ (fun a b => twistedCharacterForm 2
    (stabilise (tupleArray (expPair 0))) a b) ((h1 _).trans (congrArg _ h3))
      ((h1 _).trans (congrArg _ h4))).trans ?_⟩
  rw [h2]
  exact twistedSurfaceForm_one_value

end FurtherTheory.LagrangianFloer

end
