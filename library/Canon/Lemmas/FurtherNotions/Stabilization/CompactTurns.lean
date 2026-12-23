/-
Lifted plane rotations on compact groups over the orthogonal group.
-/
import Canon.Lemmas.FurtherNotions.Stabilization.OneParameter
import Canon.Lemmas.SymmetryType.SpinCover.TurnSystem
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The lifted plane rotations of a compact group over `O(n)`

Let `G` be a compact group with a faithful orthogonal representation and a homomorphism to `O(n)`
whose image contains `SO(n)`.  The one-parameter groups of rotations of a plane have one lift to `G`
each that is perpendicular to the kernel for the trace form of the representation, and these lifts
are a continuous `TurnSystem` (`FurtherNotions.exists_turnSystem`).
-/

open Matrix NormedSpace
open scoped Matrix.Norms.Operator

namespace FurtherNotions

/-- The rotations of a plane are a one-parameter group. -/
theorem exp_smul_planeTangent {n : ℕ} {u v : Fin n → ℝ} (h : IsOrthoPair u v) (t : ℝ) :
    exp (t • planeTangent u v) = rotationIn u v t := by
  set J := planeTangent u v with hJ
  have hR : ∀ t, HasDerivAt (fun t => rotationIn u v t) (J * rotationIn u v t) t := fun t => by
    have := (((Real.hasDerivAt_cos t).sub_const 1).smul_const (planeProjection u v)).const_add 1
      |>.add ((Real.hasDerivAt_sin t).smul_const (planeTangent u v))
    refine this.congr_deriv ?_
    simp only [J, rotationIn, mul_add, mul_one, mul_smul_comm, planeTangent_mul_planeProjection h,
      planeTangent_mul_self h]
    module
  have hE : ∀ t, HasDerivAt (fun t : ℝ => exp (t • -J)) (exp (t • -J) * -J) t := fun t =>
    hasDerivAt_exp_smul_const (-J) t
  have hM : ∀ t, HasDerivAt (fun t => exp (t • -J) * rotationIn u v t) 0 t := fun t =>
    ((hE t).fun_mul (hR t)).congr_deriv (by noncomm_ring)
  have hc : exp (t • -J) * rotationIn u v t = 1 := by
    have := is_const_of_deriv_eq_zero (fun t => (hM t).differentiableAt) (fun t => (hM t).deriv) t 0
    simpa [rotationIn_zero] using this
  have hi : exp (t • J) * exp (t • -J) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl J).neg_right.smul_left t).smul_right t),
      smul_neg, add_neg_cancel, exp_zero]
  rw [← mul_one (exp _), ← hc, ← mul_assoc, hi, one_mul]

/-- The infinitesimal rotation of a moved plane. -/
theorem planeTangent_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) :
    planeTangent (A *ᵥ u) (A *ᵥ v) = A * planeTangent u v * Aᵀ := by
  simp only [planeTangent, mul_sub, sub_mul, mul_vecMulVec, vecMulVec_mul, vecMul_transpose]

/-- The trace form of matrices. -/
def traceForm (N : ℕ) : LinearMap.BilinForm ℝ (Matrix (Fin N) (Fin N) ℝ) :=
  LinearMap.mk₂ ℝ (fun X Y => Matrix.trace (Xᵀ * Y)) (by simp [add_mul]) (by simp)
    (by simp [mul_add]) (by simp)

theorem traceForm_apply {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℝ) :
    traceForm N X Y = Matrix.trace (Xᵀ * Y) := rfl

theorem eq_zero_of_traceForm {N : ℕ} {X : Matrix (Fin N) (Fin N) ℝ} (h : traceForm N X X = 0) :
    X = 0 :=
  trace_conjTranspose_mul_self_eq_zero_iff.1 (by rwa [conjTranspose_eq_transpose_of_trivial])

theorem isSymm_traceForm (N : ℕ) : (traceForm N).IsSymm :=
  ⟨fun X Y => by
    rw [traceForm_apply, traceForm_apply, ← trace_transpose, transpose_mul, transpose_transpose]⟩

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {n N : ℕ}

/-- The homomorphism to matrices of a homomorphism to the orthogonal group. -/
abbrev matrixHom (η : G →* orthogonalGroup (Fin N) ℝ) : G →* Matrix (Fin N) (Fin N) ℝ :=
  (orthogonalGroup (Fin N) ℝ).subtype.comp η

omit [TopologicalSpace G] [CompactSpace G] in
theorem matrixHom_inv (η : G →* orthogonalGroup (Fin N) ℝ) (g : G) :
    matrixHom η g⁻¹ = (matrixHom η g)ᵀ := by
  rw [matrixHom, MonoidHom.comp_apply, map_inv]
  rfl

/-- The tangents of `π` have lifts along `η` that depend linearly on them and are equivariant: those
perpendicular to the lifts of zero. -/
theorem exists_linearLift {η : G →* orthogonalGroup (Fin N) ℝ} (hη : Continuous η)
    {π : G →* orthogonalGroup (Fin n) ℝ} (hπ : Continuous π) :
    ∃ l : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin N) (Fin N) ℝ, ∀ J,
      IsTangent (matrixHom π) J → IsTangent ((matrixHom η).prod (matrixHom π)) (l J, J) ∧
        ∀ g, matrixHom η g * l J * (matrixHom η g)ᵀ =
          l (matrixHom π g * J * (matrixHom π g)ᵀ) := by
  have hφ : Continuous (matrixHom η) := continuous_subtype_val.comp hη
  have hρ : Continuous (matrixHom π) := continuous_subtype_val.comp hπ
  let V := flowSpace (ψ := (matrixHom η).prod (matrixHom π)) (hφ.prodMk hρ)
  let K := V.comap (LinearMap.inl ℝ _ _)
  let W := V ⊓ ((traceForm N).orthogonal K).comap (LinearMap.fst ℝ _ _)
  have hK : IsCompl K ((traceForm N).orthogonal K) := by
    refine (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (isSymm_traceForm N).isRefl).2 ?_
    exact Submodule.disjoint_def.2 fun X hX hX' => eq_zero_of_traceForm (hX' X hX)
  let f := (LinearMap.snd ℝ (Matrix (Fin N) (Fin N) ℝ) (Matrix (Fin n) (Fin n) ℝ)).domRestrict W
  have hf : LinearMap.ker f = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun ⟨⟨X, J⟩, hV, hX⟩ h => ?_
    obtain rfl : J = 0 := h
    exact Subtype.ext (Prod.ext (eq_zero_of_traceForm (hX X hV)) rfl)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective f hf
  have hl : ∀ X J, (X, J) ∈ W → (g J).1.1 = X := fun X J h =>
    congrArg (fun w => w.1.1) (LinearMap.congr_fun hg ⟨(X, J), h⟩)
  refine ⟨(LinearMap.fst ℝ _ _).comp (W.subtype.comp g), fun J hJ => ?_⟩
  obtain ⟨X, hX⟩ := exists_isTangent_prod hφ hρ hJ
  obtain ⟨Z, Y, hZ, hY, rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.1 hK.codisjoint X
  have hYV : (Y, J) ∈ V := by
    have := V.sub_mem hX hZ
    simpa using this
  have e : (g J).1.1 = Y := hl Y J ⟨hYV, hY⟩
  refine ⟨?_, fun a => ?_⟩
  · show IsTangent _ ((g J).1.1, J)
    rw [e]
    exact hYV
  · show _ * (g J).1.1 * _ = (g _).1.1
    rw [e]
    refine (hl _ _ ⟨?_, fun Z hZ => ?_⟩).symm
    · have := IsTangent.conj hYV a
      simp only [MonoidHom.prod_apply, matrixHom_inv, Prod.mk_mul_mk] at this
      exact this
    · have h₁ := IsTangent.conj hZ a⁻¹
      simp only [MonoidHom.prod_apply, inv_inv, matrixHom_inv, LinearMap.inl_apply, Prod.mk_mul_mk,
        mul_zero, zero_mul] at h₁
      have h₂ : Matrix.trace (((matrixHom η a)ᵀ * Z * matrixHom η a)ᵀ * Y) = 0 := hY _ h₁
      show Matrix.trace (Zᵀ * (matrixHom η a * Y * (matrixHom η a)ᵀ)) = 0
      rw [← mul_assoc, trace_mul_comm, ← h₂]
      simp only [transpose_mul, transpose_transpose, mul_assoc]

/-- **Plane rotations lift continuously** to a compact group with a faithful orthogonal
representation and a homomorphism to `O(n)` whose image contains `SO(n)`. -/
theorem exists_turnSystem {η : G →* orthogonalGroup (Fin N) ℝ} (hη : Continuous η)
    (hηi : Function.Injective η) {π : G →* orthogonalGroup (Fin n) ℝ} (hπ : Continuous π)
    (hSO : ∀ A ∈ specialOrthogonalGroup (Fin n) ℝ, ∃ g, (π g : Matrix (Fin n) (Fin n) ℝ) = A) :
    ∃ T : TurnSystem n G, T.π = π ∧
      Continuous fun p : {q : (Fin n → ℝ) × (Fin n → ℝ) // IsOrthoPair q.1 q.2} × ℝ =>
        T.turn p.1.1.1 p.1.1.2 p.2 := by
  obtain ⟨l, hl⟩ := exists_linearLift hη hπ
  have hφ : Continuous (matrixHom η) := continuous_subtype_val.comp hη
  have hφi : Function.Injective (matrixHom η) := Subtype.val_injective.comp hηi
  have hJ : ∀ {u v : Fin n → ℝ}, IsOrthoPair u v → IsTangent (matrixHom π) (planeTangent u v) :=
    fun h t => (hSO _ (mem_specialOrthogonalGroup_iff.2
      ⟨rotationIn_mem h t, det_rotationIn h t⟩)).imp fun _ hg =>
        hg.trans (exp_smul_planeTangent h t).symm
  let turn (u v : Fin n → ℝ) (t : ℝ) : G :=
    Function.invFun (matrixHom η) (exp (t • l (planeTangent u v)))
  have key : ∀ {u v : Fin n → ℝ}, IsOrthoPair u v → ∀ t,
      matrixHom η (turn u v t) = exp (t • l (planeTangent u v)) ∧
        matrixHom π (turn u v t) = rotationIn u v t := fun {u v} h t => by
    obtain ⟨g, hg⟩ := (hl _ (hJ h)).1 t
    have e₁ : matrixHom η g = exp (t • l (planeTangent u v)) :=
      (congrArg Prod.fst hg).trans (Prod.fst_exp _)
    have e₂ : matrixHom π g = exp (t • planeTangent u v) :=
      (congrArg Prod.snd hg).trans (Prod.snd_exp _)
    have e : turn u v t = g := by
      show Function.invFun _ _ = g
      rw [← e₁, Function.leftInverse_invFun hφi]
    rw [e, e₁, e₂, exp_smul_planeTangent h]
    exact ⟨rfl, rfl⟩
  refine ⟨⟨π, turn, fun {u v} h s t => hφi ?_, fun h t => (key h t).2, fun g {u v} h t => hφi ?_,
    fun {u v} h t => hφi ?_⟩, rfl, ?_⟩
  · rw [map_mul, (key h _).1, (key h _).1, (key h _).1, add_smul]
    exact Matrix.exp_add_of_commute _ _ (((Commute.refl _).smul_left s).smul_right t)
  · have h' := h.mulVec (π g).2
    have e := (hl _ (hJ h)).2 g
    rw [map_mul, map_mul, (key h _).1, (key h' _).1, planeTangent_mulVec]
    refine Eq.trans ?_ (congrArg (fun X => exp (t • X)) e)
    rw [← matrixHom_inv]
    have := Matrix.exp_units_conj ((matrixHom η).toHomUnits g) (t • l (planeTangent u v))
    rw [← map_inv, MonoidHom.coe_toHomUnits, MonoidHom.coe_toHomUnits] at this
    rw [← this, mul_smul_comm, smul_mul_assoc]
  · rw [(key h _).1, (key h.neg_right _).1, planeTangent_neg_right, map_neg, smul_neg, neg_smul]
  · refine (hφ.isClosedEmbedding hφi).continuous_iff.2 ?_
    have hc : Continuous fun p : {q : (Fin n → ℝ) × (Fin n → ℝ) // IsOrthoPair q.1 q.2} × ℝ =>
        exp (p.2 • l (planeTangent p.1.1.1 p.1.1.2)) := by
      let +nondep : NormedAlgebra ℚ (Matrix (Fin N) (Fin N) ℝ) := .restrictScalars ℚ ℝ _
      have hu : Continuous fun p : {q : (Fin n → ℝ) × (Fin n → ℝ) // IsOrthoPair q.1 q.2} × ℝ =>
          planeTangent p.1.1.1 p.1.1.2 := by
        unfold planeTangent
        fun_prop
      exact exp_continuous.comp (continuous_snd.smul (l.continuous_of_finiteDimensional.comp hu))
    exact hc.congr fun p => (key p.1.2 p.2).1.symm

end FurtherNotions
