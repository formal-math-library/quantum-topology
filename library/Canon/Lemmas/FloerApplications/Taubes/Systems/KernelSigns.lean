/-
The sign of a linear equation on a punctured surface with one further equation.
-/
import Canon.Lemmas.FloerApplications.Taubes.Systems.Signs

/-!
# One further equation

A linear equation on a punctured surface with one further equation is uniquely solvable exactly if
the further equation is not zero on the kernel. If it is replaced by another one, the sign changes
by the signs of the values on the kernel.

## Main results

* `FarFloer.Taubes.isInvertible_borderedBy_single`: the linear algebra.
* `FarFloer.Taubes.AreSurfaceSigns.of_kernel`: the signs of systems on a surface.
-/

universe u

open Complex EmbeddedContact Manifold Set
open FurtherProofs FurtherProofs.InstantonKnot
open FurtherProofs.PropertyP (finiteRank_le_approximable relSign_add_smulRight
  smulRight_mem_finiteRank)
open scoped ContDiff Manifold

noncomputable section

namespace FarFloer.Taubes

attribute [local instance] circleBorel borelSpace_circle

section Linear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **One further equation** is replaced by another one that is not zero on the kernel. -/
theorem isInvertible_borderedBy_single {T : E →L[ℝ] F} {φ φ' : E →L[ℝ] ℝ} {e : Fin 0 → F}
    {M : Matrix (Fin 1) (Fin 0) ℝ} (h : (borderedBy T e (fun _ => φ) M).IsInvertible) {K : E}
    (hK : T K = 0) (hφ' : φ' K ≠ 0) :
    (borderedBy T e (fun _ => φ') M).IsInvertible ∧
      sign (borderedBy T e (fun _ => φ) M) (borderedBy T e (fun _ => φ') M) =
        SignType.sign (φ K) * SignType.sign (φ' K) := by
  let S := borderedBy T e (fun _ => φ) M
  let ψ : E × (Fin 0 → ℝ) →L[ℝ] ℝ := (φ' - φ).comp (.fst ℝ E (Fin 0 → ℝ))
  let v : F × (Fin 1 → ℝ) := (0, fun _ => 1)
  have h1 : borderedBy T e (fun _ => φ') M = S + ψ.smulRight v := by
    refine ContinuousLinearMap.ext fun x => Prod.ext ?_ (funext fun j => ?_)
    · simp [S, borderedBy_apply, v]
    · simp [S, borderedBy_apply, ψ, v, Subsingleton.elim x.2 0]
  have hS (x : E) : S (x, 0) = (T x, fun _ => φ x) := by simp [S, borderedBy_apply]
  have hφ : φ K ≠ 0 := fun h0 => by
    have h2 : ((K, 0) : E × (Fin 0 → ℝ)) = 0 := h.injective (by
      rw [map_zero]
      exact (hS K).trans (by rw [hK, h0]; rfl))
    exact hφ' (by rw [show K = 0 from congrArg Prod.fst h2, map_zero])
  have hw : S.inverse v = (φ K)⁻¹ • (K, 0) := by
    rw [show v = S ((φ K)⁻¹ • (K, 0)) by
      rw [map_smul, hS, hK]
      refine Prod.ext (smul_zero _).symm (funext fun j => (inv_mul_cancel₀ hφ).symm)]
    exact h.inverse_apply_self _
  have hψ : 1 + ψ (S.inverse v) = (φ K)⁻¹ * φ' K := by
    rw [hw, map_smul]
    show 1 + (φ K)⁻¹ * (φ' K - φ K) = _
    field_simp
    ring
  have h0 : 1 + ψ (S.inverse v) ≠ 0 := hψ ▸ mul_ne_zero (inv_ne_zero hφ) hφ'
  have h2 : (S + ψ.smulRight v).IsInvertible := by
    have h3 (y) : S (S.inverse y) = y := h.self_apply_inverse y
    have h4 (x) : S.inverse (S x) = x := h.inverse_apply_self x
    refine .of_inverse (g := S.inverse - (1 + ψ (S.inverse v))⁻¹ •
      (ψ.comp S.inverse).smulRight (S.inverse v)) (ContinuousLinearMap.ext fun y => ?_)
      (ContinuousLinearMap.ext fun x => ?_)
    · show S (S.inverse y - (1 + ψ (S.inverse v))⁻¹ • ψ (S.inverse y) • S.inverse v) +
        ψ (S.inverse y - (1 + ψ (S.inverse v))⁻¹ • ψ (S.inverse y) • S.inverse v) • v = y
      rw [map_sub, map_smul, map_smul, h3, h3, map_sub, map_smul, map_smul, smul_eq_mul,
        smul_eq_mul]
      have h5 := inv_mul_cancel₀ h0
      linear_combination (norm := module) (-ψ (S.inverse y)) • congrArg (fun a : ℝ => a • v) h5
    · show S.inverse (S x + ψ x • v) -
        (1 + ψ (S.inverse v))⁻¹ • ψ (S.inverse (S x + ψ x • v)) • S.inverse v = x
      rw [map_add, map_smul, h4, map_add, map_smul, smul_eq_mul]
      have h5 := inv_mul_cancel₀ h0
      linear_combination (norm := module) (-ψ x) • congrArg (fun a : ℝ => a • S.inverse v) h5
  refine ⟨h1 ▸ h2, ?_⟩
  rw [h1, sign_eq_relSign h h2 ?_, relSign_add_smulRight h h2, hψ]
  · obtain h3 | h3 := hφ.lt_or_gt
    · simp [sign_mul, sign_neg (inv_lt_zero.2 h3), sign_neg h3]
    · simp [sign_mul, sign_pos (inv_pos.2 h3), sign_pos h3]
  · rw [add_sub_cancel_left]
    exact finiteRank_le_approximable (smulRight_mem_finiteRank _ _)

end Linear

variable {σ₀ : (ℝ → ℂ →L[ℝ] ℂ) → (ℝ → ℂ →L[ℝ] ℂ) → BorderFunction CylinderSobolev CylinderSquare}
  {dg : (ℝ → ℂ →L[ℝ] ℂ) → ZMod 2} {M : Type u} {v : Parametrisation M} [T2Space v.Domain]
  [IsManifold 𝓘(ℂ) ω v.Domain] {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {X : v.Domain → ℂ} {hX : IsSurfaceField v σ l X} {O : Type} [LinearOrder O] {rk : v.Domain → O}
  {ν : SurfaceSystem v → ℤ}

/-- **The further equation of a linear equation on a surface** is replaced by another one: the sign
changes by the signs of the values on a solution. -/
theorem AreSurfaceSigns.of_kernel (hν : AreSurfaceSigns σ₀ dg hX rk ν)
    {B : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ} {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ} {w w' : v.Domain → ℂ} {κ : ℝ}
    (h : SurfaceSystem.IsRegular ⟨B, A, 0, 1, Fin.elim0, fun _ => w⟩ hX κ) {K : SobolevField hX}
    (hK : termOperator hX h.isBoundedTerm K = 0) (hw' : squareForm hX w' K ≠ 0) :
    ∃ κ', SurfaceSystem.IsRegular ⟨B, A, 0, 1, Fin.elim0, fun _ => w'⟩ hX κ' ∧
      ν ⟨B, A, 0, 1, Fin.elim0, fun _ => w'⟩ = SignType.sign (squareForm hX w K) *
        SignType.sign (squareForm hX w' K) * ν ⟨B, A, 0, 1, Fin.elim0, fun _ => w⟩ := by
  have h0 : (borderedBy (termOperator hX h.isBoundedTerm)
      (fun i : Fin 0 => squareVector hX (Fin.elim0 i : v.Domain → ℂ))
      (fun _ : Fin 1 => squareForm hX w) 0).IsInvertible := h.isInvertible
  obtain ⟨h1, h2⟩ := isInvertible_borderedBy_single h0 hK hw'
  set S' : SurfaceSystem v := ⟨B, A, 0, 1, Fin.elim0, fun _ => w'⟩ with hS'
  have h1' : (S'.operator hX h.isBoundedTerm).IsInvertible := h1
  have h3 : 0 < ‖(S'.operator hX h.isBoundedTerm).inverse‖ + 1 := by positivity
  have h' : S'.IsRegular hX (‖(S'.operator hX h.isBoundedTerm).inverse‖ + 1)⁻¹ :=
    { h with
      isInvertible := h1'
      pos := inv_pos.2 h3
      le_norm := fun x => by
        rw [inv_mul_le_iff₀ h3]
        have h4 := (S'.operator hX h.isBoundedTerm).inverse.le_opNorm
          (S'.operator hX h.isBoundedTerm x)
        rw [h1'.inverse_apply_self] at h4
        exact h4.trans (by gcongr; linarith) }
  refine ⟨_, h', ?_⟩
  have h4 := hν.mul_eq_sign h h (fun _ _ => rfl) fun _ _ _ => rfl
  have h5 := hν.mul_eq_sign h h' (fun _ _ => rfl) fun _ _ _ => rfl
  rw [sign_self] at h4
  rw [← one_mul (ν S'), ← h4, mul_assoc, h5]
  exact (congrArg _ h2).trans (mul_comm _ _)

end FarFloer.Taubes
