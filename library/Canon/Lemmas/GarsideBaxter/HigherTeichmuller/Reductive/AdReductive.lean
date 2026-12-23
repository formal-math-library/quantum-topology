/-
Irreducible homomorphisms with split loxodromic generators are reductive.
-/
import Canon.FockGoncharov.HigherTeichmuller.Hitchin
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Reductive.Balanced
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.StdBasis

/-!
# Irreducible homomorphisms with split loxodromic generators are reductive

A homomorphism to `PGL_m(ℝ)` that is irreducible on `ℝ^m` and sends the elements of a finite
generating set to classes of diagonalisable matrices with distinct eigenvalues of one sign has a
completely reducible adjoint action.  The logarithms of these matrices have the same stable
subspaces of vectors, and their commutators the same stable spaces of matrices.

## Main statements

* `GarsideBaxter.HigherTeichmuller.isAdReductive_of_irreducible`
-/

open Matrix FockGoncharov
open scoped MatrixGroups

namespace GarsideBaxter.HigherTeichmuller

/-- Operators with a common eigenbasis: if the eigenvalues of `S` are a function of those of `T`
then a subspace stable under `T` is stable under `S`. -/
lemma mem_of_mem_of_eigenbasis {ι V : Type*} [Finite ι] [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis ι ℝ V) {T S : Module.End ℝ V} {x y : ι → ℝ}
    (hT : ∀ i, T (b i) = x i • b i) (hS : ∀ i, S (b i) = y i • b i)
    (hxy : ∀ i j, x i = x j → y i = y j) {W : Submodule ℝ V} (hW : ∀ v ∈ W, T v ∈ W) :
    ∀ v ∈ W, S v ∈ W := by
  obtain ⟨r, hr⟩ := (Polynomial.exists_eval_eq_iff x y).mpr fun i j => hxy i j
  have hST : S = Polynomial.aeval T r := b.ext fun i => by
    rw [hS, Module.End.aeval_apply_of_mem_apply_eq_smul (hT i), hr]
  intro v hv
  rw [hST]
  exact Polynomial.aeval_apply_smul_mem_of_le_comap hv r T hW

/-- Two lifts of one element of `PGL_m(ℝ)` act on matrices by the same conjugation. -/
lemma conj_eq_of_mk_eq {m : ℕ} {A B : GL (Fin m) ℝ} (h : (A : RealPGL m) = B)
    (X : Matrix (Fin m) (Fin m) ℝ) :
    (A : Matrix (Fin m) (Fin m) ℝ) * X * (A⁻¹ : GL (Fin m) ℝ) =
      (B : Matrix (Fin m) (Fin m) ℝ) * X * (B⁻¹ : GL (Fin m) ℝ) := by
  obtain ⟨u, hB⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.1 h
  have hcomm : ((Matrix.GeneralLinearGroup.scalar (Fin m) u : GL (Fin m) ℝ) :
      Matrix (Fin m) (Fin m) ℝ) * X = X * (Matrix.GeneralLinearGroup.scalar (Fin m) u :
      GL (Fin m) ℝ) := by
    simpa using (Matrix.scalar_commute (u : ℝ) (fun r => mul_comm _ _) X).eq
  rw [← hB, _root_.mul_inv_rev, Units.val_mul, Units.val_mul, mul_assoc (A : Matrix _ _ ℝ) _ X,
    hcomm]
  simp [mul_assoc]

variable {Γ : Type*} [Group Γ] {m : ℕ}

/-- **Reductivity.**  Let `S` be a finite generating set, each of whose elements has in `PGL_m(ℝ)`
a lift that is diagonalisable with distinct eigenvalues of one sign, and suppose that no subspace
of `ℝ^m` other than `⊥` and `⊤` is stable under the lifts of the elements of `S`.  Then the
adjoint action is completely reducible. -/
theorem isAdReductive_of_irreducible (ρ : Γ →* RealPGL m) (S : Finset Γ)
    (hS : Subgroup.closure (S : Set Γ) = ⊤)
    (hirr : ∀ U : Submodule ℝ (Fin m → ℝ),
      (∀ γ ∈ S, ∀ A : GL (Fin m) ℝ, (A : RealPGL m) = ρ γ → ∀ v ∈ U, A.1 *ᵥ v ∈ U) →
        U = ⊥ ∨ U = ⊤)
    (hdiag : ∀ γ ∈ S, ∃ (A P : GL (Fin m) ℝ) (d : Fin m → ℝ), (A : RealPGL m) = ρ γ ∧
      A.1 * P.1 = P.1 * diagonal d ∧ Function.Injective d ∧ ∀ i k, 0 < d i * d k) :
    IsAdReductive ρ := by
  intro W hW hWst
  choose! A P d hA hAP hd hsign using hdiag
  -- the logarithms
  let L : S → Matrix (Fin m) (Fin m) ℝ := fun s =>
    (P s).1 * diagonal (fun i => Real.log (d s i)) * ((P s)⁻¹ : GL (Fin m) ℝ).1
  have hlog : ∀ s : S, ∀ i k : Fin m, Real.log (d s i) = Real.log (d s k) → d s i = d s k := by
    intro s i k h
    have h0 := hsign s s.2 i k
    rcases lt_trichotomy (d s i) 0 with hi | hi | hi
    · have hk : d s k < 0 := by nlinarith
      rw [← Real.log_neg_eq_log, ← Real.log_neg_eq_log (d s k)] at h
      linarith [Real.log_injOn_pos (neg_pos.mpr hi : 0 < -d s i) (neg_pos.mpr hk : 0 < -d s k) h]
    · simp [hi] at h0
    · exact Real.log_injOn_pos hi (pos_of_mul_pos_right h0 hi.le) h
  -- vectors: the same stable subspaces
  have hirrL : ∀ U : Submodule ℝ (Fin m → ℝ), (∀ s, ∀ v ∈ U, L s *ᵥ v ∈ U) → U = ⊥ ∨ U = ⊤ := by
    refine fun U hU => hirr U fun γ hγ B hB v hv => ?_
    set s : S := ⟨γ, hγ⟩
    let b : Module.Basis (Fin m) ℝ (Fin m → ℝ) :=
      (Pi.basisFun ℝ (Fin m)).map (toLin'OfInv (by simp : ((P s)⁻¹ : GL _ ℝ).1 * (P s).1 = 1)
        (by simp : (P s).1 * ((P s)⁻¹ : GL _ ℝ).1 = 1))
    have hb : ∀ i, b i = (P s).1 *ᵥ Pi.single i 1 := fun i => by
      simp [b, toLin'OfInv, Matrix.toLin'_apply]
    have hAv : (A s).1 *ᵥ v ∈ U := by
      refine mem_of_mem_of_eigenbasis b (T := (L s).mulVecLin) (S := (A s).1.mulVecLin)
        (x := fun i => Real.log (d s i)) (y := d s) (fun i => ?_) (fun i => ?_)
        (fun i k h => hlog s i k h) (hU s) v hv
      · have : L s * (P s).1 = (P s).1 * diagonal (fun i => Real.log (d s i)) := by
          simp [L, mul_assoc]
        rw [mulVecLin_apply, hb, mulVec_mulVec, this, ← mulVec_mulVec, diagonal_mulVec_single,
          ← mulVec_smul, ← Pi.single_smul, smul_eq_mul]
      · rw [mulVecLin_apply, hb, mulVec_mulVec, hAP γ hγ, ← mulVec_mulVec, diagonal_mulVec_single,
          ← mulVec_smul, ← Pi.single_smul, smul_eq_mul]
    obtain ⟨u, hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.1 ((hA γ hγ).trans hB.symm)
    rw [← hu, Units.val_mul, ← mulVec_mulVec]
    simpa [mulVec_smul, s, ← Matrix.smul_one_eq_diagonal, smul_mulVec] using U.smul_mem (u : ℝ) hAv
  -- matrices: conjugation by `A` and commutation with `L` have the same stable subspaces
  have hpair : ∀ (s : S) (W₀ : Submodule ℝ (Matrix (Fin m) (Fin m) ℝ)),
      (∀ Y ∈ W₀, (A s).1 * Y * ((A s)⁻¹ : GL _ ℝ).1 ∈ W₀) ↔
        ∀ Y ∈ W₀, L s * Y - Y * L s ∈ W₀ := by
    intro s W₀
    let c : Matrix (Fin m) (Fin m) ℝ ≃ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ :=
      LinearEquiv.ofLinearMap
        ((LinearMap.mulRight ℝ ((P s)⁻¹ : GL _ ℝ).1).comp (LinearMap.mulLeft ℝ (P s).1))
        ((LinearMap.mulRight ℝ (P s).1).comp (LinearMap.mulLeft ℝ ((P s)⁻¹ : GL _ ℝ).1))
        (by ext Y : 1; simp [mul_assoc]) (by ext Y : 1; simp [mul_assoc])
    let b := (Matrix.stdBasis ℝ (Fin m) (Fin m)).map c
    have hb : ∀ p : Fin m × Fin m,
        b p = (P s).1 * Matrix.single p.1 p.2 1 * ((P s)⁻¹ : GL _ ℝ).1 := fun ⟨i, k⟩ => by
      simp [b, c, Matrix.stdBasis_eq_single]
    have hsingle : ∀ (a : Fin m → ℝ) i k, diagonal a * Matrix.single i k 1 =
          a i • Matrix.single i k (1 : ℝ) ∧
        Matrix.single i k (1 : ℝ) * diagonal a = a k • Matrix.single i k (1 : ℝ) := fun a i k => by
      constructor <;> ext p q <;> simp [Matrix.single_apply] <;> aesop
    let T := (LinearMap.mulRight ℝ ((A s)⁻¹ : GL _ ℝ).1).comp (LinearMap.mulLeft ℝ (A s).1)
    let D := LinearMap.mulLeft ℝ (L s) - LinearMap.mulRight ℝ (L s)
    have hd0 : ∀ i, d s i ≠ 0 := fun i h => by simpa [h] using hsign s s.2 i i
    have hAinv : ((P s)⁻¹ : GL _ ℝ).1 * ((A s)⁻¹ : GL _ ℝ).1 =
        diagonal (fun i => (d s i)⁻¹) * ((P s)⁻¹ : GL _ ℝ).1 := by
      have h1 : diagonal (fun i => (d s i)⁻¹) * diagonal (d s) = 1 := by simp [hd0]
      calc ((P s)⁻¹ : GL _ ℝ).1 * ((A s)⁻¹ : GL _ ℝ).1
          = diagonal (fun i => (d s i)⁻¹) * (((P s)⁻¹ : GL _ ℝ).1 * ((P s).1 * diagonal (d s))) *
              (((P s)⁻¹ : GL _ ℝ).1 * ((A s)⁻¹ : GL _ ℝ).1) := by simp [h1]
        _ = _ := by rw [← hAP s s.2]; simp [mul_assoc]
    have hT : ∀ p, T (b p) = (d s p.1 / d s p.2) • b p := fun p => by
      simp only [T, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, hb]
      rw [mul_assoc, mul_assoc, mul_assoc, hAinv, ← mul_assoc, hAP s s.2]
      rw [show (P s).1 * diagonal (d s) *
          (Matrix.single p.1 p.2 1 * (diagonal (fun i => (d s i)⁻¹) * ((P s)⁻¹ : GL _ ℝ).1)) =
          (P s).1 * (diagonal (d s) * Matrix.single p.1 p.2 1 * diagonal (fun i => (d s i)⁻¹)) *
            ((P s)⁻¹ : GL _ ℝ).1 by simp only [mul_assoc]]
      rw [(hsingle _ _ _).1, smul_mul_assoc, (hsingle _ _ _).2, smul_smul, mul_smul_comm,
        smul_mul_assoc, div_eq_mul_inv]
    have hD : ∀ p, D (b p) = Real.log (d s p.1 / d s p.2) • b p := fun p => by
      simp only [D, L, LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, hb]
      simp only [mul_assoc, Units.inv_mul_cancel_left]
      rw [← mul_assoc (diagonal _), ← mul_assoc (Matrix.single _ _ _), (hsingle _ _ _).1,
        (hsingle _ _ _).2, Real.log_div (hd0 p.1) (hd0 p.2)]
      simp only [smul_mul_assoc, mul_smul_comm, sub_smul]
    refine ⟨fun h => mem_of_mem_of_eigenbasis b hT hD (fun i k hik => by rw [hik]) h,
      fun h => mem_of_mem_of_eigenbasis b hD hT (fun i k hik => ?_) h⟩
    refine Real.log_injOn_pos ?_ ?_ hik <;>
      exact div_pos_iff.mpr ((mul_pos_iff.mp (hsign s s.2 _ _)).imp id id)
  have hWL : ∀ s, ∀ Y ∈ W, L s * Y - Y * L s ∈ W := fun s =>
    (hpair s W).mp fun Y hY => hWst s (A s) (hA s s.2) Y hY
  obtain ⟨W₁, hc, hW₁⟩ := exists_isCompl_commutator_stable L hirrL W hWL
  refine ⟨W₁ ⊓ traceZero m, ?_, hc.disjoint.mono_right inf_le_left, ?_⟩
  · suffices ∀ γ, ∀ B : GL (Fin m) ℝ, (B : RealPGL m) = ρ γ → ∀ Y ∈ W₁,
        B.1 * Y * (B⁻¹ : GL _ ℝ).1 ∈ W₁ by
      intro γ B hB Y hY
      refine ⟨this γ B hB Y hY.1, ?_⟩
      have h0 : Y.trace = 0 := hY.2
      change (B.1 * Y * (B⁻¹ : GL _ ℝ).1).trace = 0
      rw [trace_mul_comm, ← mul_assoc]
      simp [h0]
    intro γ
    induction (hS ▸ Subgroup.mem_top γ : γ ∈ Subgroup.closure (S : Set Γ)) using
      Subgroup.closure_induction with
    | mem γ hγ =>
      intro B hB Y hY
      rw [conj_eq_of_mk_eq (hB.trans (hA γ hγ).symm)]
      exact (hpair ⟨γ, hγ⟩ W₁).mpr (hW₁ _) Y hY
    | one =>
      intro B hB Y hY
      rw [conj_eq_of_mk_eq (B := 1) (by simpa using hB)]
      simpa using hY
    | mul a b _ _ iha ihb =>
      intro B hB Y hY
      obtain ⟨B₁, hB₁⟩ := QuotientGroup.mk_surjective (ρ a)
      have hB₂ : ((B₁⁻¹ * B : GL _ ℝ) : RealPGL m) = ρ b := by
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hB₁, hB, map_mul, inv_mul_cancel_left]
      simpa [mul_assoc] using iha B₁ hB₁ _ (ihb _ hB₂ Y hY)
    | inv a _ iha =>
      intro B hB Y hY
      have hB' : ((B⁻¹ : GL _ ℝ) : RealPGL m) = ρ a := by
        rw [QuotientGroup.mk_inv, hB, map_inv, inv_inv]
      let f : W₁ →ₗ[ℝ] W₁ := ((LinearMap.mulRight ℝ B.1).comp
        (LinearMap.mulLeft ℝ (B⁻¹ : GL _ ℝ).1)).restrict fun Z hZ => by
          simpa using iha _ hB' Z hZ
      have hf : Function.Injective f := fun Z Z' h => Subtype.ext <| by
        have hv : (B⁻¹ : GL _ ℝ).1 * Z.1 * B.1 = (B⁻¹ : GL _ ℝ).1 * Z'.1 * B.1 :=
          congrArg Subtype.val h
        rwa [Units.mul_left_inj, Units.mul_right_inj] at hv
      obtain ⟨Z, hZ⟩ := LinearMap.injective_iff_surjective.mp hf ⟨Y, hY⟩
      have hZY : (B⁻¹ : GL _ ℝ).1 * Z.1 * B.1 = Y := congrArg Subtype.val hZ
      simp [← hZY, mul_assoc]
  · rw [← sup_inf_assoc_of_le W₁ hW, hc.sup_eq_top, top_inf_eq]

end GarsideBaxter.HigherTeichmuller
