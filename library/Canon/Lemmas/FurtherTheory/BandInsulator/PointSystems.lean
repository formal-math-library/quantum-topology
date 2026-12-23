import Canon.Lemmas.BandInsulator.SystemRealize
import Canon.Lemmas.FurtherTheory.BandInsulator.Cancellation
import Canon.Lemmas.FreeFermion.Point
import Canon.Lemmas.KTheory.Spinors.Irreducible

/-!
# Gapped systems without symmetry over one momentum

A Hermitian involution of trace zero anticommutes with another one, so over one momentum and without
symmetry a gapped system with as many levels below zero as above has an odd automorphism.

## Main definitions

* `FurtherTheory.BandInsulator.pointSymmetry`: the trivial group without translations.
* `FurtherTheory.BandInsulator.level`: the system with one level at a given height.

## Main results

* `FurtherTheory.BandInsulator.exists_anticommuting`: the anticommuting involution.
* `FurtherTheory.BandInsulator.hasOddInvolution_of_trace_eq_zero`: the odd automorphism.
-/

noncomputable section

open KTheory Matrix AltlandZirnbauer

namespace FurtherTheory.BandInsulator

/-- A Hermitian involution of trace zero on the range of a projection anticommutes with another
one. -/
theorem exists_anticommuting {n : Type} [Fintype n] [DecidableEq n] {P M : Matrix n n ℂ}
    (hP : P.IsHermitian) (hM : M.IsHermitian) (hPM : P * M = M) (hMM : M * M = P)
    (ht : M.trace = 0) : ∃ N : Matrix n n ℂ, N.IsHermitian ∧ N * N = P ∧ P * N = N ∧ N * P = N ∧
      N * M = -(M * N) := by
  have hMP : M * P = M := by simpa [hP.eq, hM.eq] using congrArg conjTranspose hPM
  have hPP : P * P = P := by rw [← hMM, ← mul_assoc, hMM, hPM, hMM]
  have hA : ((1 / 2 : ℂ) • (P + M)).IsHermitian := by
    simp [IsHermitian, hP.eq, hM.eq]
  have hB : ((1 / 2 : ℂ) • (P - M)).IsHermitian := by
    simp [IsHermitian, hP.eq, hM.eq]
  have hAA : ((1 / 2 : ℂ) • (P + M)) * ((1 / 2 : ℂ) • (P + M)) = (1 / 2 : ℂ) • (P + M) := by
    simp only [smul_mul_smul_comm, mul_add, add_mul, hPP, hMP, hPM, hMM]
    module
  have hBB : ((1 / 2 : ℂ) • (P - M)) * ((1 / 2 : ℂ) • (P - M)) = (1 / 2 : ℂ) • (P - M) := by
    simp only [smul_mul_smul_comm, mul_sub, sub_mul, hPP, hMP, hPM, hMM]
    module
  obtain ⟨k, W, hW, hWA⟩ := FreeFermion.Point.exists_isometry hA hAA
  have hk : ((1 / 2 : ℂ) • (P - M)).trace = k := by
    have h := congrArg Matrix.trace hWA
    rw [trace_mul_comm, hW, trace_one, Fintype.card_fin, trace_smul, trace_add, ht] at h
    rw [trace_smul, trace_sub, ht, h, add_zero, sub_zero]
  obtain ⟨V, hV, hVB⟩ := Spinors.exists_isometry_of_isIdempotentElem hB hBB hk
  have hWV : Wᴴ * V = 0 := by
    have h : W * Wᴴ * (V * Vᴴ) = 0 := by
      rw [hWA, hVB, smul_mul_smul_comm, mul_sub, add_mul, add_mul, hPP, hMP, hPM, hMM]
      module
    calc Wᴴ * V = Wᴴ * W * Wᴴ * V * (Vᴴ * V) := by
          rw [hW, hV, Matrix.one_mul, Matrix.mul_one]
      _ = Wᴴ * (W * Wᴴ * (V * Vᴴ)) * V := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h, Matrix.mul_zero, Matrix.zero_mul]
  have hVW : Vᴴ * W = 0 := by simpa using congrArg conjTranspose hWV
  have eP : P = W * Wᴴ + V * Vᴴ := by
    rw [hWA, hVB]
    module
  have eM : M = W * Wᴴ - V * Vᴴ := by
    rw [hWA, hVB]
    module
  have r₁ : ∀ X : Matrix (Fin k) n ℂ, Wᴴ * (W * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hW, Matrix.one_mul]
  have r₂ : ∀ X : Matrix (Fin k) n ℂ, Vᴴ * (V * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hV, Matrix.one_mul]
  have r₃ : ∀ X : Matrix (Fin k) n ℂ, Wᴴ * (V * X) = 0 := fun X => by
    rw [← Matrix.mul_assoc, hWV, Matrix.zero_mul]
  have r₄ : ∀ X : Matrix (Fin k) n ℂ, Vᴴ * (W * X) = 0 := fun X => by
    rw [← Matrix.mul_assoc, hVW, Matrix.zero_mul]
  refine ⟨V * Wᴴ + W * Vᴴ, ?_, ?_, ?_, ?_, ?_⟩
  · simp [IsHermitian, conjTranspose_mul, add_comm]
  all_goals
    simp only [eP, eM, mul_add, add_mul, mul_sub, sub_mul, Matrix.mul_assoc, r₁, r₂, r₃, r₄,
      Matrix.mul_zero]
    abel

variable {σ : LatticeSymmetry 0}

/-- Over one momentum and without symmetry, a system with as many levels below zero as above has an
odd automorphism. -/
theorem hasOddInvolution_of_trace_eq_zero [Subsingleton σ.sym] (P : GappedSystem σ)
    {χ₀ : σ.twist.space} (h : (P.hamiltonian.sign χ₀).trace = 0) :
    P.bandGraded.HasOddInvolution := by
  have hA := P.hamiltonian.isSign_sign
  obtain ⟨N, hN, hNN, hPN, hNP, hNM⟩ := exists_anticommuting (P.system.bandFrame.herm χ₀)
    (hA.herm χ₀) (hA.odd.proj_mul χ₀) (hA.sq χ₀) h
  have hχ : ∀ χ : σ.twist.space, χ = χ₀ := fun χ =>
    DFunLike.ext (F := σ.Torus) χ χ₀ fun n => by
      rw [Subsingleton.elim n 1]
      exact (MonoidHom.map_one (χ : _ →* Circle)).trans (MonoidHom.map_one (χ₀ : _ →* Circle)).symm
  refine hasOddInvolution_of_anticommuting hA (q := fun _ => N)
    ⟨⟨continuous_const, fun χ => ?_, fun χ => ?_, fun e χ => ?_⟩, fun _ => hN, fun χ => ?_⟩
    fun χ => ?_
  · rw [hχ χ, hPN]
  · rw [hχ χ, hNP]
  · obtain ⟨z, rfl⟩ : e ∈ σ.twist.extension.ext.inl.range := by
      rw [σ.twist.extension.ext.range_inl_eq_ker_rightHom]
      exact Subsingleton.elim (α := σ.sym) _ _
    have hr : σ.twist.extension.ext.rightHom (σ.twist.extension.ext.inl z) = 1 :=
      σ.twist.extension.ext.rightHom_inl z
    rw [BandFrame.inl, EquivariantTwist.antiFlag, EquivariantTwist.parity, hr, map_one, map_one,
      hχ χ]
    simp [hPN, hNP]
  · rw [hχ χ, hNN]
  · rw [hχ χ, hNM]

/-- The trace of the gradation of a system on the fibre over a momentum is that of its sign. -/
theorem trace_bandGraded {d : ℕ} {σ : LatticeSymmetry d} (P : GappedSystem σ)
    (χ : σ.twist.space) :
    LinearMap.trace ℂ _ (P.bandGraded.grading.toFun χ) = (P.hamiltonian.sign χ).trace := by
  have hA := P.hamiltonian.isSign_sign.odd
  rw [← Matrix.trace_toLin'_eq]
  exact LinearMap.trace_comp_comm' (Submodule.subtype _) (LinearMap.codRestrict
    (LinearMap.range (P.system.bandFrame.P χ).mulVecLin) (P.hamiltonian.sign χ).toLin' fun v =>
      ⟨P.hamiltonian.sign χ *ᵥ v, by
        rw [mulVecLin_apply, mulVec_mulVec, hA.proj_mul, toLin'_apply]⟩)

/-- The trivial group as the symmetry of systems over one momentum. -/
abbrev pointSymmetry : LatticeSymmetry 0 where
  sym := PUnit.{1}
  antiunitary := 1
  hamiltonian := 1
  translations := ⊤
  normal := inferInstance
  finiteIndex := inferInstance
  basis :=
    { toFun := fun _ => 1
      invFun := fun _ => 1
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _
      map_mul' := fun _ _ => Subsingleton.elim _ _ }
  antiunitary_translation _ _ := rfl
  hamiltonian_translation _ _ := rfl
  extension :=
    { carrier := Circle
      ext :=
        { inl := MonoidHom.id Circle
          rightHom := 1
          inl_injective := fun _ _ h => h
          range_inl_eq_ker_rightHom := by
            ext z
            exact ⟨fun _ => rfl, fun _ => ⟨z, rfl⟩⟩
          rightHom_surjective := fun _ => ⟨1, Subsingleton.elim _ _⟩ }
      conj_inl := fun e z => by
        show e * z * e⁻¹ = signAct 1 z
        simp [signAct] }
  splitting := 1
  rightHom_splitting _ := Subsingleton.elim _ _
  conj_splitting e n := by simp

section Level

variable (τ : EquivariantTwist) [Subsingleton τ.sym]

/-- Without symmetry every lift is a phase. -/
def liftPhase : τ.extension.carrier →* Circle :=
  (MulEquiv.ofBijective τ.extension.ext.inl ⟨τ.extension.ext.inl_injective, fun e =>
    (τ.extension.ext.range_inl_eq_ker_rightHom ▸ Subsingleton.elim _ _ :
      e ∈ τ.extension.ext.inl.range)⟩).symm.toMonoidHom

variable {τ} in
/-- The phase of a scalar. -/
lemma liftPhase_inl (z : Circle) : liftPhase τ (τ.extension.ext.inl z) = z :=
  (MulEquiv.symm_apply_eq _).2 rfl

/-- One band without symmetry. -/
def levelBand : BandFrame τ (Fin 1) :=
  have hf : ∀ e, τ.antiFlag e = false := fun e => by
    rw [EquivariantTwist.antiFlag, Subsingleton.elim (τ.extension.ext.rightHom e) 1, map_one]
    decide
  { P := ContinuousMap.const _ 1
    U := fun e => ContinuousMap.const _ ((liftPhase τ e : ℂ) • 1)
    herm := fun _ => isHermitian_one
    idem := fun _ => one_mul _
    proj_mul := fun _ _ => one_mul _
    mul_proj := fun e _ => by
      rw [hf]
      exact mul_one _
    isometry := fun e _ => by
      rw [hf]
      simp [conjTranspose_smul, smul_smul, ← Circle.coe_inv_eq_conj]
    mul := fun e e' _ => by
      rw [hf, FreeFermion.cj_false]
      simp [smul_smul, mul_comm]
    inl := fun z _ => by
      rw [liftPhase_inl]
      rfl
    lift := fun k χ => by
      have h := τ.scalar_mul 1 1 χ
      rw [one_mul, left_eq_mul] at h
      rw [Subsingleton.elim k 1, map_one, h]
      simp }

/-- Multiples of the identity are fields on it. -/
lemma isGapped_levelBand {r : ℝ} (hr : r ≠ 0) :
    (levelBand τ).IsGapped fun _ => (r : ℂ) • 1 where
  odd :=
    { continuous := continuous_const
      proj_mul := fun _ => one_mul _
      mul_proj := fun _ => mul_one _
      equiv := fun e _ => by
        rw [EquivariantTwist.antiFlag, EquivariantTwist.parity,
          Subsingleton.elim (τ.extension.ext.rightHom e) 1, map_one, map_one]
        simp [levelBand, smul_comm r] }
  herm _ := by simp [IsHermitian, conjTranspose_smul]
  unit _ := by
    show IsUnit ((r : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) + (1 - 1))
    rw [sub_self, add_zero]
    exact (isUnit_one).smul (Units.mk0 (r : ℂ) (by exact_mod_cast hr))

variable (σ) in
/-- The system with one level, at a given height. -/
def level [Subsingleton σ.sym] {r : ℝ} (hr : r ≠ 0) : GappedSystem σ :=
  have : Subsingleton σ.twist.sym := ‹Subsingleton σ.sym›
  BandFrame.crystallineSystem (isGapped_levelBand σ.twist hr)

/-- The field of its Hamiltonian is the height. -/
lemma field_level [Subsingleton σ.sym] {r : ℝ} (hr : r ≠ 0) (χ : σ.Torus) :
    (level σ hr).hamiltonian.field χ = (r : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) :=
  BandFrame.field_hamiltonianOf _ _ χ

/-- Above zero the sign has trace one. -/
lemma trace_sign_level [Subsingleton σ.sym] (χ : σ.twist.space) :
    ((level σ one_ne_zero).hamiltonian.sign χ).trace = 1 := by
  have : Subsingleton σ.twist.sym := ‹Subsingleton σ.sym›
  have hh := isGapped_levelBand σ.twist one_ne_zero
  have h : (level σ one_ne_zero).hamiltonian.sign = fun _ => ((1 : ℝ) : ℂ) • 1 :=
    (BandFrame.sign_hamiltonianOf _).trans
      (BandFrame.IsSign.flatField_eq ⟨hh.odd, hh.herm, fun _ => by simp [levelBand]⟩)
  rw [h, Complex.ofReal_one, one_smul, trace_one, Fintype.card_fin]
  exact Nat.cast_one

end Level

end FurtherTheory.BandInsulator

end
