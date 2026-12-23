/-
Every Clifford family of self-adjoint matrices of least size is the standard one.
-/
import Canon.Lemmas.KTheory.Spinors.Lift
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Uniqueness of spinors

A family of self-adjoint matrices of size `2^m` with the Clifford relations of `ℝ^(2m)` is the
standard family up to a unitary change of basis: the product of the last two generators splits
the space in two halves, on the first of which the other generators act as spinors one step
lower.  Consequently only scalars commute with the family and it has two gradings, opposite to
each other.

## Main results

* `Matrix.exists_smul_one_of_commute_complexGamma`: only scalars commute with the standard family.
* `KTheory.Spinors.exists_unitary_complexGamma`: uniqueness of the family.
* `KTheory.Spinors.exists_sign_of_anticommute`: uniqueness of the grading.
-/

noncomputable section

open Matrix

namespace Matrix

variable {m : ℕ}

/-- Clifford multiplication by a vector with given last two coordinates. -/
theorem complexGamma_snoc (x : Fin (2 * m) → ℝ) (β α : ℝ) :
    complexGamma (m + 1) (Fin.snoc (Fin.snoc x β) α : Fin (2 * m + 1 + 1) → ℝ) =
      spinorBlock (complexGamma m x) (((α : ℂ) - β * Complex.I) • spinorGrading m)
        (((α : ℂ) + β * Complex.I) • spinorGrading m) (complexGamma m x) := by
  simp [complexGamma, Fin.snoc_castSucc, Fin.snoc_last]

/-- A matrix of size `2 ^ (m + 1)` is made of four blocks. -/
theorem exists_eq_spinorBlock (X : Matrix (Fin (2 ^ (m + 1))) (Fin (2 ^ (m + 1))) ℂ) :
    ∃ a b c d, X = spinorBlock a b c d := by
  set Y := X.submatrix (doublingEquiv m) (doublingEquiv m) with hY
  refine ⟨Y.toBlocks₁₁, Y.toBlocks₁₂, Y.toBlocks₂₁, Y.toBlocks₂₂, ?_⟩
  rw [spinorBlock, fromBlocks_toBlocks, hY, submatrix_submatrix]
  simp

/-- Block matrices agree only if their blocks do. -/
theorem spinorBlock_inj {a b c d a' b' c' d' : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ} :
    spinorBlock a b c d = spinorBlock a' b' c' d' ↔ a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  rw [← fromBlocks_inj, spinorBlock, spinorBlock]
  exact (reindex (doublingEquiv m) (doublingEquiv m)).injective.eq_iff

/-- **Only scalars commute with Clifford multiplication.** -/
theorem exists_smul_one_of_commute_complexGamma :
    ∀ {m : ℕ} {X : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ},
      (∀ u, Commute X (complexGamma m u)) → ∃ r : ℂ, X = r • 1
  | 0, X, _ => ⟨X 0 0, by
      have : Subsingleton (Fin (2 ^ 0)) := inferInstanceAs (Subsingleton (Fin 1))
      ext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp⟩
  | m + 1, X, h => by
    obtain ⟨a, b, c, d, rfl⟩ := exists_eq_spinorBlock X
    have hs : ∀ (x : Fin (2 * m) → ℝ) (β α : ℝ), a * complexGamma m x +
          b * (((α : ℂ) + β * Complex.I) • spinorGrading m) =
            complexGamma m x * a + (((α : ℂ) - β * Complex.I) • spinorGrading m) * c ∧
        a * (((α : ℂ) - β * Complex.I) • spinorGrading m) + b * complexGamma m x =
          complexGamma m x * b + (((α : ℂ) - β * Complex.I) • spinorGrading m) * d := by
      intro x β α
      have h1 := (h (Fin.snoc (Fin.snoc x β) α : Fin (2 * m + 1 + 1) → ℝ)).eq
      rw [complexGamma_snoc, spinorBlock_mul, spinorBlock_mul, spinorBlock_inj] at h1
      exact ⟨h1.1, h1.2.1⟩
    obtain ⟨hA, hA'⟩ := hs 0 0 1
    obtain ⟨hB, -⟩ := hs 0 1 0
    have h0 : complexGamma m 0 = 0 := map_zero (complexGammaₗ m)
    simp [h0] at hA hA' hB
    have hb : b * spinorGrading m = 0 := by
      linear_combination (norm := (match_scalars <;> ring_nf <;> simp [Complex.I_sq]))
        (1 / 2 : ℂ) • hA + (-Complex.I / 2) • hB
    have hb0 : b = 0 := by
      simpa [mul_assoc, spinorGrading_mul_self] using congrArg (· * spinorGrading m) hb
    have hc0 : c = 0 := by
      rw [hb] at hA
      simpa [← mul_assoc, spinorGrading_mul_self] using congrArg (spinorGrading m * ·) hA.symm
    obtain ⟨r, rfl⟩ := exists_smul_one_of_commute_complexGamma (X := a) fun u => by
      simpa [Commute, SemiconjBy] using (hs u 0 0).1
    have hd : d = r • 1 := by
      have := congrArg (spinorGrading m * ·) hA'
      simpa [← mul_assoc, spinorGrading_mul_self, mul_smul_comm] using this.symm
    exact ⟨r, by rw [hb0, hc0, hd, spinorBlock_smul_one]⟩

end Matrix

namespace KTheory.Spinors

/-- A self-adjoint idempotent of trace `N` is `W Wᴴ` for an isometry `W` of `ℂ^N`. -/
theorem exists_isometry_of_isIdempotentElem {K : Type*} [Fintype K] [DecidableEq K]
    {P : Matrix K K ℂ} (hP : P.IsHermitian) (hP' : P * P = P) {N : ℕ} (hN : P.trace = N) :
    ∃ W : Matrix K (Fin N) ℂ, Wᴴ * W = 1 ∧ W * Wᴴ = P := by
  set V : Matrix K K ℂ := (hP.eigenvectorUnitary : Matrix K K ℂ)
  set l : K → ℂ := fun i => (hP.eigenvalues i : ℂ)
  have hVV : Vᴴ * V = 1 := mem_unitaryGroup_iff'.1 hP.eigenvectorUnitary.2
  have hspec : P = V * diagonal l * Vᴴ := hP.spectral_theorem
  have hl : ∀ i, l i = 0 ∨ l i = 1 := fun i => by
    have h : diagonal (fun i => l i * l i) = diagonal l := by
      calc diagonal (fun i => l i * l i)
          = Vᴴ * V * diagonal l * (Vᴴ * V) * diagonal l * (Vᴴ * V) := by
            rw [hVV, one_mul, mul_one, mul_one, diagonal_mul_diagonal]
        _ = Vᴴ * (P * P) * V := by rw [hspec]; simp only [mul_assoc]
        _ = diagonal l := by
            rw [hP', hspec]
            simp only [mul_assoc, hVV, mul_one]
            rw [← mul_assoc, hVV, one_mul]
    have h' := congrFun (diagonal_injective h) i
    by_cases h0 : l i = 0
    · exact Or.inl h0
    · exact Or.inr (mul_left_cancel₀ h0 (h'.trans (mul_one _).symm))
  have hcard : Fintype.card {i // l i = 1} = N := by
    have h : P.trace = ∑ i, l i := by
      rw [hspec, Matrix.trace_mul_comm, ← mul_assoc, hVV, one_mul, trace_diagonal]
    rw [hN, ← Finset.sum_filter_add_sum_filter_not _ (fun i => l i = 1),
      Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.1 hi).2),
      Finset.sum_eq_zero (fun i hi => (hl i).resolve_right (Finset.mem_filter.1 hi).2),
      Finset.sum_const, nsmul_eq_mul, mul_one, add_zero, Nat.cast_inj] at h
    rw [Fintype.card_subtype, h]
  let e := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨V.submatrix id fun j => (e j : K), ?_, ?_⟩
  · rw [conjTranspose_submatrix, ← submatrix_mul _ _ _ _ _ Function.bijective_id, hVV]
    exact submatrix_one _ (Subtype.val_injective.comp e.injective)
  · ext i k
    rw [hspec, mul_apply, mul_apply]
    simp only [conjTranspose_apply, submatrix_apply, id_eq, mul_diagonal]
    rw [Fintype.sum_equiv e _ (fun x : {i // l i = 1} => V i x * star (V k x)) fun _ => rfl,
      ← Finset.sum_subtype (Finset.univ.filter fun x => l x = 1) (by simp)
        (fun x => V i x * star (V k x)), Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    rcases hl x with h | h <;> simp [h]

/-- **A Clifford family of least size is the standard one.** -/
theorem exists_unitary_complexGamma :
    ∀ {m : ℕ} (c : (Fin (2 * m) → ℝ) →ₗ[ℝ] Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ),
      (∀ v, c v * c v = (v ⬝ᵥ v) • 1) → (∀ v, (c v)ᴴ = c v) →
        ∃ U ∈ Matrix.unitaryGroup (Fin (2 ^ m)) ℂ, ∀ v, c v * U = U * complexGamma m v
  | 0, c, _, _ => ⟨1, one_mem _, fun v => by
      have : IsEmpty (Fin (2 * 0)) := inferInstanceAs (IsEmpty (Fin 0))
      rw [Subsingleton.elim v 0, map_zero, show complexGamma 0 (0 : Fin (2 * 0) → ℝ) = 0 from rfl,
        zero_mul, mul_zero]⟩
  | m + 1, c, hc, hh => by
    set va : Fin (2 * m + 1 + 1) → ℝ := Pi.single (Fin.last (2 * m + 1)) 1
    set vb : Fin (2 * m + 1 + 1) → ℝ := Pi.single (Fin.last (2 * m)).castSucc 1
    let low : (Fin (2 * m) → ℝ) →ₗ[ℝ] (Fin (2 * m + 1 + 1) → ℝ) :=
      { toFun := fun x => Fin.snoc (Fin.snoc x 0) 0
        map_add' := fun x y => by
          ext i
          refine Fin.lastCases ?_ (Fin.lastCases ?_ fun i => ?_) i <;> simp
        map_smul' := fun r x => by
          ext i
          refine Fin.lastCases ?_ (Fin.lastCases ?_ fun i => ?_) i <;> simp }
    have hlow : ∀ x, low x = Fin.snoc (Fin.snoc x 0) 0 := fun _ => rfl
    have hdot : ∀ x y, low x ⬝ᵥ low y = x ⬝ᵥ y := fun x y => by
      simp [hlow, dotProduct, Fin.sum_univ_castSucc (n := 2 * m + 1), Fin.sum_univ_castSucc]
    have hva : ∀ x, low x ⬝ᵥ va = 0 := fun x => by simp [hlow, va, dotProduct_single]
    have hvb : ∀ x, low x ⬝ᵥ vb = 0 := fun x => by simp [hlow, vb, dotProduct_single]
    have hab : va ⬝ᵥ vb = 0 := by
      simp [va, vb, dotProduct_single, Fin.ext_iff]
    set ca := c va with hca
    set cb := c vb with hcb
    have haa : ca * ca = 1 := by rw [hca, hc]; simp [va, dotProduct_single]
    have hbb : cb * cb = 1 := by rw [hcb, hc]; simp [vb, dotProduct_single]
    have hba : cb * ca = -(ca * cb) := by
      have h := anticomm hc vb va
      rw [dotProduct_comm, hab, mul_zero, zero_smul] at h
      exact eq_neg_of_add_eq_zero_left h
    have hxa : ∀ x, c (low x) * ca = -(ca * c (low x)) := fun x => by
      have h := anticomm hc (low x) va
      rw [hva, mul_zero, zero_smul] at h
      exact eq_neg_of_add_eq_zero_left h
    have hxb : ∀ x, c (low x) * cb = -(cb * c (low x)) := fun x => by
      have h := anticomm hc (low x) vb
      rw [hvb, mul_zero, zero_smul] at h
      exact eq_neg_of_add_eq_zero_left h
    set Γ := Complex.I • (cb * ca) with hΓ
    have hΓΓ : Γ * Γ = 1 := by
      rw [hΓ, smul_mul_smul_comm, Complex.I_mul_I,
        show cb * ca * (cb * ca) = -1 by
          rw [hba, neg_mul, ← hba, mul_assoc, ← mul_assoc cb, hbb, one_mul, haa], neg_smul,
        one_smul, neg_neg]
    have hΓh : Γᴴ = Γ := by
      rw [hΓ, conjTranspose_smul, conjTranspose_mul, hh, hh, hba, ← hca, ← hcb]
      simp
    have haΓ : ca * Γ = -(Γ * ca) := by
      rw [hΓ, mul_smul_comm, smul_mul_assoc, mul_assoc, haa, mul_one, ← mul_assoc,
        show ca * cb = -(cb * ca) by rw [hba, neg_neg], neg_mul, mul_assoc, haa, mul_one, smul_neg]
    have hxΓ : ∀ x, Commute (c (low x)) Γ := fun x => by
      refine Commute.smul_right ?_ _
      rw [Commute, SemiconjBy, ← mul_assoc, hxb, neg_mul, mul_assoc, hxa, mul_neg, neg_neg,
        mul_assoc]
    set P := (1 / 2 : ℂ) • (1 + Γ) with hPdef
    have hPP : P * P = P := by
      simp only [hPdef, smul_mul_smul_comm, add_mul, mul_add, one_mul, mul_one, hΓΓ]
      module
    have hPh : P.IsHermitian := by
      rw [IsHermitian, hPdef, conjTranspose_smul, conjTranspose_add, conjTranspose_one, hΓh]
      simp
    have htr : P.trace = ((2 ^ m : ℕ) : ℂ) := by
      have h : Γ.trace = 0 := self_eq_neg.1 <| calc
        Γ.trace = (ca * Γ * ca).trace := by rw [Matrix.trace_mul_comm, ← mul_assoc, haa, one_mul]
        _ = _ := by rw [haΓ, neg_mul, mul_assoc, haa, mul_one, Matrix.trace_neg]
      simp [hPdef, h, pow_succ]
      ring
    obtain ⟨W, hWW, hWP⟩ := exists_isometry_of_isIdempotentElem hPh hPP htr
    have hPW : P * W = W := by rw [← hWP, Matrix.mul_assoc, hWW, Matrix.mul_one]
    have hxP : ∀ x, c (low x) * P = P * c (low x) := fun x =>
      (((Commute.one_right _).add_right (hxΓ x)).smul_right _).eq
    let c' : (Fin (2 * m) → ℝ) →ₗ[ℝ] Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ :=
      { toFun := fun x => Wᴴ * c (low x) * W
        map_add' := fun x y => by simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun r x => by simp }
    have hW : ∀ x, c (low x) * W = W * c' x := fun x => by
      show _ = W * (Wᴴ * c (low x) * W)
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hWP, ← hxP, Matrix.mul_assoc _ P, hPW]
    have hc' : ∀ x, c' x * c' x = (x ⬝ᵥ x) • 1 := fun x => by
      show Wᴴ * c (low x) * W * c' x = _
      rw [Matrix.mul_assoc, ← hW, Matrix.mul_assoc, ← Matrix.mul_assoc (c (low x)), hc, hdot]
      simp [hWW]
    have hh' : ∀ x, (c' x)ᴴ = c' x := fun x => by
      show (Wᴴ * c (low x) * W)ᴴ = _
      simp [conjTranspose_mul, hh, Matrix.mul_assoc, c']
    obtain ⟨U₀, hU₀, hcU₀⟩ := exists_unitary_complexGamma c' hc' hh'
    set U₁ := W * U₀ with hU₁
    set U₂ := ca * U₁ * spinorGrading m with hU₂
    have h11 : U₁ᴴ * U₁ = 1 := by
      rw [hU₁, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hWW, Matrix.one_mul]
      exact mem_unitaryGroup_iff'.1 hU₀
    have hU₁P : U₁ * U₁ᴴ = P := by
      rw [hU₁, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U₀,
        show U₀ * U₀ᴴ = 1 from mem_unitaryGroup_iff.1 hU₀, Matrix.one_mul, hWP]
    have hΓU : Γ * U₁ = U₁ := by
      have h : Γ * P = P := by
        rw [hPdef, mul_smul_comm, mul_add, mul_one, hΓΓ, add_comm Γ 1]
      rw [hU₁, ← Matrix.mul_assoc, ← hPW, ← Matrix.mul_assoc, h]
    have hxU : ∀ x, c (low x) * U₁ = U₁ * complexGamma m x := fun x => by
      rw [hU₁, ← Matrix.mul_assoc, hW, Matrix.mul_assoc, hcU₀, Matrix.mul_assoc]
    have haU : ca * U₁ = U₂ * spinorGrading m := by
      rw [hU₂, Matrix.mul_assoc _ (spinorGrading m), spinorGrading_mul_self, Matrix.mul_one]
    have hbU : cb * U₁ = Complex.I • (U₂ * spinorGrading m) := by
      have h : ca * cb = Complex.I • Γ := by
        rw [hΓ, smul_smul, Complex.I_mul_I, neg_smul, one_smul, hba, neg_neg]
      calc cb * U₁ = ca * (ca * cb) * U₁ := by rw [← mul_assoc ca ca, haa, one_mul]
        _ = _ := by
          rw [h, mul_smul_comm, Matrix.smul_mul, Matrix.mul_assoc, hΓU, haU]
    have hbU₂ : cb * U₂ = -(Complex.I • (U₁ * spinorGrading m)) := by
      have h : cb * ca = (-Complex.I) • Γ := by
        rw [hΓ, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
      rw [hU₂, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.smul_mul, hΓU, Matrix.smul_mul,
        neg_smul]
    have haU₂ : ca * U₂ = U₁ * spinorGrading m := by
      rw [hU₂, ← Matrix.mul_assoc, ← Matrix.mul_assoc, haa, Matrix.one_mul]
    have hxU₂ : ∀ x, c (low x) * U₂ = U₂ * complexGamma m x := fun x => by
      rw [hU₂, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hxa, Matrix.neg_mul, Matrix.neg_mul,
        Matrix.mul_assoc ca, hxU]
      simp only [Matrix.mul_assoc, spinorGrading_mul_complexGamma, Matrix.mul_neg]
    have hεh := conjTranspose_spinorGrading m
    have h12 : U₁ᴴ * U₂ = 0 := by
      have h1 : U₁ᴴ * P = U₁ᴴ := by rw [← hU₁P, ← Matrix.mul_assoc, h11, Matrix.one_mul]
      have h2 : P * ca = ca * (1 - P) := by
        rw [hPdef, mul_sub, mul_one, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, one_mul,
          mul_one, haΓ]
        module
      have h3 : (1 - P) * U₁ = 0 := by
        rw [Matrix.sub_mul, Matrix.one_mul, ← hU₁P, Matrix.mul_assoc, h11, Matrix.mul_one,
          sub_self]
      rw [hU₂, ← h1, ← Matrix.mul_assoc, Matrix.mul_assoc U₁ᴴ, ← Matrix.mul_assoc P, h2,
        Matrix.mul_assoc ca, h3]
      simp
    have h22 : U₂ᴴ * U₂ = 1 := by
      rw [hU₂, conjTranspose_mul, conjTranspose_mul, hεh, hh]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc ca ca, haa, Matrix.one_mul, ← Matrix.mul_assoc U₁ᴴ, h11,
        Matrix.one_mul, spinorGrading_mul_self]
    let U := (fromCols U₁ U₂).submatrix id (doublingEquiv m).symm
    have hU : Uᴴ * U = 1 := by
      rw [conjTranspose_submatrix, ← submatrix_mul _ _ _ _ _ Function.bijective_id,
        conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols, h11, h22, h12,
        show U₂ᴴ * U₁ = 0 by simpa using congrArg conjTranspose h12, fromBlocks_one,
        submatrix_one_equiv]
    refine ⟨U, mem_unitaryGroup_iff'.2 hU, fun v => ?_⟩
    set x : Fin (2 * m) → ℝ := fun i => v i.castSucc.castSucc
    set β := v (Fin.last (2 * m)).castSucc
    set α := v (Fin.last (2 * m + 1))
    have hv : v = low x + α • va + β • vb := by
      ext i
      refine Fin.lastCases ?_ (Fin.lastCases ?_ fun j => ?_) i
      · simp [hlow, va, vb, Fin.ext_iff, α]
      · simp [hlow, va, vb, Fin.ext_iff, β]
      · have hj : (j : ℕ) < 2 * m := j.isLt
        simp [hlow, va, vb, Fin.ext_iff, x, (hj.trans (Nat.lt_succ_self _)).ne,
          hj.ne]
    rw [hv, show complexGamma (m + 1) (low x + α • va + β • vb) = complexGamma (m + 1) v by
        rw [← hv],
      show complexGamma (m + 1) v = spinorBlock (complexGamma m x)
        (((α : ℂ) - β * Complex.I) • spinorGrading m)
        (((α : ℂ) + β * Complex.I) • spinorGrading m) (complexGamma m x) from rfl]
    show _ * (fromCols U₁ U₂).submatrix id (doublingEquiv m).symm =
      (fromCols U₁ U₂).submatrix id (doublingEquiv m).symm * _
    rw [spinorBlock, submatrix_mul_equiv, ← submatrix_id_id (c (low x + α • va + β • vb)),
      ← submatrix_mul _ _ _ _ _ Function.bijective_id, fromCols_mul_fromBlocks, mul_fromCols]
    congr 1
    simp only [map_add, map_smul, ← hca, ← hcb, Matrix.add_mul, Matrix.smul_mul, hxU, hxU₂, haU,
      haU₂, hbU, hbU₂, Matrix.mul_smul]
    congr 1 <;> simp only [← Complex.coe_smul] <;> module

/-- **A grading of the standard family is the standard one or its opposite.** -/
theorem exists_sign_of_anticommute {m : ℕ} {E : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ}
    (hE : ∀ u, E * complexGamma m u = -(complexGamma m u * E)) (hE' : E * E = 1) :
    ∃ s : ℤˣ, E = ((s : ℤ) : ℂ) • spinorGrading m := by
  obtain ⟨r, hr⟩ := exists_smul_one_of_commute_complexGamma (X := spinorGrading m * E) fun u => by
    rw [Commute, SemiconjBy, mul_assoc, hE, mul_neg, ← mul_assoc, spinorGrading_mul_complexGamma,
      neg_mul, neg_neg, mul_assoc]
  have hEr : E = r • spinorGrading m := by
    have h := congrArg (spinorGrading m * ·) hr
    simpa [← mul_assoc, spinorGrading_mul_self, mul_smul_comm] using h
  have hrr : r * r = 1 := by
    rw [hEr, smul_mul_smul_comm, spinorGrading_mul_self] at hE'
    have h := congrFun (congrFun hE' ⟨0, Nat.two_pow_pos m⟩) ⟨0, Nat.two_pow_pos m⟩
    simpa using h
  rcases mul_self_eq_one_iff.1 hrr with rfl | rfl
  · exact ⟨1, by simpa using hEr⟩
  · exact ⟨-1, by simpa using hEr⟩

end KTheory.Spinors

end
