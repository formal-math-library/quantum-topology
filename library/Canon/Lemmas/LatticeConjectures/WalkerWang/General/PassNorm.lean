import Canon.Lemmas.FusionTheory.WalkerWang.FusionVertex
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.StepNorm
import Canon.Lemmas.LatticeConjectures.WalkerWang.PassCoeff
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The passage past the waiting junction is a contraction

Give a pair of junctions, of which the second waits on the segment `V s D U`, the weight
`d_U / d_D` of the waiting one. The matrix of the passage then does not increase the weighted sum
of squares: rescaled by the square roots of the weights, each of its blocks is an F-matrix, bent
at the string, between two exchanges, hence unitary.

## Main definitions

* `LatticeConjectures.passBlock`: a rescaled block of the passage.

## Main results

* `LatticeConjectures.passBlock_unitary`: it is unitary.
* `LatticeConjectures.isWeightedContraction_passMatrix`: the passage is a contraction.
-/

open Matrix
open scoped Kronecker

namespace LatticeConjectures

open FusionTheory

universe u

section Blocks

variable {X ι : Type*} [Fintype X] [DecidableEq X] [Fintype ι] {A C : ι → Type u}
  [∀ i, Fintype (A i)] [∀ i, Fintype (C i)]

/-- A matrix with orthonormal columns keeps the sum of the squared norms. -/
theorem sum_normSq_mulVec {A C : Type u} [Fintype A] [Fintype C] [DecidableEq C]
    {Q : Matrix A C ℂ} (hQ : Qᴴ * Q = 1) (v : C → ℂ) :
    ∑ l, Complex.normSq ((Q *ᵥ v) l) = ∑ r, Complex.normSq (v r) := by
  have key : ∀ {κ : Type _} [Fintype κ] (u : κ → ℂ),
      ((∑ l, Complex.normSq (u l) : ℝ) : ℂ) = star u ⬝ᵥ u := fun u => by
    simp [dotProduct, Complex.normSq_eq_conj_mul_self]
  apply Complex.ofReal_injective
  rw [key, key, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hQ,
    Matrix.one_mulVec]

/-- A sum of blocks does not increase a weighted sum of squares if each block, rescaled by the
square roots of the weights, has orthonormal columns. -/
theorem isWeightedContraction_of_blocks [∀ i, DecidableEq (C i)] (f : ∀ i, A i → X)
    (g : ∀ i, C i → X) (hf : Function.Injective fun t : Σ i, A i => f t.1 t.2)
    (hg : Function.Injective fun t : Σ i, C i => g t.1 t.2) (c : ∀ i, C i → A i → ℂ) (w : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hwg : ∀ i r, 0 < w (g i r)) (Q : ∀ i, Matrix (A i) (C i) ℂ)
    (hQ : ∀ i, (Q i)ᴴ * Q i = 1)
    (hc : ∀ i l r, (Real.sqrt (w (g i r)) : ℂ) * Q i l r =
      (Real.sqrt (w (f i l)) : ℂ) * c i r l)
    {N : Matrix X X ℂ} (hN : N = ∑ i, ∑ r, ∑ l, Matrix.single (f i l) (g i r) (c i r l)) :
    IsWeightedContraction w N := by
  intro z
  have happ : ∀ y, (N *ᵥ z) y = ∑ i, ∑ l, if f i l = y then ∑ r, c i r l * z (g i r) else 0 := by
    intro y
    simp only [hN, Matrix.sum_mulVec, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases h : f i l = y <;>
      simp [Matrix.mulVec, dotProduct, Matrix.single_apply, h]
  have hf' : ∀ (i : ι) (l : A i), (N *ᵥ z) (f i l) = ∑ r, c i r l * z (g i r) := by
    intro i l
    rw [happ, Fintype.sum_eq_single i, Fintype.sum_eq_single l, if_pos rfl]
    · exact fun l' h' => if_neg fun e => h' (eq_of_heq (Sigma.mk.inj
        (hf (a₁ := ⟨i, l'⟩) (a₂ := ⟨i, l⟩) e)).2)
    · exact fun i' h' => Finset.sum_eq_zero fun l' _ => if_neg fun e =>
        h' (congrArg Sigma.fst (hf (a₁ := ⟨i', l'⟩) (a₂ := ⟨i, l⟩) e))
  calc ∑ y, w y * Complex.normSq ((N *ᵥ z) y)
      = ∑ t : Σ i, A i, w (f t.1 t.2) * Complex.normSq ((N *ᵥ z) (f t.1 t.2)) := by
        refine (Fintype.sum_of_injective _ hf _ _ (fun y hy => ?_) fun _ => rfl).symm
        rw [happ, Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun l _ =>
          if_neg fun e => hy ⟨⟨i, l⟩, e⟩]
        simp
    _ = ∑ i, ∑ l, Complex.normSq ((Q i *ᵥ fun r => (Real.sqrt (w (g i r)) : ℂ) * z (g i r)) l) := by
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
        have e : (Q i *ᵥ fun r => (Real.sqrt (w (g i r)) : ℂ) * z (g i r)) l =
            (Real.sqrt (w (f i l)) : ℂ) * (N *ᵥ z) (f i l) := by
          rw [hf', Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [← mul_assoc, mul_comm (Q i l r), hc, mul_assoc]
        rw [e, map_mul, Complex.normSq_ofReal, Real.mul_self_sqrt (hw _)]
    _ = ∑ t : Σ i, C i, w (g t.1 t.2) * Complex.normSq (z (g t.1 t.2)) := by
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [sum_normSq_mulVec (hQ i)]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [map_mul, Complex.normSq_ofReal, Real.mul_self_sqrt (hwg i r).le]
    _ ≤ _ := by
        classical
        rw [← Finset.sum_image (f := fun x => w x * Complex.normSq (z x)) fun a _ b _ e => hg e]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun x _ _ => mul_nonneg (hw x) (Complex.normSq_nonneg _)

end Blocks

variable {M : Type u} [Fintype M] [DecidableEq M] (T : FusionTheory M) (B : T.Braiding)

variable (s : M)

/-- By the hexagon equation the passage is one F-move between two exchanges with the edge. -/
theorem passCoeff_eq (above : Bool) {U X W X' : M} (ψ : T.V s X U) (ψ₀ : T.V s X W)
    (ψ' : T.V s W X') (ψ₀' : T.V s U X') :
    passCoeff B above ψ ψ₀ ψ' ψ₀' =
      ∑ g' : T.V U s X', ∑ l : T.V X s W, crossingCoeff B above s U X' ψ₀' g' *
        T.F s X s X' ⟨U, ψ, g'⟩ ⟨W, ψ', l⟩ * star (crossingCoeff B above s X W ψ₀ l) := by
  classical
  set τ := crossingCoeff B above
  -- the hexagon, with the left trees resolved
  have h : ∀ l : T.V X s W,
      ∑ t : Σ e, T.V s s e × T.V e X X', star (T.F s s X X' t ⟨U, ψ₀', ψ⟩) *
          (∑ ξ' : T.V s s t.1, ∑ m : T.V s X W, τ s s t.1 t.2.1 ξ' *
            T.F s s X X' ⟨t.1, ξ', t.2.2⟩ ⟨W, ψ', m⟩ * τ s X W m l) =
        ∑ g' : T.V U s X', τ s U X' ψ₀' g' * T.F s X s X' ⟨U, ψ, g'⟩ ⟨W, ψ', l⟩ := by
    intro l
    calc _ = ∑ t : Σ e, T.V s s e × T.V e X X', star (T.F s s X X' t ⟨U, ψ₀', ψ⟩) *
          ∑ q : Σ r, T.V s r X' × T.V s X r, T.F s s X X' t q *
            ∑ g' : T.V q.1 s X', τ s q.1 X' q.2.1 g' *
              T.F s X s X' ⟨q.1, q.2.2, g'⟩ ⟨W, ψ', l⟩ := by
          refine Finset.sum_congr rfl fun t _ => congrArg _ ?_
          refine (crossingCoeff_hexagon B above s s X X' t.1 W t.2.1 t.2.2 ψ' l).trans ?_
          rw [Fintype.sum_sigma]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Fintype.sum_prod_type]
          simp only [Finset.mul_sum, mul_assoc]
          rfl
      _ = ∑ q : Σ r, T.V s r X' × T.V s X r, (∑ t, star (T.F s s X X' t ⟨U, ψ₀', ψ⟩) *
            T.F s s X X' t q) * ∑ g' : T.V q.1 s X', τ s q.1 X' q.2.1 g' *
              T.F s X s X' ⟨q.1, q.2.2, g'⟩ ⟨W, ψ', l⟩ := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by simp only [T.star_F_mul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
            Finset.mem_univ, if_true]
  have hτ : ∀ m : T.V s X W, ∑ l : T.V X s W, τ s X W m l * star (τ s X W ψ₀ l) =
      if m = ψ₀ then 1 else 0 := fun m => by
    simpa [Matrix.mul_apply, Matrix.one_apply] using
      congrFun (congrFun (crossingCoeff_mul_conjTranspose B above s X W) m) ψ₀
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← h]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm, Fintype.sum_sigma, passCoeff]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ξ' _ => ?_
  rw [Finset.sum_comm]
  simp only [← mul_assoc (star _) _ _, ← Finset.mul_sum, hτ, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  cases above <;> simp [τ, crossingCoeff, mul_assoc]

variable (U W : M)

/-- The F-matrix of the passage, bent at the string and rescaled. -/
noncomputable def rotatedF :
    Matrix (Σ X, T.V s X U × T.V X s W) (Σ X', T.V s W X' × T.V U s X') ℂ :=
  Matrix.of fun l r => (Real.sqrt (T.qdim l.1 * T.qdim r.1 / (T.qdim U * T.qdim W)) : ℂ) *
    T.F s l.1 s r.1 ⟨U, l.2.1, r.2.2⟩ ⟨W, r.2.1, l.2.2⟩

/-- The bent F-matrix is unitary. -/
theorem rotatedF_unitary :
    rotatedF T s U W * (rotatedF T s U W)ᴴ = 1 ∧ (rotatedF T s U W)ᴴ * rotatedF T s U W = 1 := by
  classical
  set q := T.cupRev s
  let Jl := blockDiagonal' fun X =>
    T.junctionLeft q X U ⊗ₖ (1 : Matrix (T.V X s W) (T.V X s W) ℂ)
  let Jr := blockDiagonal' fun X' =>
    T.junctionLeft q W X' ⊗ₖ (1 : Matrix (T.V U s X') (T.V U s X') ℂ)
  let Φ : Matrix (Σ p, T.V (T.dual s) U p × T.V p s W)
      (Σ r, T.V (T.dual s) r W × T.V U s r) ℂ := T.F (T.dual s) U s W
  have h : (rotatedF T s U W).map star * Jr = Jl * Φ := by
    ext ⟨X, ψ, l⟩ ⟨X', ω, g'⟩
    have := T.fusionSlide_rootFirst q l ψ g' ω
    simp only [Matrix.mul_apply, Fintype.sum_sigma]
    rw [Fintype.sum_eq_single X', Fintype.sum_eq_single X]
    · simpa [Jl, Jr, Φ, rotatedF, Fintype.sum_prod_type, Matrix.one_apply, q, mul_assoc,
        Complex.conj_ofReal] using this
    · intro p hp
      simp [Jl, blockDiagonal'_apply_ne _ _ _ hp.symm]
    · intro p hp
      simp [Jr, blockDiagonal'_apply_ne _ _ _ hp]
  have hΦ₁ : Φ * Φᴴ = 1 := by
    ext a a'
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact T.F_mul_star (T.dual s) U s W a a'
  have hΦ₂ : Φᴴ * Φ = 1 := by
    ext a a'
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact T.star_F_mul (T.dual s) U s W a a'
  have hl₁ : Jl * Jlᴴ = 1 := by
    simp only [Jl, blockDiagonal'_conjTranspose, ← blockDiagonal'_mul, conjTranspose_kronecker,
      ← mul_kronecker_mul, junctionLeft_mul_conjTranspose, conjTranspose_one, mul_one, mul_zero,
      zero_mul, implies_true, kroneckerMap_one_one]
    exact blockDiagonal'_one
  have hl₂ : Jlᴴ * Jl = 1 := by
    simp only [Jl, blockDiagonal'_conjTranspose, ← blockDiagonal'_mul, conjTranspose_kronecker,
      ← mul_kronecker_mul, conjTranspose_mul_junctionLeft, conjTranspose_one, mul_one, mul_zero,
      zero_mul, implies_true, kroneckerMap_one_one]
    exact blockDiagonal'_one
  have hr₁ : Jr * Jrᴴ = 1 := by
    simp only [Jr, blockDiagonal'_conjTranspose, ← blockDiagonal'_mul, conjTranspose_kronecker,
      ← mul_kronecker_mul, junctionLeft_mul_conjTranspose, conjTranspose_one, mul_one, mul_zero,
      zero_mul, implies_true, kroneckerMap_one_one]
    exact blockDiagonal'_one
  have hr₂ : Jrᴴ * Jr = 1 := by
    simp only [Jr, blockDiagonal'_conjTranspose, ← blockDiagonal'_mul, conjTranspose_kronecker,
      ← mul_kronecker_mul, conjTranspose_mul_junctionLeft, conjTranspose_one, mul_one, mul_zero,
      zero_mul, implies_true, kroneckerMap_one_one]
    exact blockDiagonal'_one
  have hN : (rotatedF T s U W).map star = Jl * Φ * Jrᴴ := by
    rw [← h, Matrix.mul_assoc, hr₁, Matrix.mul_one]
  set N := (rotatedF T s U W).map star
  have hN₁ : N * Nᴴ = 1 := by
    rw [hN, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Jrᴴ, hr₂, Matrix.one_mul, ← Matrix.mul_assoc Φ, hΦ₁, Matrix.one_mul,
      hl₁]
  have hN₂ : Nᴴ * N = 1 := by
    rw [hN, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Jlᴴ, hl₂, Matrix.one_mul, ← Matrix.mul_assoc Φᴴ, hΦ₂, Matrix.one_mul,
      hr₁]
  constructor
  · rw [← transpose_one, ← hN₁, transpose_mul]
    congr 1
    ext
    simp [N]
  · rw [← transpose_one, ← hN₂, transpose_mul]
    congr 1
    ext
    simp [N]

/-- The block of the passage with the segments `U` and `W` outside, rescaled by the square roots
of the weights. -/
noncomputable def passBlock (above : Bool) :
    Matrix (Σ X, T.V s X U × T.V s X W) (Σ X', T.V s W X' × T.V s U X') ℂ :=
  Matrix.of fun l r => (Real.sqrt (T.qdim l.1 * T.qdim r.1 / (T.qdim U * T.qdim W)) : ℂ) *
    passCoeff B above l.2.1 l.2.2 r.2.1 r.2.2

/-- The rescaled block of the passage is unitary. -/
theorem passBlock_unitary (above : Bool) :
    passBlock T B s U W above * (passBlock T B s U W above)ᴴ = 1 ∧
      (passBlock T B s U W above)ᴴ * passBlock T B s U W above = 1 := by
  classical
  set τ := crossingCoeff B above
  let P := blockDiagonal' fun X => (1 : Matrix (T.V s X U) (T.V s X U) ℂ) ⊗ₖ (τ s X W)ᴴᵀ
  let R := blockDiagonal' fun X' => (1 : Matrix (T.V s W X') (T.V s W X') ℂ) ⊗ₖ (τ s U X')ᵀ
  have h : passBlock T B s U W above = P * rotatedF T s U W * R := by
    ext ⟨X, ψ, ψ₀⟩ ⟨X', ψ', ψ₀'⟩
    simp only [Matrix.mul_apply, Fintype.sum_sigma]
    rw [Fintype.sum_eq_single X']
    · simp only [passBlock, passCoeff_eq, P, R, rotatedF, Matrix.of_apply, kroneckerMap_apply,
        blockDiagonal'_apply_eq, Fintype.sum_prod_type, Matrix.one_apply, ite_mul, mul_ite,
        one_mul, zero_mul, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g' _ => ?_
      rw [Fintype.sum_eq_single X]
      · simp only [τ, Matrix.one_apply, RCLike.star_def, blockDiagonal'_apply_eq,
          kroneckerMap_apply, transpose_apply, conjTranspose_apply, ite_mul, one_mul, zero_mul,
          mul_comm, mul_ite, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      · intro p hp
        simp [blockDiagonal'_apply_ne _ _ _ hp.symm]
    · intro p hp
      simp [R, blockDiagonal'_apply_ne _ _ _ hp]
  have hτ := fun a b c => crossingCoeff_mul_conjTranspose B above a b c
  have hτ' := fun a b c => conjTranspose_mul_crossingCoeff B above a b c
  have hP₁ : P * Pᴴ = 1 := by
    simp only [P, blockDiagonal'_conjTranspose, ← blockDiagonal'_mul, conjTranspose_kronecker,
      ← mul_kronecker_mul, ← transpose_mul, conjTranspose_transpose_eq_transpose_conjTranspose, τ,
      hτ, conjTranspose_one, conjTranspose_conjTranspose, transpose_one, mul_one, mul_zero,
      zero_mul, implies_true, kroneckerMap_one_one]
    exact blockDiagonal'_one
  have hP₂ : Pᴴ * P = 1 := by
    simp only [P, blockDiagonal'_conjTranspose, ← blockDiagonal'_mul, conjTranspose_kronecker,
      ← mul_kronecker_mul, ← transpose_mul, conjTranspose_transpose_eq_transpose_conjTranspose, τ,
      hτ', conjTranspose_one, conjTranspose_conjTranspose, transpose_one, mul_one, mul_zero,
      zero_mul, implies_true, kroneckerMap_one_one]
    exact blockDiagonal'_one
  have hR₁ : R * Rᴴ = 1 := by
    simp only [R, blockDiagonal'_conjTranspose, ← blockDiagonal'_mul, conjTranspose_kronecker,
      ← mul_kronecker_mul, ← transpose_mul, conjTranspose_transpose_eq_transpose_conjTranspose, τ,
      hτ', conjTranspose_one, transpose_one, mul_one, mul_zero, zero_mul, implies_true,
      kroneckerMap_one_one]
    exact blockDiagonal'_one
  have hR₂ : Rᴴ * R = 1 := by
    simp only [R, blockDiagonal'_conjTranspose, ← blockDiagonal'_mul, conjTranspose_kronecker,
      ← mul_kronecker_mul, ← transpose_mul, conjTranspose_transpose_eq_transpose_conjTranspose, τ,
      hτ, conjTranspose_one, transpose_one, mul_one, mul_zero, zero_mul, implies_true,
      kroneckerMap_one_one]
    exact blockDiagonal'_one
  obtain ⟨hF₁, hF₂⟩ := rotatedF_unitary T s U W
  constructor <;> rw [h, conjTranspose_mul, conjTranspose_mul] <;> simp only [Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc R, hR₁, Matrix.one_mul, ← Matrix.mul_assoc (rotatedF T s U W), hF₁,
      Matrix.one_mul, hP₁]
  · rw [← Matrix.mul_assoc Pᴴ, hP₂, Matrix.one_mul, ← Matrix.mul_assoc (rotatedF T s U W)ᴴ, hF₂,
      Matrix.one_mul, hR₂]

/-- **The passage contracts** in the weight of the waiting junction. -/
theorem isWeightedContraction_passMatrix (down above : Bool) :
    IsWeightedContraction (fun z : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) =>
      waitingWeight T z.2) (passMatrix T B s down above) := by
  classical
  let fin : ∀ i : M × M, (Σ X, T.V s X i.1 × T.V s X i.2) →
      (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) :=
    fun i l => (⟨s, l.1, i.1, l.2.1⟩, ⟨s, l.1, i.2, l.2.2⟩)
  let fout : ∀ i : M × M, (Σ X', T.V s i.2 X' × T.V s i.1 X') →
      (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) :=
    fun i r => (⟨s, i.2, r.1, r.2.1⟩, ⟨s, i.1, r.1, r.2.2⟩)
  have hin : Function.Injective fun t : Σ i : M × M, Σ X, T.V s X i.1 × T.V s X i.2 =>
      fin t.1 t.2 := by
    rintro ⟨⟨_, _⟩, _, _, _⟩ ⟨⟨_, _⟩, _, _, _⟩ h
    cases h
    rfl
  have hout : Function.Injective fun t : Σ i : M × M, Σ X', T.V s i.2 X' × T.V s i.1 X' =>
      fout t.1 t.2 := by
    rintro ⟨⟨_, _⟩, _, _, _⟩ ⟨⟨_, _⟩, _, _, _⟩ h
    cases h
    rfl
  have hd := fun a => T.qdim_pos a
  have hw : ∀ x : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c), 0 ≤ waitingWeight T x.2 :=
    fun x => (waitingWeight_pos T x.2).le
  -- the square roots of the weights and the ratios of the blocks
  have hsq : ∀ U W X X' : M, Real.sqrt (T.qdim W / T.qdim X) *
      Real.sqrt (T.qdim X * T.qdim X' / (T.qdim U * T.qdim W)) =
      Real.sqrt (T.qdim X' / T.qdim U) := fun U W X X' => by
    have := hd U; have := hd W; have := hd X; have := hd X'
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  have hsq' : ∀ U W X X' : M, Real.sqrt (T.qdim X' / T.qdim U) *
      Real.sqrt (T.qdim X * T.qdim X' / (T.qdim U * T.qdim W)) =
      Real.sqrt (T.qdim W / T.qdim X) * (T.qdim X * T.qdim X' / (T.qdim U * T.qdim W)) :=
    fun U W X X' => by
    have := hd U; have := hd W; have := hd X; have := hd X'
    rw [← hsq U W X X', mul_assoc, Real.mul_self_sqrt (by positivity)]
  -- the sum over all labels and junctions, block by block
  have hsum : ∀ φ : ∀ i : M × M, (Σ X, T.V s X i.1 × T.V s X i.2) →
      (Σ X', T.V s i.2 X' × T.V s i.1 X') → Matrix ((Σ a b c, T.V a b c) × (Σ a b c, T.V a b c))
        ((Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) ℂ,
      ∑ U, ∑ X, ∑ W, ∑ X', ∑ ψ : T.V s X U, ∑ ψ₀ : T.V s X W, ∑ ψ' : T.V s W X',
          ∑ ψ₀' : T.V s U X', φ (U, W) ⟨X, ψ, ψ₀⟩ ⟨X', ψ', ψ₀'⟩ =
        ∑ i, ∑ l, ∑ r, φ i l r := by
    intro φ
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun U _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun W _ => ?_)
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun X _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ψ _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun ψ₀ _ => ?_)
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun X' _ => by rw [Fintype.sum_prod_type]
  cases down
  · refine isWeightedContraction_of_blocks fout fin hout hin
      (fun i l r => passCoeff B above l.2.1 l.2.2 r.2.1 r.2.2)
      (fun x => waitingWeight T x.2) hw (fun _ _ => waitingWeight_pos T _)
      (fun i => (passBlock T B s i.1 i.2 above)ᵀ) (fun i => ?_) (fun i r l => ?_) ?_
    · rw [conjTranspose_transpose_eq_transpose_conjTranspose, ← transpose_mul,
        (passBlock_unitary T B s i.1 i.2 above).1, transpose_one]
    · simp only [Matrix.transpose_apply, passBlock, Matrix.of_apply, fin, fout, waitingWeight,
        ← mul_assoc, ← Complex.ofReal_mul, hsq]
    · refine Eq.trans ?_ (hsum _)
      cases above <;> rfl
  · refine isWeightedContraction_of_blocks fin fout hin hout
      (fun i r l => ((T.qdim l.1 * T.qdim r.1 / (T.qdim i.1 * T.qdim i.2) : ℝ) : ℂ) *
        star (passCoeff B above l.2.1 l.2.2 r.2.1 r.2.2))
      (fun x => waitingWeight T x.2) hw (fun _ _ => waitingWeight_pos T _)
      (fun i => (passBlock T B s i.1 i.2 above)ᴴᵀ) (fun i => ?_) (fun i l r => ?_) ?_
    · rw [conjTranspose_transpose_eq_transpose_conjTranspose, conjTranspose_conjTranspose,
        ← transpose_mul,
        (passBlock_unitary T B s i.1 i.2 above).2, transpose_one]
    · simp only [Matrix.transpose_apply, Matrix.conjTranspose_apply, passBlock, Matrix.of_apply,
        fin, fout, waitingWeight, star_mul', Complex.star_def, Complex.conj_ofReal, ← mul_assoc,
        ← Complex.ofReal_mul, hsq']
    · refine Eq.trans ?_ ((hsum _).trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm))
      cases above <;> rfl

end LatticeConjectures
