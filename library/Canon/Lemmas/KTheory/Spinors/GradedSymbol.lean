/-
Symbols of spinors in graded bases.
-/
import Canon.Lemmas.KTheory.Banach.SymbolSum
import Canon.Lemmas.KTheory.Spinors.Planes
import Canon.Lemmas.KTheory.Spinors.ThomSymbol
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Symbols of spinors in graded bases

A unitary basis of the spinors in which the grading is `diag(1, -1)` splits into bases of the
even and of the odd spinors, so the symbol of the spinors along a map into the representation
has the class of the symbol in that basis.  The standard spinors of coordinates with trivial
action give the Bott class.

## Main definitions and results

* `KTheory.standardSpinors`: the standard spinors of a space with coordinates and trivial action.
* `KTheory.bottClass`: the class of their symbol.
* `KTheory.SpinorModule.symbolClass_comp_eq`: the comparison in a graded basis.
-/

noncomputable section

open Filter Matrix Topology
open scoped Kronecker

namespace KTheory

section Standard

variable (K : Type*) [Group K] [TopologicalSpace K] {W : Type*} [AddCommGroup W] [Module ℝ W]
  [TopologicalSpace W] {k : ℕ}

/-- The standard spinors of coordinates of a space that the group fixes pointwise. -/
def standardSpinors (e : W ≃L[ℝ] (Fin (2 * k) → ℝ)) :
    SpinorModule K (WithTrivialAction K W)
      (fun x => e (WithTrivialAction.out x) ⬝ᵥ e (WithTrivialAction.out x)) where
  m := k
  finiteDimensional := e.symm.toLinearEquiv.finiteDimensional
  finrank_eq := by
    have h : Module.finrank ℝ W = 2 * k := by rw [e.toLinearEquiv.finrank_eq]; simp
    exact h
  rep := 1
  continuous_rep := continuous_const
  rep_mem_unitary _ := one_mem _
  even := Matrix.spinorParity k
  rep_even g i j h := by
    rw [MonoidHom.one_apply, Matrix.one_apply_ne fun hij => h (congrArg _ hij)]
  clifford := (Matrix.complexGammaₗ k ∘ₗ e.toLinearEquiv.toLinearMap :
    W →ₗ[ℝ] Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ)
  continuous_clifford := (LinearMap.continuous_of_finiteDimensional (Matrix.complexGammaₗ k)).comp
    e.continuous
  clifford_odd v := Matrix.complexGamma_odd _
  clifford_conjTranspose v := Matrix.conjTranspose_complexGamma k _
  clifford_mul_self v := Matrix.complexGamma_mul_self k _
  rep_clifford g v := by rw [MonoidHom.one_apply, one_mul, mul_one]; rfl
  continuous_form := by
    have h : Continuous fun u : Fin (2 * k) → ℝ => u ⬝ᵥ u := by
      simp only [dotProduct]
      fun_prop
    exact h.comp e.continuous
  tendsto_form := by
    have h : Tendsto (fun u : Fin (2 * k) → ℝ => u ⬝ᵥ u) (cocompact _) atTop := by
      let E := (EuclideanSpace.equiv (Fin (2 * k)) ℝ).symm
      have h1 : (fun u : Fin (2 * k) → ℝ => u ⬝ᵥ u) = fun u => ‖E u‖ ^ 2 := funext fun u => by
        rw [EuclideanSpace.real_norm_sq_eq]
        simp [E, dotProduct, sq]
      rw [h1]
      exact ((tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop).comp
        E.toHomeomorph.toCocompactMap.cocompact_tendsto'
    exact h.comp e.toHomeomorph.toCocompactMap.cocompact_tendsto'
  form_pos v hv := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (e v i))
    fun h => hv (e.map_eq_zero_iff.1 (dotProduct_self_eq_zero.1 h.symm))

/-- The Bott class of coordinates: the class of the symbol of the standard spinors. -/
def bottClass [T2Space W] (e : W ≃L[ℝ] (Fin (2 * k) → ℝ)) :
    equivariantK0 (onePointAction (WithTrivialAction K W) (1 : K →* (ℂ →ₐ[ℂ] ℂ))
      fun _ => continuous_id) :=
  (standardSpinors K e).isProperSymbol.symbolClass (standardSpinors K e).continuous_evenRep
    (standardSpinors K e).continuous_oddRep

end Standard

namespace SpinorModule

variable {G V : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace V] [MulAction G V] {q : V → ℝ} (S : SpinorModule G V q)
  {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- A unitary basis in which the grading is `diag(1, -1)` consists of bases of the parts. -/
theorem exists_halves {U : Matrix (Fin (2 ^ S.m)) (α ⊕ β) ℂ} (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1)
    (hE : (S.evenProj - S.oddProj) * U = U * fromBlocks 1 0 0 (-1)) :
    ∃ (A : Matrix S.EvenIndex α ℂ) (B : Matrix S.OddIndex β ℂ),
      U.submatrix S.partEquiv id = fromBlocks A 0 0 B ∧ Aᴴ * A = 1 ∧ A * Aᴴ = 1 ∧
        Bᴴ * B = 1 ∧ B * Bᴴ = 1 := by
  set U' := U.submatrix S.partEquiv id with hU₁
  have hz : ∀ i j, (if S.even i then (1 : ℂ) else -1) * U i j =
      U i j * Sum.elim (fun _ => 1) (fun _ => -1) j := fun i j => by
    have h := congrFun (congrFun hE i) j
    rw [show S.evenProj - S.oddProj = diagonal fun i => if S.even i then (1 : ℂ) else -1 by
        rw [evenProj, oddProj, diagonal_sub]
        congr 1
        funext i
        split_ifs <;> simp,
      show fromBlocks (1 : Matrix α α ℂ) 0 0 (-1 : Matrix β β ℂ) =
          diagonal (Sum.elim (fun _ => 1) fun _ => -1) by
        rw [← diagonal_one, ← diagonal_one, diagonal_neg, fromBlocks_diagonal],
      diagonal_mul, mul_diagonal] at h
    exact h
  have hblock : U' = fromBlocks U'.toBlocks₁₁ 0 0 U'.toBlocks₂₂ := by
    ext (i | i) (j | j)
    · rfl
    · have h := hz i.1 (Sum.inr j)
      rw [if_pos i.2, Sum.elim_inr, one_mul, mul_neg_one] at h
      exact self_eq_neg.1 h
    · have h := hz i.1 (Sum.inl j)
      rw [if_neg i.2, Sum.elim_inl, neg_one_mul, mul_one] at h
      exact neg_eq_self.1 h
    · rfl
  have h1 : U'ᴴ * U' = 1 := by
    rw [hU₁, conjTranspose_submatrix, submatrix_mul_equiv, hU, submatrix_id_id]
  have h2 : U' * U'ᴴ = 1 := by
    rw [hU₁, conjTranspose_submatrix, ← submatrix_mul _ _ _ _ _ Function.bijective_id, hU',
      submatrix_one_equiv]
  rw [hblock, fromBlocks_conjTranspose, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj]
    at h1 h2
  refine ⟨_, _, hblock, ?_, ?_, ?_, ?_⟩
  · simpa using h1.1
  · simpa using h2.1
  · simpa using h1.2.2.2
  · simpa using h2.2.2.2

/-- **The symbol of spinors in a graded basis.**  If in a unitary basis the grading is
`diag(1, -1)`, the pulled back representation is `r ⊕ p` and Clifford multiplication along `v`
exchanges the summands by `c`, then the symbol along `v` has the class of `c`. -/
theorem symbolClass_comp_eq {K X : Type*} [Group K] [TopologicalSpace K] [TopologicalSpace X]
    [MulAction K X] [ContinuousConstSMul K X] {ψ : K →* G} {v : X → V}
    (hs : IsProperSymbol (S.evenRep.comp ψ) (S.oddRep.comp ψ) (fun x => S.halfClifford (v x))
      fun x => q (v x))
    {r : K →* Matrix α α ℂ} {p : K →* Matrix β β ℂ} {c : X → Matrix β α ℂ}
    (hc : IsProperSymbol r p c fun x => q (v x))
    {U : Matrix (Fin (2 ^ S.m)) (α ⊕ β) ℂ} (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1)
    (hE : (S.evenProj - S.oddProj) * U = U * fromBlocks 1 0 0 (-1))
    (hrep : ∀ k, S.rep (ψ k) * U = U * blockRep r p k)
    (hcl : ∀ x, S.clifford (v x) * U = U * fromBlocks 0 (c x)ᴴ (c x) 0)
    (h₁ : Continuous (S.evenRep.comp ψ)) (h₂ : Continuous (S.oddRep.comp ψ))
    (hr : Continuous r) (hp : Continuous p) :
    hs.symbolClass h₁ h₂ = hc.symbolClass hr hp := by
  obtain ⟨A, B, hAB, hA, hA', hB, hB'⟩ := S.exists_halves hU hU' hE
  have hmove : ∀ (M : Matrix (Fin (2 ^ S.m)) (Fin (2 ^ S.m)) ℂ) (N : Matrix (α ⊕ β) (α ⊕ β) ℂ),
      M * U = U * N → M.submatrix S.partEquiv S.partEquiv * fromBlocks A 0 0 B =
        fromBlocks A 0 0 B * N := fun M N h => by
    rw [← hAB, submatrix_mul_equiv, h, ← submatrix_id_id N,
      ← submatrix_mul _ _ _ _ _ Function.bijective_id, submatrix_id_id]
  refine (hs.symbolClass_conj hc A B hA hA' hB hB' (fun k => ?_) (fun k => ?_) (fun x => ?_)
    h₁ h₂ hr hp).symm
  · have h := hmove _ _ (hrep k)
    rw [S.rep_submatrix_eq, blockRep_apply, blockRep_apply, fromBlocks_multiply,
      fromBlocks_multiply, fromBlocks_inj] at h
    simpa using h.1
  · have h := hmove _ _ (hrep k)
    rw [S.rep_submatrix_eq, blockRep_apply, blockRep_apply, fromBlocks_multiply,
      fromBlocks_multiply, fromBlocks_inj] at h
    simpa using h.2.2.2
  · have h := hmove _ _ (hcl x)
    rw [S.clifford_submatrix, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj] at h
    simpa using h.2.2.1

end SpinorModule

end KTheory

end
