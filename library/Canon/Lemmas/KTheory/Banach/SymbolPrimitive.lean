/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.LinesInjective
import Canon.Lemmas.KTheory.Banach.ScalarK0

/-!
# The class of a linear symbol is not a proper multiple

For the trivial group the class of a linear symbol on `n` lines between spaces of total dimension
`2 ^ n` is no multiple of another class, except by `1` and `-1`: the index of the first line takes
it to minus the class of the symbol on the others, and on a point its rank is `1` or `-1`.  So in
an infinite cyclic group it is a generator.

## Main results

* `KTheory.exteriorMul_one`: the exterior product with the scalar unit.
* `KTheory.IsLinearSymbol.eq_one_or_neg_one_of_eq_zsmul`: the class is not a proper multiple.
-/

open Filter Matrix Topology
open scoped OnePoint

namespace KTheory

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The exterior product with the unit of the scalars changes nothing. -/
theorem exteriorMul_one {X : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (b : equivariantK0 (onePointAction X (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id)) :
    exteriorMul X (1 : G →* (ℂ →ₐ[ℂ] ℂ)) (fun _ => continuous_id) b
      (idemClass (1 : G →* (ℂ →ₐ[ℂ] ℂ)) (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) continuous_const 1
        IsIdempotentElem.one intertwines_one) = b := by
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := (exteriorMul X (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id).flip
      (idemClass (1 : G →* (ℂ →ₐ[ℂ] ℂ)) (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) continuous_const 1
        IsIdempotentElem.one intertwines_one)) (ψ := AddMonoidHom.id _) fun P => ?_) b
  have hP : Intertwines (onePointAction X (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id) P.rep P.rep
      P.matrix := P.equivariant
  rw [AddMonoidHom.flip_apply, AddMonoidHom.id_apply,
    show equivariantK0.of P = idemClass _ P.rep P.continuous_rep P.matrix P.isIdempotentElem hP from
      (idemClass_matrix P).symm]
  unfold exteriorMul
  refine (k0Product_idemClass _ _ _ _ _ _ _).trans ?_
  refine (idemClass_congr _ _ _ _ _ _ ?_).symm
  set a : Fin P.rank × Fin 1 ≃ Fin P.rank := Equiv.prodUnique _ _
  have hrep : ∀ g, tensorRep P.rep (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) g =
      (P.rep g).submatrix a a := by
    intro g
    ext ⟨x, i⟩ ⟨y, j⟩
    obtain rfl := Subsingleton.elim i j
    simp [a]
  have hmat : tensorMatrix (scalarFun ℂ X) (constAlgHom (X := X)) P.matrix
      (1 : Matrix (Fin 1) (Fin 1) ℂ) = P.matrix.submatrix a a := by
    ext ⟨x, i⟩ ⟨y, j⟩ z
    obtain rfl := Subsingleton.elim i j
    simp [a]
  rw [hmat, funext hrep]
  exact idemEquiv_submatrix a P.isIdempotentElem hP

variable [Subsingleton G]

namespace IsLinearSymbol

universe v

/-- **The class of a linear symbol is not a proper multiple.** -/
theorem eq_one_or_neg_one_of_eq_zsmul :
    ∀ {n : ℕ} {χ : Fin n → (G →ₜ* Circle)} {ι κ : Type v} [Fintype ι] [DecidableEq ι] [Fintype κ]
      [DecidableEq κ] {ρ : G →* Matrix ι ι ℂ} {π : G →* Matrix κ κ ℂ}
      {L : (Fin n → ℂ) →ₗ[ℝ] Matrix κ ι ℂ} (h : IsLinearSymbol χ ρ π L),
      Fintype.card ι + Fintype.card κ = 2 ^ n → ∀ (z) (r : ℤ),
      h.isProperSymbol.symbolClass h.continuous_source h.continuous_target = r • z →
      r = 1 ∨ r = -1 := by
  intro n
  induction n with
  | zero =>
    intro χ ι κ _ _ _ _ ρ π L h hcard z r hz
    obtain ⟨e, he⟩ := equivariantK0.exists_addEquiv_int G
    let x₀ : LinesSpace χ := fun i => i.elim0
    have hfix : ∀ (g : G) (F : C(OnePoint (LinesSpace χ), ℂ)), evalHom (x₀ : OnePoint _)
        (onePointAction (LinesSpace χ) (1 : G →* (ℂ →ₐ[ℂ] ℂ)) (fun _ => continuous_id) g F) =
          (1 : G →* (ℂ →ₐ[ℂ] ℂ)) g (evalHom (x₀ : OnePoint _) F) := fun g F => by
      rw [Subsingleton.elim g 1, map_one, map_one]
      rfl
    have h₀ := congrArg (fun b => equivariantK0.rankHom (AlgHom.id ℂ ℂ)
      (equivariantK0.map (evalHom (x₀ : OnePoint (LinesSpace χ))) hfix b)) hz
    simp only [map_zsmul, he, smul_eq_mul, IsProperSymbol.symbolClass, map_sub,
      map_idemClass, Int.cast_sub] at h₀
    have hr : ∀ {μ : Type v} [Fintype μ] [DecidableEq μ] {θ : G →* Matrix μ μ ℂ}
        (hθ : Continuous θ) {f : Matrix μ μ ℂ} (hf : IsIdempotentElem f)
        (hfq : Intertwines (1 : G →* (ℂ →ₐ[ℂ] ℂ)) θ θ f),
        (e (idemClass (1 : G →* (ℂ →ₐ[ℂ] ℂ)) θ hθ f hf hfq) : ℂ) = f.trace := by
      intro μ _ _ θ hθ f hf hfq
      rw [← he, idemClass, equivariantK0.rankHom_of]
      show ∑ i, f.submatrix (Fintype.equivFin μ).symm (Fintype.equivFin μ).symm i i = _
      exact Equiv.sum_comp (Fintype.equivFin μ).symm fun i => f i i
    replace h₀ := Eq.trans (congrArg₂ (· - ·) (hr _ _ _) (hr _ _ _)).symm h₀
    have hq : linesNorm (linesCoord x₀) = 0 := by simp [linesNorm]
    have hg : (h.isProperSymbol.graphProjection.map (evalHom (x₀ : OnePoint _))).trace =
        Fintype.card ι := by
      simp [IsProperSymbol.map_evalHom_coe, IsProperSymbol.graphValue, hq, Matrix.trace,
        Fintype.sum_sum_type]
    rw [hg, Matrix.map_one _ (map_zero _) (map_one _), Matrix.trace_one] at h₀
    have h₁ : (Fintype.card ι : ℤ) - Fintype.card κ = r * e (equivariantK0.map _ hfix z) := by
      exact_mod_cast h₀
    rw [pow_zero] at hcard
    rcases Nat.eq_zero_or_pos (Fintype.card κ) with hk | hk
    · rw [hk, show Fintype.card ι = 1 by omega] at h₁
      exact Int.eq_one_or_neg_one_of_mul_eq_one (show r * _ = 1 by simpa using h₁.symm)
    · rw [show Fintype.card κ = 1 by omega, show Fintype.card ι = 0 by omega] at h₁
      refine Int.eq_one_or_neg_one_of_mul_eq_one
        (show r * -e (equivariantK0.map _ hfix z) = 1 from ?_)
      rw [mul_neg, ← h₁]
      norm_num
  | succ n ih =>
    intro χ ι κ _ _ _ _ ρ π L h hcard z r hz
    let σ : G →* (ℂ →ₐ[ℂ] ℂ) := 1
    have hσ : ∀ g, Continuous (σ g) := fun _ => continuous_id
    obtain ⟨p, hp, ρ', π', M, hM, hcard', key⟩ :=
      h.exists_bottMul_factor (1 : G →* (ℂ →ₐ[ℂ] ℂ)) (fun _ => continuous_id) hcard
    have hkey := key (idemClass (1 : G →* (ℂ →ₐ[ℂ] ℂ)) (1 : G →* Matrix (Fin 1) (Fin 1) ℂ)
      continuous_const 1 IsIdempotentElem.one intertwines_one)
    rw [exteriorMul_one, exteriorMul_one, hz, map_zsmul, map_zsmul] at hkey
    set σ' := onePointAction (LinesSpace fun i => χ i.succ) (1 : G →* (ℂ →ₐ[ℂ] ℂ))
      fun _ => continuous_id
    set D := lineData_sphereToLine (χ 0) σ' (continuous_onePointAction _ _ _)
    have hindex := congrArg (lineIndex D (χ 0).continuous) hkey
    rw [map_zsmul, lineIndex_bottMul] at hindex
    revert hindex
    generalize lineIndex D (χ 0).continuous _ = Z
    refine Germ.inductionOn Z fun f hindex => ?_
    rw [← Germ.coe_smul, Germ.coe_eq] at hindex
    obtain ⟨N, hN⟩ := hindex.exists
    refine ih hM hcard'
      (-k0Product (isCommutingPair_scalars σ') (powersClass (χ := (χ 0).toMonoidHom⁻¹)
        (χ 0).continuous.inv fun _ : Fin 1 => 2 * N + 1) (f N)) r ?_
    simp only [Pi.smul_apply] at hN
    rw [smul_neg, ← map_zsmul, hN, map_neg, neg_neg,
      k0Product_character_leftInverse (σ := σ') (χ 0).continuous (χ 0).continuous.inv]

end IsLinearSymbol

end KTheory
