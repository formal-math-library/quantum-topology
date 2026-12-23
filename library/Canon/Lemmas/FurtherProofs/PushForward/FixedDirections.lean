/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.SplittingFamily
import Canon.Lemmas.FurtherProofs.PushForward.TorusDirections

/-!
# Vectors fixed by a regular element

An element of the maximal torus is regular if only elements of the torus commute with it.  Such an
element fixes, in the Lie algebra, only the directions of the torus.

## Main results

* `LieStrata.IsCompactFrame.mem_range_torusDirections_of_fixed`: what a regular element fixes.
* `LieStrata.IsCompactFrame.exists_eigenvector`: representations of the torus have eigenvectors.
-/

noncomputable section

open KTheory KTheory.ConjugationTwisting NormedSpace
open scoped Matrix.Norms.L2Operator

namespace LieStrata

/-- Representations of compact commutative groups have eigenvectors. -/
private theorem exists_character_eigenvector {E K : Type*} [Group E] [IsMulCommutative E]
    [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K] {π : E →* unitary (K →L[ℂ] K)}
    (hπ : ∀ v : K, Continuous fun k => (π k : K →L[ℂ] K) v) :
    ∃ (v₀ : K) (ν : E →* ℂ), ‖v₀‖ = 1 ∧ Continuous ν ∧
      ∀ k, (π k : K →L[ℂ] K) v₀ = ν k • v₀ := by
  let W : E →* (K →L[ℂ] K) := (unitary (K →L[ℂ] K)).subtype.comp π
  obtain ⟨V, hV⟩ : ∃ V : FiniteInvariant W, V.1 ≠ ⊥ := by
    by_contra! h
    have h1 := topologicalClosure_iSup_finiteInvariant (W := W) hπ fun k => Unitary.norm_map (π k)
    simp only [h, iSup_bot] at h1
    rw [(Submodule.closed_of_finiteDimensional ⊥).submodule_topologicalClosure_eq] at h1
    exact bot_ne_top h1
  have : Nontrivial V.1 := Submodule.nontrivial_iff_ne_bot.2 hV
  let bV := Module.finBasis ℂ V.1
  let A (k : E) : V.1 →ₗ[ℂ] V.1 := (W k : K →ₗ[ℂ] K).restrict (V.2.2 k)
  have hA (k k' : E) : A k * A k' = A (k * k') := LinearMap.ext fun v => Subtype.ext <| by
    show W k (W k' v) = W (k * k') v
    rw [map_mul]
    rfl
  obtain ⟨v, hv0, hv⟩ := exists_common_eigenvector Module.finrank_pos
    (fun k => LinearMap.toMatrix bV bV (A k)) fun k k' => by
      rw [Commute, SemiconjBy, ← LinearMap.toMatrix_mul, ← LinearMap.toMatrix_mul, hA, hA,
        mul_comm']
  obtain ⟨w, rfl⟩ := bV.equivFun.surjective v
  have hw (k) : ∃ c : ℂ, W k w = c • (w : K) := by
    obtain ⟨c, hc⟩ := hv k
    refine ⟨c, congrArg Subtype.val (bV.equivFun.injective (a₁ := A k w) (a₂ := c • w) ?_)⟩
    rw [map_smul]
    exact (LinearMap.toMatrix_mulVec_repr bV bV (A k) w).symm.trans hc
  have hw0 : (w : K) ≠ 0 := fun h => hv0 (by rw [(Subtype.ext h : w = 0), map_zero])
  obtain ⟨v₀, hv₀, hev⟩ : ∃ v₀ : K, ‖v₀‖ = 1 ∧ ∀ k, ∃ c : ℂ, W k v₀ = c • v₀ := by
    refine ⟨((‖(w : K)‖⁻¹ : ℝ) : ℂ) • (w : K), ?_, fun k => ?_⟩
    · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hw0)]
    · obtain ⟨c, hc⟩ := hw k
      exact ⟨c, by rw [map_smul, hc, smul_comm]⟩
  have hν (k) : W k v₀ = inner ℂ v₀ (W k v₀) • v₀ := by
    obtain ⟨c, hc⟩ := hev k
    simp [hc, hv₀]
  refine ⟨v₀, ⟨⟨fun k => inner ℂ v₀ (W k v₀), by simp [hv₀]⟩, fun k k' => ?_⟩, hv₀,
    continuous_const.inner (hπ v₀), hν⟩
  show inner ℂ v₀ (W (k * k') v₀) = inner ℂ v₀ (W k v₀) * inner ℂ v₀ (W k' v₀)
  rw [map_mul, mul_apply_eq_comp, hν k', map_smul, inner_smul_right, inner_smul_right,
    inner_self_eq_norm_sq_to_K, hv₀]
  simp [mul_comm]

namespace IsCompactFrame

variable {ι L : Type} [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℂ L]
  [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
  {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {b : LieAlgebra.Basis ι H} {θ : L →ₛₗ[starRingEnd ℂ] L}
  (hF : IsCompactFrame (matrixSubmonoid G) φ b θ)

omit [DecidableEq ι] in
/-- **A representation of the torus has an eigenvector.** -/
theorem exists_eigenvector {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [Nontrivial K] {π : hF.torusGroup →* unitary (K →L[ℂ] K)}
    (hπ : ∀ v : K, Continuous fun k => (π k : K →L[ℂ] K) v) :
    ∃ (v₀ : K) (ν : hF.torusGroup →* ℂ), ‖v₀‖ = 1 ∧ Continuous ν ∧
      ∀ k, (π k : K →L[ℂ] K) v₀ = ν k • v₀ :=
  exists_character_eigenvector hπ

variable [CompactSpace G] {t : hF.torusGroup} (ht : ∀ u : G, Commute u t.1 → u ∈ hF.torusGroup)
include ht

omit [DecidableEq ι] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- The vectors that a regular element fixes are those of the torus. -/
private theorem exists_torusLie_eq {A : AdjointSpace G} (hA : t.1 • A = A) :
    ∃ z, A = adjointPoint (hF.torusLie z) := by
  set X : Matrix n n ℂ := A.out.out
  have h0 (g : G) : g • A = A ↔ Commute (toMatrix G g) X := by
    have h1 : g • A = A ↔ toMatrix G g * X * star (toMatrix G g) = X :=
      ⟨fun h => congrArg (fun B : AdjointSpace G => B.out.out) h, fun h => Subtype.ext h⟩
    rw [h1, Commute, SemiconjBy]
    refine ⟨fun h => ?_, fun h => by rw [h, mul_assoc, toMatrix_mul_star, mul_one]⟩
    conv_rhs => rw [← h, mul_assoc, star_toMatrix_mul, mul_one]
  have h1 (y) : Commute (toMatrix G (hF.torusElement y)) X := by
    have h1 (s : ℝ) : toMatrix G (hF.torusElement y) * exp (s • X) =
        exp (s • X) * toMatrix G (hF.torusElement y) := by
      have h2 : toMatrix G (expGroup (s • liePoint A)) = exp (s • X) := toMatrix_expGroup _
      have h3 : expGroup (s • liePoint A) ∈ hF.torusGroup := by
        refine ht _ (toMatrix_injective ?_)
        rw [toMatrix_mul, toMatrix_mul, h2]
        exact ((((h0 _).1 hA).smul_right s).exp_right).symm
      rw [← h2]
      exact congrArg (toMatrix G) (hF.commute_of_mem_torusGroup (hF.torusElement_mem y) h3)
    have hd := hasDerivAt_exp_smul_const' X (0 : ℝ)
    rw [zero_smul, exp_zero, mul_one] at hd
    exact (hd.const_mul (toMatrix G (hF.torusElement y))).unique
      ((hd.mul_const (toMatrix G (hF.torusElement y))).congr_of_eventuallyEq (.of_forall h1))
  exact hF.exists_torusLie_eq_of_fixed A fun y => (h0 _).2 (h1 y)

omit [DecidableEq ι] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- **The pairs of tuples that a regular element fixes** are the directions of the torus. -/
theorem mem_range_torusDirections_of_fixed {κ : Type}
    {v : (κ → AdjointSpace G) × (κ → AdjointSpace G)} (hv : hF.torusInclusion t • v = v) :
    v ∈ Set.range (hF.torusDirections κ) := by
  choose x hx using fun i => hF.exists_torusLie_eq ht (congrFun (congrArg Prod.fst hv) i)
  choose y hy using fun i => hF.exists_torusLie_eq ht (congrFun (congrArg Prod.snd hv) i)
  exact ⟨WithTrivialAction.mk (fun p => x p.1 p.2, fun p => y p.1 p.2),
    Prod.ext (funext fun i => (hx i).symm) (funext fun i => (hy i).symm)⟩

end IsCompactFrame

end LieStrata
