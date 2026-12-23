/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.CornerComparison
import Canon.Lemmas.KTheory.Banach.CornerUnits
import Canon.Lemmas.KTheory.Banach.SuspensionBijective
import Canon.Lemmas.KTheory.Sections.Fibre
import Canon.Lemmas.KTheory.Sections.FixedPoint

/-!
# A twisting near a fixed point is split on equivariant `K_0`

The fibre of a twisting at a fixed point is an algebra of compact operators with a projective
action.  The matrix units of one of its invariant corners extend to a neighbourhood, and the
equivariant map of the matrix algebra that they define is a bijection on the suspended
equivariant `K_0` of every nearby fixed point.

## Main results

* `KTheory.CompactOperatorBundle.exists_isCompactOperatorModel`: the fibre at a frame.
* `KTheory.CompactOperatorBundle.exists_local_matrixHom`: the map of the matrix algebra.
* `KTheory.CompactOperatorBundle.bijective_k0Map_point`: it is bijective at the nearby points.
-/

open Module Topology
open scoped ZeroAtInfty Matrix.Norms.Operator
open ZeroAtInftyContinuousMap (mapValues)

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {G X H P : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P]

/-- **Over one point the sections are the compact operators with the action of the extension of
a frame.** -/
theorem exists_isCompactOperatorModel (τ : CompactOperatorBundle G X H P) [Subsingleton X]
    (p : P) : ∃ χ : τ.FrameExtension p → ℂ, IsCompactOperatorModel τ.sectionsAction
      (τ.frameHom p) χ (τ.frameRep p) (τ.frameEval p) := by
  classical
  refine ⟨fun e => if h : τ.frameHom p e = 1 then
    Classical.choose (τ.exists_frameRep_eq_smul_one p h) else 1, ?_⟩
  exact
    { continuous_proj := τ.continuous_frameHom p
      surjective_proj := τ.surjective_frameHom p fun _ => Subsingleton.elim _ _
      continuous_rep := τ.continuous_frameRep_apply p
      isometry_rep := τ.norm_frameRep_apply p
      twisted_rep := fun e he => by
        rw [dif_pos he]
        exact Classical.choose_spec (τ.exists_frameRep_eq_smul_one p he)
      norm_map := τ.norm_frameEval p
      isCompactOperator := τ.isCompactOperator_frameEval p
      exists_eq := fun _ hT => τ.exists_frameEval_eq p hT
      conj := fun e f => by rw [τ.frameEval_sectionsAction p e f, ← τ.frameRep_inv] }

variable (τ : CompactOperatorBundle G X H P) [T2Space G] [T2Space X] [LocallyCompactSpace X]

/-- Near a fixed point there is an equivariant map of a matrix algebra into the sections whose
value at the unit has the rank of the matrices at a frame over each nearby point. -/
theorem exists_local_matrixHom {q : X} (hq : ∀ g : G, g • q = q) :
    ∃ (S : InvariantNhds G q) (n : ℕ) (β : AlgAction G (Matrix (Fin n) (Fin n) ℂ))
      (φ : Matrix (Fin n) (Fin n) ℂ →ₙₐ[ℂ] (τ.restrict S.subset).Sections),
      β.IsEquivariant (τ.restrict S.subset).sectionsAction φ ∧ n ≠ 0 ∧ Continuous φ ∧
      ∃ U ∈ 𝓝 q, U ⊆ (S.subset : Set X) ∧ ∀ x ∈ U, ∃ p : τ.frames S.subset,
        τ.proj p.1 = x ∧ finrank ℂ (φ 1 p : H →ₗ[ℂ] H).range = n := by
  have : Subsingleton (pointSet hq) := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
  obtain ⟨p₀, -⟩ := (τ.restrict (pointSet hq)).surjective_proj ⟨q, rfl⟩
  obtain ⟨χ, hM⟩ := (τ.restrict (pointSet hq)).exists_isCompactOperatorModel p₀
  have : CompactSpace ((τ.restrict (pointSet hq)).FrameExtension p₀) :=
    (τ.restrict (pointSet hq)).compactSpace_frameExtension p₀ fun _ => Subsingleton.elim _ _
  obtain ⟨V⟩ := hM.nonempty_nonzeroInvariant
  obtain ⟨e, hemul, hesym, hesum⟩ := hM.exists_corner_units V.1
  have hL := (τ.isLimitCone_fixedPoint hq).comap
    (q := (τ.restrict (pointSet hq)).frameHom p₀)
    ((τ.restrict (pointSet hq)).continuous_frameHom p₀)
  obtain ⟨S₀⟩ : Nonempty (InvariantNhds G q) := inferInstance
  have hρ : Continuous (contragredient V.1.matrixRep) :=
    continuous_contragredient (hM.isTwistedExtension_matrixRep V.1).continuous_rep
  obtain ⟨S, -, f, hfsym, hfmul, hfe⟩ := hL.exists_matrixUnits
    (τ.surjective_restrictMap (pointSet_subset hq S₀) (isClosed_pointSet hq) S₀.isClosed) hρ hesym
    hemul
  set φ := AlgAction.unitsHom f hfmul
  have hφ : (hM.matrixAlgAction V.1).IsEquivariant (τ.restrict S.subset).sectionsAction φ :=
    AlgAction.isEquivariant_unitsHom hfmul hM.continuous_proj hM.surjective_proj
      (fun e X => by rw [hM.matrixAlgAction_toFun, hM.matrixAction_proj]) hfsym
  have hφc : Continuous φ :=
    LinearMap.continuous_of_finiteDimensional
      (φ : Matrix (Fin V.1.dim) (Fin V.1.dim) ℂ →ₗ[ℂ] (τ.restrict S.subset).Sections)
  -- the frames over the neighbourhood at which the value at the unit has the rank of the corner
  set F : τ.frames S.subset → H →L[ℂ] H := fun p => φ 1 p
  have hF : Continuous F := (φ 1).isSection.1
  have hFi : ∀ p, IsIdempotentElem (F p) := fun p => by
    show φ 1 p * φ 1 p = φ 1 p
    rw [← Sections.mul_apply, ← map_mul, one_mul]
  set p₁ : τ.frames S.subset := ⟨p₀.1, pointSet_subset hq S p₀.2⟩
  have hF₁ : F p₁ = V.1.1.starProjection := by
    rw [← hesum, ← hfe, frameEval_apply]
    show φ 1 p₁ = (∑ a, τ.restrictMap (pointSet_subset hq S) (isClosed_pointSet hq) (f a a)) p₀
    rw [← map_sum, AlgAction.unitsHom_one, restrictMap_apply]
  have hrange : (F p₁ : H →ₗ[ℂ] H).range = V.1.1 := by
    rw [hF₁]
    exact Submodule.range_starProjection V.1.1
  have hev := eventually_finrank_range_eq hF hFi (p₀ := p₁) (by rw [hrange]; infer_instance)
  obtain ⟨U, hU, hUS⟩ := mem_nhds_subtype (S.subset : Set X) _ _ |>.1
    (((τ.restrict S.subset).isOpenQuotientMap_proj.isOpenMap).image_mem_nhds hev)
  have hp₁ : ((τ.restrict S.subset).proj p₁ : X) = q := p₀.2
  rw [hp₁] at hU
  refine ⟨S, V.1.dim, hM.matrixAlgAction V.1, φ, hφ,
    fun h0 => V.2 (Submodule.finrank_eq_zero.1 h0), hφc, U ∩ S.subset,
    Filter.inter_mem hU S.mem_nhds, Set.inter_subset_right, fun x hx => ?_⟩
  obtain ⟨p, hp, hpx⟩ := hUS (show (⟨x, hx.2⟩ : S.subset) ∈ Subtype.val ⁻¹' U from hx.1)
  exact ⟨p, congrArg Subtype.val hpx, hp.trans (by rw [hrange])⟩

omit [T2Space X] [LocallyCompactSpace X] in
/-- An equivariant map of a matrix algebra into the sections over a point with the rank of the
matrices at the unit is a bijection in every degree. -/
theorem bijective_k0Map_point (τ : CompactOperatorBundle G X H P) [Subsingleton X] {n : ℕ}
    (hn : n ≠ 0) {β : AlgAction G (Matrix (Fin n) (Fin n) ℂ)}
    {φ : Matrix (Fin n) (Fin n) ℂ →ₙₐ[ℂ] τ.Sections} (hφ : β.IsEquivariant τ.sectionsAction φ)
    (hφc : Continuous φ) (p : P) (hp : finrank ℂ (φ 1 p : H →ₗ[ℂ] H).range = n) (j : ℕ) :
    Function.Bijective (AlgAction.k0Map (mapValues (EuclideanSpace ℝ (Fin j)) φ hφc)
      (hφ.mapValues hφc)) := by
  obtain ⟨χ, hM⟩ := τ.exists_isCompactOperatorModel p
  have : CompactSpace (τ.FrameExtension p) :=
    τ.compactSpace_frameExtension p fun _ => Subsingleton.elim _ _
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero hn)
  exact AlgAction.bijective_k0Map_mapValues_euclidean hφ hφc
    (hM.k0Map_matrix_bijective hφ (by rw [Fintype.card_fin]; exact hp))
    β.k0_zeroAtInfty_real_eq_zero_of_finiteDimensional hM.k0_zeroAtInfty_real_eq_zero j

end KTheory.CompactOperatorBundle
