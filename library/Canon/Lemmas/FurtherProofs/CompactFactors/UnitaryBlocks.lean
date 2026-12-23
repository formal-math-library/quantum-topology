/-
Unitary representations in irreducible blocks.
-/
import Canon.Lemmas.RingTheory.SimpleModuleBaseChange
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.RepresentationTheory.AlgebraRepresentation.Basic

/-!
# Unitary representations in blocks

A unitary matrix representation of a group is a sum of irreducible ones after a unitary change of
basis.  By Burnside's theorem the coefficients of each irreducible block are linearly independent.

## Main results

* `FurtherProofs.CompactFactors.exists_orthonormal_blocks`: the basis for a selfadjoint algebra.
* `FurtherProofs.CompactFactors.exists_unitaryBlocks`: the blocks of a unitary representation.
-/

open scoped InnerProductSpace
open Module

noncomputable section

namespace FurtherProofs.CompactFactors

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {A : Subalgebra ℂ (Module.End ℂ V)}

/-- Burnside's theorem: operators on an irreducible subspace come from the algebra. -/
theorem exists_mem_forall_apply_eq {U : Submodule A V} (hU : IsAtom U)
    (f : U.restrictScalars ℂ →ₗ[ℂ] U.restrictScalars ℂ) :
    ∃ a ∈ A, ∀ x (hx : x ∈ U), a x = f ⟨x, hx⟩ := by
  have : IsSimpleModule A U := isSimpleModule_iff_isAtom.2 hU
  have : FiniteDimensional ℂ U := inferInstanceAs (FiniteDimensional ℂ (U.restrictScalars ℂ))
  obtain ⟨a, ha⟩ := IsSimpleModule.exists_smul_eq_of_end_eq_smul (k := ℂ) (A := A) (M := U)
    (fun φ ↦ by
      obtain ⟨c, rfl⟩ :=
        (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed (A := A) (V := U) ℂ).2 φ
      exact ⟨c, fun m ↦ rfl⟩) f
  exact ⟨a, a.2, fun x hx ↦ congrArg Subtype.val (ha ⟨x, hx⟩)⟩

/-- A subspace stable under a selfadjoint algebra has an orthonormal basis in blocks, on each of
which the algebra contains all matrices. -/
theorem exists_orthonormal_blocks (hA : ∀ a ∈ A, LinearMap.adjoint a ∈ A) (W : Submodule A V) :
    ∃ (ι : Type) (_ : Fintype ι) (v : ι → V) (block : ι → ℕ), Orthonormal ℂ v ∧
      Submodule.span ℂ (Set.range v) = W.restrictScalars ℂ ∧
      (∀ a ∈ A, ∀ i j, block i ≠ block j → ⟪v i, a (v j)⟫_ℂ = 0) ∧
      ∀ i j, block i = block j → ∃ a ∈ A, a (v j) = v i ∧
        ∀ l, block l = block j → l ≠ j → a (v l) = 0 := by
  induction hd : finrank ℂ (W.restrictScalars ℂ) using Nat.strong_induction_on generalizing W with
  | _ d ih =>
    have : IsArtinian A V := isArtinian_of_tower ℂ inferInstance
    obtain rfl | ⟨U, hU, hUW⟩ := IsAtomic.eq_bot_or_exists_atom_le W
    · exact ⟨Empty, inferInstance, Empty.elim, Empty.elim, by simp [Orthonormal], by simp,
        fun _ _ i ↦ i.elim, fun i ↦ i.elim⟩
    let U' : Submodule ℂ V := U.restrictScalars ℂ
    have hU' : U' ≤ W.restrictScalars ℂ := hUW
    let W' : Submodule A V :=
      { U'ᗮ ⊓ W.restrictScalars ℂ with
        smul_mem' := fun a x hx ↦ ⟨fun u hu ↦
          (LinearMap.adjoint_inner_left a.1 x u).symm.trans
            (hx.1 _ (U.smul_mem ⟨_, hA a a.2⟩ hu)), W.smul_mem a hx.2⟩ }
    have hW' : finrank ℂ U' + finrank ℂ (W'.restrictScalars ℂ) = finrank ℂ (W.restrictScalars ℂ) :=
      Submodule.finrank_add_inf_finrank_orthogonal hU'
    have hU₀ : 0 < finrank ℂ U' := by
      refine Nat.pos_of_ne_zero fun h ↦ hU.1 (eq_bot_iff.2 fun x hx ↦ ?_)
      exact (Submodule.finrank_eq_zero.1 h).le (show x ∈ U' from hx)
    obtain ⟨ι, _, v, block, h₁, h₂, h₃, h₄⟩ := ih _ (by omega) W' rfl
    have hv (i : ι) : v i ∈ W'.restrictScalars ℂ := h₂.le (Submodule.subset_span ⟨i, rfl⟩)
    let e := stdOrthonormalBasis ℂ U'
    refine ⟨Fin (finrank ℂ U') ⊕ ι, inferInstance, Sum.elim (fun i ↦ e i) v,
      Sum.elim (fun _ ↦ 0) fun i ↦ block i + 1, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · rintro (i | i)
        · exact e.orthonormal.1 i
        · exact h₁.1 i
      · rintro (i | i) (j | j) hij
        · exact e.orthonormal.2 fun h ↦ hij (congrArg _ h)
        · exact (hv j).1 _ (e i).2
        · exact inner_eq_zero_symm.1 ((hv i).1 _ (e j).2)
        · exact h₁.2 fun h ↦ hij (congrArg _ h)
    · have he : Submodule.span ℂ (Set.range fun i ↦ (e i : V)) = U' := by
        have h := congrArg (Submodule.map U'.subtype) e.toBasis.span_eq
        rwa [Submodule.map_span, ← Set.range_comp, Submodule.map_subtype_top, e.coe_toBasis] at h
      rw [Set.Sum.elim_range, Submodule.span_union, h₂, he]
      exact Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hU'
    · rintro a ha (i | i) (j | j) hij
      · exact (hij rfl).elim
      · exact (W'.smul_mem ⟨a, ha⟩ (hv j)).1 _ (e i).2
      · exact inner_eq_zero_symm.1 ((hv i).1 _ (U.smul_mem ⟨a, ha⟩ (e j).2))
      · exact h₃ a ha i j fun h ↦ hij (congrArg (· + 1) h)
    · rintro (i | i) (j | j) hij
      · obtain ⟨a, ha, h⟩ := exists_mem_forall_apply_eq hU
          (e.toBasis.constr ℂ fun l ↦ if l = j then e i else 0)
        have h' (l) : a (e l) = if l = j then (e i : V) else 0 := by
          rw [h _ (e l).2, Subtype.coe_eta, ← e.coe_toBasis, Basis.constr_basis]
          split <;> rfl
        refine ⟨a, ha, (h' j).trans (if_pos rfl), ?_⟩
        rintro (l | l) hl hlj
        · exact (h' l).trans (if_neg fun h ↦ hlj (congrArg _ h))
        · simp at hl
      · simp at hij
      · simp at hij
      · obtain ⟨a, ha, h, h'⟩ := h₄ i j (by simpa using hij)
        refine ⟨a, ha, h, ?_⟩
        rintro (l | l) hl hlj
        · simp at hl
        · exact h' l (by simpa using hl) fun h ↦ hlj (congrArg _ h)

/-- **A unitary representation is irreducible in blocks** after a unitary change of basis: the
coefficients of each block are linearly independent. -/
theorem exists_unitaryBlocks {G : Type*} [Group G] {n : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin n) ℂ) :
    ∃ (u : Matrix.unitaryGroup (Fin n) ℂ) (block : Fin n → ℕ),
      (∀ g i j, block i ≠ block j → (u * ρ g * u⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).1 i j = 0) ∧
      ∀ b, LinearIndependent ℂ fun (p : {i // block i = b} × {i // block i = b}) (g : G) ↦
        (u * ρ g * u⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).1 p.1 p.2 := by
  let V := EuclideanSpace ℂ (Fin n)
  let F : G →* Module.End ℂ V :=
    (Matrix.toLpLinAlgEquiv 2 : Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ] Module.End ℂ V).toMonoidHom.comp
      ((Matrix.unitaryGroup (Fin n) ℂ).subtype.comp ρ)
  let A := Algebra.adjoin ℂ (MonoidHom.mrange F : Set (Module.End ℂ V))
  have hF (g : G) : LinearMap.adjoint (F g) = F g⁻¹ := by
    refine (Matrix.toEuclideanLin_conjTranspose_eq_adjoint (ρ g).1).symm.trans ?_
    rw [show (ρ g).1.conjTranspose = (ρ g⁻¹).1 by rw [map_inv]; rfl]
    rfl
  have hA (a) (ha : a ∈ A) : LinearMap.adjoint a ∈ A := by
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨g, rfl⟩ := hx
      rw [hF]
      exact Algebra.subset_adjoin ⟨_, rfl⟩
    | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one, map_smulₛₗ, ← LinearMap.star_eq_adjoint, star_one]
      exact A.smul_mem A.one_mem _
    | add x y _ _ hx hy =>
      rw [map_add]
      exact add_mem hx hy
    | mul x y _ _ hx hy =>
      rw [Module.End.mul_eq_comp, LinearMap.adjoint_comp]
      exact mul_mem hy hx
  obtain ⟨ι, _, v, block, h₁, h₂, h₃, h₄⟩ := exists_orthonormal_blocks hA ⊤
  let b₀ : OrthonormalBasis ι ℂ V := .mk h₁ h₂.ge
  let e : ι ≃ Fin n := Fintype.equivFinOfCardEq (by
    rw [← Module.finrank_eq_card_basis b₀.toBasis, finrank_euclideanSpace_fin])
  let w := b₀.reindex e
  let P : Matrix.unitaryGroup (Fin n) ℂ := ⟨(EuclideanSpace.basisFun (Fin n) ℂ).toBasis.toMatrix w,
    (EuclideanSpace.basisFun (Fin n) ℂ).toMatrix_orthonormalBasis_mem_unitary w⟩
  have hP (g : G) (i j : Fin n) : (P⁻¹ * ρ g * P⁻¹⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).1 i j =
      ⟪v (e.symm i), F g (v (e.symm j))⟫_ℂ := by
    have hw (i) : w i = v (e.symm i) :=
      (b₀.reindex_apply e i).trans (congrFun (OrthonormalBasis.coe_mk h₁ h₂.ge) _)
    rw [inv_inv, EuclideanSpace.inner_eq_star_dotProduct, ← hw, ← hw, dotProduct_comm]
    show (P.1.conjTranspose * (ρ g).1 * P.1) i j = _
    rw [mul_assoc]
    rfl
  refine ⟨P⁻¹, block ∘ e.symm, fun g i j hij ↦ ?_, fun b ↦ ?_⟩
  · rw [hP]
    exact h₃ _ (Algebra.subset_adjoin ⟨g, rfl⟩) _ _ hij
  simp only [hP]
  refine Fintype.linearIndependent_iff.2 fun c hc p ↦ ?_
  have hT (x) (hx : x ∈ A) : ∑ p : {i // (block ∘ e.symm) i = b} × {i // (block ∘ e.symm) i = b},
      c p * ⟪v (e.symm p.1), x (v (e.symm p.2))⟫_ℂ = 0 := by
    replace hx : x ∈ Subalgebra.toSubmodule A := hx
    rw [Algebra.adjoin_eq_span, Submonoid.closure_eq] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, rfl⟩ := hx
      simpa using congrFun hc g
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [LinearMap.add_apply, inner_add_right, mul_add, Finset.sum_add_distrib, hx, hy,
        add_zero]
    | smul a x _ hx =>
      simp only [LinearMap.smul_apply, inner_smul_right, mul_left_comm _ a, ← Finset.mul_sum, hx,
        mul_zero]
  obtain ⟨a, ha, h, h'⟩ := h₄ (e.symm p.1) (e.symm p.2) (p.1.2.trans p.2.2.symm)
  have h₅ := hT a ha
  rw [Finset.sum_eq_single p] at h₅
  · simpa [h, h₁.1] using h₅
  · rintro q - hq
    by_cases hq₂ : q.2 = p.2
    · have hq₁ : e.symm q.1 ≠ e.symm p.1 := fun h ↦
        hq (Prod.ext (Subtype.ext (e.symm.injective h)) hq₂)
      rw [hq₂, h, h₁.2 hq₁, mul_zero]
    · rw [h' _ (q.2.2.trans p.2.2.symm) fun h ↦ hq₂ (Subtype.ext (e.symm.injective h)),
        inner_zero_right, mul_zero]
  · simp

end FurtherProofs.CompactFactors
