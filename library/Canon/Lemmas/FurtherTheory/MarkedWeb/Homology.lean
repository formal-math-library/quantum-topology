import Canon.Lemmas.FoamCategories.ColouredKR.HomogeneousPart
import Mathlib.Algebra.DirectSum.Module

/-!
# The bigrading of the homology of a web

The projections of the factorization of a web to its elements of a parity and a degree commute
with the differential and keep the multiples of the boundary variables, so they act on the
homology, and the homology is the direct sum of its elements of the single parities and degrees.

## Main results

* `FurtherTheory.MarkedWeb.isInternal_piece`: the decomposition of the factorization.
* `FurtherTheory.MarkedWeb.nonempty_directSum_equiv`: that of the homology.
-/

open MvPolynomial FoamCat FoamCat.MarkedWeb

namespace FurtherTheory.MarkedWeb

variable {B : Type} {col : B → ℕ} (W : FoamCat.MarkedWeb B col) (k : Type) [CommRing k] (N : ℕ)

/-- Submodules are independent if for each of them a linear map fixes it and kills the others. -/
theorem iSupIndep_of_projections {ι R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {P : ι → Submodule R M} (π : ι → M →ₗ[R] M) (h₁ : ∀ i, ∀ x ∈ P i, π i x = x)
    (h₀ : ∀ i j, i ≠ j → ∀ x ∈ P j, π i x = 0) : iSupIndep P := by
  refine fun i => Submodule.disjoint_def.2 fun x hx hx' => ?_
  rw [← h₁ i x hx]
  exact (iSup₂_le fun j hj y hy => LinearMap.mem_ker.2 (h₀ i j hj.symm y hy) :
    (⨆ (j) (_ : j ≠ i), P j) ≤ LinearMap.ker (π i)) hx'

/-- The pieces of the factorization of a web add up to it. -/
theorem iSup_piece : ⨆ p : ZMod 2 × ℤ, W.piece k N p.1 p.2 = ⊤ := by
  refine (Submodule.eq_top_iff').2 fun x => ?_
  induction x using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem hx hy
  | single S p =>
    induction p using MvPolynomial.induction_on' with
    | monomial μ c =>
      exact Submodule.mem_iSup_of_mem
        ((S.card : ZMod 2), W.genDegree N S + Finsupp.weight varDegree μ) (single_mem_piece rfl
          (isWeightedHomogeneous_monomial _ _ _ (add_sub_cancel_left _ _).symm))
    | add p q hp hq => rw [Finsupp.single_add]; exact add_mem hp hq

/-- **The factorization of a web is the direct sum of its pieces.** -/
theorem isInternal_piece : DirectSum.IsInternal fun p : ZMod 2 × ℤ => W.piece k N p.1 p.2 := by
  classical
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_of_projections (fun p => W.pieceProjection k N p.1 p.2)
      (fun p x hx => ?_) fun p q hpq x hx => ?_) (iSup_piece W k N)
  · rw [pieceProjection_of_mem hx, if_pos ⟨rfl, rfl⟩]
  · rw [pieceProjection_of_mem hx, if_neg fun h => hpq (Prod.ext h.1 h.2)]

variable {W k N}

/-- The module of a closed web has no multiples of boundary variables. -/
theorem boundaryMultiples_eq_bot [IsEmpty B] : W.boundaryMultiples k = ⊥ := by
  have : IsEmpty W.BoundaryVar := ⟨fun v => isEmptyElim v.1⟩
  have h : idealOfVars W.BoundaryVar k = ⊥ := by
    rw [idealOfVars, Set.range_eq_empty, Ideal.span_empty]
  rw [boundaryMultiples, h, Ideal.map_bot, Submodule.bot_smul]
  rfl

/-- Projections keep the multiples of the boundary variables. -/
theorem pieceProjection_mem_boundaryMultiples (ε : ZMod 2) (j : ℤ) {x : W.Space k}
    (hx : x ∈ W.boundaryMultiples k) :
    W.pieceProjection k N ε j x ∈ W.boundaryMultiples k := by
  rw [boundaryMultiples, idealOfVars, Ideal.map_span, Submodule.restrictScalars_mem] at hx ⊢
  refine Submodule.smul_induction_on hx (fun p hp y _ => ?_) fun y z hy hz => by
    rw [map_add]; exact add_mem hy hz
  induction hp using Submodule.span_induction generalizing y with
  | mem p hp =>
    obtain ⟨_, ⟨v, rfl⟩, rfl⟩ := hp
    have hv : IsWeightedHomogeneous varDegree (W.boundaryInclusion k (X v)) (varDegree v) := by
      rw [boundaryInclusion, rename_X]
      exact isWeightedHomogeneous_X k varDegree (⟨Sum.inl v.1, v.2⟩ : W.Var)
    have h := pieceProjection_map (isHomogeneous_smul (N := N) hv) ε (j - varDegree v) y
    rw [add_zero, sub_add_cancel] at h
    refine (congrArg (· ∈ _) h).mpr (Submodule.smul_mem_smul (Ideal.subset_span ?_) trivial)
    exact ⟨_, ⟨v, rfl⟩, rfl⟩
  | zero => rw [zero_smul, map_zero]; exact zero_mem _
  | add p q _ _ hp hq => rw [add_smul, map_add]; exact add_mem (hp y trivial) (hq y trivial)
  | smul a p _ hp => rw [smul_assoc, ← smul_comm]; exact hp (a • y) trivial

/-- Projections keep the cycles. -/
theorem pieceProjection_mem_cycles (ε : ZMod 2) (j : ℤ) {x : W.Space k} (hx : x ∈ W.cycles k N) :
    W.pieceProjection k N ε j x ∈ W.cycles k N := by
  rw [cycles, Submodule.mem_comap, ← pieceProjection_map (W.isHomogeneous_differential k N)]
  exact pieceProjection_mem_boundaryMultiples _ _ hx

/-- Projections keep the boundaries. -/
theorem pieceProjection_mem_boundaries (ε : ZMod 2) (j : ℤ) {x : W.Space k}
    (hx : x ∈ W.boundaries k N) : W.pieceProjection k N ε j x ∈ W.boundaries k N := by
  obtain ⟨_, ⟨y, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
  have h := pieceProjection_map (W.isHomogeneous_differential k N) (ε - 1) (j - (N + 1)) y
  rw [sub_add_cancel, sub_add_cancel] at h
  rw [map_add, h]
  exact Submodule.mem_sup.2 ⟨_, ⟨_, rfl⟩, _, pieceProjection_mem_boundaryMultiples ε j hz, rfl⟩

variable (W k N)

/-- The classes of the cycles of a parity and a degree. -/
noncomputable def classes (p : ZMod 2 × ℤ) : Submodule k (W.Space k ⧸ W.boundaries k N) :=
  (W.piece k N p.1 p.2 ⊓ W.cycles k N).map (W.boundaries k N).mkQ

/-- The classes of the single parities and degrees are independent. -/
theorem iSupIndep_classes : iSupIndep (classes W k N) := by
  refine iSupIndep_of_projections (fun p => (W.boundaries k N).mapQ (W.boundaries k N)
    (W.pieceProjection k N p.1 p.2) fun x hx => pieceProjection_mem_boundaries _ _ hx)
      (fun p _ hx => ?_) fun p q hpq _ hx => ?_
  · obtain ⟨x, hx, rfl⟩ := hx
    rw [Submodule.mkQ_apply, Submodule.mapQ_apply, pieceProjection_of_mem hx.1, if_pos ⟨rfl, rfl⟩]
  · obtain ⟨x, hx, rfl⟩ := hx
    rw [Submodule.mkQ_apply, Submodule.mapQ_apply, pieceProjection_of_mem hx.1,
      if_neg fun h => hpq (Prod.ext h.1 h.2), Submodule.Quotient.mk_zero]

/-- The classes of the single parities and degrees add up to those of all cycles. -/
theorem iSup_classes :
    ⨆ p, classes W k N p = (W.cycles k N).map (W.boundaries k N).mkQ := by
  classical
  refine le_antisymm (iSup_le fun p => Submodule.map_mono inf_le_right) ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ x).1
    (iSup_piece W k N ▸ Submodule.mem_top : x ∈ ⨆ p : ZMod 2 × ℤ, W.piece k N p.1 p.2)
  rw [Finsupp.sum, map_sum]
  refine sum_mem fun p _ => Submodule.mem_iSup_of_mem p ⟨f p, ⟨hf p, ?_⟩, rfl⟩
  have h := pieceProjection_mem_cycles p.1 p.2 hx
  rw [Finsupp.sum, map_sum, Finset.sum_eq_single p (fun q _ hq => ?_) fun hp => ?_,
    pieceProjection_of_mem (hf p), if_pos ⟨rfl, rfl⟩] at h
  · exact h
  · rw [pieceProjection_of_mem (hf q), if_neg fun e => hq (Prod.ext e.1 e.2).symm]
  · rw [Finsupp.notMem_support_iff.1 hp, map_zero]

/-- **The homology of a web is the direct sum of its pieces.** -/
theorem nonempty_directSum_equiv :
    Nonempty ((DirectSum (ZMod 2 × ℤ) fun p => (W.piece k N).homology p.1 p.2) ≃ₗ[k]
      ↥((W.cycles k N).map (W.boundaries k N).mkQ)) := by
  classical
  have hinj : Function.Injective (DirectSum.coeLinearMap (classes W k N)) :=
    (iSupIndep_classes W k N).dfinsupp_lsum_injective
  exact ⟨(LinearEquiv.ofInjective _ hinj).trans (LinearEquiv.ofEq _ _
    (DirectSum.range_coeLinearMap.trans (iSup_classes W k N)))⟩

end FurtherTheory.MarkedWeb
