/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Related.Regroup.Weights
import Canon.Lemmas.FurtherTheory.GraphHQFT.Proofs.MovedImage

/-!
# The surgery theory does not depend on the tracks

In a surgery theory a filling with a coloured graph has the same vector when its colouring is read
along other tracks.

## Main results

* `FurtherTheory.GraphHQFT.Moved.vector_eq`: the vectors are equal.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT
open FieldTheoryResults FieldTheoryResults.SurgeryHQFT ShortProofs.SurgeryHQFT AlgebraicTopology
open scoped TensorProduct Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- Lagrangian subspaces are restricted along X-homeomorphisms to Lagrangian subspaces. -/
theorem isLagrangianB_map_xHomeomorph {M N : XManifold.{0} X x 2} (e : M.XHomeomorph N)
    {L : Submodule ℝ (singularCohomologyB ℝ N.M ℝ 1)} (hL : (toClosedSurface N).IsLagrangianB L) :
    (toClosedSurface M).IsLagrangianB (L.map (singularCohomologyB.map ℝ ℝ 1
      ⟨e.toDiffeomorph, e.toDiffeomorph.continuous⟩)) := by
  have h := bijective_map_diffeomorph e.toDiffeomorph
  have hc : ∀ c, singularCohomologyB.map ℝ ℝ 1
      ⟨e.symm.toDiffeomorph, e.symm.toDiffeomorph.continuous⟩ (singularCohomologyB.map ℝ ℝ 1
        ⟨e.toDiffeomorph, e.toDiffeomorph.continuous⟩ c) = c := fun c => by
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
    refine Eq.trans ?_ (LinearMap.congr_fun (singularCohomologyB.map_id (R := ℝ) ..) c)
    exact congrArg (fun f => singularCohomologyB.map ℝ ℝ 1 f c)
      (ContinuousMap.ext e.toDiffeomorph.apply_symm_apply)
  have heq : L.map (singularCohomologyB.map ℝ ℝ 1 ⟨e.toDiffeomorph, e.toDiffeomorph.continuous⟩) =
      L.comap (singularCohomologyB.map ℝ ℝ 1
        ⟨e.symm.toDiffeomorph, e.symm.toDiffeomorph.continuous⟩) := by
    refine SetLike.ext fun d => ?_
    obtain ⟨c, rfl⟩ := h.2 d
    rw [Submodule.mem_comap, hc]
    exact ⟨fun ⟨c', hc', e'⟩ => h.1 e' ▸ hc', fun hc' => ⟨c, hc', rfl⟩⟩
  exact heq ▸ isLagrangianB_comap_xHomeomorph e.symm hL

variable [RightRigidCategory C] [PivotalCategoryB C] {D : k} {H : HQFT.{0} X x 2 k}

/-- **A surgery theory does not depend on the tracks** of the coloured graphs: a filling has the
same vector when its colouring is read along other tracks. -/
theorem Moved.vector_eq (hX : IsEilenbergMacLaneOneB G X) (hS : S.IsGModular)
    (hD : D ≠ 0)
    (hΔ : ∀ (N : ℕ) (I : Fin N → C) (hI : S.grading.IsRepresentativeSimples k 1 I),
      neutralGaussSum S I hI.mem false = D)
    (v : ∀ P : Filling S φ, H.space P.surface)
    (hspan : ∀ M : XManifold.{0} X x 2, Submodule.span k
      {y | ∃ (P : Filling S φ) (e : P.surface.XHomeomorph M), y = H.act e (v P)} = ⊤)
    (hpush : ∀ (P : Filling S φ) (W : XCobordism.{0} X x 2) (Q : Filling S φ)
      (f : P.surface.XHomeomorph W.xBase₀)
      (g : XCobordism.Gluing P.bare (W.map (ContinuousMap.const X PUnit.unit) rfl) Q.bare
        (P.attachIso W f))
      (e : W.xBase₁.XHomeomorph Q.surface) (F : P.GraphImage Q g.j₀),
      (∀ m, e.toDiffeomorph m = g.base₁.toDiffeomorph m) → Function.Bijective F.index →
      (∀ w h, Q.map ⟨g.j₁ w, h⟩ = W.charMap w) → v Q = H.act e (H.τ W (H.act f (v P))))
    (hunion : ∀ (P P' Q : Filling S φ) (D₀ : XCobordism.DisjointUnion P.bare P'.bare Q.bare)
      (D₁ : XManifold.DisjointUnion P.surface P'.surface Q.surface)
      (F : P.GraphImage Q D₀.i) (F' : P'.GraphImage Q D₀.j),
      (∀ m, D₁.i m = D₀.base₁.i m) → (∀ m, D₁.j m = D₀.base₁.j m) →
      IsCompl (Set.range F.index) (Set.range F'.index) → H.tensorIso D₁ (v Q) = v P ⊗ₜ v P')
    (hclosed : ∀ (P : Filling S φ) (h : IsEmpty P.surface.M), ConnectedSpace P.bare.W →
      Nonempty (SurgeryHQFT.SurgeryPresentation P) ∧
      ∀ (Q : SurgeryHQFT.SurgeryPresentation P) (N : G → ℕ) (R : ∀ a, Fin (N a) → C)
        (hR : ∀ a, S.grading.IsRepresentativeSimples k a (R a)),
        H.unitIso P.surface h (v P) = Q.value D N R fun a => (hR a).mem)
    (P : Filling S φ) {u : SurgeryHQFT.Colouring S φ P.graph P.map} (hu : Moved P.colouring u) :
    v (withColouring P u) = v P := by
  have := hX.1
  obtain ⟨L, hL⟩ := (toClosedSurface P.surface).exists_isLagrangianB
  refine isTwinRelation_moved.vector_eq (E := ExtendedHQFT.ofHQFT H) (D := D) hX hS
    (fun P => v P.toFilling) (fun M => ?_) ?_ ?_ ?_ (fun P h hc => (hclosed P h hc).1)
    ⟨P, L, hL, 0⟩ u hu
  · refine le_antisymm le_top ((hspan M.toXManifold).ge.trans (Submodule.span_mono ?_))
    rintro _ ⟨P, e, rfl⟩
    exact ⟨⟨P, _, isLagrangianB_map_xHomeomorph e M.isLagrangian, 0⟩, ⟨e, rfl⟩, rfl⟩
  · intro P W Q f g e F he hF hm _
    exact hpush P.toFilling W.toXCobordism Q.toFilling f.toXHomeomorph g e.toXHomeomorph F he hF hm
  · intro P P' Q D₀ D₁ F F' hi hj hc _
    exact hunion P.toFilling P'.toFilling Q.toFilling D₀ D₁.toDisjointUnion F F' hi hj hc
  · intro P h hc Q N R hR
    refine ((hclosed P.toFilling h hc).2 Q N R hR).trans ?_
    rw [ExtendedFilling.presentedValue, hΔ (N 1) (R 1) (hR 1),
      div_self hD, one_zpow, one_mul]

end FurtherTheory.GraphHQFT

end
