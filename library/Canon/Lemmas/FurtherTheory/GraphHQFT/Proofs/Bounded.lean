/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.Components.Split
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Related.Regroup.Weights
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Span.Coherence

/-!
# Fillings without closed components span

The closed components of a filling split off, and in a surgery theory they only multiply its
vector by a number.  So the vectors of the fillings without closed components span.

## Main results

* `FurtherTheory.GraphHQFT.exists_split_closed`: the closed components split off.
* `FurtherTheory.GraphHQFT.span_bounded_eq_top`: the vectors of the other fillings span.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT
open FieldTheoryResults.SurgeryHQFT FieldTheoryResults.HQFTUnique ShortProofs.SurgeryHQFT AlgebraicTopology
open scoped TensorProduct Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- **The closed components of a filling split off.** -/
theorem exists_split_closed (P : Filling S φ) :
    ∃ (P₁ P₂ : Filling S φ) (D₀ : XCobordism.DisjointUnion P₁.bare P₂.bare P.bare)
      (D₁ : XManifold.DisjointUnion P₁.surface P₂.surface P.surface)
      (F : P₁.GraphImage P D₀.i) (F' : P₂.GraphImage P D₀.j),
      (∀ m, D₁.i m = D₀.base₁.i m) ∧ (∀ m, D₁.j m = D₀.base₁.j m) ∧
      IsCompl (range F.index) (range F'.index) ∧ IsEmpty P₂.surface.M ∧
      ∀ w : P₁.bare.W, ¬ Disjoint (connectedComponent w) ((𝓡∂ (2 + 1)).boundary P₁.bare.W) := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (2 + 1)) P.bare.W
  let V : Set P.bare.W := {w | ¬ Disjoint (connectedComponent w) ((𝓡∂ (2 + 1)).boundary P.bare.W)}
  have hV : ∀ w w' : P.bare.W, w' ∈ connectedComponent w → (w' ∈ V ↔ w ∈ V) := fun w w' h => by
    simp only [V, mem_ofPred, connectedComponent_eq h]
  have hopen : IsOpen V := isOpen_iff_mem_nhds.2 fun w hw =>
    Filter.mem_of_superset (isOpen_connectedComponent.mem_nhds mem_connectedComponent)
      fun w' h => (hV w w' h).2 hw
  have hclosed : IsClosed V := ⟨isOpen_iff_mem_nhds.2 fun w hw =>
    Filter.mem_of_superset (isOpen_connectedComponent.mem_nhds mem_connectedComponent)
      fun w' h h' => hw ((hV w w' h).1 h')⟩
  have hb : ∀ m, P.bare.incl₁ m ∈ V := fun m h =>
    disjoint_left.1 h mem_connectedComponent (P.bare.range_union ▸ .inr (mem_range_self m))
  obtain ⟨P₁, P₂, D₀, D₁, F, F', hi, hj, hc, hr⟩ := exists_filling_split P ⟨V, hopen⟩ hclosed
  have hr' : range D₀.j = Vᶜ := by rw [← D₀.isCompl_range.compl_eq, hr]; rfl
  have h₂ : IsEmpty P₂.surface.M := ⟨fun m =>
    (hr'.subset ⟨P₂.bare.incl₁ m, rfl⟩) (D₀.incl₁_j m ▸ hb _)⟩
  refine ⟨P₁, P₂, D₀, D₁, F, F', hi, hj, hc, h₂, fun w hw => ?_⟩
  have hw' : D₀.i w ∈ V := hr.subset (mem_range_self w)
  obtain ⟨b, hb, hm⟩ := not_disjoint_iff.1 hw'
  rw [← P.bare.range_union] at hm
  obtain ⟨m, rfl⟩ := hm.resolve_left fun ⟨m, _⟩ => P.isEmpty₀.false m
  obtain ⟨m, rfl⟩ : m ∈ range D₁.i := by
    have := (Set.ext_iff.1 D₁.isCompl_range.sup_eq_top m).2 trivial
    exact this.resolve_right fun ⟨m, _⟩ => h₂.false m
  have hb : D₀.i (P₁.bare.incl₁ m) ∈ connectedComponent (D₀.i w) := by
    rw [D₀.incl₁_i m]
    exact hi m ▸ hb
  have hemb : Topology.IsOpenEmbedding D₀.i :=
    D₀.isLocalDiffeomorph_i.isLocalHomeomorph.isOpenEmbedding_of_injective D₀.injective_i
  refine disjoint_left.1 hw (ConnectedComponents.coe_eq_coe'.1 ?_)
    (P₁.bare.range_union.subset (.inr (mem_range_self m)))
  refine injective_connectedComponentsMap hemb (hr ▸ hclosed) ?_
  exact ConnectedComponents.coe_eq_coe'.2 hb

/-- The Lagrangian subspace of a disjoint union with an empty second piece. -/
theorem lagrangian_eq_of_isEmpty {M N L : ExtendedXSurface X x}
    (D : M.toXManifold.DisjointUnion N.toXManifold L.toXManifold) (hN : IsEmpty N.toXManifold.M)
    (e : M.Iso L) (he : ∀ m, e.toXHomeomorph.toDiffeomorph m = D.i m) :
    L.lagrangian = M.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1
        ⟨D.i, D.isLocalDiffeomorph_i.contMDiff.continuous⟩) ⊓
      N.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1
        ⟨D.j, D.isLocalDiffeomorph_j.contMDiff.continuous⟩) := by
  have : Subsingleton (singularCohomologyB ℝ N.toXManifold.M ℝ 1) :=
    subsingleton_singularCohomology_of_subsingleton ℝ N.toXManifold.M ℝ one_ne_zero
  have hi : (⟨D.i, D.isLocalDiffeomorph_i.contMDiff.continuous⟩ : C(M.toXManifold.M, _)) =
      ⟨e.toXHomeomorph.toDiffeomorph, e.toXHomeomorph.toDiffeomorph.continuous⟩ :=
    ContinuousMap.ext fun m => (he m).symm
  rw [hi, Subsingleton.elim N.lagrangian ⊤, Submodule.comap_top, inf_top_eq, ← e.map_lagrangian]
  exact (Submodule.comap_map_eq_of_injective
    (bijective_map_diffeomorph e.toXHomeomorph.toDiffeomorph).1 _).symm

variable {E : ExtendedHQFT X x k}

/-- A vector joined from one on the first piece and one on an empty second piece. -/
theorem eq_smul_act_of_tensorIso {M N L : ExtendedXSurface X x} (D : M.DisjointUnion N L)
    (hN : IsEmpty N.toXManifold.M) (e : M.Iso L)
    (he : ∀ m, e.toXHomeomorph.toDiffeomorph m = D.toDisjointUnion.i m) {a : E.space M}
    {b : E.space N} {c : E.space L} (h : E.tensorIso D c = a ⊗ₜ b) :
    c = E.unitIso N hN b • E.act e a := by
  refine (E.tensorIso D).injective ?_
  rw [h, map_smul, tensorIso_act_of_isEmpty E D hN e he, ← TensorProduct.tmul_smul, ← map_smul,
    smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]

/-- **The vectors of the fillings without closed components span.** -/
theorem span_bounded_eq_top (v : ∀ P : ExtendedFilling S φ, E.space P.surface)
    (hspan : ∀ M : ExtendedXSurface X x, Submodule.span k
      {y | ∃ (P : ExtendedFilling S φ) (e : P.surface.Iso M), y = E.act e (v P)} = ⊤)
    (hunion : ∀ (P P' Q : ExtendedFilling S φ)
      (D₀ : XCobordism.DisjointUnion P.toFilling.bare P'.toFilling.bare Q.toFilling.bare)
      (D₁ : P.surface.DisjointUnion P'.surface Q.surface)
      (F : P.toFilling.GraphImage Q.toFilling D₀.i)
      (F' : P'.toFilling.GraphImage Q.toFilling D₀.j),
      (∀ m, D₁.toDisjointUnion.i m = D₀.base₁.i m) →
      (∀ m, D₁.toDisjointUnion.j m = D₀.base₁.j m) →
      IsCompl (range F.index) (range F'.index) →
      Q.weight = P.weight + P'.weight → E.tensorIso D₁ (v Q) = v P ⊗ₜ v P')
    (M : ExtendedXSurface X x) : Submodule.span k
      {y | ∃ (P : ExtendedFilling S φ) (e : P.surface.Iso M), (∀ w : P.toFilling.bare.W,
        ¬ Disjoint (connectedComponent w) ((𝓡∂ (2 + 1)).boundary P.toFilling.bare.W)) ∧
          y = E.act e (v P)} = ⊤ := by
  refine top_le_iff.1 ((hspan M).ge.trans (Submodule.span_le.2 ?_))
  rintro _ ⟨P, e, rfl⟩
  obtain ⟨P₁, P₂, D₀, D₁, F, F', hi, hj, hc, h₂, hb⟩ := exists_split_closed P.toFilling
  obtain ⟨e₁, he₁⟩ := exists_xHomeomorph_of_union_isEmpty D₁ h₂
  obtain ⟨L, hL, e', he'⟩ := exists_extendedFilling_over P₁ P.surface e₁ P.weight
  obtain ⟨L₂, hL₂⟩ := (toClosedSurface P₂.surface).exists_isLagrangianB
  let Q₁ : ExtendedFilling S φ := ⟨P₁, L, hL, P.weight⟩
  let Q₂ : ExtendedFilling S φ := ⟨P₂, L₂, hL₂, 0⟩
  have he₁ : ∀ m, e'.toXHomeomorph.toDiffeomorph m = D₁.i m := he' ▸ he₁
  let D : Q₁.surface.DisjointUnion Q₂.surface P.surface :=
    ⟨D₁, lagrangian_eq_of_isEmpty (M := Q₁.surface) (N := Q₂.surface) (L := P.surface) D₁ h₂ e' he₁⟩
  have h := eq_smul_act_of_tensorIso D h₂ e' he₁
    (hunion Q₁ Q₂ P D₀ D F F' hi hj hc (add_zero P.weight).symm)
  rw [h, map_smul]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨Q₁, isoTrans e' e, hb, ?_⟩)
  rw [act_isoTrans]
  rfl

end FurtherTheory.GraphHQFT
