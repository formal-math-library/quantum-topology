/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cut.Rim
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Exterior.Regular
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Matrix.Corner
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Matrix.GraphWeight

/-!
# The region of a coloured cut graph is regular

The triangles on the sheets of a coloured cut graph and those of a pattern on the boundary of the
manifold less the ends of the graph make the exterior of the graph a regular region.

## Main results

* `FurtherTheorems.GraphHQFT.ColouredCutGraph.isRegular_region`
-/

open Set Function CategoryTheory TensorCat TensorCat.Grading CategoryTheory.Semisimple
open CenterInduction
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

namespace CutGraph

variable {W : HQFT.Cobordism.{0} 2} (Γ : CutGraph W)

theorem support_subset_body : Γ.support ⊆ Γ.body := by
  have hz : ({0} : Set ℝ) ⊆ Icc (-1) 1 := singleton_subset_iff.2 (by norm_num)
  refine union_subset_union (iUnion_mono fun c => image_mono ?_)
    (iUnion₂_mono fun a e => image_mono ?_)
  · exact prod_mono subset_rfl (prod_mono subset_rfl hz)
  · exact prod_mono (singleton_subset_iff.2 (by norm_num)) (prod_mono subset_rfl hz)

/-- On the boundary of the manifold the graph is inner to its body. -/
theorem mem_interior_body_of_mem_support {q : W.W} (hq : q ∈ Γ.support)
    (hb : q ∈ (𝓡∂ (2 + 1)).boundary W.W) : q ∈ interior Γ.body := by
  rcases hq with h | h
  · obtain ⟨c, p, ⟨h₁, h₂, h₃ : p.2.2 = 0⟩, rfl⟩ := mem_iUnion.1 h
    exact absurd hb (Γ.coupon_notMem_boundary c ⟨h₁, h₂, by rw [h₃]; norm_num⟩)
  · obtain ⟨a, e, p, ⟨h₁ : p.1 = 1 / 2, h₂, h₃ : p.2.2 = 0⟩, rfl⟩ := mem_iUnion₂.1 h
    have hp : p ∈ FieldTheoryResults.SurgeryHQFT.box := ⟨by rw [h₁]; norm_num, h₂, by rw [h₃]; norm_num⟩
    obtain ⟨D⟩ := nonempty_thickChart (Γ.isThick_arc a e)
    obtain ⟨i, ⟨ha, rfl⟩, hi⟩ := (D.mem_boundary p ⟨D.box_subset hp, box_subset_within _ hp⟩).1 hb
    refine (Γ.mem_interior_body_iff hb).2 ⟨(⟨a, ha⟩, i), (p.1, p.2.2), ?_, ?_⟩
    · rw [h₁, h₃]
      norm_num
    · rw [tile, ← hi]

end CutGraph

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  {S : BraidedGCrossed k G B} {φ : FundamentalGroup.Concat X x ≃* G}

namespace ColouredCutGraph

variable (P : ColouredCutGraph S φ)

/-- **The region of a coloured cut graph is regular.** -/
theorem isRegular_region {Y T : Type} [TopologicalSpace Y] [Finite T] {place : C(Y, P.space.W)}
    (hplace : Injective place) (hrange : range place = (𝓡∂ (2 + 1)).boundary P.space.W)
    {τ : P.graph.End → ℝ × ℝ → Y}
    (hτ : ∀ i, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, place (τ i p) = P.graph.tile i.1 i.2 p)
    {tri : T → C(stdSimplex ℝ (Fin 3), Y)} {positive : T → Bool}
    {mate : T × Fin 3 → Option (T × Fin 3)} {side : P.graph.End × Bool → T × Fin 3}
    (H : IsTilePattern τ (fun i => i.2) tri positive mate side) (η : ∀ q, Path (P.map q) x) :
    (P.region (fun t => place.comp (tri t)) η).IsRegular := by
  have hrim := P.graph.iUnion_range_outerFace hplace hrange hτ H.iUnion_range
  have : Finite (P.region (fun t => place.comp (tri t)) η).Index :=
    inferInstanceAs (Finite (P.graph.Cell ⊕ T))
  refine CutGraph.isRegular P.graph rfl hrim ?_ P.graph.support_subset_body ?_
  · obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (P.graph.Cell ⊕ T)
    refine ⟨n, e.symm, P.graph.exists_isClosedPattern hplace hrange hτ H Subtype.val_injective
      (fun _ _ => rfl) ?_ e.symm⟩
    rintro ⟨p, hp⟩
    obtain ⟨i, q, h⟩ := mem_iUnion.1 hp
    exact ⟨i, q, Subtype.ext h⟩
  · rintro (i | t) l
    · exact fun h => P.graph.corner_mem _ (P.graph.cellFace_vertex i l ▸ h)
    · intro h
      have hv := hrim.subset (mem_iUnion.2 ⟨.inr t, mem_range_self (stdSimplex.vertex l)⟩)
      exact hv.1 (P.graph.mem_interior_body_of_mem_support h (hrange ▸ mem_range_self _))

end ColouredCutGraph

end FurtherTheorems.GraphHQFT

end
