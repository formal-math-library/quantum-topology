/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Ears.Annuli
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Ears.Region
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.Insertion

/-!
# The squeezed triangles as an insertion

The squeezed triangles of a graph are those of the graph without the erased coupon, with three
annuli in place of one.

## Main definitions

* `FurtherTheorems.GraphHQFT.ColouredCutGraph.insertion`: the three annuli.
-/

open Function Set CategoryTheory MonoidalCategory TensorCat HQFT
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT.ColouredCutGraph

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  {S : BraidedGCrossed k G B} {φ : FundamentalGroup.Concat X x ≃* G} (P : ColouredCutGraph S φ)
  {D : Fin P.graph.coupons} (K : P.graph.Squeeze D) {e : Bool} (h : P.graph.IsErasable D e)
  {T : Type} {f : T → C(stdSimplex ℝ (Fin 3), P.space.W)} {g : C(↥h.erase.supportᶜ, X)}
  (η : ∀ q, Path (g q) x)

/-- **The squeezed triangles as an insertion** of three annuli in place of the changed one.  A sheet
`b` goes to the copy `!b` of the collar. -/
def insertion (hf : ∀ t q, f t q ∈ (𝓡∂ (2 + 1)).boundary P.space.W) :
    (P.erased h f η).Insertion (P.squeezedFace K f) :=
  have hi : ∀ {x : h.erase.Cell}, .inl x ∉ range (fun m => (.inl (h.changed m) : _ ⊕ T)) ↔
      x ∉ range h.changed := by simp
  have ht : ∀ t, P.squeezedFace K f (.inr t) = f t := fun t =>
    ContinuousMap.ext fun q => K.map_boundary 1 (hf t q)
  have hx : ∀ x ∉ range h.changed, P.squeezedFace K f (.inl (h.oldCell x)) = h.erase.cellFace x :=
    fun x hx => ContinuousMap.ext fun q => h.map_oldCell K (.inl hx)
  { copy := e
    annuli o b := h.annuli K o (!b)
    isSeries := (h.isSeries K).exchange
    index m := .inl (h.changed m)
    face_index m := (h.annuli_old K m).symm
    height_eq m q i q' hi' e' := by
      rcases i with ⟨c, b, j, m'⟩ | t
      · rcases CutGraph.cellFace_cases e' with ⟨hs, hb⟩ | ⟨-, hq⟩ | ⟨hq, -⟩
        · exact absurd hs.symm ((h.notMem_changed.1 (hi.1 hi')).resolve_left
            (by subst hb; cases e <;> simp))
        · exact .inr hq
        · exact .inl hq
      · obtain ⟨j, hj, -⟩ := h.erase.sheet_mem_boundary_iff.1 (e' ▸ hf t q')
        obtain rfl := (near_slot _ (hj.trans_lt (by norm_num))).1
        exact .inl (norm_stdFace_sub_eq_iff.1 hj)
    exists_old i hi' := by
      rcases i with x | t
      exacts [⟨_, hx x (hi.1 hi')⟩, ⟨_, ht t⟩]
    exists_new o b m ho := ⟨.inl (h.nearCell o (!b) m), (h.annuli_new K (by simpa using ho) m).symm⟩
    face_cases := by
      rintro (x | t)
      · rcases h.cell_cases x with ⟨y, hy, rfl⟩ | ⟨o, b, m, ho, rfl⟩
        · exact .inl ⟨.inl y, hi.2 hy, hx y hy⟩
        · refine .inr ⟨o, !b, m, by simpa [Bool.not_eq_eq_eq_not] using ho, ?_⟩
          rw [Bool.not_not]
          exact (h.annuli_new K ho m).symm
      · refine .inl ⟨.inr t, ?_, ht t⟩
        rintro ⟨_, h⟩
        cases h }

end FurtherTheorems.GraphHQFT.ColouredCutGraph

end
