/-
Taut foliations with continuously differentiable charts: one embedded closed transversal.
-/
import Canon.Lemmas.FurtherNotions.Taut.Embed
import Canon.Topology.Pseudogroup.Taut.OneTransversal
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# One embedded closed transversal through all the leaves

A foliation of codimension one is taut when every leaf meets a closed curve transverse to the
leaves; many authors ask for one such curve that meets all the leaves.  On a compact connected
manifold the two conditions agree for foliations with continuously differentiable charts, smooth
ones among them, and in dimension three and higher the one curve can be taken embedded.  No
transverse orientation is needed.

## Main results

* `FurtherNotions.isTaut_iff_isTautWithOneTransversal`: tautness is one closed transversal through all
  the leaves.
* `FurtherNotions.isTaut_iff_exists_isEmbedding`: in dimension at least three, tautness is one embedded
  circle, transverse to the leaves, that meets every leaf.
* `FurtherNotions.isTaut_iff_exists_isEmbedding_of_isSmoothFoliation`: the same for smooth foliations.
-/

namespace FurtherNotions

open Set Topology.Pseudogroup
open scoped _root_.Manifold _root_.Topology ContDiff

/-- A closed curve without double points is an embedding of the circle. -/
theorem isEmbedding_lift {X : Type*} [TopologicalSpace X] [T2Space X] {γ : ℝ → X}
    (hc : Continuous γ) (hp : Function.Periodic γ 1) (hi : InjOn γ (Ico 0 1)) :
    _root_.Topology.IsEmbedding (hp.lift : AddCircle (1 : ℝ) → X) := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have hcont : Continuous (hp.lift : AddCircle (1 : ℝ) → X) :=
    continuous_coinduced_dom.2 (by exact hc)
  have hrep := (AddCircle.coe_image_Ico_eq (1 : ℝ) 0).ge
  rw [zero_add] at hrep
  refine (hcont.isClosedEmbedding fun a b hab => ?_).isEmbedding
  obtain ⟨s, hs, rfl⟩ := hrep (mem_univ a)
  obtain ⟨t, ht, rfl⟩ := hrep (mem_univ b)
  rw [hi hs ht hab]

variable {n : ℕ} {M : Type*} [TopologicalSpace M] {V H : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [TopologicalSpace H] {I : ModelWithCorners ℝ V H} [ChartedSpace H M]
  {F : CodimensionFoliation n 1 M}

/-- A smooth foliation has continuously differentiable charts. -/
theorem exists_isC1Chart_of_isSmoothFoliation [IsManifold I ∞ M] (hF : IsSmoothFoliation I F)
    (x : M) : ∃ φ, IsC1Chart I F φ ∧ x ∈ φ.source :=
  let ⟨φ, hφ, hx, h₁, h₂⟩ := hF x
  ⟨φ, ⟨hφ, h₁.of_le (by simp), h₂.of_le (by simp)⟩, hx⟩

variable [CompactSpace M] [ConnectedSpace M]

/-- On a compact connected manifold, a foliation of codimension one with continuously
differentiable charts is taut if and only if one closed transversal meets every leaf. -/
theorem isTaut_iff_isTautWithOneTransversal [IsManifold I 1 M]
    (hF : ∀ x, ∃ φ, IsC1Chart I F φ ∧ x ∈ φ.source) :
    IsTaut I F ↔ IsTautWithOneTransversal I F :=
  ⟨fun h => exists_c1Transversal_all_leaves hF h.2, fun ⟨γ, hγ, h⟩ => ⟨hγ.1, fun x => ⟨γ, hγ, h x⟩⟩⟩

/-- On a compact connected manifold of dimension at least three, a foliation of codimension one
with continuously differentiable charts is taut if and only if some embedded circle, everywhere
transverse to the leaves, meets every leaf. -/
theorem isTaut_iff_exists_isEmbedding [IsManifold I 1 M] (hn : 3 ≤ n)
    (hF : ∀ x, ∃ φ, IsC1Chart I F φ ∧ x ∈ φ.source) :
    IsTaut I F ↔ ∃ c : AddCircle (1 : ℝ) → M, _root_.Topology.IsEmbedding c ∧
      IsC1ClosedTransversal I F (fun t : ℝ => c t) ∧ ∀ x, ∃ s, c s ∈ leaf F x := by
  refine ⟨fun h => ?_, fun ⟨c, _, hc, h⟩ => ⟨hc.1, fun x => ⟨_, hc, ?_⟩⟩⟩
  · obtain ⟨γ, hγ, hl⟩ := exists_c1Transversal_all_leaves hF h.2
    obtain ⟨hp, hγ⟩ := (isC1ClosedTransversal_iff hF).1 hγ
    obtain ⟨ρ, hρp, hρ, hρl, hi⟩ := exists_injOn hF hn hp hγ
    have := F.t2Space
    refine ⟨hρp.lift, isEmbedding_lift (continuous_iff_continuousAt.2 fun t => (hρ t).1) hρp hi,
      (isC1ClosedTransversal_iff hF).2 ⟨hρp, hρ⟩, fun x => ?_⟩
    obtain ⟨t, ht⟩ := hl x
    exact ⟨t, leaf_eq_of_mem ht ▸ hρl t⟩
  · obtain ⟨s, hs⟩ := h x
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective s
    exact ⟨t, hs⟩

/-- On a compact connected manifold of dimension at least three, a smooth foliation of codimension
one is taut if and only if some embedded circle, everywhere transverse to the leaves, meets every
leaf. -/
theorem isTaut_iff_exists_isEmbedding_of_isSmoothFoliation [IsManifold I ∞ M] (hn : 3 ≤ n)
    (hF : IsSmoothFoliation I F) :
    IsTaut I F ↔ ∃ c : AddCircle (1 : ℝ) → M, _root_.Topology.IsEmbedding c ∧
      IsC1ClosedTransversal I F (fun t : ℝ => c t) ∧ ∀ x, ∃ s, c s ∈ leaf F x :=
  isTaut_iff_exists_isEmbedding hn (exists_isC1Chart_of_isSmoothFoliation hF)

end FurtherNotions
