/-
The boundary of a disjoint union of bordered fields.
-/
import Canon.Lemmas.ChernSimons.BorderedMaps
import Mathlib.Topology.Sets.Closeds

/-!
# The boundary of a disjoint union of bordered fields

When orientation-preserving diffeomorphisms take two surfaces onto disjoint open and closed parts of
a third, and sections over their boundaries to all of the section over its boundary, this boundary
is the oriented sum of the two boundaries.

## Main result

* `FurtherNotions.exists_circles_sum`
-/

open Set Function TopologicalSpace ChernSimons
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {V W₁ W₂ W : BorderedField I G}

/-- A diffeomorphism onto an open and closed part of a surface that preserves orientation gives such
a map of the boundary circles, if the section over the first boundary is part of that over the
second. -/
theorem exists_circleMap {U : Clopens W.carrier} (b : V.carrier ≃ₘ⟮V.IY, W.IY⟯ U.toOpens)
    (p : V.orientation.Preserves W.orientation fun x => b x) {m : V.bundle.E → W.bundle.E}
    (q : ∀ q, W.bundle.proj (m q) = b (V.bundle.proj q))
    (s : m '' range V.boundarySection ⊆ range W.boundarySection) :
    ∃ k : V.circles.carrier → W.circles.carrier, ContMDiff (𝓡 1) (𝓡 1) ∞ k ∧ Injective k ∧
      V.circles.orientation.Preserves W.circles.orientation k ∧
      (∀ x, W.incl (k x) = b (V.incl x)) ∧
      ∀ x, W.boundarySection (k x) = m (V.boundarySection x) := by
  obtain ⟨k, hk, hs⟩ := ChernSimons.BorderedField.exists_circle_factor
    (base := fun x => (b x : W.carrier)) q (mapsTo_iff_image_subset.2 s)
  have hb : ContMDiff V.IY W.IY ∞ fun x => (b x : W.carrier) :=
    contMDiff_subtype_val.comp b.contMDiff
  have hsm : ContMDiff (𝓡 1) (𝓡 1) ∞ k :=
    ChernSimons.BorderedField.contMDiff_circles_of_comp (hk ▸ hb.comp V.contMDiff_incl)
  refine ⟨k, hsm, Injective.of_comp (f := W.incl) ?_,
    V.isBoundary.preserves_of_comp W.isBoundary (hb.mdifferentiable (by simp)) p
      (hsm.mdifferentiable (by simp)) hk.symm, congrFun hk, fun x => (congrFun hs x).symm⟩
  rw [hk]
  exact (Subtype.val_injective.comp b.injective).comp V.injective_incl

/-- The boundary of a surface in two parts is the disjoint union of their boundaries, with the
section over it that the two sections make up. -/
theorem exists_circles_sum {U₁ U₂ : Clopens W.carrier} (h : Disjoint U₁ U₂)
    {b₁ : W₁.carrier ≃ₘ⟮W₁.IY, W.IY⟯ U₁.toOpens} {b₂ : W₂.carrier ≃ₘ⟮W₂.IY, W.IY⟯ U₂.toOpens}
    (p₁ : W₁.orientation.Preserves W.orientation fun x => b₁ x)
    (p₂ : W₂.orientation.Preserves W.orientation fun x => b₂ x)
    {m₁ : W₁.bundle.E → W.bundle.E} {m₂ : W₂.bundle.E → W.bundle.E}
    (q₁ : ∀ q, W.bundle.proj (m₁ q) = b₁ (W₁.bundle.proj q))
    (q₂ : ∀ q, W.bundle.proj (m₂ q) = b₂ (W₂.bundle.proj q))
    (s : m₁ '' range W₁.boundarySection ∪ m₂ '' range W₂.boundarySection =
      range W.boundarySection) :
    ∃ Φ : (W₁.circles.carrier ⊕ W₂.circles.carrier) ≃ₘ⟮𝓡 1, 𝓡 1⟯ W.circles.carrier,
      (W₁.circles.orientation.sum W₂.circles.orientation).Preserves W.circles.orientation Φ ∧
        W.boundarySection ∘ Φ =
          Sum.elim (m₁ ∘ W₁.boundarySection) (m₂ ∘ W₂.boundarySection) := by
  obtain ⟨k₁, c₁, i₁, o₁, e₁, s₁⟩ := exists_circleMap b₁ p₁ q₁ (subset_union_left.trans s.subset)
  obtain ⟨k₂, c₂, i₂, o₂, e₂, s₂⟩ := exists_circleMap b₂ p₂ q₂ (subset_union_right.trans s.subset)
  have hs : Injective W.boundarySection := Injective.of_comp (f := W.bundle.proj) <| by
    rw [show W.bundle.proj ∘ W.boundarySection = W.incl from funext W.proj_boundarySection]
    exact W.injective_incl
  have hk : IsCompl (range k₁) (range k₂) := by
    refine ⟨disjoint_left.2 ?_, codisjoint_iff_le_sup.2 fun y _ => ?_⟩
    · rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      have hd : Disjoint (U₁ : Set W.carrier) U₂ :=
        disjoint_iff.2 (congrArg (SetLike.coe (A := Clopens W.carrier)) (disjoint_iff.1 h))
      refine disjoint_left.1 hd (b₁ (W₁.incl x)).2 ?_
      rw [← e₁, ← hy, e₂]
      exact (b₂ (W₂.incl y)).2
    · rcases s.ge (mem_range_self y) with ⟨_, ⟨x, rfl⟩, hx⟩ | ⟨_, ⟨x, rfl⟩, hx⟩
      exacts [Or.inl ⟨x, hs ((s₁ x).trans hx)⟩, Or.inr ⟨x, hs ((s₂ x).trans hx)⟩]
  obtain ⟨Φ, hΦ, ho⟩ := Manifold.Orientation.exists_diffeomorph_sum c₁ c₂ i₁ i₂ o₁ o₂ hk
  refine ⟨Φ, ho, funext fun x => ?_⟩
  rw [comp_apply, hΦ]
  rcases x with x | x
  exacts [s₁ x, s₂ x]

end FurtherNotions
