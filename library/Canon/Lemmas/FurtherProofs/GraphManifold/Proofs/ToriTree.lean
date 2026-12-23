/-
A manifold with finite first homology, cut along tori, is made of the pieces of a tree.
-/
import Canon.Lemmas.Manifold3.BicollarNhd
import Canon.Lemmas.Manifold3.TwoSidedBasic
import Canon.Lemmas.FurtherProofs.GraphManifold.CollarTree
import Canon.Lemmas.FurtherProofs.GraphManifold.InfiniteHomology
import Canon.Lemmas.FurtherProofs.GraphManifold.Legs
import Canon.Lemmas.FurtherProofs.GraphManifold.Proofs.Attach

/-!
# Trees of tori in manifolds with finite first homology

Let a closed manifold with finite first homology be cut along disjoint tori.  Each torus has two
closed sides.  If the property of being made of the pieces of a reduced tree passes from the far
sides of a piece to the near sides, then it holds for both sides of each torus, and the manifold is
made of the pieces of a closed tree.

## Main definition and results

* `GraphManifold.IsTreeSide W`: the closed side `W` of a torus is made of the pieces of a tree.
* `GraphManifold.exists_collars`: disjoint collars of disjoint two-sided tori.
* `GraphManifold.exists_exp_eq`: logarithms of maps to the circle.
* `GraphManifold.exists_realises_of_tori`
-/

open Topology Manifold3 Set Function

noncomputable section

universe u

namespace FurtherProofs.GraphManifold

variable {Y : Type u} [TopologicalSpace Y]

/-- The closed side `W` of a torus is made of the pieces of a reduced tree with a node. -/
def IsTreeSide (W : Set Y) : Prop :=
  ∃ (s : Code) (f : Circle × Circle → Y), s.IsReduced ∧ s ≠ .solid ∧ s.RealisesOn W f ∧
    range f = frontier W

/-- A two-sided torus has a collar in every neighbourhood. -/
theorem exists_collar_subset {T W : Set Y} (φ : T ≃ₜ Circle × Circle) (h : IsTwoSided T)
    (hW : W ∈ 𝓝ˢ T) : ∃ d : (Circle × Circle) × ℝ → Y, IsOpenEmbedding d ∧ range d ⊆ W ∧
      range (fun k => d (k, 0)) = T := by
  have : CompactSpace T := φ.symm.compactSpace
  obtain ⟨b, hb, h0, hn, -⟩ := isTwoSided_iff.1 h
  obtain ⟨c, hc, hc0⟩ :=
    exists_isOpenEmbedding_real_of_bicollarNhd (isCompact_iff_compactSpace.2 ‹_›) hb h0 hn
  obtain ⟨U, hU, hTU, hUW⟩ := mem_nhdsSet_iff_exists.1 hW
  obtain ⟨u, v, -, hv, hu, h0v, huv⟩ := generalized_tube_lemma (isCompact_univ (X := T))
    (isCompact_singleton (x := (0 : ℝ))) (hU.preimage hc.continuous) (by
      rintro ⟨x, t⟩ ⟨-, rfl⟩
      exact hTU (hc0 x ▸ x.2))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hv 0 (h0v rfl)
  let s := OpenPartialHomeomorph.univBall (0 : ℝ) ε
  have hs : IsOpenEmbedding s := s.isOpenEmbedding (OpenPartialHomeomorph.univBall_source 0 ε)
  refine ⟨c ∘ Prod.map φ.symm s, hc.comp (φ.symm.isOpenEmbedding.prodMap hs),
    range_subset_iff.2 fun p => hUW (huv ⟨hu trivial, hball ?_⟩), ?_⟩
  · rw [← OpenPartialHomeomorph.univBall_target (0 : ℝ) hε]
    exact s.map_source (OpenPartialHomeomorph.univBall_source (0 : ℝ) ε ▸ trivial)
  · have h1 : (fun k => (c ∘ Prod.map φ.symm s) (k, 0)) = Subtype.val ∘ φ.symm := funext fun k => by
      show c (φ.symm k, s 0) = φ.symm k
      rw [show s 0 = 0 from OpenPartialHomeomorph.univBall_apply_zero 0 ε, hc0]
    rw [h1, φ.symm.surjective.range_comp, Subtype.range_coe]

/-- Disjoint two-sided tori have disjoint collars. -/
theorem exists_collars [T2Space Y] {𝒯 : Set (Set Y)} (hfin : 𝒯.Finite)
    (hdis : 𝒯.PairwiseDisjoint id)
    (h : ∀ T ∈ 𝒯, Nonempty (T ≃ₜ Circle × Circle) ∧ IsTwoSided T) :
    ∃ d : 𝒯 → (Circle × Circle) × ℝ → Y, (∀ T, IsOpenEmbedding (d T)) ∧
      Pairwise (Disjoint on fun T => range (d T)) ∧ ∀ T, range (fun k => d T (k, 0)) = T := by
  have := hfin.to_subtype
  let φ := fun T : 𝒯 => (h T T.2).1.some
  have hc : ∀ T : 𝒯, IsCompact (T : Set Y) := fun T =>
    have := (φ T).symm.compactSpace
    isCompact_iff_compactSpace.2 this
  have hnhds : Pairwise (Disjoint on fun T : 𝒯 => 𝓝ˢ (T : Set Y)) := fun S T hST =>
    (SeparatedNhds.of_isCompact_isCompact (hc S) (hc T)
      (hdis S.2 T.2 (Subtype.coe_injective.ne hST))).disjoint_nhdsSet
  obtain ⟨W, hW, hWdis⟩ := hnhds.exists_mem_filter_of_disjoint
  choose d hd hdW hd0 using fun T : 𝒯 => exists_collar_subset (φ T) (h T T.2).2 (hW T)
  exact ⟨d, hd, fun S T hST => (hWdis hST).mono (hdW S) (hdW T), hd0⟩

/-- If the first homology is finite, then maps to the circle have logarithms. -/
theorem exists_exp_eq [PathConnectedSpace Y] [LocallyPathConnectedSpace Y]
    (h : firstHomologyOrder Y ≠ 0) (Θ : C(Y, Circle)) :
    ∃ f : C(Y, ℝ), ∀ x, Circle.exp (f x) = Θ x := by
  obtain ⟨x⟩ := (inferInstance : Nonempty Y)
  obtain ⟨f, hf⟩ := Circle.exists_lift_of_forall_map_eq_one Θ x
    (map_eq_one_of_firstHomologyOrder_ne_zero h Θ x)
  exact ⟨f, hf⟩

/-- **A closed manifold cut along tori is made of the pieces of a closed tree**, if in each piece
the property of being made of the pieces of a tree passes from the far sides to the near sides. -/
theorem exists_realises_of_tori [T2Space Y] [ConnectedSpace Y]
    (hlog : ∀ Θ : C(Y, Circle), ∃ f : C(Y, ℝ), ∀ x, Circle.exp (f x) = Θ x) {𝒯 : Set (Set Y)}
    (hfin : 𝒯.Finite) (hdis : 𝒯.PairwiseDisjoint id) (hne : 𝒯.Nonempty)
    (h : ∀ T ∈ 𝒯, Nonempty (T ≃ₜ Circle × Circle) ∧ IsTwoSided T)
    (step : ∀ x ∉ ⋃₀ 𝒯, ∀ (J : Set 𝒯) (c : J → (Circle × Circle) × ℝ → Y) (W : J → Set Y),
      HasEnds (connectedComponentIn (⋃₀ 𝒯)ᶜ x) c W → (∀ j, range (fun k => c j (k, 0)) = j) →
        ∀ j₀, (∀ j, j ≠ j₀ → IsTreeSide (W j)) → IsTreeSide (interior (W j₀))ᶜ) :
    ∃ c : ClosedCode, c.IsReduced ∧ c.Realises Y := by
  have := hfin.to_subtype
  obtain ⟨d, hd, hdd, hd0⟩ := exists_collars hfin hdis h
  have hU : ⋃ T, range (fun k => d T (k, 0)) = ⋃₀ 𝒯 := by
    rw [iUnion_congr hd0, sUnion_eq_iUnion]
  obtain ⟨T, hT⟩ := hne
  obtain ⟨A, B, hA, hB, hAB, hI, hfA, hfB, ⟨s, _, hs', hs, ⟨f, hsA, hf⟩, hfr⟩, t, _, ht', ht,
      ⟨g, htB, hg⟩, hgr⟩ :=
    side_induction hd hdd hlog (S := IsTreeSide) (fun x J σ W j₀ hx hσ hW hj => by
      rw [hU] at hx hW
      exact step x hx J _ W hW (fun j => by simp only [mul_zero, hd0]) j₀ hj) ⟨T, hT⟩
  obtain rfl := funext hf
  obtain rfl := funext hg
  obtain ⟨C, t', h1, h2⟩ := ClosedCode.exists_realises_of_union hA hB hAB hsA htB
    (hfr.trans (hfA.trans hI.symm)) (hgr.trans (hfB.trans hI.symm))
  have h3 : t' ≠ .solid ∧ t'.IsReduced := by
    rcases h1 with rfl | rfl
    exacts [⟨ht, ht'⟩, ⟨fun h => ht (Code.mirror_eq_solid_iff.1 h), ht'.mirror⟩]
  exact ⟨⟨s, C, t'⟩, .inr ⟨hs, hs', fun h => (h3.1 h).elim, h3.2⟩, h2⟩

end FurtherProofs.GraphManifold
