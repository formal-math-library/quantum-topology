/-
Intersection numbers in the base of a regular covering.
-/
import Canon.Lemmas.Knot.Solvable.InteriorCovering
import Canon.Lemmas.MixedLemmas.Duality.Number
import Canon.Lemmas.MixedLemmas.HalfSolvable.SolutionCycles
import Canon.Lemmas.MixedLemmas.HalfSolvable.TubeClasses

/-!
# Intersection numbers in the base of a regular covering

The intersection number in the base of the images of two classes of a regular covering is the sum of
the intersection numbers of the first class with the translates of the second.

## Main results

* `FurtherNotions.Wall.isIntersectionNumber_push_finsum`
-/

open AlgebraicTopology CassonGordon CategoryTheory Set Topology TopManifold MixedLemmas
  MixedLemmas.HalfSolvable

noncomputable section

namespace FurtherNotions.Wall

/-- **The numbers of the translates add up to that in the base.** -/
theorem isIntersectionNumber_push_finsum {E W : Type} [TopologicalSpace E] [TopologicalSpace W]
    [PathConnectedSpace E] (hE : IsTopologicalManifold (2 + 2) E)
    (hW : IsTopologicalManifold (2 + 2) W) {p : C(E, W)} (hp : IsNormalCovering p)
    (hs : Function.Surjective p) {o : Orientation (2 + 2) E} {o' : Orientation (2 + 2) W}
    (ho : ∀ e, ∃ U ∈ 𝓝 e, o.PreservesOn o' p U) {x y : H₂ E} {c : deckTransformations p → ℤ}
    (h : ∀ τ, MixedLemmas.IsIntersectionNumber o x (push₂ (τ.1 : C(E, E)) y) (c τ)) :
    MixedLemmas.IsIntersectionNumber o' (push₂ p x) (push₂ p y) (∑ᶠ τ, c τ) := by
  classical
  have := hE.2.1
  have := hW.2.1
  have : NeZero (2 + 2) := ⟨by norm_num⟩
  obtain ⟨O, π, hO, hOo', hπp, hOE, hOo⟩ :=
    exists_pullbackOrientation two_pos hE hW hp.isCoveringMap.isLocalHomeomorph ho
  obtain ⟨_, hq, hact⟩ := exists_isAddQuotientCoveringMap hp hs
    (manifoldInterior_eq_preimage (n := 2 + 2) hp.isCoveringMap.isLocalHomeomorph)
  have hq' := hq.homeomorph_comp (Homeomorph.Set.univ ↥(manifoldInterior (2 + 2) W)).symm
  obtain rfl : coverProj hq' = π := ContinuousMap.ext fun e => Subtype.ext (hπp e).symm
  have hpush : ∀ {M N : Type} [TopologicalSpace M] [TopologicalSpace N] (f : C(M, N))
      {z : singularChain M 2}, singularChainBoundary M 2 z = 0 →
      singularChainBoundary N 2 (singularChainPush 2 f z) = 0 := fun f z hz => by
    rw [singularChainBoundary_singularChainPush, hz, map_zero]
  -- the classes as cycles of the interior
  obtain ⟨a, ha, hax⟩ := exists_interior_chainClass_eq hE x
  obtain ⟨b, hb, hby⟩ := exists_interior_chainClass_eq hE y
  have hproj : ∀ {e : singularChain ↥(manifoldInterior (2 + 2) E) 2} {v : H₂ E},
      singularChainBoundary _ 2 e = 0 →
      chainClass (singularChainPush 2 ⟨Subtype.val, continuous_subtype_val⟩ e) = v →
      chainClass (singularChainPush 2 ⟨Subtype.val, continuous_subtype_val⟩
        (singularChainPush 2 (coverProj hq') e)) = push₂ p v := fun {e v} he hv => by
    rw [← hv, push₂, map_chainClass p (hpush _ he), ← singularChainPush_comp,
      ← singularChainPush_comp]
    exact congrArg (fun f => chainClass (singularChainPush 2 f e)) (ContinuousMap.ext hπp)
  obtain ⟨r, hr⟩ := MixedLemmas.exists_isIntersectionNumber hW two_pos o' (push₂ p x) (push₂ p y)
  -- the dual cochains and the transfer
  obtain ⟨φ, hφ, hφd, hφv⟩ := (h 1).exists_dual_cochain hE two_pos hOE hOo ha hax
  obtain ⟨α, hα, hαd, hαv⟩ := hr.exists_dual_cochain hW two_pos hO hOo' (hpush _ ha) (hproj ha hax)
  obtain ⟨⟨K, hK, -, hφK⟩, hφδ⟩ := mem_compactSupportCocycles.1 hφ
  obtain ⟨Φ, hΦ, hΦK, hΦσ⟩ := exists_transferCochain hq' isOpen_univ hK hφK hφδ
  have h1 : Finsupp.linearCombination ℤ α (singularChainPush 2 (coverProj hq') b) =
      Finsupp.linearCombination ℤ Φ (singularChainPush 2 (coverProj hq') b) := by
    refine linearCombination_eq_of_cupPairing_eq hO hα (mem_compactSupportCocycles.2
      ⟨⟨_, hK.image (coverProj hq').continuous, subset_univ _, hΦK⟩, hΦ⟩) (fun w hw => ?_)
      (hpush _ hb)
    have hw0 : singularCoboundary ℚ _ ℚ 2 w = 0 := by rwa [cocyclesOn_univ] at hw
    rw [← hαd w hw0, cupPairing_transfer hq' hO isOpen_univ hK hφK hφδ hΦ hΦK hΦσ rfl hw0,
      ← linearCombination_singularCochainMap_eq (R := ℚ), hφd]
    rw [← singularCochainMap_singularCoboundary, hw0, map_zero]
  -- the value of the transfer
  let L : Set ↥(manifoldInterior (2 + 2) E) := ⋃ σ ∈ b.support, range (SingularSimplex.toMap σ)
  have hL : IsCompact L := b.support.isCompact_biUnion fun σ _ =>
    isCompact_range (SingularSimplex.toMap σ).continuous
  have hbL : b ∈ singularChainsIn _ L 2 :=
    (mem_singularChainsIn_iff b).2 fun σ hσ t => mem_iUnion₂.2 ⟨σ, hσ, mem_range_self t⟩
  obtain ⟨S, hS, hS'⟩ := exists_finset_liftSum_comp hq' hK hL hφK
  have hc : ∀ τ, Finsupp.linearCombination ℤ (singularCochainMap ℚ ℚ 2
      (translate hq' (Additive.ofMul τ)) φ) b = c τ := fun τ => by
    rw [linearCombination_singularCochainMap_eq (R := ℚ)]
    refine hφv _ (hpush _ hb) (c τ) ?_
    have hτ : (⟨Subtype.val, continuous_subtype_val⟩ : C(_, E)).comp (translate hq' (.ofMul τ)) =
        (τ.1 : C(E, E)).comp ⟨Subtype.val, continuous_subtype_val⟩ := ContinuousMap.ext (hact τ)
    rw [← singularChainPush_comp, hτ, singularChainPush_comp, ← map_chainClass _ (hpush _ hb), hby]
    exact h τ
  have h2 : Finsupp.linearCombination ℤ Φ (singularChainPush 2 (coverProj hq') b) =
      ∑ τ ∈ S, (c τ.toMul : ℚ) := by
    have h3 : IsVanishingOn (singularCochainMap ℚ ℚ 2 (coverProj hq') Φ -
        ∑ τ ∈ S, singularCochainMap ℚ ℚ 2 (translate hq' τ) φ) L := fun σ hσ => by
      rw [← hS' σ hσ, Pi.sub_apply, Pi.sub_apply, singularCochainMap_apply,
        singularCochainMap_apply, hΦσ _ fun _ => mem_univ _]
    have h4 := h3.linearCombination_eq_zero hbL
    rw [linearCombination_sub_cochain, sub_eq_zero,
      linearCombination_singularCochainMap_eq (R := ℚ)] at h4
    rw [h4]
    refine Eq.trans ?_ (Finset.sum_congr rfl fun τ _ => hc τ.toMul)
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Finset.smul_sum]
    exact Finset.sum_comm
  have h5 := hαv _ (hpush _ hb) r (by rw [hproj hb hby]; exact hr)
  have h6 : ∑ᶠ τ, c τ = ∑ τ ∈ S, c τ.toMul :=
    finsum_eq_sum_of_support_subset (fun τ : Additive (deckTransformations p) => c τ.toMul)
      fun τ hτ => by_contra fun hτS => hτ (by
        have := (hS τ hτS).linearCombination_eq_zero hbL
        exact_mod_cast (hc τ.toMul).symm.trans this)
  rw [h1, h2, ← Int.cast_sum, Int.cast_inj, ← h6] at h5
  exact h5 ▸ hr

end FurtherNotions.Wall
