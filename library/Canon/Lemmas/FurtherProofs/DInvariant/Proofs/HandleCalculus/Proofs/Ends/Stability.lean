import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HandleCalculus.Proofs.Ends.GeneralPosition
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HandleCalculus.Proofs.Morse.Stability.Nearby
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Stability of nodes on a manifold with standard ends

A tame Morse function has standard pseudo-gradients, also generic ones which are adapted at the
critical points, hence nodes.  A diffeomorphism of compact support carries all this along.  Near
a Morse time of a tame family a family of flow maps of compact support brings the critical points
back, so the nearby members share such a field and a node: if the nodes of one function are
joined, so are those of nearby members.

## Main results

* `FurtherProofs.DInvariant.HandleCalculus.Ends.IsMorse.exists_isGradient`,
  `IsGradient.exists_generic_adapted`; -/

noncomputable section

open Set Filter Function Canon

open scoped Manifold ContDiff Topology

namespace FurtherProofs.DInvariant.HandleCalculus

open _root_.HandleCalculus

open FurtherProofs.DInvariant

namespace Ends

section Gradient

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M] {E : Ends n M} {f : M → ℝ}
  {X : M → EuclideanSpace ℝ (Fin n)}

/-- A tame Morse function has a standard pseudo-gradient. -/
theorem IsMorse.exists_isGradient (hf : E.IsMorse f) : ∃ X, E.IsGradient f X := by
  have := Manifold.locallyCompact_of_finiteDimensional (I := 𝓡 n) (M := M)
  obtain ⟨K₁, hK₁, hpos⟩ := mem_cocompact.1 hf.isTame.pos
  have hfin := hf.finite_setOf_isCriticalPoint
  have : Finite {p // IsCriticalPoint (𝓡 n) f p} := hfin.to_subtype
  obtain ⟨K, hK, hKi⟩ := exists_compact_superset (hK₁.union hfin.isCompact)
  obtain ⟨U, hU, hdis⟩ := hfin.t2_separation
  choose i e he using fun q : {p // IsCriticalPoint (𝓡 n) f p} =>
    exists_isAdaptedChart hf.isMorse q.2
  have ho : ∀ q : {p // IsCriticalPoint (𝓡 n) f p}, IsOpen (U q.1 ∩ interior K) := fun q =>
    (hU q.1).2.inter isOpen_interior
  have hs : ∀ q, ((e q).restr (U q.1 ∩ interior K)).source =
      (e q).source ∩ (U q.1 ∩ interior K) := fun q => (e q).restr_source' _ (ho q)
  have hrate : Continuous fun y => differential (𝓡 n) 𝓘(ℝ, ℝ) f y (E.field y) :=
    (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ) (n := ∞)).continuous.comp
      ((hf.isMorse.1.contMDiff_tangentMap (m := ∞) le_rfl).continuous.comp
        E.contMDiff_field.continuous)
  obtain ⟨Z, hZ, hZL, -⟩ := exists_linearField_of_finite hf.isMorse.1 (c := Subtype.val)
    (fun q => (he q).toIsNormalChart.restr (ho q) ⟨(hU q.1).1, hKi (.inr q.2)⟩) (fun q => q.2)
    (fun p hp => ⟨⟨p, hp⟩, rfl⟩)
    (fun q q' hne => by
      rw [hs, hs]
      exact (hdis q.2 q'.2 fun h => hne (Subtype.ext h)).mono (fun _ h => h.2.1) fun _ h => h.2.1)
    (K := fun q => {q.1}) (fun _ => isClosed_singleton)
    (fun q => singleton_subset_iff.2
      ((hs q).symm ▸ ⟨(he q).mem_source, (hU q.1).1, hKi (.inr q.2)⟩))
    (fun _ => rfl) (L := (interior K)ᶜ)
    (fun q => disjoint_compl_right.mono_left (by rw [hs]; exact fun _ h => h.2.2))
    E.field fun x₀ hx₀ => by
      by_cases hK₀ : x₀ ∈ interior K
      · obtain ⟨W, hW, V, hV, hp⟩ := exists_local_field_pos hf.isMorse.1 hx₀
        exact ⟨W ∩ interior K, inter_mem hW (isOpen_interior.mem_nhds hK₀), V,
          hV.mono inter_subset_left, fun y hy => ⟨fun _ => hp y hy.1, fun h => absurd hy.2 h⟩⟩
      · exact ⟨_, (hrate.tendsto x₀).eventually
          (eventually_gt_nhds (hpos fun h => hK₀ (hKi (.inl h)))), E.field,
          E.contMDiff_field.contMDiffOn, fun y hy => ⟨fun _ => hy, fun _ => rfl⟩⟩
  refine ⟨Z, hZ, ?_⟩
  filter_upwards [hK.compl_mem_cocompact] with x hx
  exact hZL fun h => hx (interior_subset h)

/-- **Adapted general position.**  A standard pseudo-gradient is changed, off a closed set
without critical points, to a standard one adapted at the critical points, with linear zeros and
no orbit from a zero to another one of equal or smaller index. -/
theorem IsGradient.exists_generic_adapted (hX : E.IsGradient f X) (hf : E.IsMorse f)
    {L : Set M} (hLc : IsClosed L) (hL : ∀ p, IsCriticalPoint (𝓡 n) f p → p ∉ L) :
    ∃ X' : M → EuclideanSpace ℝ (Fin n), E.IsGradient f X' ∧ EqOn X' X L ∧
      (∀ p, IsCriticalPoint (𝓡 n) f p → IsAdaptedAt f X' p) ∧
      (∀ p, X' p = 0 → ∃ k, IsLinearZero X' p k) ∧
      ∀ φ : ℝ → M → M, IsFlowOf φ X' → ∀ x p q i j, IsLinearZero X' p i → IsLinearZero X' q j →
        j ≤ i → Tendsto (fun t => φ t x) atBot (𝓝 p) → Tendsto (fun t => φ t x) atTop (𝓝 q) →
        x = q := by
  obtain ⟨K, hK, hKc⟩ := hf.exists_compact_mem_interior
  obtain ⟨X₁, hX₁, hXL, had⟩ := exists_isPseudoGradient_adapted_of_finite hf.isMorse
    hf.finite_setOf_isCriticalPoint hX.pseudo (hLc.union isOpen_interior.isClosed_compl)
    (L := L ∪ (interior K)ᶜ) fun p hp h => h.elim (hL p hp) fun h => h (hKc p hp)
  have hX₁' : E.IsGradient f X₁ := ⟨hX₁, by
    filter_upwards [hX.std, hK.compl_mem_cocompact] with x h₁ h₂
    rw [hXL (.inr fun h => h₂ (interior_subset h)), h₁]⟩
  obtain ⟨X', hX', hX'L, hev, hzero, hno⟩ := hX₁'.exists_generic hf
    (fun p hp => let ⟨i, _, _, hi⟩ := (had p hp).isLinearZero; ⟨i, hi⟩) hLc hL
  exact ⟨X', hX', hX'L.trans fun x hx => hXL (.inl hx),
    fun p hp => (had p hp).congr (hev p hp), hzero, hno⟩

end Gradient

end Ends

end FurtherProofs.DInvariant.HandleCalculus

end
