/-
Ambient isotopy of subsets and of oriented knots: the level-preserving version agrees with the
official one.
-/
import Canon.Bridge.Proofs.Knot.OrientedIsotopy
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Separation.Regular

/-!
# Ambient isotopy through cylinders and through families of homeomorphisms

`Canon.AreIsotopic` asks for a level-preserving homeomorphism of cylinders, so for a family of
homeomorphisms whose inverses vary continuously as well.  The official relations
`Homeomorph.IsotopicB`, `Knot.AmbientIsotopic` and `Knot.OrientedAmbientIsotopic` ask for a
continuous family of homeomorphisms only.  On a locally compact and locally connected Hausdorff
space, so on every manifold with or without boundary, the inverses of a continuous family of
homeomorphisms vary continuously, and the notions agree.  They also agree on every compact
Hausdorff space: see `Canon.areAmbientIsotopic_iff_of_compactSpace` and
`Knot.areAmbientIsotopicOriented_iff`.

## Main results

* `Published3.Links.areIsotopic_iff_isotopicB`: isotopy of homeomorphisms.
* `Published3.Links.areAmbientIsotopic_iff`: ambient isotopy of subsets.
* `Published3.Links.areAmbientIsotopicOriented_iff`: ambient isotopy of oriented knots.
-/

open Set Filter Topology
open scoped unitInterval

namespace Published3.Links

variable {P X Y : Type*} [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Y]

/-- In a continuous family of homeomorphisms from a locally compact Hausdorff space onto a locally
connected Hausdorff space the inverse homeomorphisms depend continuously on both variables. -/
theorem continuous_symm_of_locallyConnected [T2Space X] [LocallyCompactSpace X] [T2Space Y]
    [LocallyConnectedSpace Y] (h : P → X ≃ₜ Y) (hh : Continuous fun p : P × X => h p.1 p.2) :
    Continuous fun p : P × Y => (h p.1).symm p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨p₀, y₀⟩
  obtain ⟨x₀, rfl⟩ := (h p₀).surjective y₀
  rw [ContinuousAt, (h p₀).symm_apply_apply]
  intro W hW
  -- an open set `V` about `x₀` with compact closure in `W`
  obtain ⟨K, hK, hKW, hKc⟩ := LocallyCompactSpace.local_compact_nhds x₀ W hW
  obtain ⟨V, hVK, hVo, hxV⟩ := mem_nhds_iff.1 hK
  have hclV : closure V ⊆ K := closure_minimal hVK hKc.isClosed
  have hfc : IsCompact (frontier V) :=
    hKc.of_isClosed_subset isClosed_frontier (frontier_subset_closure.trans hclV)
  -- near `p₀` the images of the frontier of `V` miss a connected open set `N` about `h p₀ x₀`
  have hne : ∀ x ∈ frontier V, h p₀ x ≠ h p₀ x₀ := fun x hx he => by
    rw [(h p₀).injective he, hVo.frontier_eq] at hx
    exact hx.2 hxV
  obtain ⟨A, B, hA, hB, hfA, hyB, hAB⟩ :=
    (hfc.image (h p₀).continuous).separation_of_notMem (x := h p₀ x₀) (by
      rintro ⟨x, hx, he⟩
      exact hne x hx he)
  obtain ⟨N, hNB, hNo, hyN, hNc⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.1
    ‹LocallyConnectedSpace Y› (h p₀ x₀) B (hB.mem_nhds hyB)
  have h1 : ∀ᶠ p in 𝓝 p₀, ∀ x ∈ frontier V, h p x ∈ A := by
    refine hfc.eventually_forall_of_forall_eventually fun x hx => ?_
    exact hh.continuousAt.eventually (hA.mem_nhds (hfA (mem_image_of_mem _ hx)))
  have h2 : ∀ᶠ p in 𝓝 p₀, h p x₀ ∈ N := by
    have hc : Continuous fun p => h p x₀ := hh.comp (continuous_id.prodMk continuous_const)
    exact hc.continuousAt.eventually (hNo.mem_nhds hyN)
  have h3 : ∀ᶠ q in 𝓝 (p₀, h p₀ x₀), (∀ x ∈ frontier V, h q.1 x ∈ A) ∧ h q.1 x₀ ∈ N ∧ q.2 ∈ N :=
    ((h1.and h2).prod_nhds (hNo.mem_nhds hyN)).mono fun q hq => ⟨hq.1.1, hq.1.2, hq.2⟩
  refine h3.mono fun q ⟨hqA, hqx, hqN⟩ => hKW (hVK ?_)
  -- the connected set `N` meets the image of `V` and not the image of its frontier
  have hpre : IsPreconnected ((h q.1) ⁻¹' N) :=
    hNc.isPreconnected.preimage_of_isOpenMap (h q.1).injective (h q.1).isOpenMap
      (by rw [(h q.1).surjective.range_eq]; exact subset_univ N)
  have hsub : (h q.1) ⁻¹' N ⊆ V := by
    refine hpre.subset_of_closure_inter_subset hVo ⟨x₀, hqx, hxV⟩ ?_
    rintro x ⟨hxc, hxN⟩
    by_contra hxV'
    exact disjoint_left.1 hAB (hqA x (hVo.frontier_eq ▸ ⟨hxc, hxV'⟩)) (hNB hxN)
  exact hsub (by simpa using hqN)

/-- On a locally compact and locally connected Hausdorff space, in particular on a manifold with or
without boundary, isotopy of homeomorphisms through a homeomorphism of cylinders is isotopy through
homeomorphisms. -/
theorem areIsotopic_iff_isotopicB [T2Space X] [LocallyCompactSpace X] [T2Space Y]
    [LocallyConnectedSpace Y] {f g : X ≃ₜ Y} : Canon.AreIsotopic f g ↔ f.IsotopicB g := by
  refine ⟨Canon.AreIsotopic.isotopicB, fun hfg => ?_⟩
  obtain ⟨h, hh, h0, h1⟩ := Canon.exists_family_of_isotopicB hfg
  exact Canon.areIsotopic_of_family h hh (continuous_symm_of_locallyConnected h hh) h0 h1

/-- Two subsets of a locally compact and locally connected Hausdorff space, in particular two links
in a manifold, are ambient isotopic in the sense of `Canon.AreAmbientIsotopic` exactly when they
are ambient isotopic in the official sense.  In an arbitrary space the first relation implies the
second (`Canon.AreAmbientIsotopic.ambientIsotopic`). -/
theorem areAmbientIsotopic_iff [T2Space X] [LocallyCompactSpace X] [LocallyConnectedSpace X]
    {A B : Set X} : Canon.AreAmbientIsotopic A B ↔ Knot.AmbientIsotopic A B := by
  refine ⟨Canon.AreAmbientIsotopic.ambientIsotopic, fun ⟨h, hh, h0, h1⟩ => ⟨h 1, ?_, h1⟩⟩
  exact Canon.areIsotopic_of_family h hh (continuous_symm_of_locallyConnected h hh)
    (fun x => by rw [h0]) fun _ => rfl

/-- In an arbitrary space, knots that are ambient isotopic as oriented knots in the sense of
`Canon.AreAmbientIsotopicOriented` are so in the official sense. -/
theorem orientedAmbientIsotopic_of_areAmbientIsotopicOriented {γ γ' : Circle → X}
    (h : Canon.AreAmbientIsotopicOriented γ γ') : Knot.OrientedAmbientIsotopic γ γ' := by
  obtain ⟨φ, hφ, g, hg, he⟩ := h
  obtain ⟨F⟩ := Canon.AreIsotopic.isotopicB hφ
  exact ⟨g, φ, Canon.AreIsotopic.isotopicB hg, ContinuousMap.Homotopic.symm ⟨F.toHomotopy⟩, he⟩

/-- Two parametrised knots in a locally compact and locally connected Hausdorff space, in particular
in a manifold, are ambient isotopic as oriented knots in the sense of
`Canon.AreAmbientIsotopicOriented` exactly when they are so in the official sense. -/
theorem areAmbientIsotopicOriented_iff [T2Space X] [LocallyCompactSpace X]
    [LocallyConnectedSpace X] {γ γ' : Circle → X} :
    Canon.AreAmbientIsotopicOriented γ γ' ↔ Knot.OrientedAmbientIsotopic γ γ' := by
  refine ⟨orientedAmbientIsotopic_of_areAmbientIsotopicOriented, ?_⟩
  rintro ⟨g, φ, hg, hφ, he⟩
  exact ⟨φ, Canon.areIsotopic_iff_isotopicB_of_compactSpace.2
    (Knot.circle_isotopicB_refl_of_homotopic_id φ hφ), g, areIsotopic_iff_isotopicB.2 hg, he⟩

end Published3.Links
