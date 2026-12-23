/-
Closed oriented 3-manifolds with the same open book are diffeomorphic.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.SmoothModel
import Canon.Lemmas.Topology.CompactQuotient
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.BookValue.SurgeryBook

/-!
# Manifolds with the same open book

A map of the page times the interval onto a space that is an open book determines the space: two
Hausdorff spaces with the same page and monodromy are homeomorphic. Closed connected oriented
3-manifolds are then diffeomorphic, by a map which preserves the orientation when the two maps of
the page times the interval are smooth at one inner point and behave there in the same way.

## Main results

* `FurtherProofs.KuperbergHennings.exists_homeomorph_of_isBookMap`: the homeomorphism.
* `FurtherProofs.KuperbergHennings.exists_diffeomorph_of_isBookMap`: the diffeomorphism.
-/

open Set Filter Manifold
open scoped Manifold ContDiff Topology
open DefectTQFT.SurgeryHQFT.OpenBook ReshetikhinTuraev.BookValue

noncomputable section

namespace FurtherProofs.KuperbergHennings

variable {n : ℕ} {φ : ℂ → ℂ}

/-- The map of an open book is a quotient map of the page times the interval. -/
theorem isQuotientMap_of_isBookMap {Y : Type*} [TopologicalSpace Y] [T2Space Y] {Φ : ℂ × ℝ → Y}
    (hΦ : IsBookMap n φ Φ) :
    Topology.IsQuotientMap fun x : ↥(page n ×ˢ Icc (0 : ℝ) 1) => Φ x := by
  have : CompactSpace ↥(page n ×ˢ Icc (0 : ℝ) 1) :=
    isCompact_iff_compactSpace.1 ((isCompact_page n).prod isCompact_Icc)
  exact .of_compact_t2 (continuousOn_iff_continuous_domRestrict.1 hΦ.continuousOn) fun y =>
    let ⟨x, hx, e⟩ := hΦ.exists_eq y
    ⟨⟨x, hx⟩, e⟩

/-- Two spaces with the same open book are homeomorphic. -/
theorem exists_homeomorph_of_isBookMap {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [T2Space Y] [T2Space Z] {Φ : ℂ × ℝ → Y} {Ψ : ℂ × ℝ → Z} (hΦ : IsBookMap n φ Φ)
    (hΨ : IsBookMap n φ Ψ) :
    ∃ F : Y ≃ₜ Z, ∀ x ∈ page n ×ˢ Icc (0 : ℝ) 1, F (Φ x) = Ψ x := by
  have hk : ∀ x x' : ↥(page n ×ˢ Icc (0 : ℝ) 1), Φ x = Φ x' ↔ Ψ x = Ψ x' := fun x x' =>
    (hΦ.eq_iff x.2 x'.2).trans (hΨ.eq_iff x.2 x'.2).symm
  exact ⟨(isQuotientMap_of_isBookMap hΦ).homeomorphOfKerEq (isQuotientMap_of_isBookMap hΨ) hk,
    fun x hx => Topology.IsQuotientMap.homeomorphOfKerEq_apply (isQuotientMap_of_isBookMap hΦ)
      (isQuotientMap_of_isBookMap hΨ) hk ⟨x, hx⟩⟩

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y] {Z : Type}
  [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z]
  [T2Space Z] {oY : Manifold.Orientation (𝓡 3) Y} {oZ : Manifold.Orientation (𝓡 3) Z}

/-- Two closed connected oriented 3-manifolds with the same open book are diffeomorphic. The
diffeomorphism preserves the orientation if the two maps of the page times the interval reverse it
near one inner point. -/
theorem exists_diffeomorph_of_isBookMap {Φ : ℂ × ℝ → Y} {Ψ : ℂ × ℝ → Z} (hΦ : IsBookMap n φ Φ)
    (hΨ : IsBookMap n φ Ψ) {y₀ : EuclideanSpace ℝ (Fin 3)} (hy₀ : (slab y₀).1 ∈ pageInterior n)
    (hy₀' : (slab y₀).2 ∈ Ioo (0 : ℝ) 1)
    (h : ∀ᶠ y in 𝓝 y₀, ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun y => Φ (slab y)) y ∧
      (Manifold.Orientation.euclidean 3).PreservesAt (-oY) (fun y => Φ (slab y)) y)
    (h' : ∀ᶠ y in 𝓝 y₀, ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun y => Ψ (slab y)) y ∧
      (Manifold.Orientation.euclidean 3).PreservesAt (-oZ) (fun y => Ψ (slab y)) y) :
    ∃ D : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Z, oY.Preserves oZ D := by
  obtain ⟨F, hF⟩ := exists_homeomorph_of_isBookMap hΦ hΨ
  have hloc : ∀ {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
      [IsManifold (𝓡 3) ∞ X] {o : Manifold.Orientation (𝓡 3) X} {f : ℂ × ℝ → X},
      (∀ᶠ y in 𝓝 y₀, ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun y => f (slab y)) y ∧
        (Manifold.Orientation.euclidean 3).PreservesAt o (fun y => f (slab y)) y) →
      ∀ᶠ y in 𝓝 y₀, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (fun y => f (slab y)) y := fun hf => by
    filter_upwards [hf.eventually_nhds] with y hy
    exact hy.self_of_nhds.2.isLocalDiffeomorphAt (BoundarylessManifold.isInteriorPoint' y)
      (hy.mono fun z hz => hz.1)
  have hin : ∀ᶠ y in 𝓝 y₀, slab y ∈ page n ×ˢ Icc (0 : ℝ) 1 := by
    filter_upwards [continuous_slab.fst.continuousAt.eventually_mem
      ((isOpen_pageInterior n).mem_nhds hy₀), continuous_slab.snd.continuousAt.eventually_mem
      (isOpen_Ioo.mem_nhds hy₀')] with y h₁ h₂
    exact ⟨pageInterior_subset_page n h₁, Ioo_subset_Icc_self h₂⟩
  obtain ⟨V, hV, hVo, hyV⟩ := eventually_nhds_iff.1
    ((h.and h').and ((hloc h).and ((hloc h').and hin.eventually_nhds)))
  have hreg : ∀ y ∈ V, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F (Φ (slab y)) := fun y hy =>
    Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (j := fun y => Φ (slab y))
      (j' := fun y => Ψ (slab y)) (w := y) (hV y hy).2.1 (hV y hy).2.2.1
      ((hV y hy).2.2.2.mono fun z hz => hF _ hz)
  have ho : ∀ y ∈ V, oY.PreservesAt oZ F (Φ (slab y)) := fun y hy => by
    rw [← Manifold.Orientation.preservesAt_neg_neg_iff]
    exact (hV y hy).1.1.2.of_comp_right ((hV y hy).1.2.2.congr_of_eventuallyEq
      ((hV y hy).2.2.2.mono fun z hz => (hF _ hz).symm))
      ((hreg y hy).mdifferentiableAt (by simp)) ((hV y hy).2.1.mdifferentiableAt (by simp))
  have hU : IsOpen ((fun y => Φ (slab y)) '' V) := isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨y, hy, rfl⟩
    exact (hV y hy).2.1.map_nhds_eq' ▸ image_mem_map (hVo.mem_nhds hy)
  obtain ⟨D, hD, -, -⟩ := FurtherProofs.InstantonKnot.exists_diffeomorph_of_homeomorph
    (oY := oY) (oZ := oZ) F hU ⟨_, mem_image_of_mem _ hyV⟩ (by
      rintro _ ⟨y, hy, rfl⟩
      exact (hreg y hy).contMDiffAt.contMDiffWithinAt) (by
      rintro _ ⟨y, hy, rfl⟩
      exact ho y hy) isClosed_empty (empty_subset _)
  exact ⟨D, hD⟩

end FurtherProofs.KuperbergHennings

end
