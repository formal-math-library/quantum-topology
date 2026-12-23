/-
Families of smooth curves in minimal position and the official ones.
-/
import Canon.Lemmas.Links2.Proofs.Surface.MeetsOnce
import Canon.Lemmas.Links2.Proofs.Surface.MinimalPosition

/-!
# Families of curves in minimal position

`Canon.SimpleClosedCurve.IsMinimalFamily` asks that smooth closed curves be pairwise transverse and
in minimal position and that no three of them pass one point.  The official
`Published2.CurvePosition.ArePairwiseMinimal` is about sets of points and asks for topological
crossings only; so it allows smooth curves that are tangent where they cross.

## Main results

* `Published2.Links.CurvePosition.crossAt_of_isTransverse`: smooth transverse curves cross.
* `Published2.Links.CurvePosition.isMinimalFamily_iff`: on a closed connected oriented surface, for
  pairwise transverse curves, both notions agree.
-/

open Set Topology
open scoped Manifold ContDiff

namespace Published2.Links.CurvePosition

open Canon (SimpleClosedCurve)
open Published2.CurvePosition

/-- Transverse smooth curves with finitely many common points cross at each of them in the official
sense. -/
theorem crossAt_of_isTransverse {F : Type*} [TopologicalSpace F] [T2Space F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
    {a b : SimpleClosedCurve (𝓡 2) F} (ht : a.IsTransverse b) (hf : (a.range ∩ b.range).Finite)
    {p : F} (hp : p ∈ a.range ∩ b.range) : CrossAt a.range b.range p := by
  set ψ := MeetsOnce.planeChart p
  have hpψ : p ∈ ψ.source := by simp [ψ, MeetsOnce.planeChart]
  set U : Set F := ((a.range ∩ b.range) \ {p})ᶜ
  have hU : IsOpen U := (hf.subset sdiff_subset).isClosed.isOpen_compl
  have hpU : p ∈ U := fun h => h.2 rfl
  have hab : a.range ∩ U ∩ (b.range ∩ U) = {p} := by
    refine subset_antisymm (fun x hx => ?_) (singleton_subset_iff.2 ⟨⟨hp.1, hpU⟩, hp.2, hpU⟩)
    by_contra h
    exact hx.1.2 ⟨⟨hx.1.1, hx.2.1⟩, h⟩
  refine ⟨hp, U, hU, hpU, MeetsOnce.crossOnce_of_chart ψ (hab ▸ singleton_subset_iff.2 hpψ) ?_⟩
  obtain ⟨⟨s₀, hs⟩, t₀, ht₀⟩ := hp
  obtain ⟨f, hf, hf0, hfa⟩ := MeetsOnce.exists_germ a ψ (s₀ := s₀) (hs ▸ hpψ)
  obtain ⟨g, hg, hg0, hga⟩ := MeetsOnce.exists_germ b ψ (s₀ := t₀) (ht₀ ▸ hpψ)
  have hnear : ∀ c : Set F, ∀ᶠ y in 𝓝 (ψ p),
      (y ∈ ψ '' (ψ.source ∩ (c ∩ U)) ↔ y ∈ ψ '' (ψ.source ∩ c)) := fun c => by
    filter_upwards [(ψ.isOpen_image_source_inter hU).mem_nhds (mem_image_of_mem ψ ⟨hpψ, hpU⟩)]
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨fun h => image_mono (inter_subset_inter_right _ inter_subset_left) h, ?_⟩
    rintro ⟨z, hz, hzx⟩
    obtain rfl := ψ.injOn hz.1 hx.1 hzx
    exact mem_image_of_mem ψ ⟨hz.1, hz.2, hx.2⟩
  refine Surface.crossOnce_of_transverse (x := ψ p) ?_
    ((MeetsOnce.hasStrictDerivAt_planeChart a hs).congr_of_eventuallyEq hf.symm)
    ((MeetsOnce.hasStrictDerivAt_planeChart b ht₀).congr_of_eventuallyEq hg.symm) (hs ▸ hf0)
    (ht₀ ▸ hg0) (MeetsOnce.det_ne_zero_of_span (ht s₀ t₀ (hs.trans ht₀.symm))) ?_ ?_
  · rw [← ψ.injOn.image_inter inter_subset_left inter_subset_left, ← inter_inter_distrib_left, hab,
      inter_eq_right.2 (singleton_subset_iff.2 hpψ), image_singleton]
  · intro ε hε
    filter_upwards [hnear a.range, hs ▸ hfa ε hε] with y h1 h2 using h1.trans h2
  · intro ε hε
    filter_upwards [hnear b.range, ht₀ ▸ hga ε hε] with y h1 h2 using h1.trans h2

/-- **Families in minimal position.**  On a closed connected oriented surface, smooth simple closed
curves form a minimal family in the sense of the proofs exactly when they are pairwise transverse
and their sets of points are pairwise in minimal position in the official sense. -/
theorem isMinimalFamily_iff {F : Type} [TopologicalSpace F] [T2Space F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] [CompactSpace F]
    [ConnectedSpace F] (o : Canon.ManifoldOrientation (𝓡 2) F) {ι : Type*}
    (d : ι → SimpleClosedCurve (𝓡 2) F) :
    SimpleClosedCurve.IsMinimalFamily d ↔ (Pairwise fun i j => (d i).IsTransverse (d j)) ∧
      ArePairwiseMinimal fun i => (d i).range := by
  constructor
  · intro h
    have hfin : ∀ i j, i ≠ j → ((d i).range ∩ (d j).range).Finite := fun i j hij =>
      Canon.finite_inter_range o (h.transverse hij)
    exact ⟨h.transverse, ⟨fun i => Links.Surface.isSimpleClosedCurve_range (d i),
      fun i j hij x => crossAt_of_isTransverse (h.transverse hij) (hfin i j hij),
      fun i j k hij hjk hik => (h.triple i j k hij hik.symm hjk.symm).inter_eq⟩,
      fun i j hij => (isMinimalWith_iff o (hfin i j hij)).1 (h.minimal hij)⟩
  · rintro ⟨ht, h⟩
    exact ⟨ht, fun i j hij => (isMinimalWith_iff o (h.inMinimalPosition i j hij).finite_inter).2
      (h.inMinimalPosition i j hij), fun i j k hij hki hkj =>
        disjoint_iff_inter_eq_empty.2 (h.inter_eq_empty i j k hij hkj.symm hki.symm)⟩

end Published2.Links.CurvePosition
