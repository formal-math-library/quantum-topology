/-
The two halves of a space with an intersection that carries the fundamental groupoid.
-/
import Canon.Lemmas.FloerApplications.FibredDetection.Slide
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Halves

Let the intersection of two open sets be an equivalence into their union.  Then it is one into
each of them: cocycles on one half are continued over the other by that of the union.  So a level
that carries the fundamental group of a space with two ends carries that of both of its sides.

## Main results

* `FurtherTheorems.ZeroSurgery.isGroupoidEquiv_of_common`
* `FurtherTheorems.ZeroSurgery.isGroupoidEquiv_half`
-/

open Set Topology unitInterval VanKampen FarFloer.FibredDetection

namespace FurtherTheorems.ZeroSurgery

variable {X : Type} [TopologicalSpace X] {A B C U V : Set X}

/-- If two sets, one in the other, are equivalences into a third, the smaller one is one into the
larger. -/
theorem isGroupoidEquiv_of_common (hA : IsGroupoidEquiv A C) (hB : IsGroupoidEquiv B C)
    (hAB : A ⊆ B) : IsGroupoidEquiv A B where
  subset := hAB
  joined b hb := by
    obtain ⟨a, ha, η, hη⟩ := hA.joined b (hB.subset hb)
    obtain ⟨q, hq, -⟩ := hB.onto hb (hAB ha) η hη
    exact ⟨a, ha, q, hq⟩
  onto ha ha' p hp := by
    obtain ⟨q, hq, hpq⟩ := hA.onto ha ha' p fun t => hB.subset (hp t)
    exact ⟨q, hq, hB.homotopicIn hp (fun t => hAB (hq t)) hpq⟩
  extends' hΦ := by
    obtain ⟨Ψ, hΨ, h⟩ := hA.extends' hΦ
    exact ⟨Ψ, hΨ.mono hB.subset, h⟩

/-- A path in the union of two open sets from a point of the one to a common point gives a path in
the one from its start to a common point. -/
theorem exists_path_inter (hU : IsOpen U) (hV : IsOpen V) {v a : X} (hv : v ∈ V) (η : Path v a)
    (hη : ∀ t, η t ∈ U ∪ V) (ha : a ∈ U ∩ V) : ∃ b ∈ U ∩ V, ∃ ξ : Path v b, ∀ t, ξ t ∈ V := by
  by_contra hno
  have hJ : ∀ y, JoinedIn V v y → y ∉ U := fun y hy hyU =>
    hno ⟨y, ⟨hyU, hy.mem.2⟩, hy.somePath, hy.somePath_mem⟩
  have : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  have hstep : ∀ s : I, η s ∈ V → ∀ᶠ t in 𝓝 s, JoinedIn V (η s) (η t) := fun s hs => by
    obtain ⟨W, ⟨hW, hsW⟩, hWV⟩ := (LocallyPathConnectedSpace.path_connected_basis s).mem_iff.1
      ((hV.preimage η.continuous).mem_nhds hs)
    filter_upwards [hW] with t ht
    exact ((hsW.joinedIn s (mem_of_mem_nhds hW) t ht).map_continuousOn
      η.continuous.continuousOn).mono (image_subset_iff.2 hWV)
  have hclopen : IsClopen {t : I | JoinedIn V v (η t)} := by
    refine ⟨isClosed_iff_clusterPt.2 fun s hs => ?_, isOpen_iff_mem_nhds.2 fun s hs => ?_⟩
    · have hfr := clusterPt_principal_iff_frequently.1 hs
      rcases hη s with h | h
      · obtain ⟨t, ht, htU⟩ := (hfr.and_eventually
          ((hU.preimage η.continuous).mem_nhds h)).exists
        exact absurd htU (hJ _ ht)
      · obtain ⟨t, ht, hst⟩ := (hfr.and_eventually (hstep s h)).exists
        exact ht.trans hst.symm
    · filter_upwards [hstep s hs.mem.2] with t ht
      exact hs.trans ht
  have h1 : (1 : I) ∈ {t : I | JoinedIn V v (η t)} := by
    rw [hclopen.eq_univ ⟨0, by simpa using JoinedIn.refl hv⟩]
    exact mem_univ _
  exact hJ _ h1 (by simpa using ha.1)

/-- **Halves.**  If the intersection of two open sets is an equivalence into their union, it is one
into each of them. -/
theorem isGroupoidEquiv_half (hU : IsOpen U) (hV : IsOpen V)
    (h : IsGroupoidEquiv (U ∩ V) (U ∪ V)) : IsGroupoidEquiv (U ∩ V) V := by
  refine isGroupoidEquiv_of_common h ?_ inter_subset_right
  refine { h.toIsGroupoidOnto.of_between inter_subset_right subset_union_right fun v hv => ?_ with
    extends' := fun {H} _ Φ hΦ => ?_ }
  · obtain ⟨a, ha, η, hη⟩ := h.joined v (.inr hv)
    exact exists_path_inter hU hV hv η hη ha
  · obtain ⟨Ψ, hΨ, hΨe⟩ := h.extends' (hΦ.mono inter_subset_right)
    obtain ⟨Θ, hΘ, -, hΘV⟩ := exists_isCocycleOn_union_of_eq hU hV (hΨ.mono subset_union_left) hΦ
      fun p hpU hpV => hΨe p fun t => ⟨hpU t, hpV t⟩
    exact ⟨Θ, hΘ, hΘV⟩

end FurtherTheorems.ZeroSurgery
