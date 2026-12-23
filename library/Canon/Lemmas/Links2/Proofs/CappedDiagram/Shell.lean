import Canon.Lemmas.Links2.OneDiscCap
import Canon.Lemmas.Sutured.CappedDiagram.Basic
import Canon.Sutured.Models.ShellDiagram

/-!
# The caps of the shell

The proofs close all ends of the surface of a balanced diagram with one connected cap. The surface
of the diagram of the shell with two parallel circles is an annulus. It has two ends, so that this
cap is not a disc.

## Main result

* `Published2.Links.CappedDiagram.compl_target_ne_disc_shell`
-/

open Set Topology Metric Sutured.Shell

namespace Published2.Links.CappedDiagram

/-- The logarithm of the radius is continuous on the annulus. -/
private theorem continuous_logRadius_coe : Continuous fun w : Equator => logRadius (w : ℂ) :=
  continuousOn_logRadius.comp_continuous continuous_subtype_val fun w => w.ne_zero

/-- The part of the annulus on one side of a circle, cut down to an open set that holds the circle,
is not compact. -/
private theorem not_isCompact_side {b : ℝ} {s : Set ℝ} (hs : IsPreconnected s) (hb : b ∈ s)
    (hsc : ¬ IsCompact s) {V : Set Equator} (hV : IsOpen V)
    (hbV : range (equatorCircle 0 b) ⊆ V) :
    ¬ IsCompact ((fun w : Equator => logRadius (w : ℂ)) ⁻¹' s ∩ V) := by
  intro h
  have hray := continuous_equatorRay 1
  suffices hsub : s ⊆ equatorRay 1 ⁻¹' V by
    have : (fun w : Equator => logRadius (w : ℂ)) '' ((fun w => logRadius (w : ℂ)) ⁻¹' s ∩ V) = s :=
      (image_subset_iff.2 fun w hw => hw.1).antisymm fun t ht =>
        ⟨equatorRay 1 t, ⟨by rwa [mem_preimage, logRadius_equatorRay], hsub ht⟩,
          logRadius_equatorRay 1 t⟩
    exact hsc (this ▸ h.image continuous_logRadius_coe)
  intro t ht
  by_contra htV
  obtain ⟨r, hr, hr1, hr2⟩ := hs _ _ (hV.preimage hray) (h.isClosed.preimage hray).isOpen_compl
    (fun r _ => (em (equatorRay 1 r ∈ V)).imp id fun h' h'' => h' h''.2)
    ⟨b, hb, hbV (mem_range_equatorCircle.2 (by rw [logRadius_equatorRay, zero_mul, zero_add]))⟩
    ⟨t, ht, fun h' => htV h'.2⟩
  exact hr2 ⟨by rwa [mem_preimage, logRadius_equatorRay], hr1⟩

/-- A circle of the annulus divides it into two parts whose ends no single disc closes. -/
private theorem compl_target_ne_disc_equator {b : ℝ} {T : Type*} [TopologicalSpace T]
    [CompactSpace T] [T2Space T] (φ : OpenPartialHomeomorph Equator T)
    (hsub : range (equatorCircle 0 b) ⊆ φ.source) {u : ℂ → T} (hu : IsOpenEmbedding u) :
    φ.targetᶜ ≠ u '' closedBall 0 1 := by
  have hr : range (equatorCircle 0 b) = (fun w : Equator => logRadius (w : ℂ)) ⁻¹' {b} :=
    ext fun w => mem_range_equatorCircle.trans (by rw [zero_mul, zero_add]; rfl)
  refine OneDiscCap.compl_target_ne_disc φ
    (isCompact_range (contMDiff_equatorCircle 0 b).continuous) hsub
    ((isOpen_Iio (a := b)).preimage continuous_logRadius_coe)
    ((isOpen_Ioi (a := b)).preimage continuous_logRadius_coe)
    (Disjoint.preimage _ Iio_disjoint_Ioi_same) ?_ ?_ ?_ hu
  · rw [hr, ← preimage_union, ← preimage_compl, Iio_union_Ioi]
  · rw [hr, ← preimage_union, Iio_union_right]
    exact not_isCompact_side isPreconnected_Iic self_mem_Iic
      (fun h => not_bddBelow_Iic b h.bddBelow) φ.open_source hsub
  · rw [hr, ← preimage_union, Ioi_union_left]
    exact not_isCompact_side isPreconnected_Ici self_mem_Ici
      (fun h => not_bddAbove_Ici b h.bddAbove) φ.open_source hsub

/-- **The shell.** The surface of the diagram of the shell with two parallel circles is an annulus,
with two ends. The proofs close both with one cap, so that the cap is never a disc. -/
theorem compl_target_ne_disc_shell {b : ℝ} (hb : |(0 : ℝ)| ≠ |b|)
    {K : Set (diagram 0 b hb).Surface} (C : (diagram 0 b hb).Capping K) {u : ℂ → C.Closed}
    (hu : IsOpenEmbedding u) : C.map.targetᶜ ≠ u '' closedBall 0 1 :=
  compl_target_ne_disc_equator (b := b) C.map (C.lower_mem_source (0 : Fin 1)) hu

end Published2.Links.CappedDiagram
