/-
The solid torus with tunnels and the official standard handlebody.
-/
import Canon.Lemmas.SharedLemmasB.Proofs.StandardHandlebody
import Canon.Lemmas.Manifold3.SmoothHandlebody
import Canon.Lemmas.Manifold3.SmoothHandlebodyModel
import Canon.Lemmas.Manifold3.TunnelFilling.Neighbourhood
import Canon.Lemmas.Topology.InteriorInvariance
import Canon.Surface.Basic.Witnesses.Genus

/-!
# The reference solid torus with tunnels is the standard handlebody

The proofs about tunnels of knots use one subset of `ℝ³` as a model, the solid torus whose hole is
bridged by `t` tunnels.  It is homeomorphic to the official standard handlebody of genus `t + 1`,
the closed ball without `t + 1` vertical tunnels, boundary surface going to boundary surface, and
to no standard handlebody of another genus.

## Main results

* `Published2.Links.Handlebody.exists_homeomorph_refBody`: the homeomorphism.
* `Published2.Links.Handlebody.nonempty_homeomorph_refBody_iff`: the genus is `t + 1`.
-/

open Set Metric Manifold3 Manifold3.TunnelFilling

namespace Published2.Links.Handlebody

/-- Two closed subsets of `ℝ³` that are homeomorphic have corresponding frontiers. -/
theorem mem_frontier_iff {A B : Set (EuclideanSpace ℝ (Fin 3))} (hA : IsClosed A)
    (hB : IsClosed B) (e : A ≃ₜ B) (x : A) :
    (x : EuclideanSpace ℝ (Fin 3)) ∈ frontier A ↔ (e x : EuclideanSpace ℝ (Fin 3)) ∈ frontier B := by
  have hc : ∀ x : EuclideanSpace ℝ (Fin 3), ∃ φ : OpenPartialHomeomorph
      (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)), x ∈ φ.source := fun x =>
    ⟨OpenPartialHomeomorph.refl _, trivial⟩
  rw [hA.frontier_eq, hB.frontier_eq, mem_sdiff, mem_sdiff,
    Brouwer.mem_interior_iff_of_homeomorph rfl hc hc e x]
  exact and_congr_left fun _ => iff_of_true x.2 (e x).2

/-- Two closed subsets of `ℝ³` that are homeomorphic have homeomorphic frontiers. -/
theorem nonempty_homeomorph_frontier {A B : Set (EuclideanSpace ℝ (Fin 3))} (hA : IsClosed A)
    (hB : IsClosed B) (e : A ≃ₜ B) : Nonempty (frontier A ≃ₜ frontier B) :=
  ⟨{ toFun := fun x => ⟨e ⟨x, hA.frontier_subset x.2⟩, (mem_frontier_iff hA hB e _).1 x.2⟩
     invFun := fun y => ⟨e.symm ⟨y, hB.frontier_subset y.2⟩,
       (mem_frontier_iff hB hA e.symm _).1 y.2⟩
     left_inv := fun x => Subtype.ext (by simp)
     right_inv := fun y => Subtype.ext (by simp)
     continuous_toFun := (continuous_subtype_val.comp (e.continuous.comp
       (continuous_subtype_val.subtype_mk _))).subtype_mk _
     continuous_invFun := (continuous_subtype_val.comp (e.symm.continuous.comp
       (continuous_subtype_val.subtype_mk _))).subtype_mk _ }⟩

/-- The smooth standard handlebody, whose thickness tends to zero at the rim, and the standard
handlebody, a ball with tunnels, are homeomorphic. -/
theorem nonempty_homeomorph_smoothHandlebody (g : ℕ) :
    Nonempty (smoothHandlebody g ≃ₜ standardHandlebody g) := by
  obtain ⟨e, -⟩ := exists_homeomorph_smoothHandlebody_handlebody g
  obtain ⟨d⟩ := Bridge.nonempty_handlebody_homeomorph_standardHandlebody g
  obtain ⟨Θ, hΘ⟩ := SharedLemmasB.exists_homeomorph_standardHandlebody g
  exact ⟨(e.trans d).trans (Θ.subtype fun x => (hΘ x).symm).symm⟩

/-- The standard handlebody is closed. -/
theorem isClosed_standardHandlebody (g : ℕ) : IsClosed (standardHandlebody g) := by
  obtain ⟨e⟩ := nonempty_homeomorph_smoothHandlebody g
  have : CompactSpace (smoothHandlebody g) :=
    isCompact_iff_compactSpace.1 (isCompact_smoothHandlebody g)
  exact (isCompact_iff_compactSpace.2 e.compactSpace).isClosed

/-- An embedded smooth handlebody is homeomorphic to the standard handlebody of its genus. -/
theorem nonempty_homeomorph_of_isSmoothHandlebody {g : ℕ} {H : Set (EuclideanSpace ℝ (Fin 3))}
    (h : IsSmoothHandlebody g H) : Nonempty (H ≃ₜ standardHandlebody g) := by
  obtain ⟨f, hf, hinj, rfl⟩ := h
  obtain ⟨e⟩ := nonempty_homeomorph_smoothHandlebody g
  have : CompactSpace (smoothHandlebody g) :=
    isCompact_iff_compactSpace.1 (isCompact_smoothHandlebody g)
  let d : smoothHandlebody g ≃ₜ f '' smoothHandlebody g :=
    Continuous.homeoOfEquivCompactToT2 (f := (hinj.bijOn_image).equiv f)
      (hf.contMDiffOn.continuousOn.domRestrict.subtype_mk _)
  exact ⟨d.symm.trans e⟩

/-- The solid torus with `t` tunnels is closed. -/
theorem isClosed_refBody (t : ℕ) : IsClosed (refBody t) := by
  obtain ⟨f, hf, -, h⟩ := isSmoothHandlebody_refBody t
  rw [← h]
  exact ((isCompact_smoothHandlebody _).image_of_continuousOn hf.contMDiffOn.continuousOn).isClosed

/-- The reference solid torus with `t` tunnels of the proofs is the official standard handlebody of
genus `t + 1`: there is a homeomorphism, and it carries boundary surface to boundary surface. -/
theorem exists_homeomorph_refBody (t : ℕ) :
    ∃ e : refBody t ≃ₜ standardHandlebody (t + 1), ∀ x : refBody t,
      (x : EuclideanSpace ℝ (Fin 3)) ∈ frontier (refBody t) ↔
        (e x : EuclideanSpace ℝ (Fin 3)) ∈ frontier (standardHandlebody (t + 1)) := by
  obtain ⟨e⟩ := nonempty_homeomorph_of_isSmoothHandlebody (isSmoothHandlebody_refBody t)
  exact ⟨e, mem_frontier_iff (isClosed_refBody t) (isClosed_standardHandlebody _) e⟩

/-- The reference solid torus with `t` tunnels of the proofs is homeomorphic to the official
standard handlebody of genus `g` exactly when `g = t + 1`. -/
theorem nonempty_homeomorph_refBody_iff (t g : ℕ) :
    Nonempty (refBody t ≃ₜ standardHandlebody g) ↔ g = t + 1 := by
  refine ⟨fun ⟨e⟩ => ?_, ?_⟩
  · obtain ⟨d⟩ := nonempty_homeomorph_smoothHandlebody g
    obtain ⟨a⟩ := nonempty_homeomorph_frontier (isClosed_smoothHandlebody g) (isClosed_refBody t)
      (d.trans e.symm)
    obtain ⟨b⟩ := (isSmoothHandlebody_refBody t).nonempty_homeomorph_frontier
    rw [frontier_smoothHandlebody] at a
    exact Surface.eq_of_homeomorph_standard (a.trans b)
  · rintro rfl
    exact ⟨(exists_homeomorph_refBody t).choose⟩

end Published2.Links.Handlebody
