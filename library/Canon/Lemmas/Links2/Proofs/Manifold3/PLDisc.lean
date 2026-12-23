import Canon.Lemmas.TopManifold.Boundary
import Canon.Manifold3.EssentialDisc
import Canon.Other.Proofs.Lemmas.Manifold.PL.PLBall
import Canon.Other.Proofs.Lemmas.Manifold.PL.TopologicalChart

/-!
# Piecewise-linear proper discs and properly embedded discs

`Canon.IsPLDiscIn X R j` says that `j` is a piecewise-linear disc of the subset `X` of a vector
space which meets the boundary of `X` exactly in its rim, and that the rim lies in `R`.  The
official notion is `Manifold3.IsProperDisc D`, for discs without a parametrisation in a 3-manifold
with boundary.

## Main results

* `Published2.Links.PLDisc.mem_plBoundary_iff`: the boundary of a piecewise-linear manifold in a
  vector space is its boundary as a topological manifold.
* `Published2.Links.PLDisc.isPLDiscIn_iff`: for every piecewise-linear 3-manifold `X`, the maps of
  `IsPLDiscIn X R` are the piecewise-linear parametrisations of the properly embedded discs of `X`
  whose boundary circle lies in `R`.
-/

open Set Metric Topology Canon

namespace Published2.Links.PLDisc

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The boundary points of a piecewise-linear `n`-manifold `X` in a vector space are the points of
its boundary as a topological `n`-manifold. -/
theorem mem_plBoundary_iff {n : ℕ} [NeZero n] {X : Set E} (hX : IsPLManifoldSet n X) (x : X) :
    (x : E) ∈ plBoundary n X ↔ x ∈ TopManifold.boundary n X := by
  obtain ⟨U, f, hf, hxU⟩ := hX x x.2
  obtain ⟨e, hes, hev⟩ := hf.exists_halfSpace_chart x
  have he : x ∈ e.source := hes ▸ hxU
  rw [hf.mem_plBoundary_iff ⟨x.2, hxU⟩, TopManifold.mem_boundary_iff_of_mem_source e he,
    show (e x).1 0 = f x 0 from congrFun (hev x he) 0]

/-- The closed unit disc is homeomorphic to the standard piecewise-linear 2-ball, the unit circle
going to the standard piecewise-linear 1-sphere. -/
theorem exists_homeomorph_plBall : ∃ e : closedBall (0 : ℂ) 1 ≃ₜ plBall 2,
    ∀ z, (e z : Fin 2 → ℝ) ∈ plSphere 1 ↔ ‖(z : ℂ)‖ = 1 := by
  let L : (Fin 2 → ℝ) ≃L[ℝ] ℂ := (EuclideanSpace.equiv (Fin 2) ℝ).symm.trans
    Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv
  have hint : interior (L '' plBall 2) = L '' ball 0 1 := by
    rw [show L '' plBall 2 = L.toHomeomorph '' plBall 2 from rfl, ← L.toHomeomorph.image_interior,
      plBall_eq_closedBall, interior_closedBall _ one_ne_zero]
    rfl
  have hfr : frontier (L '' plBall 2) = L '' plSphere 1 := by
    rw [show L '' plBall 2 = L.toHomeomorph '' plBall 2 from rfl, ← L.toHomeomorph.image_frontier,
      plBall_eq_closedBall, frontier_closedBall _ one_ne_zero, plSphere_eq_sphere]
    rfl
  have hc : IsCompact (L '' plBall 2) := (isCompact_plBall 2).image L.continuous
  obtain ⟨h, -, hcl, hs⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    ((convex_plBall 2).linear_image L.toLinearMap)
    (by
      change (interior (L '' plBall 2)).Nonempty
      rw [hint]; exact (nonempty_ball.2 one_pos).image _) hc.isBounded
  change h '' closure (L '' plBall 2) = _ at hcl
  change h '' frontier (L '' plBall 2) = _ at hs
  rw [hc.isClosed.closure_eq, image_image] at hcl
  rw [hfr, image_image] at hs
  let k : (Fin 2 → ℝ) ≃ₜ ℂ := L.toHomeomorph.trans h
  let e : plBall 2 ≃ₜ closedBall (0 : ℂ) 1 := (k.image (plBall 2)).trans (Homeomorph.setCongr hcl)
  refine ⟨e.symm, fun z => ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective z
  rw [e.symm_apply_apply, ← k.injective.mem_set_image, ← mem_sphere_zero_iff_norm, ← hs]
  rfl

/-- Every homeomorphism of the closed unit disc respects the unit circle. -/
theorem norm_eq_one_iff (θ : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1)
    (z : closedBall (0 : ℂ) 1) : ‖(θ z : ℂ)‖ = 1 ↔ ‖(z : ℂ)‖ = 1 := by
  have h := congrArg (z ∈ ·) (TopManifold.preimage_boundary (n := 2) θ)
  simpa [TopManifold.boundary_complexClosedBall] using h

/-- Let `X` be a piecewise-linear 3-manifold with boundary in a vector space and `R` any subset.
Then `IsPLDiscIn X R j` holds exactly for the injective piecewise-linear maps `j` of the standard
2-ball whose image is a disc `D` properly embedded in `X`, in the official sense, with boundary
circle `D ∩ ∂X` in `R`. -/
theorem isPLDiscIn_iff {X R : Set E} (hX : IsPLManifoldSet 3 X) {j : (Fin 2 → ℝ) → E} :
    IsPLDiscIn X R j ↔ IsPiecewiseAffineOn j (plBall 2) ∧ InjOn j (plBall 2) ∧
      ∃ D : Set X, Manifold3.IsProperDisc D ∧ Subtype.val '' D = j '' plBall 2 ∧
        Subtype.val '' (D ∩ TopManifold.boundary 3 X) ⊆ R := by
  obtain ⟨e, he⟩ := exists_homeomorph_plBall
  have := isCompact_iff_compactSpace.1 (isCompact_plBall 2)
  -- a parametrisation of a subset of `X` by the square is an embedding
  have hemb : ∀ hj : MapsTo j (plBall 2) X, IsPiecewiseAffineOn j (plBall 2) →
      InjOn j (plBall 2) → IsEmbedding fun x : plBall 2 => (⟨j x, hj x.2⟩ : X) := fun hj hc hi =>
    (Continuous.isClosedEmbedding
      ((continuousOn_iff_continuous_domRestrict.1 hc.1).subtype_mk fun x => hj x.2)
      fun x y h => Subtype.ext (hi x.2 y.2 (congrArg Subtype.val h))).isEmbedding
  constructor
  · intro h
    refine ⟨h.isPiecewiseAffineOn, h.injOn, Subtype.val ⁻¹' (j '' plBall 2),
      ⟨_, (hemb h.mapsTo h.isPiecewiseAffineOn h.injOn).comp e.isEmbedding, ?_, ?_⟩, ?_, ?_⟩
    · rw [range_comp, e.surjective.range_eq, image_univ]
      ext x
      simp [Subtype.ext_iff]
    · ext z
      rw [mem_preimage, ← mem_plBoundary_iff hX, mem_ofPred_eq, ← he,
        ← h.injOn.mem_image_iff (plSphere_subset_plBall 1) (e z).2, ← h.inter_plBoundary]
      exact (and_iff_right (mem_image_of_mem j (e z).2)).symm
    · rw [Subtype.image_preimage_val, inter_eq_right]
      exact h.mapsTo.image_subset
    · rintro _ ⟨x, ⟨hx, hxb⟩, rfl⟩
      exact h.rim_subset (h.inter_plBoundary ▸ ⟨hx, (mem_plBoundary_iff hX x).2 hxb⟩)
  · rintro ⟨hc, hi, D, ⟨f, hf, rfl, hb⟩, hD, hR⟩
    have hm : MapsTo j (plBall 2) X := fun x hx => by
      obtain ⟨y, -, hy⟩ := hD.superset (mem_image_of_mem j hx)
      exact hy ▸ y.2
    have hg := hemb hm hc hi
    have hgr : range (fun x : plBall 2 => (⟨j x, hm x.2⟩ : X)) = range f := by
      ext x
      rw [← Subtype.val_injective.mem_set_image (s := range f), hD]
      simp [Subtype.ext_iff]
    let θ : plBall 2 ≃ₜ closedBall (0 : ℂ) 1 :=
      hg.toHomeomorph.trans ((Homeomorph.setCongr hgr).trans hf.toHomeomorph.symm)
    have hθ : ∀ x : plBall 2, f (θ x) = ⟨j x, hm x.2⟩ := fun x =>
      congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply _)
    have key : ∀ x (hx : x ∈ plBall 2), j x ∈ plBoundary 3 X ↔ x ∈ plSphere 1 := fun x hx => by
      rw [mem_plBoundary_iff hX ⟨j x, hm hx⟩, ← hθ ⟨x, hx⟩, ← mem_preimage, hb, mem_ofPred_eq,
        show θ ⟨x, hx⟩ = (e.trans θ) (e.symm ⟨x, hx⟩) by simp, norm_eq_one_iff, ← he]
      simp
    have hrim : j '' plBall 2 ∩ plBoundary 3 X = j '' plSphere 1 := by
      ext y
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hxb⟩
        exact mem_image_of_mem j ((key x hx).1 hxb)
      · rintro ⟨x, hx, rfl⟩
        exact ⟨mem_image_of_mem j hx.1, (key x hx.1).2 hx⟩
    refine ⟨hc, hi, hm, hrim, ?_⟩
    rw [← hrim]
    rintro y ⟨hy, hyb⟩
    obtain ⟨x, hx, rfl⟩ := hD.superset hy
    exact hR (mem_image_of_mem _ ⟨hx, (mem_plBoundary_iff hX x).1 hyb⟩)

end Published2.Links.PLDisc
