/-
The points of a foam at which all axes vanish.
-/
import Canon.Lemmas.FurtherProofs.ConicalBifolds.FoamTetrahedra
import Canon.Lemmas.FurtherProofs.ConicalBifolds.Restrict
import Canon.Lemmas.FurtherProofs.ConicalBifolds.SeamAxes

/-!
# The axes at the points of a foam

On a facet two of the axes of a bifold vanish, on a seam three.  So all of them vanish only at the
tetrahedral points.

## Main results

* `FoamBifolds.IsSurfaceAt.injectsAt`: surfaces inject into the plane.
* `FoamBifolds.exists_toCylinder_eq_of_card_eq_four`: points at which all axes vanish.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb

noncomputable section

namespace FoamBifolds

/-- **Surfaces** inject into the plane near each point. -/
theorem IsSurfaceAt.injectsAt {S : Set SpaceTime} {p : SpaceTime} (h : IsSurfaceAt S p) :
    InjectsAt (ℝ × ℝ) S p := by
  obtain ⟨f, hf, hs⟩ := h
  have h1 : HasStrictFDerivAt f (fderiv ℝ f p) p :=
    hf.self_of_nhds.1.hasStrictFDerivAt (by simp)
  have hr : (fderiv ℝ f p).range = ⊤ := LinearMap.range_eq_top.2 hs
  let φ := h1.implicitToOpenPartialHomeomorph f _ hr
  have hφ (q) : (φ q).1 = f q := h1.implicitToOpenPartialHomeomorph_fst hr q
  let e : (fderiv ℝ f p).ker ≃L[ℝ] ℝ × ℝ := .ofFinrankEq (by
    have h2 := (fderiv ℝ f p).toLinearMap.finrank_range_add_finrank_ker
    rw [show (fderiv ℝ f p).toLinearMap.range = ⊤ from hr, finrank_top,
      Complex.finrank_real_complex] at h2
    simp at h2 ⊢
    omega)
  refine ⟨φ.source ∩ {q | f q = 0 ↔ q ∈ S}, inter_mem (φ.open_source.mem_nhds
    (h1.mem_implicitToOpenPartialHomeomorph_source hr)) (hf.mono fun q hq => hq.2),
      fun q => e (φ q).2, e.continuous.comp_continuousOn
        (φ.continuousOn.mono fun q hq => hq.1.1).snd, fun q hq q' hq' h => ?_⟩
  exact φ.injOn hq.1.1 hq'.1.1 (Prod.ext (((hφ q).trans (hq.1.2.2 hq.2)).trans
    ((hφ q').trans (hq'.1.2.2 hq'.2)).symm) (e.injective h))

variable {K₀ K₁ : Web} {F : Foam K₀ K₁} {r₀ r₁ : ℝ} {ρ : ℝ → ℝ}
  {A : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod (𝓡 3)) CylinderSpace (foamSharpSet F ρ)} {i : A.Index}
  {x : Coord 4}

/-- **All axes vanish** at the tetrahedral points only. -/
theorem exists_toCylinder_eq_of_card_eq_four (hρ : IsBallPath F r₀ r₁ ρ) (hx : x ∈ A.domain i)
    (h : {k ∈ A.axes i | x k = 0}.card = 4) :
    ∃ q ∈ F.tetrahedralPoints, toCylinder q = A.chart i x := by
  have h1 (k : Fin 4) : k ∈ A.axes i ∧ x k = 0 := Finset.mem_filter.1
    ((Finset.eq_univ_of_card _ h).ge (Finset.mem_univ k))
  have hS : A.chart i x ∈ foamSharpSet F ρ := (A.chart_mem_iff i x hx).2 fun hf => by
    have h2 := congrFun (hf (Pi.mulSingle 0 (-1) * Pi.mulSingle 1 (-1))
      ⟨fun k hk => (hk (h1 k).1).elim, by simp [Finset.prod_mul_distrib]⟩
        (by ext k; simp [signAct, (h1 k).2])) 0
    simp at h2
  obtain ⟨q, hq⟩ := (mem_range_toCylinder_or (F := F) hρ.2.1 (A.chart i x)).resolve_right
    fun h => h.2 hS
  obtain ⟨B, -⟩ := exists_restrict (A := A) isLocalDiffeomorph_toCylinder injective_toCylinder
  obtain ⟨j, z, hz, hzq⟩ := B.exists_chart q
  have hqS : B.chart j z ∈ toCylinder ⁻¹' foamSharpSet F ρ := by
    rwa [hzq, mem_preimage, hq]
  let e : OpenPartialHomeomorph SpaceTime CylinderSpace :=
    (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      isLocalDiffeomorph_toCylinder.contMDiff.continuous injective_toCylinder
        isLocalDiffeomorph_toCylinder.isOpenMap).toOpenPartialHomeomorph toCylinder
  have h2 := (card_eq_card (e := e) (fun _ _ => .rfl) hz trivial hqS hx (hzq ▸ hq.symm)).trans h
  have h3 : ¬IsSurfaceAt (toCylinder ⁻¹' foamSharpSet F ρ) q := fun h3 => by
    rw [card_axes_eq hz hqS, if_pos (hzq ▸ h3.injectsAt)] at h2
    simp at h2
  have h4 {Z} : ¬IsSeamAt (toCylinder ⁻¹' foamSharpSet F ρ) Z q := fun h4 => by
    rw [card_eq_three h4 hz hzq] at h2
    simp at h2
  obtain ⟨h5, h6⟩ := mem_carrier_of_mem_corners hρ ⟨hzq ▸ hqS, h3, h4⟩
  have h7 {Y} := (hasLocalModel_preimage_toCylinder_iff hρ h5 h6 (X := Y)).2
  obtain h8 | ⟨d, hd, hd', h8⟩ | h8 := F.model q h5 h6.1 h6.2
  · exact (h3 (isSurfaceAt_of_facetModel (h7 h8))).elim
  · exact (h4 (isSeamAt_of_seamModel hd hd' (h7 h8))).elim
  · exact ⟨q, ⟨h5, h6, h8⟩, hq⟩

end FoamBifolds
