/-
Seifert surfaces of links of the 3-sphere in a rotated stereographic chart.
-/
import Canon.Knot.SeifertSurface
import Canon.Lemmas.Checks.Knot.SphereRotation
import Canon.Lemmas.Knot.SeifertIsotopy
import Canon.Lemmas.Knot.StereographicParallel
import Canon.Lemmas.StandardForms.Blanchfield.PushOffChart
import Canon.Lemmas.Topology.SuperlevelComponent

/-!
# Seifert surfaces of links in a rotated chart

Let `R` be a rotation of `ℝ⁴`.  The map `x ↦ R (stereoInv x)` shows a link of the 3-sphere that
avoids the point `R e₃` as a link of `ℝ³`, and the Seifert surfaces that avoid this point as Seifert
surfaces of that link.

## Main results

* `Knot.Link.exists_rotated_chart`: the rotation and the link of `ℝ³`.
* `Knot.Link.IsSeifertSurface.exists_space`, `Knot.Link.IsSeifertSurface.exists_sphere`: surfaces.
-/

open Metric Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Knot.Link

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- A Seifert surface of a link is not the whole ambient manifold. -/
theorem IsSeifertSurface.ne_univ {M : Type*} [TopologicalSpace M] [Nonempty M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {K : Link (𝓡 3) M n} {F : Set M}
    (h : K.IsSeifertSurface F) : F ≠ univ := by
  rintro rfl
  obtain ⟨p⟩ := ‹Nonempty M›
  have key : ∀ φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)), p ∈ φ.source →
      (∀ y ∈ φ.target, y 0 = 0) → False := fun φ hp h0 => by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 φ.open_target (φ p) (φ.map_source hp)
    have h1 := h0 (φ p + EuclideanSpace.single 0 (ε / 2)) (hball (by
      simpa [mem_ball, dist_eq_norm, abs_of_pos hε] using half_lt_self hε))
    simp [h0 _ (φ.map_source hp), hε.ne'] at h1
  by_cases hp : p ∈ K.carrier
  · obtain ⟨φ, -, hpφ, hF, -⟩ := h.2.2.1 p hp
    rw [inter_univ, φ.image_source_eq_target] at hF
    exact key φ hpφ fun y hy => (hF ▸ hy : y ∈ φ.target ∩ _).2.1
  · obtain ⟨φ, -, hpφ, hF⟩ := h.2.1 p ⟨mem_univ p, hp⟩
    rw [inter_univ, φ.image_source_eq_target] at hF
    exact key φ hpφ fun y hy => (hF ▸ hy : y ∈ φ.target ∩ _).2

/-- **A rotated chart.**  A link of the 3-sphere that misses a point is the image of a link of `ℝ³`
under a rotation of the inverse stereographic projection. -/
theorem exists_rotated_chart {q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hq : q ∉ L.carrier) :
    ∃ (R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
      (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n),
      LinearMap.det (R.toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4))
        = 1 ∧ R (EuclideanSpace.single 3 1) = q ∧
      ∀ i s, (L i s : EuclideanSpace ℝ (Fin 4)) = R (stereoInv (k i s)) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨R, hdet, hRq⟩ := StandardForms.Blanchfield.exists_rotation_pole q
  obtain ⟨k, hk, -⟩ := (L.rotate R.symm).exists_toSphere_eq fun i t h => hq (by
    have h1 : (L i t : EuclideanSpace ℝ (Fin 4)) = R (spherePole : EuclideanSpace ℝ (Fin 4)) := by
      rw [← h, coe_rotate_apply, LinearIsometryEquiv.apply_symm_apply]
    rw [← Subtype.ext (h1.trans hRq)]
    exact L.apply_mem_carrier i t)
  refine ⟨R, k, hdet, hRq, fun i s => ?_⟩
  rw [← toSphere_apply, hk, coe_rotate_apply, LinearIsometryEquiv.apply_symm_apply]

/-- A link of the sphere that a rotated chart shows as a link of `ℝ³` is isotopic to the image of
this link in the sphere. -/
theorem isotopicB_toSphere_of_rotated_chart
    {R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hdet : LinearMap.det
      (R.toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = 1)
    (hk : ∀ i s, (L i s : EuclideanSpace ℝ (Fin 4)) = R (stereoInv (k i s))) :
    L.IsotopicB k.toSphere := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have e : L = k.toSphere.rotate R := Link.ext fun i t => Subtype.ext (hk i t)
  rw [e]
  exact Checks.SphereRotation.isotopic_rotate_of_det_eq_one (n := 3) k.toSphere R hdet

variable {R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)}

/-- A rotated chart is an embedding. -/
theorem isEmbedding_rotated_chart [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1)]
    (R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) :
    IsEmbedding fun x => Manifold.sphereDiffeomorph (n := 3) R (stereoInv x) :=
  (Manifold.sphereDiffeomorph (n := 3) R).toHomeomorph.isEmbedding.comp isEmbedding_stereoInv

/-- The Seifert surfaces of a link in a rotated chart are the Seifert surfaces of the link of the
chart. -/
theorem isSeifertSurface_image_rotated_chart_iff
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1)]
    (hk : ∀ i s, (L i s : EuclideanSpace ℝ (Fin 4)) = R (stereoInv (k i s)))
    {S : Set (EuclideanSpace ℝ (Fin 3))} :
    L.IsSeifertSurface ((fun x => Manifold.sphereDiffeomorph (n := 3) R (stereoInv x)) '' S) ↔
      k.IsSeifertSurface S := by
  set Ψ := Manifold.sphereDiffeomorph (n := 3) R
  set j : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun x => Ψ (stereoInv x)
  have hj : IsEmbedding j := isEmbedding_rotated_chart R
  have hcar : L.carrier = j '' k.carrier := by
    rw [Link.carrier, Link.carrier, image_iUnion]
    refine iUnion_congr fun i => ?_
    rw [← range_comp]
    exact congrArg range (funext fun s => Subtype.ext (hk i s))
  have himage : ∀ T : Set (EuclideanSpace ℝ (Fin 3)), j '' T = Ψ '' (stereoInv '' T) := fun T =>
    (image_image _ _ T).symm
  have hback : ∀ T : Set (EuclideanSpace ℝ (Fin 3)), stereoInv ⁻¹' (Ψ.symm '' (j '' T)) = T := by
    intro T
    rw [himage, image_image]
    simp only [Ψ.symm_apply_apply, image_id']
    exact preimage_image_eq T stereoInv_injective
  have hback' : ∀ x, Ψ.symm (j x) = stereoInv x := fun x => Ψ.symm_apply_apply _
  have hsurf : ∀ x, IsSurfaceAt (j '' S) (j x) ↔ IsSurfaceAt S x := fun x =>
    ⟨fun h => by
      have h1 := (h.image Ψ.symm le_top)
      rw [hback'] at h1
      simpa only [hback] using h1.preimage_stereoInv, fun h => by
      rw [himage]
      exact h.stereoInv_image.image Ψ le_top⟩
  have hedge : ∀ x, IsSurfaceWithEdgeAt (j '' S) (j '' k.carrier) (j x) ↔
      IsSurfaceWithEdgeAt S k.carrier x := fun x =>
    ⟨fun h => by
      have h1 := (h.image Ψ.symm le_top)
      rw [hback'] at h1
      simpa only [hback] using h1.preimage_stereoInv, fun h => by
      rw [himage, himage]
      exact h.stereoInv_image.image Ψ le_top⟩
  refine and_congr hj.isInducing.isCompact_iff.symm (and_congr ?_ (and_congr ?_ ?_))
  · rw [hcar, ← image_sdiff hj.injective, forall_mem_image]
    exact forall₂_congr fun x _ => hsurf x
  · rw [hcar, forall_mem_image]
    exact forall₂_congr fun x _ => hedge x
  · rw [forall_mem_image]
    refine forall₂_congr fun x _ => exists₂_congr fun g b => and_congr_right fun _ => ?_
    rw [← hj.image_connectedComponentIn_eq]
    exact ⟨fun h => h.of_homeomorph (hj.homeomorphImage _).symm,
      fun h => h.of_homeomorph (hj.homeomorphImage _)⟩

/-- **From the sphere to space.**  A Seifert surface of a link of the 3-sphere that misses the pole
of a rotated chart is the image of a Seifert surface of the link of `ℝ³`. -/
theorem IsSeifertSurface.exists_space
    (hk : ∀ i s, (L i s : EuclideanSpace ℝ (Fin 4)) = R (stereoInv (k i s)))
    {F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hF : L.IsSeifertSurface F)
    (hR : ∀ x ∈ F, (x : EuclideanSpace ℝ (Fin 4)) ≠ R (EuclideanSpace.single 3 1)) :
    ∃ (S : Set (EuclideanSpace ℝ (Fin 3))) (χ : S ≃ₜ F), k.IsSeifertSurface S ∧
      ∀ x, ((χ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
        R (stereoInv (x : EuclideanSpace ℝ (Fin 3))) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  set j : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun x => Manifold.sphereDiffeomorph (n := 3) R (stereoInv x)
  have hFj : j '' (j ⁻¹' F) = F := image_preimage_eq_of_subset fun y hy => by
    obtain ⟨x, hx⟩ : (Manifold.sphereDiffeomorph (n := 3) R).symm y ∈ range stereoInv := by
      rw [range_stereoInv_eq_compl_pole]
      refine fun hpole => hR y hy ?_
      rw [← (Manifold.sphereDiffeomorph (n := 3) R).apply_symm_apply y, mem_singleton_iff.1 hpole,
        Manifold.coe_sphereDiffeomorph]
      rfl
    exact ⟨x, by simp only [j, hx, Diffeomorph.apply_symm_apply]⟩
  refine ⟨j ⁻¹' F, ((isEmbedding_rotated_chart R).homeomorphImage _).trans
    (Homeomorph.setCongr hFj), ?_, fun x => Manifold.coe_sphereDiffeomorph (n := 3) R _⟩
  rwa [← isSeifertSurface_image_rotated_chart_iff hk, hFj]

/-- **From space to the sphere.**  The image in the sphere of a Seifert surface of the link of `ℝ³`
is a Seifert surface of the link of the sphere. -/
theorem IsSeifertSurface.exists_sphere
    (hk : ∀ i s, (L i s : EuclideanSpace ℝ (Fin 4)) = R (stereoInv (k i s)))
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : k.IsSeifertSurface S) :
    ∃ (F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (χ : S ≃ₜ F), L.IsSeifertSurface F ∧
      ∀ x, ((χ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
        R (stereoInv (x : EuclideanSpace ℝ (Fin 3))) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact ⟨_, (isEmbedding_rotated_chart R).homeomorphImage S,
    (isSeifertSurface_image_rotated_chart_iff hk).2 hS,
    fun x => Manifold.coe_sphereDiffeomorph (n := 3) R _⟩

end Knot.Link
