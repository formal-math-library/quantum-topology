/-
A Seifert surface of genus zero is a parametrised disc whose boundary circle is the knot.
-/
import Canon.Knot.Seifert
import Canon.Lemmas.Knot.Seifert
import Canon.Lemmas.Surface.DiscClassification
import Canon.Lemmas.Surface.SphereStereo
import Canon.Lemmas.TopManifold.SmoothLink

/-!
# Disc parametrisation of a Seifert surface of genus zero

Let `F` be a Seifert surface of a knot `K` in a manifold `M` modelled on `ℝ³`, and suppose that
`F` is a surface of genus zero with one boundary circle.  Then `F` is the image of the closed unit
disc of `ℂ` under a map that is continuous and injective on the disc and carries the unit circle
onto the knot.

The homeomorphism with the disc comes from the classification of surfaces of type `(0, 1, 0)`.
That it carries the circle onto the knot is seen on planar points (`Surface.IsPlanarAt`): a point
of `F` off the knot has a neighbourhood in `F` homeomorphic to an open subset of the plane, by a
chart of `M` flattening `F` onto a plane, while a point of the knot has a neighbourhood in `F`
homeomorphic to a relatively open part of a closed half-plane around an edge point; in the closed
disc the planar points are those of the open disc.

* `Knot.IsSurfaceAt.isPlanarAt`, `Knot.IsSurfaceWithEdgeAt.not_isPlanarAt`,
  `Knot.IsSeifertSurface.isPlanarAt_iff`: the planar points of a Seifert surface are its points
  off the knot.
* `Knot.IsSeifertSurface.exists_disc_param`: the parametrisation.
-/

open Set Metric Topology
open scoped Manifold ContDiff

namespace Knot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The map `ℝ³ → ℝ²` forgetting the coordinate `y₀` is continuous. -/
theorem continuous_tail_coords :
    Continuous fun y : EuclideanSpace ℝ (Fin 3) => (!₂[y 1, y 2] : EuclideanSpace ℝ (Fin 2)) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact (EuclideanSpace.proj (1 : Fin 3)).continuous
  · exact (EuclideanSpace.proj (2 : Fin 3)).continuous

/-- The inclusion `ℝ² → ℝ³` of the plane `y₀ = 0` is continuous. -/
theorem continuous_plane_coords :
    Continuous fun v : EuclideanSpace ℝ (Fin 2) => Surface.point₃ 0 (v 0) (v 1) :=
  Surface.continuous_point₃ continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous
    (EuclideanSpace.proj (1 : Fin 2)).continuous

/-- A point of the plane `y₀ = 0` of `ℝ³` is recovered from its last two coordinates. -/
theorem point₃_tail_coords {y : EuclideanSpace ℝ (Fin 3)} (hy : y 0 = 0) :
    Surface.point₃ 0 ((!₂[y 1, y 2] : EuclideanSpace ℝ (Fin 2)) 0)
      ((!₂[y 1, y 2] : EuclideanSpace ℝ (Fin 2)) 1) = y := by
  ext i
  fin_cases i
  · exact hy.symm
  · rfl
  · rfl

/-- The last two coordinates of the point `(0, v₀, v₁)` of `ℝ³` form the point `v` of `ℝ²`. -/
theorem tail_coords_point₃ (v : EuclideanSpace ℝ (Fin 2)) :
    (!₂[Surface.point₃ 0 (v 0) (v 1) 1, Surface.point₃ 0 (v 0) (v 1) 2] :
      EuclideanSpace ℝ (Fin 2)) = v := by
  ext i
  fin_cases i <;> rfl

/-- A set `F` which is a smooth surface without boundary near its point `p` is planar at `p` for
the subspace topology: a chart of `M` flattening `F` onto a plane gives a chart of `F`. -/
theorem IsSurfaceAt.isPlanarAt {F : Set M} {p : F} (h : IsSurfaceAt F p) :
    Surface.IsPlanarAt p := by
  obtain ⟨φ, -, hpφ, hflat⟩ := h
  have hmem : ∀ {z : M}, z ∈ φ.source → (z ∈ F ↔ φ z 0 = 0) := fun hz =>
    TopManifold.mem_iff_of_image_source_inter_eq φ hflat hz
  let χ : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)) :=
    TopManifold.subtypeChartTo (p := fun z => z ∈ F)
      (fun z => (!₂[φ z 1, φ z 2] : EuclideanSpace ℝ (Fin 2)))
      (fun v => φ.symm (Surface.point₃ 0 (v 0) (v 1))) φ.source
      ((fun v : EuclideanSpace ℝ (Fin 2) => Surface.point₃ 0 (v 0) (v 1)) ⁻¹' φ.target) p
      φ.open_source (φ.open_target.preimage continuous_plane_coords)
      (fun z hz hzs => by
        rw [mem_preimage, point₃_tail_coords ((hmem hzs).1 hz)]
        exact φ.map_source hzs)
      (fun v hv => by
        refine ⟨(hmem (φ.map_target hv)).2 ?_, φ.map_target hv⟩
        rw [φ.right_inv hv]
        rfl)
      (fun z hz hzs => by
        change φ.symm (Surface.point₃ 0 ((!₂[φ z 1, φ z 2] : EuclideanSpace ℝ (Fin 2)) 0)
          ((!₂[φ z 1, φ z 2] : EuclideanSpace ℝ (Fin 2)) 1)) = z
        rw [point₃_tail_coords ((hmem hzs).1 hz), φ.left_inv hzs])
      (fun v hv => by
        change (!₂[φ (φ.symm (Surface.point₃ 0 (v 0) (v 1))) 1,
          φ (φ.symm (Surface.point₃ 0 (v 0) (v 1))) 2] : EuclideanSpace ℝ (Fin 2)) = v
        rw [φ.right_inv hv, tail_coords_point₃])
      (continuous_tail_coords.comp_continuousOn (φ.continuousOn.mono inter_subset_right))
      (φ.continuousOn_symm.comp continuous_plane_coords.continuousOn fun v hv => hv)
  exact ⟨χ, hpφ⟩

/-- A set `F` which is, near its point `p`, a smooth surface with boundary curve `C` is not
planar at `p` for the subspace topology when `p` lies on `C`: a chart of `M` flattening `F` onto
a half-plane carries `p` to a point of the edge of the half-plane. -/
theorem IsSurfaceWithEdgeAt.not_isPlanarAt {F C : Set M} {p : F}
    (h : IsSurfaceWithEdgeAt F C p) (hp : (p : M) ∈ C) : ¬ Surface.IsPlanarAt p := by
  obtain ⟨φ, -, hpφ, hflat, hedge⟩ := h
  have hmem : ∀ {z : M}, z ∈ φ.source → (z ∈ F ↔ φ z 0 = 0 ∧ 0 ≤ φ z 1) := fun hz =>
    TopManifold.mem_iff_of_image_source_inter_eq φ hflat hz
  have hp1 : φ p 1 = 0 := ((TopManifold.mem_iff_of_image_source_inter_eq φ hedge hpφ).1 hp).2
  let χ : OpenPartialHomeomorph F {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ v 0} :=
    TopManifold.subtypeChart (p := fun z => z ∈ F)
      (q := fun v : EuclideanSpace ℝ (Fin 2) => v ∈ {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ v 0})
      (fun z => (!₂[φ z 1, φ z 2] : EuclideanSpace ℝ (Fin 2)))
      (fun v => φ.symm (Surface.point₃ 0 (v 0) (v 1))) φ.source
      ((fun v : EuclideanSpace ℝ (Fin 2) => Surface.point₃ 0 (v 0) (v 1)) ⁻¹' φ.target) p
      ⟨0, by simp⟩ φ.open_source (φ.open_target.preimage continuous_plane_coords)
      (fun z hz hzs => by
        refine ⟨((hmem hzs).1 hz).2, ?_⟩
        rw [mem_preimage, point₃_tail_coords ((hmem hzs).1 hz).1]
        exact φ.map_source hzs)
      (fun v hv hvt => by
        refine ⟨(hmem (φ.map_target hvt)).2 ?_, φ.map_target hvt⟩
        rw [φ.right_inv hvt]
        exact ⟨rfl, hv⟩)
      (fun z hz hzs => by
        change φ.symm (Surface.point₃ 0 ((!₂[φ z 1, φ z 2] : EuclideanSpace ℝ (Fin 2)) 0)
          ((!₂[φ z 1, φ z 2] : EuclideanSpace ℝ (Fin 2)) 1)) = z
        rw [point₃_tail_coords ((hmem hzs).1 hz).1, φ.left_inv hzs])
      (fun v _ hvt => by
        change (!₂[φ (φ.symm (Surface.point₃ 0 (v 0) (v 1))) 1,
          φ (φ.symm (Surface.point₃ 0 (v 0) (v 1))) 2] : EuclideanSpace ℝ (Fin 2)) = v
        rw [φ.right_inv hvt, tail_coords_point₃])
      (continuous_tail_coords.comp_continuousOn (φ.continuousOn.mono inter_subset_right))
      (φ.continuousOn_symm.comp continuous_plane_coords.continuousOn fun v hv => hv.2)
  have hχs : p ∈ χ.source := hpφ
  have hχ : ((χ p : {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ v 0}) : EuclideanSpace ℝ (Fin 2)) =
      !₂[φ p 1, φ p 2] := TopManifold.subtypeChart_apply hpφ
  rw [← TopManifold.isPlanarAt_openPartialHomeomorph_iff χ hχs,
    TopManifold.isPlanarAt_halfPlane_iff, hχ]
  change ¬ 0 < φ p 1
  rw [hp1]
  exact lt_irrefl 0

/-- **The planar points of a Seifert surface are its points off the knot**: for the subspace
topology, a Seifert surface of a knot has a neighbourhood homeomorphic to an open subset of the
plane exactly at the points that are not on the knot. -/
theorem IsSeifertSurface.isPlanarAt_iff {K : Link (𝓡 3) M 1} {F : Set M}
    (hF : IsSeifertSurface K F) (p : F) : Surface.IsPlanarAt p ↔ (p : M) ∉ K.carrier := by
  constructor
  · exact fun hpl hp => (hF.2.2 p hp).not_isPlanarAt hp hpl
  · exact fun hp => (hF.2.1 p ⟨p.2, hp⟩).isPlanarAt

/-- In the closed unit disc of `ℂ`, with the subspace topology, the planar points are the points
of the open disc. -/
theorem isPlanarAt_complex_closedBall_iff (w : closedBall (0 : ℂ) 1) :
    Surface.IsPlanarAt w ↔ ‖(w : ℂ)‖ < 1 := by
  rw [← Surface.isPlanarAt_homeomorph_iff Complex.closedBallHomeomorphEuclidean,
    TopManifold.isPlanarAt_closedBall_iff, Complex.norm_closedBallHomeomorphEuclidean]

/-- **A Seifert surface of genus zero is a disc bounded by the knot.**  If the Seifert surface
`F` of the knot `K` is a surface of genus zero with one boundary circle, then `F` is the image of
the closed unit disc of `ℂ` under a map `h` that is continuous and injective on the disc, and `h`
carries the unit circle onto the knot. -/
theorem IsSeifertSurface.exists_disc_param {K : Link (𝓡 3) M 1} {F : Set M}
    (hF : IsSeifertSurface K F) (h0 : Surface.IsOfType F 0 1 0) :
    ∃ h : ℂ → M, ContinuousOn h (closedBall 0 1) ∧ InjOn h (closedBall 0 1) ∧
      h '' closedBall 0 1 = F ∧ h '' sphere 0 1 = K.carrier := by
  classical
  obtain ⟨e₀⟩ := h0.nonempty_homeomorph_closedBall
  let e : closedBall (0 : ℂ) 1 ≃ₜ F :=
    Complex.closedBallHomeomorphEuclidean.trans e₀.symm
  obtain ⟨p₀, -⟩ := hF.nonempty
  let h : ℂ → M := fun w => if hw : w ∈ closedBall (0 : ℂ) 1 then (e ⟨w, hw⟩ : M) else p₀
  have hval : ∀ w : closedBall (0 : ℂ) 1, h w = (e w : M) := fun w => by
    change (if hw : (w : ℂ) ∈ closedBall (0 : ℂ) 1 then (e ⟨w, hw⟩ : M) else p₀) = _
    rw [dif_pos w.2]
  -- the circle corresponds to the knot: both are the sets of non-planar points
  have hnorm : ∀ w : closedBall (0 : ℂ) 1, ‖(w : ℂ)‖ = 1 ↔ ((e w : F) : M) ∈ K.carrier := by
    intro w
    have h1 : Surface.IsPlanarAt (e w) ↔ Surface.IsPlanarAt w :=
      Surface.isPlanarAt_homeomorph_iff e
    rw [hF.isPlanarAt_iff, isPlanarAt_complex_closedBall_iff] at h1
    have hle : ‖(w : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 w.2
    constructor
    · intro hw
      by_contra hne
      exact (h1.1 hne).ne hw
    · intro hw
      by_contra hne
      exact h1.2 (lt_of_le_of_ne hle hne) hw
  refine ⟨h, ?_, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have hr : (closedBall (0 : ℂ) 1).domRestrict h = fun w => (e w : M) := funext hval
    rw [hr]
    exact continuous_subtype_val.comp e.continuous
  · intro a ha b hb hab
    have h2 : (e ⟨a, ha⟩ : M) = e ⟨b, hb⟩ := by
      rw [← hval ⟨a, ha⟩, ← hval ⟨b, hb⟩]
      exact hab
    exact congrArg Subtype.val (e.injective (Subtype.ext h2))
  · ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hval ⟨w, hw⟩]
      exact (e ⟨w, hw⟩).2
    · intro hx
      refine ⟨e.symm ⟨x, hx⟩, (e.symm ⟨x, hx⟩).2, ?_⟩
      rw [hval, e.apply_symm_apply]
  · ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hw' : w ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hw
      rw [hval ⟨w, hw'⟩]
      exact (hnorm ⟨w, hw'⟩).1 (mem_sphere_zero_iff_norm.1 hw)
    · intro hx
      have hxF : x ∈ F := hF.carrier_subset hx
      refine ⟨e.symm ⟨x, hxF⟩, ?_, ?_⟩
      · rw [mem_sphere_zero_iff_norm, hnorm, e.apply_symm_apply]
        exact hx
      · rw [hval, e.apply_symm_apply]

end Knot
