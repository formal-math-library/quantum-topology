/-
A point of a surface opened to a segment, in a chart in which the surface is a plane.
-/
import Canon.Lemmas.FurtherProofs.InvolutiveCobordism.Handles.SlitMap
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Maps of a plane in a chart

Where a surface in a three-manifold is the plane orthogonal to the first axis of a chart, a map of
the plane that is the identity far out moves the points of the surface, and nothing outside the
chart. So the surface without a point is diffeomorphic to the surface without a segment.

## Main definitions

* `FurtherProofs.InvolutiveCobordism.planePoint`,
  `FurtherProofs.InvolutiveCobordism.planeCoord`: the plane and its coordinates.
* `FurtherProofs.InvolutiveCobordism.planeMap`: the map of the manifold.

## Main results

* `FurtherProofs.InvolutiveCobordism.exists_slitMaps`: the plane without a segment.
* `FurtherProofs.InvolutiveCobordism.planeMap_spec`,
  `FurtherProofs.InvolutiveCobordism.contMDiffAt_planeMap`: maps of the plane on the surface.
-/

open Set Metric Filter
open scoped ContDiff Manifold Topology

namespace FurtherProofs.InvolutiveCobordism

/-- The point of the plane orthogonal to the first axis with given coordinates. -/
def planePoint (z : ℂ) : EuclideanSpace ℝ (Fin 3) := !₂[0, z.re, z.im]

/-- The coordinates in the plane orthogonal to the first axis. -/
def planeCoord (y : EuclideanSpace ℝ (Fin 3)) : ℂ := ⟨y 1, y 2⟩

/-- The coordinates of a point of the plane. -/
@[simp] theorem planeCoord_planePoint (z : ℂ) : planeCoord (planePoint z) = z := rfl

/-- A point whose first coordinate is zero is the point of the plane with its coordinates. -/
theorem planePoint_planeCoord {y : EuclideanSpace ℝ (Fin 3)} (h : y 0 = 0) :
    planePoint (planeCoord y) = y := by
  ext l
  fin_cases l
  exacts [h.symm, rfl, rfl]

/-- The plane is embedded isometrically. -/
@[simp] theorem norm_planePoint (z : ℂ) : ‖planePoint z‖ = ‖z‖ := by
  simp [EuclideanSpace.norm_eq, planePoint, Fin.sum_univ_three, Complex.norm_eq_sqrt_sq_add_sq]

/-- The plane is embedded smoothly. -/
theorem contDiff_planePoint : ContDiff ℝ ∞ planePoint := contDiff_euclidean.2 fun l => by
  fin_cases l
  exacts [contDiff_const, Complex.reCLM.contDiff, Complex.imCLM.contDiff]

/-- The coordinates in the plane are smooth. -/
theorem contDiff_planeCoord : ContDiff ℝ ∞ planeCoord :=
  Complex.equivRealProdCLM.symm.contDiff.comp
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.prodMk
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff)

/-- The plane without a point is diffeomorphic to the plane without a segment of given length, by a
map that is the identity outside a disc. -/
theorem exists_slitMaps {d : ℝ} (hd : 0 < d) : ∃ f g : ℂ → ℂ,
    (∀ z ∈ ({0}ᶜ : Set ℂ), f z ∈ (Complex.ofReal '' Icc (-d) d)ᶜ) ∧
      (∀ z ∈ (Complex.ofReal '' Icc (-d) d)ᶜ, g z ∈ ({0}ᶜ : Set ℂ)) ∧
      (∀ z ∈ ({0}ᶜ : Set ℂ), g (f z) = z) ∧ (∀ z ∈ (Complex.ofReal '' Icc (-d) d)ᶜ, f (g z) = z) ∧
      ContDiffOn ℝ ∞ f {0}ᶜ ∧ ContDiffOn ℝ ∞ g (Complex.ofReal '' Icc (-d) d)ᶜ ∧
      ∀ z, 4 * d ≤ ‖z‖ → f z = z ∧ g z = z := by
  obtain ⟨φ, hs, ht, hφ, hφ', -, hfar⟩ := exists_slitMap
  have h0 {z : ℂ} (hz : z ∈ ({0}ᶜ : Set ℂ)) : d⁻¹ • z ∈ φ.source := by
    rw [hs]
    simpa [hd.ne'] using hz
  have h2 {z : ℂ} : d⁻¹ • d • z = z := inv_smul_smul₀ hd.ne' z
  have h3 {z : ℂ} : d • d⁻¹ • z = z := smul_inv_smul₀ hd.ne' z
  have h1 {z : ℂ} : d⁻¹ • z ∈ φ.target ↔ z ∈ (Complex.ofReal '' Icc (-d) d)ᶜ := by
    rw [ht]
    refine not_congr ⟨?_, ?_⟩
    · rintro ⟨t, ht, h⟩
      refine ⟨d * t, ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩, ?_⟩
      rw [Complex.ofReal_mul, h, ← Complex.real_smul, h3]
    · rintro ⟨t, ht, rfl⟩
      refine ⟨t / d, ⟨(le_div_iff₀ hd).2 ?_, (div_le_iff₀ hd).2 ?_⟩, ?_⟩
      · linarith [ht.1]
      · linarith [ht.2]
      · rw [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_inv, div_eq_inv_mul]
  refine ⟨fun z => d • φ (d⁻¹ • z), fun z => d • φ.symm (d⁻¹ • z), fun z hz => ?_, fun z hz => ?_,
    fun z hz => ?_, fun z hz => ?_, ?_, ?_, fun z hz => ?_⟩
  · exact h1.1 (by rw [h2]; exact φ.map_source (h0 hz))
  · have h := φ.map_target (h1.2 hz)
    rw [hs] at h
    simpa [hd.ne'] using h
  · dsimp only
    rw [h2, φ.left_inv (h0 hz), h3]
  · dsimp only
    rw [h2, φ.right_inv (h1.2 hz), h3]
  · exact (hφ.comp (contDiff_const_smul d⁻¹).contDiffOn fun z hz => h0 hz).const_smul d
  · exact (hφ'.comp (contDiff_const_smul d⁻¹).contDiffOn fun z hz => h1.2 hz).const_smul d
  · have h4 : 4 ≤ ‖d⁻¹ • z‖ := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hd.le, ← div_eq_inv_mul, le_div_iff₀ hd]
      exact hz
    have h5 : d⁻¹ • z ∈ φ.source := by
      rw [hs]
      rintro (h : d⁻¹ • z = 0)
      rw [h, norm_zero] at h4
      linarith
    have h6 := φ.left_inv h5
    rw [hfar _ h4] at h6
    exact ⟨(congrArg (d • ·) (hfar _ h4)).trans h3, (congrArg (d • ·) h6).trans h3⟩

variable {M : Type*} [TopologicalSpace M] {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
  {F : Set M} {P Q : Set ℂ} {f g : ℂ → ℂ} {r : ℝ}

open Classical in
/-- A map of the plane orthogonal to the first axis, read in a chart: the points of the chart that
lie in the plane move, and all others, in the chart or not, stay. -/
noncomputable def planeMap (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))) (f : ℂ → ℂ)
    (x : M) : M :=
  if x ∈ e.source ∧ e x 0 = 0 then e.symm (planePoint (f (planeCoord (e x)))) else x

/-- Off the plane nothing moves. -/
theorem planeMap_of_ne {x : M} (h : e x 0 ≠ 0) : planeMap e f x = x := if_neg fun h' => h h'.2

/-- The identity of the plane moves nothing. -/
theorem planeMap_id (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))) (x : M) :
    planeMap e id x = x := by
  unfold planeMap
  split_ifs with h
  · rw [id, planePoint_planeCoord h.2, e.left_inv h.1]
  · rfl

/-- Far out in the chart and outside it nothing moves. -/
theorem planeMap_eq_self (hf : ∀ z, r ≤ ‖z‖ → f z = z) {x : M} (hr : x ∈ e.source → r ≤ ‖e x‖) :
    planeMap e f x = x := by
  unfold planeMap
  split_ifs with hs
  · have h := planePoint_planeCoord hs.2
    rw [hf _ (by rw [← norm_planePoint, h]; exact hr hs.1), h, e.left_inv hs.1]
  · rfl

/-- A map of a part of the plane with an inverse which is the identity far out keeps the chart. -/
theorem planePoint_mem_target (ht : closedBall 0 r ⊆ e.target) (hgf : ∀ z ∈ P, g (f z) = z)
    (hfar : ∀ z, r ≤ ‖z‖ → f z = z ∧ g z = z) {w : ℂ} (hw : w ∈ P) (hwt : planePoint w ∈ e.target) :
    planePoint (f w) ∈ e.target := by
  rcases le_or_gt r ‖w‖ with hr | hr
  · rwa [(hfar w hr).1]
  · refine ht (mem_closedBall_zero_iff.2 (le_of_not_gt fun h => hr.not_ge ?_))
    rw [norm_planePoint] at h
    rw [← hgf w hw, (hfar _ h.le).2]
    exact h.le

/-- Mutually inverse maps of two parts of the plane, the identity far out, give such maps of the
parts of a surface which is the plane in the chart. -/
theorem planeMap_spec (ht : closedBall 0 r ⊆ e.target) (hF : ∀ x ∈ e.source, x ∈ F ↔ e x 0 = 0)
    (hf : ∀ z ∈ P, f z ∈ Q) (hgf : ∀ z ∈ P, g (f z) = z) (hfar : ∀ z, r ≤ ‖z‖ → f z = z ∧ g z = z)
    {x : M} (hx : x ∈ F) (hxP : x ∈ e.source → planeCoord (e x) ∈ P) :
    planeMap e f x ∈ F ∧ (planeMap e f x ∈ e.source → planeCoord (e (planeMap e f x)) ∈ Q) ∧
      planeMap e g (planeMap e f x) = x := by
  by_cases hs : x ∈ e.source
  · have hw := planePoint_planeCoord ((hF x hs).1 hx)
    have hwP := hxP hs
    generalize planeCoord (e x) = w at hw hwP
    have hm := planePoint_mem_target ht hgf hfar hwP (hw ▸ e.map_source hs)
    have h1 : planeMap e f x = e.symm (planePoint (f w)) := by
      rw [planeMap, if_pos ⟨hs, (hF x hs).1 hx⟩, ← hw, planeCoord_planePoint]
    have h2 := e.map_target hm
    rw [h1]
    refine ⟨(hF _ h2).2 (by rw [e.right_inv hm]; rfl), fun _ => ?_, ?_⟩
    · rw [e.right_inv hm, planeCoord_planePoint]
      exact hf w hwP
    · rw [planeMap, if_pos ⟨h2, by rw [e.right_inv hm]; rfl⟩, e.right_inv hm,
        planeCoord_planePoint, hgf w hwP, hw, e.left_inv hs]
  · have h1 {f : ℂ → ℂ} : planeMap e f x = x := if_neg fun h => hs h.1
    rw [h1]
    exact ⟨hx, fun h => absurd h hs, h1⟩

/-- The map of the surface is smooth where the map of the plane is. -/
theorem contMDiffAt_planeMap [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
    (ht : closedBall 0 r ⊆ e.target) (hF : ∀ x ∈ e.source, x ∈ F ↔ e x 0 = 0)
    (hgf : ∀ z ∈ P, g (f z) = z) (hfar : ∀ z, r ≤ ‖z‖ → f z = z ∧ g z = z) (hP : IsOpen P)
    (hfP : ContDiffOn ℝ ∞ f P) {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {j : S → M}
    {x : S} (hj : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ j x) (hjF : ∀ᶠ y in 𝓝 x, j y ∈ F)
    (hjP : j x ∈ e.source → planeCoord (e (j x)) ∈ P) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ (planeMap e f ∘ j) x := by
  by_cases hs : j x ∈ e.source
  · have hm := planePoint_mem_target ht hgf hfar (hjP hs) (by
      rw [planePoint_planeCoord ((hF _ hs).1 hjF.self_of_nhds)]
      exact e.map_source hs)
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun y => f (planeCoord (e (j y)))) x :=
      (hfP.contDiffAt (hP.mem_nhds (hjP hs))).contMDiffAt.comp x
        (contDiff_planeCoord.contMDiff.contMDiffAt.comp x
          ((contMDiffAt_of_mem_maximalAtlas he hs).comp x hj))
    refine (((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
      (e.open_target.mem_nhds hm)).comp x
        (contDiff_planePoint.contMDiff.contMDiffAt.comp x h1)).congr_of_eventuallyEq ?_
    filter_upwards [hj.continuousAt.eventually (e.open_source.eventually_mem hs), hjF] with y hy hyF
    exact if_pos ⟨hy, (hF _ hy).1 hyF⟩
  · refine hj.congr_of_eventuallyEq ?_
    have hcl : IsClosed (e.symm '' closedBall 0 r) :=
      ((isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn_symm.mono ht)).isClosed
    have hx : j x ∉ e.symm '' closedBall 0 r := by
      rintro ⟨p, hp, hpx⟩
      exact hs (hpx ▸ e.map_target (ht hp))
    filter_upwards [hj.continuousAt.eventually (hcl.isOpen_compl.eventually_mem hx)] with y hy
    exact planeMap_eq_self (fun z hz => (hfar z hz).1) fun hys =>
      le_of_not_gt fun h => hy ⟨_, mem_closedBall_zero_iff.2 h.le, e.left_inv hys⟩

end FurtherProofs.InvolutiveCobordism
