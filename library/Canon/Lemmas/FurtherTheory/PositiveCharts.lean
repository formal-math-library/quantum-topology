import Canon.Lemmas.FurtherTheory.PositiveCharts.FaceSign
import Canon.Lemmas.FurtherTheory.PositiveCharts.Order
import Canon.Lemmas.Teichmuller.FaceLifts
import Canon.Lemmas.Teichmuller.Penner.MirrorMetric
import Canon.Lemmas.Teichmuller.Penner.PennerShearForm
import Canon.Teichmuller.TwistCoordinate.Orientation

/-!
# The positive charts of an ideal triangulation

The charts in which the faces of an ideal triangulation of a punctured surface are positive form an
oriented atlas.  A uniformisation of finite area preserves the order of the faces exactly when it
preserves orientation in these charts.

## Main results

* `FurtherTheory.preservesFaceOrder_iff`
* `FurtherTheory.isOrientedAtlas_positiveCharts`
-/

open UpperHalfPlane Topology Filter Set Surface Teichmuller

namespace FurtherTheory

variable {S F E : Type*} [TopologicalSpace S]

/-- The plane coordinate of a point of the triangle gives the point back. -/
theorem complexTriangle_coordinate (x : idealTriangle) :
    complexTriangle (x.1 1 + x.1 2 * Complex.I) = x := by
  have e : planeToTriangle (Manifold.planeToComplex.symm (x.1 1 + x.1 2 * Complex.I)) = x.1 := by
    rw [planeToTriangle_planeToComplex_symm]
    ext i
    have := (mem_idealTriangle_iff.1 x.2).2.1
    fin_cases i <;> simp
    linarith
  rw [complexTriangle_of_mem (by rw [e]; exact x.2)]
  exact Subtype.ext e

/-- Every open set of the surface meets the interior of a face. -/
theorem exists_faceMap_mem_of_isOpen (T : IdealTriangulation S F E) {V : Set S} (hV : IsOpen V)
    (hne : V.Nonempty) : ∃ (f : F) (w : ℂ), 0 < w.re ∧ 0 < w.im ∧ w.re + w.im < 1 ∧
      T.faceMap f (complexTriangle w) ∈ V := by
  obtain ⟨s, hs⟩ := hne
  obtain ⟨f, y, rfl⟩ := T.exists_faceMap_eq s
  obtain ⟨N, hN, hNV⟩ := isOpen_induced_iff.1 (hV.preimage (T.continuous_faceMap f))
  obtain ⟨z, hzN, hz⟩ := mem_closure_iff.1 (segment_subset_closure_openSegment (𝕜 := ℝ)
    (left_mem_segment ℝ (y : Fin 3 → ℝ) IdealRealization.centre)) N hN (hNV.ge hs)
  have hzT := convex_idealTriangle.openSegment_subset y.2 IdealRealization.centre.2 hz
  have hpos : ∀ i, 0 < z i := fun i => by
    obtain ⟨a, b, ha, hb, -, rfl⟩ := hz
    have := (mem_idealTriangle_iff.1 y.2).1 i
    have h : (IdealRealization.centre : Fin 3 → ℝ) i = 1 / 3 := rfl
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h]
    positivity
  have hsum := (mem_idealTriangle_iff.1 hzT).2.1
  refine ⟨f, z 1 + z 2 * Complex.I, by simpa using hpos 1, by simpa using hpos 2, ?_, ?_⟩
  · simp
    linarith [hpos 0]
  · rw [complexTriangle_coordinate ⟨z, hzT⟩]
    exact hNV.le hzN

variable {T : IdealTriangulation S F E} {p : ℍ → S}

/-- A lift of a face through a projection that preserves the order of the faces preserves
orientation. -/
theorem isOrientationPreservingAt_of_isFaceLift (h : PreservesFaceOrder T p) {f : F}
    {J : idealTriangle → ℍ} (hJ : IsFaceLift T p f J) {w : ℂ} (hw0 : 0 < w.re) (hw1 : 0 < w.im)
    (hw2 : w.re + w.im < 1) :
    IsOrientationPreservingAt (fun w => ((J (complexTriangle w) : ℍ) : ℂ)) w := by
  obtain ⟨g, h0, h1, h2⟩ := h f J hJ
  exact isOrientationPreservingAt_faceLift hJ h0 h1 h2 hw0 hw1 hw2

/-- The map of the plane to the upper half-plane is continuous at its points. -/
theorem continuousAt_ofComplex (z : ℍ) : ContinuousAt ofComplex (z : ℂ) :=
  isOpenEmbedding_coe.continuousAt_iff.1 <| continuousAt_id.congr <|
    Eventually.of_forall fun w => (ofComplex_apply w).symm

/-- A local homeomorphism read in a chart is continuous and injective near every point. -/
theorem exists_ball_continuousOn_injOn (hp : IsLocalHomeomorph p) {e : OpenPartialHomeomorph S ℂ}
    {z : ℍ} (hz : p z ∈ e.source) : ∃ r > 0,
      (∀ w : ℍ, (w : ℂ) ∈ Metric.ball (z : ℂ) r → p w ∈ e.source) ∧
        ContinuousOn (e ∘ p ∘ ofComplex) (Metric.ball z r) ∧
          InjOn (e ∘ p ∘ ofComplex) (Metric.ball z r) := by
  obtain ⟨φ, hzφ, rfl⟩ := hp z
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (isOpenEmbedding_coe.isOpenMap _
    (φ.isOpen_inter_preimage e.open_source)) z ⟨z, ⟨hzφ, hz⟩, rfl⟩
  refine ⟨r, hr, fun w hw => ?_, fun w hw => ?_, fun w hw w' hw' hww => ?_⟩
  · obtain ⟨x, ⟨-, hxe⟩, hx⟩ := hball hw
    exact UpperHalfPlane.ext hx ▸ hxe
  · obtain ⟨x, ⟨hx, hxe⟩, rfl⟩ := hball hw
    refine ContinuousAt.continuousWithinAt (ContinuousAt.comp ?_ (ContinuousAt.comp ?_
      (continuousAt_ofComplex x)))
    · simpa using e.continuousAt hxe
    · simpa using φ.continuousAt hx
  · obtain ⟨x, ⟨hx, hxe⟩, rfl⟩ := hball hw
    obtain ⟨x', ⟨hx', hxe'⟩, rfl⟩ := hball hw'
    simp only [Function.comp_apply, ofComplex_apply] at hww
    rw [φ.injOn hx hx' (e.injOn hxe hxe' hww)]

/-- A covering that preserves the order of the faces preserves orientation in the positive
charts. -/
theorem isOrientationPreservingAt_of_mem_positiveCharts (hp : IsCoveringMap p)
    (h : PreservesFaceOrder T p) {e : OpenPartialHomeomorph S ℂ} (he : e ∈ positiveCharts T) {z : ℍ}
    (hz : p z ∈ e.source) : IsOrientationPreservingAt (e ∘ p ∘ ofComplex) z := by
  obtain ⟨r, hr, hsource, hc, hi⟩ := exists_ball_continuousOn_injOn hp.isLocalHomeomorph hz
  obtain ⟨f, w, hw0, hw1, hw2, z', hz', hzw⟩ := exists_faceMap_mem_of_isOpen T
    (hp.isLocalHomeomorph.isOpenMap _ (Metric.isOpen_ball.preimage continuous_coe))
    ⟨_, z, Metric.mem_ball_self hr, rfl⟩
  obtain ⟨J, hJ, hJw⟩ := exists_isFaceLift T hp f (complexTriangle w) hzw
  have hcomp : IsOrientationPreservingAt
      ((e ∘ p ∘ ofComplex) ∘ fun w => ((J (complexTriangle w) : ℍ) : ℂ)) w :=
    (he f (fun w => T.faceMap f (complexTriangle w)) (fun x => by rw [complexTriangle_coordinate])
      w hw0 hw1 hw2 (hzw ▸ hsource z' hz')).congr
        (Eventually.of_forall fun y => by simp [hJ.2])
  have hlift := T.continuousOn_injOn_lift f coe_injective (continuous_coe.comp hJ.1) hJ.2
  have hz'o := hcomp.of_comp_right (isOrientationPreservingAt_of_isFaceLift h hJ hw0 hw1 hw2)
    isOpen_openTriangle hlift.1 hlift.2 ⟨hw0, hw1, hw2⟩
  rw [hJw] at hz'o
  exact LocalDegree.isOrientationPreservingAt_of_isPreconnected
    (by rw [Complex.finrank_real_complex]) Metric.isOpen_ball hc hi
    (convex_ball _ _).isPreconnected Subset.rfl hz' (Metric.mem_ball_self hr) hz'o

/-- The local inverses of a covering that preserves the order of the faces are positive charts. -/
theorem exists_mem_positiveCharts (hp : IsCoveringMap p) (h : PreservesFaceOrder T p) (z : ℍ) :
    ∃ e ∈ positiveCharts T, p z ∈ e.source ∧ ∀ᶠ w in 𝓝 z, e (p w) = w := by
  obtain ⟨φ, hzφ, rfl⟩ := hp.isLocalHomeomorph z
  refine ⟨φ.symm.trans (isOpenEmbedding_coe.toOpenPartialHomeomorph _),
    fun f σ hσ w hw0 hw1 hw2 hw => ?_, by simpa using φ.map_source hzφ, ?_⟩
  · have hσ' : ∀ w : ℂ, 0 < w.re → 0 < w.im → w.re + w.im < 1 →
        σ w = T.faceMap f (complexTriangle w) := fun w h0 h1 h2 => by
      rw [← hσ, coe_complexTriangle h0 h1.le h2]
      simp
    have hw' : σ w ∈ φ.target := by simpa using hw
    obtain ⟨J, hJ, hJw⟩ := exists_isFaceLift T hp f (complexTriangle w)
      ((φ.right_inv hw').trans (hσ' w hw0 hw1 hw2))
    refine (isOrientationPreservingAt_of_isFaceLift h hJ hw0 hw1 hw2).congr ?_
    have hJc : ContinuousAt (fun w => J (complexTriangle w)) w :=
      hJ.1.continuousAt.comp (continuousAt_complexTriangle hw0 hw1 hw2)
    filter_upwards [isOpen_openTriangle.mem_nhds ⟨hw0, hw1, hw2⟩, hJc.preimage_mem_nhds
      (φ.open_source.mem_nhds (by rw [hJw]; exact φ.map_target hw'))] with y hy hyJ
    rw [Function.comp_apply, hσ' y hy.1 hy.2.1 hy.2.2, ← hJ.2]
    exact congrArg UpperHalfPlane.coe (φ.left_inv hyJ).symm
  · filter_upwards [φ.open_source.mem_nhds hzφ] with w hw
    exact congrArg UpperHalfPlane.coe (φ.left_inv hw)

/-- A uniformisation is a covering. -/
theorem isCoveringMap_of_isFiniteAreaUniformization (hp : IsFiniteAreaUniformization p) :
    IsCoveringMap p := by
  obtain ⟨⟨Δ, hp⟩, -⟩ := hp
  exact isCoveringMap_of_orbits Δ p hp.2.1 hp.2.2.1 hp.2.2.2

variable {Sbar : Type*} [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}

/-- **The projections that preserve the order of the faces** are those that preserve orientation in
the positive charts. -/
theorem preservesFaceOrder_iff (hS : IsPuncturedSurface ι g n) (T : IdealTriangulation S F E)
    (hp : IsFiniteAreaUniformization p) :
    PreservesFaceOrder T p ↔ ∀ e ∈ positiveCharts T, ∀ z : ℍ, p z ∈ e.source →
      IsOrientationPreservingAt (e ∘ p ∘ ofComplex) z := by
  refine ⟨fun h e he z => isOrientationPreservingAt_of_mem_positiveCharts
    (isCoveringMap_of_isFiniteAreaUniformization hp) h he,
    fun h => (preservesFaceOrder_or_mirror hS T hp).resolve_right fun h' => ?_⟩
  obtain ⟨e, he, hz, hev⟩ := exists_mem_positiveCharts
    (isCoveringMap_of_isFiniteAreaUniformization hp.comp_mirror) h' (mirror I)
  have hneg : IsOrientationPreservingAt (fun w : ℂ => -w) I :=
    Complex.isOrientationPreservingAt_of_hasDerivAt (hasDerivAt_neg _) (by simp)
      (Eventually.of_forall fun w => continuous_neg.continuousAt)
  refine Complex.not_isOrientationPreservingAt_conj hneg ((h e he I ?_).congr ?_)
  · simpa [mirror_mirror] using hz
  have hm : Tendsto (fun w : ℂ => mirror (ofComplex w)) (𝓝 I) (𝓝 (mirror I)) := by
    have := (mirrorHomeomorph.continuous.tendsto (ofComplex I)).comp (continuousAt_ofComplex I)
    rwa [ofComplex_apply] at this
  filter_upwards [hm.eventually hev, isOpen_upperHalfPlaneSet.mem_nhds I.im_pos] with w hw hw0
  simp only [Function.comp_apply, mirror_mirror] at hw ⊢
  rw [hw, ofComplex_apply_of_im_pos hw0]
  exact Complex.ext (by simp [mirror]) (by simp [mirror])

/-- **The positive charts orient the surface.** -/
theorem isOrientedAtlas_positiveCharts (hS : IsPuncturedSurface ι g n)
    (T : IdealTriangulation S F E) : IsOrientedAtlas (positiveCharts T) := by
  obtain ⟨p, hp, h⟩ : ∃ p : ℍ → S, IsFiniteAreaUniformization p ∧ PreservesFaceOrder T p := by
    obtain ⟨-, -, p, hp, -⟩ := exists_point_isShearCoordinates hS T (y := fun _ => 1)
      fun _ => one_pos
    exact (preservesFaceOrder_or_mirror hS T hp).elim (fun h => ⟨p, hp, h⟩)
      fun h => ⟨_, hp.comp_mirror, h⟩
  have hpc := isCoveringMap_of_isFiniteAreaUniformization hp
  have hps : Function.Surjective p := by
    obtain ⟨⟨Δ, hp⟩, -⟩ := hp
    exact hp.2.1.surjective
  refine ⟨fun x => ?_, fun e he e' he' x hx => ?_⟩
  · obtain ⟨z, rfl⟩ := hps x
    obtain ⟨e, he, hz, -⟩ := exists_mem_positiveCharts hpc h z
    exact ⟨e, he, hz⟩
  · obtain ⟨z, rfl⟩ := hps x
    obtain ⟨r, hr, -, hc, hi⟩ := exists_ball_continuousOn_injOn hpc.isLocalHomeomorph hx.1
    have h' : IsOrientationPreservingAt ((e' ∘ e.symm) ∘ (e ∘ p ∘ ofComplex)) z := by
      refine (isOrientationPreservingAt_of_mem_positiveCharts hpc h he' hx.2).congr ?_
      have hc := hpc.continuous.continuousAt.comp (continuousAt_ofComplex z)
      filter_upwards [hc.preimage_mem_nhds (e.open_source.mem_nhds (by simpa using hx.1))] with w hw
      exact congrArg e' (e.left_inv hw).symm
    simpa using h'.of_comp_right (isOrientationPreservingAt_of_mem_positiveCharts hpc h he hx.1)
      Metric.isOpen_ball hc hi (Metric.mem_ball_self hr)

end FurtherTheory
