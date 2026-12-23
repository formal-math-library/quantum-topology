/-
The determinant of a gauge along a triangle in a trivialisation, and its jumps at the corners.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.GaugeGlue.Turn
import Canon.Lemmas.FloerApplications.Signs.Triangle.Reframe
import Canon.Lemmas.FloerTheory.RectangleSigns.Gauge.ChangePath
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.EndReading
import Canon.Lemmas.FloerAnalysis.TRI.TriangleStripIndex
import Canon.Lemmas.FloerAnalysis.TRI.TriangleZeroSection

/-!
# The determinant of a gauge

A gauge along a representative on the triangle is a complex frame that is given on the edges and at
the corners turns by given angles.  Its determinant in a trivialisation along the triangle is
continuous without zeros, and the disc without the vertices is convex, so it has a continuous
argument.  At each corner this argument jumps by the sum of the angles.

## Main results

* `FurtherNotions.TriangleIndex.exists_argument_gaugeDet`: the argument.
* `FurtherNotions.TriangleIndex.exists_jumps`: the jumps at the three corners.
-/

open Set Filter Metric HeegaardFloer HeegaardFloer.ClassMaslov HeegaardFloer.CurveFamily
open HeegaardFloer.TrivializationFamily (change dom change_comp change_self)
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Polygon FloerAnalysis.Orientation
open FloerAnalysis.IndexBridge (toComplex toComplex_apply continuous_toComplex
  det_toComplex_ne_zero mfderiv_extChartAt_eq_change)
open FarFloer.ContactIndependence (triangleStrip cornerPoint IsOverTriangle)
open FarFloer.Signs
open FloerTheory.RectangleSigns (endLimit_comp_cornerInv tendsto_of_endLimit tendsto_cornerInv)
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherNotions.TriangleIndex

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The determinant, in a trivialisation along a triangle, of the frame of a representative after
a change. -/
def gaugeDet (Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) (r : StripRep d X)
    (G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (p : ℝ × ℝ) : ℂ :=
  (Ψ (HeegaardFloer.stripPoint p)).det * (toComplex (r.frame p * G p)).det

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] {r : StripRep d X}
  {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}

/-- The determinant read in a chart. -/
theorem gaugeDet_eq {x₀ : X} {p : ℝ × ℝ} (hx : r.map p ∈ dom d x₀)
    (hI : ∀ w, r.frame p (G p (Complex.I • w)) = Complex.I • r.frame p (G p w)) :
    gaugeDet Ψ r G p =
      ((Ψ (HeegaardFloer.stripPoint p)).comp (change d x₀ (r.map p) (r.map p))).det *
        (toComplex (r.frameInChart x₀ p * G p)).det := by
  set C := change d (r.map p) x₀ (r.map p)
  set C' := change d x₀ (r.map p) (r.map p)
  have hmul : ∀ A B : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ), (A.comp B).det = A.det * B.det :=
    fun A B => LinearMap.det_comp _ _
  have hCC : C'.det * C.det = 1 := by
    rw [← hmul, change_comp (mem_chart_source _ _) hx (mem_chart_source _ _),
      change_self (mem_chart_source _ _)]
    exact LinearMap.det_id
  have hread : r.frameInChart x₀ p * G p = C.restrictScalars ℝ * (r.frame p * G p) := by
    rw [StripRep.frameInChart, mfderiv_extChartAt_eq_change hx]
    rfl
  have hT : toComplex (r.frameInChart x₀ p * G p) = C.comp (toComplex (r.frame p * G p)) := by
    refine ContinuousLinearMap.ext fun w => ?_
    rw [ContinuousLinearMap.comp_apply, toComplex_apply (L := r.frame p * G p) hI, hread,
      toComplex_apply fun w => ?_]
    · rfl
    · show C (r.frame p (G p (Complex.I • w))) = Complex.I • C (r.frame p (G p w))
      rw [hI, map_smul]
  rw [hT, hmul, hmul, gaugeDet]
  linear_combination -(Ψ (HeegaardFloer.stripPoint p)).det * (toComplex (r.frame p * G p)).det * hCC

variable {u : C(closedBall (0 : ℂ) 1, X)}

/-- The limit of the determinant from those of the point of the disc and of the frame read in a
chart. -/
theorem tendsto_gaugeDet (hΨ : IsTrivialization u Ψ)
    (hu : ∀ p ∈ triangleStrip, r.map p = diskExtension u (HeegaardFloer.stripPoint p))
    (hI : ∀ p ∈ triangleStrip, ∀ w,
      r.frame p (G p (Complex.I • w)) = Complex.I • r.frame p (G p w))
    {T : Type*} {l : Filter T} {e : T → ℝ × ℝ} (he : ∀ᶠ w in l, e w ∈ triangleStrip) {z₀ : ℂ}
    (hz₀ : z₀ ∈ closedBall (0 : ℂ) 1) (hz : Tendsto (HeegaardFloer.stripPoint ∘ e) l (𝓝 z₀))
    {M : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hM : Tendsto (fun w => r.frameInChart (diskExtension u z₀) (e w) * G (e w)) l (𝓝 M)) :
    Tendsto (gaugeDet Ψ r G ∘ e) l (𝓝 ((Ψ z₀).det * (toComplex M).det)) := by
  set x₀ := diskExtension u z₀
  have hz' : Tendsto (HeegaardFloer.stripPoint ∘ e) l (𝓝[closedBall 0 1] z₀) :=
    tendsto_nhdsWithin_iff.2 ⟨hz, he.mono fun w hw =>
      (continuousOn_stripPoint_triangle.2 hw).1⟩
  have hfc := MultiplicityUnique.continuousOn_diskExtension u
  have hsrc : ∀ᶠ w in l, r.map (e w) ∈ dom d x₀ := by
    filter_upwards [hz'.eventually ((hfc z₀ hz₀).preimage_mem_nhdsWithin
      ((chartAt (Fin d → ℂ) x₀).open_source.mem_nhds (mem_chart_source _ x₀))), he] with w hw hwe
    rw [hu _ hwe]
    exact hw
  have h1 := ((isTrivialization_iff_isFrameOn.1 hΨ z₀ hz₀).2 x₀ (mem_chart_source _ x₀)).tendsto
  simp only [x₀, change_self (mem_chart_source _ _), ContinuousLinearMap.comp_id] at h1
  have h2 := ((ContinuousLinearMap.continuous_det.tendsto _).comp (h1.comp hz')).mul
    (((ContinuousLinearMap.continuous_det.comp continuous_toComplex).tendsto M).comp hM)
  refine h2.congr' ?_
  filter_upwards [hsrc, he] with w hw hwe
  simp only [Function.comp_apply]
  rw [gaugeDet_eq hw (hI _ hwe), hu _ hwe]

variable {Tα Tβ Tγ : Set X} {x y v : X} {K : FloerAnalysis.EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {ψ : TriangleClass Tα Tβ Tγ x y v} {F : FramedTriple (d := d) Tα Tβ Tγ} {k : ℤ}

/-- The determinant of a gauge is continuous on the triangle. -/
theorem continuousOn_gaugeDet (hΨ : IsTrivialization u Ψ) (hr : IsOverTriangle r K ψ)
    (hG : IsTriangleGauge F r x y v k G)
    (hu : ∀ p ∈ triangleStrip, r.map p = diskExtension u (HeegaardFloer.stripPoint p)) :
    ContinuousOn (gaugeDet Ψ r G) triangleStrip := by
  intro p hp
  obtain ⟨hc, hm⟩ := continuousOn_stripPoint_triangle
  have hx : r.map p ∈ dom d (r.map p) := mem_chart_source _ _
  have h := tendsto_gaugeDet (l := 𝓝[triangleStrip] p) (e := id) hΨ hu hG.map_smul_I
    self_mem_nhdsWithin (hm hp).1 (hc p hp) (M := r.frameInChart (r.map p) p * G p) (by
      rw [← hu p hp]
      exact (contDiffWithinAt_triangleFrameInChart hr hp
        (mem_extChartAt_source _)).1.continuousWithinAt.mul (hG.contDiffOn.continuousOn p hp))
  rw [ContinuousWithinAt, gaugeDet_eq hx (hG.map_smul_I p hp), change_self hx,
    ContinuousLinearMap.comp_id]
  exact h

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] in
/-- The determinant of a gauge has no zeros on the triangle. -/
theorem gaugeDet_ne_zero (hΨ : IsTrivialization u Ψ) (hr : IsOverTriangle r K ψ)
    (hG : IsTriangleGauge F r x y v k G) {p : ℝ × ℝ} (hp : p ∈ triangleStrip) :
    gaugeDet Ψ r G p ≠ 0 := by
  refine mul_ne_zero (MaslovUnique.det_ne_zero hΨ (continuousOn_stripPoint_triangle.2 hp).1)
    (det_toComplex_ne_zero (IsUnit.mul ?_ (hG.isUnit hp)) (hG.map_smul_I p hp))
  exact ⟨⟨_, _, (hr.2.1 p hp).1, (hr.2.1 p hp).2⟩, rfl⟩

/-- The disc without the vertices of the triangle is convex. -/
theorem convex_puncturedTriangle : Convex ℝ puncturedTriangle := by
  refine convex_iff_pairwise_pos.2 fun z hz w hw hne a b ha hb hab => ?_
  have h := strictConvex_closedBall ℝ (0 : ℂ) 1 hz.1 hw.1 hne ha hb hab
  rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff] at h
  refine ⟨mem_closedBall_zero_iff.2 h.le, fun h' => ?_⟩
  rcases h' with h' | h' | h' <;> rw [h'] at h <;> simp at h

/-- **The argument.** The determinant of a gauge has a continuous argument on the triangle. -/
theorem exists_argument_gaugeDet (hΨ : IsTrivialization u Ψ) (hr : IsOverTriangle r K ψ)
    (hG : IsTriangleGauge F r x y v k G)
    (hu : ∀ p ∈ triangleStrip, r.map p = diskExtension u (HeegaardFloer.stripPoint p)) :
    ∃ φ : ℝ × ℝ → ℝ, ContinuousOn φ triangleStrip ∧ ∀ p ∈ triangleStrip,
      Complex.exp ((2 * φ p : ℝ) * Complex.I) = ClassMaslov.turn (gaugeDet Ψ r G p) := by
  obtain ⟨hc, hm⟩ := continuousOn_stripPoint_triangle
  have hinv : ∀ p ∈ triangleStrip, IndexBridge.stripPoint (HeegaardFloer.stripPoint p) = p :=
    fun p hp => by
      rw [IndexBridge.stripPoint, stripPoint_eq_stripMap, stripInv_stripMap (by simpa using hp.1.1)]
      simp
  have hmem : ∀ z ∈ puncturedTriangle, IndexBridge.stripPoint z ∈ triangleStrip := fun z hz =>
    (stripPoint_mem_triangleStrip (X := ℂ) hz).1
  have hcont : ContinuousOn IndexBridge.stripPoint puncturedTriangle :=
    (Complex.continuous_re.prodMk Complex.continuous_im).comp_continuousOn
      (continuousOn_stripInv.mono fun z hz => ⟨hz.1, fun h => hz.2 (by
        rcases h with h | h <;> simp [h])⟩)
  obtain ⟨φ, hφ, h⟩ := exists_argument_of_convex convex_puncturedTriangle
    ((continuousOn_gaugeDet hΨ hr hG hu).comp hcont hmem)
    fun z hz => gaugeDet_ne_zero hΨ hr hG (hmem z hz)
  refine ⟨φ ∘ HeegaardFloer.stripPoint, hφ.comp hc hm, fun p hp => ?_⟩
  have h1 := h _ (hm hp)
  simp only [Function.comp_apply, hinv p hp] at h1 ⊢
  have h0 : (‖gaugeDet Ψ r G p‖ : ℂ) ≠ 0 := by
    simpa using gaugeDet_ne_zero hΨ hr hG hp
  rw [ClassMaslov.turn, (div_eq_iff h0).2 (h1.trans (mul_comm _ _)), ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] in
/-- The determinant of a frame after a rotation. -/
theorem det_toComplex_mul_endRotation (A : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) (θ : Fin d → ℝ)
    (s : ℝ) : (toComplex (A.restrictScalars ℝ * TR.endRotation θ s)).det =
      A.det * Complex.exp ((s * ∑ k, θ k : ℝ) * Complex.I) := by
  classical
  have h : toComplex (A.restrictScalars ℝ * TR.endRotation θ s) =
      A.comp (toComplex (TR.endRotation θ s)) := by
    refine ContinuousLinearMap.ext fun w => ?_
    rw [ContinuousLinearMap.comp_apply, toComplex_apply (TR.endRotation_smul_I θ s),
      toComplex_apply fun w => ?_]
    · rfl
    · show A (TR.endRotation θ s (Complex.I • w)) = Complex.I • A (TR.endRotation θ s w)
      rw [TR.endRotation_smul_I, map_smul]
  have hd : (toComplex (TR.endRotation θ s)).det =
      (Matrix.diagonal fun k => Complex.exp ((θ k : ℂ) * Complex.I * s)).det := by
    rw [toComplex]
    refine (LinearMap.det_toLin' _).trans (congrArg Matrix.det ?_)
    ext i k
    by_cases hik : i = k
    · subst hik; simp
    · simp [hik]
  rw [h, show (A.comp (toComplex (TR.endRotation θ s))).det = _ from LinearMap.det_comp _ _]
  change A.det * (toComplex (TR.endRotation θ s)).det = _
  rw [hd, Matrix.det_diagonal, ← Complex.exp_sum]
  congr 2
  push_cast
  rw [mul_right_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- **The jump at an end.** At an end where a gauge tends to a frame turned by the angles `θ`, a
continuous argument of its determinant jumps by their sum. -/
theorem exists_tendsto_end (hΨ : IsTrivialization u Ψ) (hr : IsOverTriangle r K ψ)
    (hG : IsTriangleGauge F r x y v k G)
    (hu : ∀ p ∈ triangleStrip, r.map p = diskExtension u (HeegaardFloer.stripPoint p))
    {φ : ℝ × ℝ → ℝ} (hφ : ContinuousOn φ triangleStrip) (hφG : ∀ p ∈ triangleStrip,
      Complex.exp ((2 * φ p : ℝ) * Complex.I) = ClassMaslov.turn (gaugeDet Ψ r G p))
    {l : Filter ℝ} [l.NeBot] (hl : ∀ U ∈ l, ∃ V ∈ l, V ⊆ U ∧ IsPreconnected V)
    {e : ℝ × ℝ → ℝ × ℝ} {U : Set ℝ} (hU : U ∈ l) (he : ContinuousOn e (Icc 0 1 ×ˢ U))
    (hm : MapsTo e (Icc 0 1 ×ˢ U) triangleStrip) {z₀ : ℂ} (hz₀ : z₀ ∈ closedBall (0 : ℂ) 1)
    (hz : ∀ s, Tendsto (HeegaardFloer.stripPoint ∘ e) ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝 z₀))
    {A : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} (hA : A.det ≠ 0) {θ : Fin d → ℝ}
    (hM : ∀ s, Tendsto (fun w => r.frameInChart (diskExtension u z₀) (e w) * G (e w))
      ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝 (A.restrictScalars ℝ * TR.endRotation θ s))) :
    ∃ L : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, Tendsto (fun t => φ (e (s, t))) l (𝓝 (s * ∑ k, θ k + L)) := by
  set c := (Ψ z₀).det * A.det with hc
  have hc0 : c ≠ 0 := mul_ne_zero (MaslovUnique.det_ne_zero hΨ hz₀) hA
  set D₁ : ℝ → ℂ := fun s => c * Complex.exp ((s * ∑ k, θ k : ℝ) * Complex.I) with hD₁
  have hlim : ∀ s, Tendsto (gaugeDet Ψ r G ∘ e) ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝 (D₁ s)) :=
    fun s => by
      have h := tendsto_gaugeDet hΨ hu hG.map_smul_I (e := e) ?_ hz₀ (hz s) (hM s)
      · rwa [det_toComplex_mul_endRotation, ← mul_assoc] at h
      · filter_upwards [(eventually_mem_nhdsWithin (a := s) (s := Icc (0 : ℝ) 1)).prod_inl l,
          (show ∀ᶠ t in l, t ∈ U from hU).prod_inr _] with w h1 h2
        exact hm ⟨h1, h2⟩
  have hD₁c : Continuous D₁ := by fun_prop
  have hunif : TendstoUniformlyOn (fun t s => gaugeDet Ψ r G (e (s, t))) D₁ l (Icc 0 1) := by
    rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc,
      tendstoLocallyUniformlyOn_iff_forall_tendsto]
    intro s _
    refine Tendsto.mono_right ?_ (nhds_le_uniformity (D₁ s))
    exact ((hD₁c.tendsto s).comp (tendsto_snd.mono_right nhdsWithin_le_nhds)).prodMk_nhds
      ((hlim s).comp tendsto_prod_swap)
  obtain ⟨L, hL⟩ := exists_tendsto_argument hl (D := fun s t => gaugeDet Ψ r G (e (s, t)))
    hD₁c.continuousOn (fun s _ => mul_ne_zero hc0 (Complex.exp_ne_zero _)) hunif hU
    ((continuousOn_gaugeDet hΨ hr hG hu).comp he hm) (φ := fun s t => φ (e (s, t)))
    (hφ.comp he hm) (fun s hs t ht => hφG _ (hm ⟨hs, ht⟩))
    (φ₁ := fun s => s * ∑ k, θ k + Complex.arg c) (by fun_prop) fun s _ => by
      rw [hD₁, turn_mul, turn_exp, turn_eq_exp_arg hc0, ← Complex.exp_add]
      congr 1
      simp
      ring
  exact ⟨Complex.arg c + L, fun s hs => by rw [← add_assoc]; exact hL s hs⟩

/-- **The jumps at the three corners.** A continuous argument of the determinant of a gauge jumps at
the three corners by the sums of the angles of the gauge there. -/
theorem exists_jumps [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] (hΨ : IsTrivialization u Ψ)
    (hr : IsOverTriangle r K ψ) (hK : IsComplexFamily K) (hG : IsTriangleGauge F r x y v k G)
    (huw : IsWhitneyTriangle Tα Tβ Tγ x y v u)
    (hu : ∀ p ∈ triangleStrip, r.map p = diskExtension u (HeegaardFloer.stripPoint p))
    {φ : ℝ × ℝ → ℝ} (hφ : ContinuousOn φ triangleStrip) (hφG : ∀ p ∈ triangleStrip,
      Complex.exp ((2 * φ p : ℝ) * Complex.I) = ClassMaslov.turn (gaugeDet Ψ r G p)) :
    (∃ L : ℝ, ∀ s ∈ Icc (0 : ℝ) 1,
      Tendsto (fun t => φ (s, t)) atBot (𝓝 (s * ∑ i, F.ab.angle x i + L))) ∧
    (∃ L : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, Tendsto (fun t => φ (holoMap (cornerInv 0) (s, t))) atBot
      (𝓝 (s * ∑ i, F.bc.angle y i + L))) ∧
    ∃ L : ℝ, ∀ s ∈ Icc (0 : ℝ) 1,
      Tendsto (fun t => φ (s, t)) atTop (𝓝 (s * ∑ i, shiftEnd k (F.ac.angle v) i + L)) := by
  obtain ⟨hx, hy, hv⟩ := hG.endLimit_frameInChart hr hK
  obtain ⟨mx, my, mv⟩ := mem_inter_of_isOverTriangle hr
  have hdet : ∀ {A : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}, Function.Bijective A → A.det ≠ 0 :=
    fun {A} h => (LinearEquiv.ofBijective A.toLinearMap h).isUnit_det'.ne_zero
  have hl : ∀ (A : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) (θ : Fin d → ℝ),
      ContDiff ℝ 1 fun s => A.restrictScalars ℝ * TR.endRotation θ s := fun A θ =>
    contDiff_const.mul (TR.contDiff_endRotation θ (n := 1))
  have hdisc : ∀ (z : ℂ) (h : z ∈ closedBall (0 : ℂ) 1), diskExtension u z = u ⟨z, h⟩ :=
    fun z h => dif_pos h
  have hI : -Complex.I ∈ closedBall (0 : ℂ) 1 := by simp
  have hI' : Complex.I ∈ closedBall (0 : ℂ) 1 := by simp
  have h1 : (-1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hm : ∀ U : Set ℝ, 0 ∉ U → MapsTo id (Icc (0 : ℝ) 1 ×ˢ U) triangleStrip := fun U hU p hp =>
    ⟨⟨hp.1, mem_univ _⟩, fun h => hU (by simpa [show p = 0 from h] using hp.2)⟩
  refine ⟨?_, ?_, ?_⟩
  · refine exists_tendsto_end hΨ hr hG hu hφ hφG (fun U => exists_preconnected_atBot) (e := id)
      (U := Iio 0) (Iio_mem_atBot 0) continuousOn_id ?_ hI ?_ (hdet (F.ab.bijective_β x mx.2))
      fun s => ?_
    · exact hm _ (by simp)
    · intro s W hW
      obtain ⟨R, hR⟩ := StripDisc.exists_forall_stripMap_mem_bot hW
      rw [mem_map]
      filter_upwards [(eventually_mem_nhdsWithin (a := s) (s := Icc (0 : ℝ) 1)).prod_inl atBot,
        (eventually_le_atBot (-R)).prod_inr _] with w h1 h2
      simpa [stripPoint_eq_stripMap] using
        hR (w.1 + w.2 * Complex.I) (by simpa using h1) (by simpa using le_neg.1 h2)
    · rw [hdisc _ hI, huw.1 _ rfl]
      exact (tendsto_of_endLimit hx (hl _ _) (by simpa using tendsto_neg_atBot_atTop)).1
  · refine exists_tendsto_end hΨ hr hG hu hφ hφG (fun U => exists_preconnected_atBot)
      (e := holoMap (cornerInv 0)) (U := Iio 0) (Iio_mem_atBot 0) ?_ ?_ h1 ?_
      (hdet (F.bc.bijective_β y my.2)) fun s => ?_
    · exact fun w hw => (cornerInv_point hw.1 hw.2).2.2.continuousAt.continuousWithinAt
    · exact fun w hw => (cornerInv_point hw.1 hw.2).1
    · intro s
      have h0 : ContinuousAt HeegaardFloer.stripPoint ((0, 0) : ℝ × ℝ) := by
        rw [show HeegaardFloer.stripPoint = fun p : ℝ × ℝ => stripMap (p.1 + p.2 * Complex.I) from
          funext stripPoint_eq_stripMap]
        refine ContinuousAt.comp (g := stripMap) ?_ (by fun_prop)
        exact (StripDisc.contDiffAt_stripMap (n := 0)
          (exp_pi_I_mul_add_I_ne_zero (by simp) (by simp))).continuousAt
      have h := h0.tendsto.comp (tendsto_cornerInv 0 s).1
      rwa [stripPoint_eq_stripMap, show (((0, 0) : ℝ × ℝ).1 : ℂ) + ((0, 0) : ℝ × ℝ).2 * Complex.I
        = 0 by simp, stripMap_zero_eq] at h
    · rw [hdisc _ h1, huw.2.1 _ rfl]
      exact (tendsto_of_endLimit (endLimit_comp_cornerInv
        (f := fun p => r.frameInChart y p * G p) hy) (hl _ _)
        (by simpa using tendsto_neg_atBot_atTop)).1
  · refine exists_tendsto_end hΨ hr hG hu hφ hφG (fun U => exists_preconnected_atTop) (e := id)
      (U := Ioi 0) (Ioi_mem_atTop 0) continuousOn_id ?_ hI' ?_ (hdet (F.ac.bijective_β v mv.2))
      fun s => ?_
    · exact hm _ (by simp)
    · intro s W hW
      obtain ⟨R, hR⟩ := StripDisc.exists_forall_stripMap_mem_top hW
      rw [mem_map]
      filter_upwards [(eventually_mem_nhdsWithin (a := s) (s := Icc (0 : ℝ) 1)).prod_inl atTop,
        (eventually_ge_atTop R).prod_inr _] with w h1 h2
      simpa [stripPoint_eq_stripMap] using
        hR (w.1 + w.2 * Complex.I) (by simpa using h1) (by simpa using h2)
    · rw [hdisc _ hI', huw.2.2.1 _ rfl]
      exact (tendsto_of_endLimit hv (hl _ _) (tendsto_id.congr fun t => by simp)).1

end FurtherNotions.TriangleIndex
