/-
Closed curves in the bands of a doubled surface.
-/
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Nice.PushedCopy
import Canon.Lemmas.FloerAnalysis.MOV.Transport
import Canon.Lemmas.HeegaardFloer.CurveFamily

/-!
# Closed curves in the bands

A periodic curve in the coordinates of a band gives a closed curve of the double, whose velocity
is the image of the derivative.  A closed curve through a point of a band has coordinates near
that point.  The completed edges meet a band in its lines, and those of the two kinds are
disjoint.

## Main definitions and results

* `FarFloer.Sutured.bandCircle`: the closed curve of a periodic curve.
* `FarFloer.Sutured.exists_bandCoordinates`: coordinates along a curve.
* `FarFloer.Sutured.band_mem_completed_iff`, `FarFloer.Sutured.disjoint_completed`.
-/

noncomputable section

open Set Filter Function Topology Surface
open scoped Manifold ContDiff ComplexConjugate

namespace FarFloer.Sutured

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {C : _root_.Sutured.SurfaceCut S}
  {ι : Type} {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
  {G : StraightEnds C ι} (d : DoubledCollars G.collars Y)

/-- The closed curve in the band `i` with coordinates `γ`. -/
def bandCircle (i : ι) (γ : ℝ → ℂ) (z : Circle) : Y := d.band i (γ (Complex.arg z))

theorem bandCircle_exp (i : ι) {γ : ℝ → ℂ} (hγ : Periodic γ (2 * Real.pi)) (s : ℝ) :
    bandCircle d i γ (Circle.exp s) = d.band i (γ s) := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp s))
  rw [bandCircle, hk, hγ.int_mul k s]

theorem range_bandCircle (i : ι) {γ : ℝ → ℂ} (hγ : Periodic γ (2 * Real.pi)) :
    range (bandCircle d i γ) = d.band i '' range γ := by
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨_, mem_range_self _, rfl⟩
  · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
    exact ⟨_, bandCircle_exp d i hγ s⟩

theorem contMDiff_bandCircle (i : ι) {γ : ℝ → ℂ} (hγ : Periodic γ (2 * Real.pi))
    (hs : ContDiff ℝ ∞ γ) (hb : ∀ s, γ s ∈ bandStrip) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => bandCircle d i γ (Circle.exp θ) := by
  simp only [bandCircle_exp d i hγ]
  exact fun s => ((d.contMDiffOn_band i).contMDiffAt (isOpen_bandStrip.mem_nhds (hb s))).comp s
    (hs.contMDiff s)

/-- The velocity of a curve that has coordinates in a band near a point. -/
theorem velocity_eq_of_lift {c : Circle → Y} {i : ι} {θ₀ : ℝ} {ℓ : ℝ → ℂ}
    (hℓ : DifferentiableAt ℝ ℓ θ₀) (hb : ℓ θ₀ ∈ bandStrip)
    (h : (fun θ : ℝ => c (Circle.exp θ)) =ᶠ[𝓝 θ₀] d.band i ∘ ℓ) :
    HeegaardFloer.velocity c (Circle.exp θ₀) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (d.band i) (ℓ θ₀) (deriv ℓ θ₀) := by
  have hbd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (d.band i) (ℓ θ₀) :=
    ((d.contMDiffOn_band i).contMDiffAt (isOpen_bandStrip.mem_nhds hb)).mdifferentiableAt (by simp)
  have hev : (fun θ => c (Circle.exp θ₀ * Circle.exp θ)) =ᶠ[𝓝 (0 : ℝ)]
      d.band i ∘ fun θ => ℓ (θ₀ + θ) := by
    have ht : Tendsto (fun θ => θ₀ + θ) (𝓝 (0 : ℝ)) (𝓝 θ₀) := by
      simpa using (continuous_const.add continuous_id).tendsto (0 : ℝ) (f := fun θ => θ₀ + θ)
    filter_upwards [ht.eventually h] with θ hθ
    rw [← Circle.exp_add]
    exact hθ
  have hl : HasDerivAt (fun θ => ℓ (θ₀ + θ)) (deriv ℓ θ₀) 0 :=
    HasDerivAt.comp_const_add θ₀ 0 (by rw [add_zero]; exact hℓ.hasDerivAt)
  have hm : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun θ => ℓ (θ₀ + θ)) 0 :=
    mdifferentiableAt_iff_differentiableAt.2 hl.differentiableAt
  have hbd' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (d.band i) (ℓ (θ₀ + 0)) := by rw [add_zero]; exact hbd
  rw [FloerAnalysis.MOV.velocity_eq_mfderiv ((hbd'.comp 0 hm).congr_of_eventuallyEq hev),
    hev.mfderiv_eq, mfderiv_comp (0 : ℝ) hbd' hm, mfderiv_eq_fderiv]
  show mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (d.band i) (ℓ (θ₀ + 0)) (fderiv ℝ (fun θ => ℓ (θ₀ + θ)) 0 1) = _
  rw [fderiv_apply_one_eq_deriv, hl.deriv, add_zero]
  rfl

theorem velocity_bandCircle (i : ι) {γ : ℝ → ℂ} (hγ : Periodic γ (2 * Real.pi))
    (hs : ContDiff ℝ ∞ γ) (hb : ∀ s, γ s ∈ bandStrip) (s : ℝ) :
    HeegaardFloer.velocity (bandCircle d i γ) (Circle.exp s) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (d.band i) (γ s) (deriv γ s) :=
  velocity_eq_of_lift d (hs.differentiable (by simp) s) (hb s)
    (Eventually.of_forall fun θ => bandCircle_exp d i hγ θ)

theorem injective_mfderiv_band (i : ι) {z : ℂ} (hz : z ∈ bandStrip) :
    Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (d.band i) z) := by
  set T : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (d.band i) z
  show Injective T
  refine (LinearMap.ker_eq_bot (f := (T : ℂ →ₗ[ℝ] ℂ))).1 ?_
  by_contra h
  exact (d.det_band_pos i z hz).ne' ((LinearMap.det_eq_zero_iff_ker_ne_bot (f := (T : ℂ →ₗ[ℝ] ℂ))).2 h)

/-- The derivative of a band is periodic. -/
theorem mfderiv_band_eq_of_samePoint (i : ι) {z w : ℂ} (hz : z ∈ bandStrip) (h : SamePoint z w)
    (v : ℂ) : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (d.band i) w v =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (d.band i) z v := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h.2
  set q : ℂ := z - w
  have hq : q.re = 0 ∧ q.im = k * (2 * Real.pi) := by simp [q, h.1, hk]
  have hw : w ∈ bandStrip := show |w.re| < 1 from h.1 ▸ hz
  have hev : d.band i ∘ (fun u => u + q) =ᶠ[𝓝 w] d.band i := by
    filter_upwards [isOpen_bandStrip.mem_nhds hw] with u hu
    exact (d.band_eq_iff i i _ (show |(u + q).re| < 1 by simpa [bandStrip, hq.1] using hu) u hu).2
      ⟨rfl, by simp [hq.1], Circle.exp_eq_exp.2 ⟨k, by simp [hq.2]⟩⟩
  have hzq : w + q = z := by simp [q]
  have hb : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (d.band i) (w + q) := by
    rw [hzq]
    exact ((d.contMDiffOn_band i).contMDiffAt (isOpen_bandStrip.mem_nhds hz)).mdifferentiableAt
      (by simp)
  have hT : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun u : ℂ => u + q) w :=
    mdifferentiableAt_iff_differentiableAt.2 (differentiableAt_id.add_const q)
  rw [← hev.mfderiv_eq, mfderiv_comp w hb hT, mfderiv_eq_fderiv, fderiv_add_const, fderiv_fun_id, hzq]
  rfl

/-- Two curves with independent coordinates at a common point are transverse there. -/
theorem transverse_of_lifts {i : ι} {w : ℂ} (hw : w ∈ bandStrip) {u v : ℂ}
    (h : (conj u * v).im ≠ 0) {a b : ℂ} (ha : a = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (d.band i) w u)
    (hb : b = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (d.band i) w v) : (conj a * b).im ≠ 0 := by
  rw [ha, hb]
  exact (FloerAnalysis.MOV.im_conj_mul_apply
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (d.band i) w : ℂ →L[ℝ] ℂ) u v).trans_ne
      (mul_ne_zero (d.det_band_pos i w hw).ne' h)

/-- Near a point of a band a closed curve has coordinates. -/
theorem exists_bandCoordinates [RiemannSurface Y] {c : Circle → Y}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c (Circle.exp θ)) {i : ι} {w : ℂ}
    (hw : w ∈ bandStrip) {θ₀ : ℝ} (h : c (Circle.exp θ₀) = d.band i w) :
    ∃ ℓ : ℝ → ℂ, DifferentiableAt ℝ ℓ θ₀ ∧ ℓ θ₀ = w ∧
      (fun θ : ℝ => c (Circle.exp θ)) =ᶠ[𝓝 θ₀] d.band i ∘ ℓ ∧ ∀ᶠ θ in 𝓝 θ₀, ℓ θ ∈ bandStrip := by
  set U := bandStrip ∩ Complex.im ⁻¹' Ioo (w.im - 1) (w.im + 1)
  have hinj : InjOn (d.band i) U := by
    intro x hx y hy he
    obtain ⟨-, hre, him⟩ := (d.band_eq_iff i i x hx.1 y hy.1).1 he
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 him
    have h1 : x.im ∈ Ioo (w.im - 1) (w.im + 1) := hx.2
    have h2 : y.im ∈ Ioo (w.im - 1) (w.im + 1) := hy.2
    have hk0 : k = 0 := by
      have h4 : |(k : ℝ)| * (2 * Real.pi) < 1 * (2 * Real.pi) := by
        rw [← abs_of_pos Real.two_pi_pos, ← abs_mul, abs_of_pos Real.two_pi_pos]
        exact abs_lt.2 ⟨by linarith [h1.1, h2.2, Real.two_le_pi],
          by linarith [h1.2, h2.1, Real.two_le_pi]⟩
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast lt_of_mul_lt_mul_right h4 Real.two_pi_pos.le)
    exact Complex.ext hre (by simp [hk0] at hk; exact hk)
  obtain ⟨e, hes, hec, hsm, -⟩ := FloerAnalysis.exists_openPartialHomeomorph_of_det_pos
    (isOpen_bandStrip.inter (isOpen_Ioo.preimage Complex.continuous_im))
    ((d.contMDiffOn_band i).mono inter_subset_left) hinj fun x hx => d.det_band_pos i x hx.1
  have hwU : w ∈ e.source := hes ▸ ⟨hw, by simp⟩
  have hew : e w = c (Circle.exp θ₀) := by rw [hec, h]
  have hmem : c (Circle.exp θ₀) ∈ e.target := hew ▸ e.map_source hwU
  have hev := hc.continuous.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hmem)
  refine ⟨fun θ => e.symm (c (Circle.exp θ)),
    mdifferentiableAt_iff_differentiableAt.1 (((hsm.contMDiffAt (e.open_target.mem_nhds hmem)).comp θ₀
      (hc θ₀)).mdifferentiableAt (by simp)), by show e.symm (c (Circle.exp θ₀)) = w; rw [← hew, e.left_inv hwU], ?_, ?_⟩
  · filter_upwards [hev] with θ hθ
    show c (Circle.exp θ) = d.band i (e.symm (c (Circle.exp θ)))
    rw [← hec, e.right_inv hθ]
  · filter_upwards [hev] with θ hθ
    exact (hes.subset (e.map_target hθ)).1

variable [RiemannSurface Y]

omit [RiemannSurface Y] in
/-- A point of a band is on completed edges exactly on their lines. -/
theorem band_mem_completed_iff (c : Bool) (i : ι) {w : ℂ} (hw : w ∈ bandStrip) :
    d.band i w ∈ d.completed (G.line c) (edgeOf C c) ↔
      ∃ a ∈ G.line c i, Circle.exp w.im = Circle.exp a := by
  have hw' : -conj w ∈ bandStrip := by
    show |(-conj w).re| < 1
    rw [Complex.neg_re, Complex.conj_re, abs_neg]
    exact hw
  have key : ∀ v ∈ bandStrip, 0 < v.re →
      (d.band i v ∈ d.j '' edgeOf C c ↔ ∃ a ∈ G.line c i, Circle.exp v.im = Circle.exp a) := by
    intro v hv hpos
    have hvs : v ∈ collarStrip := ⟨hpos, (abs_re_of_mem_bandStrip hv).2⟩
    rw [d.band_eq i v hvs, d.isOpenEmbedding.injective.mem_set_image, G.mem_edge c i v hvs]
  constructor
  · rintro ((h | ⟨y, ⟨p, hp, rfl⟩, h⟩) | ⟨i', a, ha, h⟩)
    · obtain ⟨p, hp, h⟩ := h
      exact (key w hw ((band_mem_range_iff d i hw).1 ⟨p, h⟩)).1 ⟨p, hp, h⟩
    · have h' : d.band i (-conj w) = d.j p := by rw [← d.τ_band i w hw, ← h, d.involutive]
      obtain ⟨a, ha, he⟩ := (key _ hw' ((band_mem_range_iff d i hw').1 ⟨p, h'.symm⟩)).1
        ⟨p, hp, h'.symm⟩
      exact ⟨a, ha, by simpa using he⟩
    · obtain ⟨rfl, -, him⟩ := (d.band_eq_iff i' i _
        (show |((a : ℂ) * Complex.I).re| < 1 by simp) w hw).1 h
      exact ⟨a, ha, by simpa using him.symm⟩
  · rintro ⟨a, ha, he⟩
    rcases lt_trichotomy w.re 0 with h | h | h
    · obtain ⟨p, hp, hpe⟩ := (key _ hw' (by simpa using h)).2 ⟨a, ha, by simpa using he⟩
      refine Or.inl (Or.inr ⟨d.j p, ⟨p, hp, rfl⟩, ?_⟩)
      rw [hpe, ← d.τ_band i w hw, d.involutive]
    · exact Or.inr ⟨i, a, ha, (d.band_eq_iff i i _ (show |((a : ℂ) * Complex.I).re| < 1 by simp)
        w hw).2 ⟨rfl, by simp [h], by simpa using he.symm⟩⟩
    · exact Or.inl (Or.inl ((key w hw h).2 ⟨a, ha, he⟩))

omit [RiemannSurface Y] in
theorem ne_middle (p : S) (i : ι) (a : ℝ) : d.j p ≠ d.band i (a * Complex.I) := fun h => by
  simpa using (band_mem_range_iff d i (show |((a : ℂ) * Complex.I).re| < 1 by simp)).1 ⟨p, h⟩

omit [RiemannSurface Y] in
/-- The completed edges of the two kinds are disjoint. -/
theorem disjoint_completed :
    Disjoint (d.completed (G.line false) (edgeOf C false))
      (d.completed (G.line true) (edgeOf C true)) := by
  have hE : ∀ p, p ∈ edgeOf C false → p ∉ edgeOf C true := fun p h h' =>
    disjoint_left.1 C.disjoint_edges h' h
  have hmid : ∀ (p : S) (i : ι) (a : ℝ), d.τ (d.j p) ≠ d.band i (a * Complex.I) := fun p i a h => by
    have := congrArg d.τ h
    rw [d.involutive, d.τ_band i _ (show |((a : ℂ) * Complex.I).re| < 1 by simp)] at this
    rw [show -conj ((a : ℂ) * Complex.I) = (a : ℂ) * Complex.I by simp] at this
    exact ne_middle d p i a this
  refine disjoint_left.2 ?_
  rintro _ ((⟨p, hp, rfl⟩ | ⟨_, ⟨p, hp, rfl⟩, rfl⟩) | ⟨i, a, ha, rfl⟩) <;>
    rintro ((⟨q, hq, h⟩ | ⟨_, ⟨q, hq, rfl⟩, h⟩) | ⟨i', b, hb, h⟩)
  · exact hE p hp (d.isOpenEmbedding.injective h ▸ hq)
  · exact d.notMem_range q (h ▸ mem_range_self _)
  · exact ne_middle d p i' b h.symm
  · exact d.notMem_range p (h ▸ mem_range_self _)
  · exact hE p hp (d.isOpenEmbedding.injective (d.involutive.injective h) ▸ hq)
  · exact hmid p i' b h.symm
  · exact ne_middle d q i a h
  · exact hmid q i a h
  · obtain ⟨rfl, -, him⟩ := (d.band_eq_iff i' i _ (show |((b : ℂ) * Complex.I).re| < 1 by simp) _
      (show |((a : ℂ) * Complex.I).re| < 1 by simp)).1 h
    have : b = a := G.injOn i' (Or.inr hb) (Or.inl ha) (by simpa using him)
    exact disjoint_left.1 (Finset.disjoint_coe.2 (G.disjoint_line i')) ha (this ▸ hb)

end FarFloer.Sutured

end
