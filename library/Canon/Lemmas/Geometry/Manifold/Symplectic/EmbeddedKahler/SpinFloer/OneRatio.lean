/-
Strips over one class with spin frames have one ratio.
-/
import Canon.Lemmas.FloerApplications.Signs.Transport.PotentialSegment
import Canon.Lemmas.Geometry.Manifold.Symplectic.EmbeddedKahler.SpinFloer.ClassRatio
import Canon.Lemmas.Geometry.Manifold.Symplectic.EmbeddedKahler.SpinFloer.Reframe

/-!
# The ratio of a class

Along strips with spin frames a coherent system of orientations differs from signs of the normal
forms by a ratio.  It depends only on the homotopy class of the strip.

## Main results

* `FloerAnalysis.Orientation.HasNormalRatio.of_frame_eq`: another potential.
* `SpinFloer.IsSpinStrip.eq_of_map_eq`: two strips with the same map.
* `SpinFloer.IsSpinStrip.eq`: two strips over one class.
-/

open Set HeegaardFloer FloerAnalysis.Orientation
open FarFloer.Signs (potentialSegment potentialSegment_zero potentialSegment_one
  isOver_potentialSegment isContinuousFamily_potentialSegment)
open SeidelSmith.StripIndex (IsEndBasis)
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {T₀ T₁ : Set M} {x y : ↥(T₀ ∩ T₁)}
  {φ : WhitneyClass T₀ T₁ (x : M) y} {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M)}
  {o : CoherentOrientation 𝒥 T₀ T₁} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}
  {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ} {ε : ℤˣ}
  {r r' : StripRep d M} {a b : Fin d → ℝ}

/-- **The ratio does not depend on the potential.** -/
theorem HasNormalRatio.of_frame_eq (hJ : J ∈ 𝒥)
    (hi : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (q : M) (v : Fin d → ℂ), J s q v = (Complex.I • v : Fin d → ℂ))
    (hs : IsModelSign a b sgn) (hr : IsNormalStrip φ a b r) (hr' : IsNormalStrip φ a b r')
    (hm : r'.map = r.map) (hf : r'.frame = r.frame) (hg : r'.coframe = r.coframe)
    (h : HasNormalRatio o sgn φ J r ε) : HasNormalRatio o sgn φ J r' ε := by
  obtain ⟨f, hfr⟩ := hr.exists_isModelFraming
  obtain ⟨g, hgr⟩ := hr'.exists_isModelFraming
  have hγ (τ) (hτ : τ ∈ Icc (0 : ℝ) 1) : IsNormalStrip φ a b (potentialSegment r r' τ) :=
    ⟨isOver_potentialSegment hr.isOver hr'.isOver hm hf τ, hr.map_smul_I,
      convex_isPotential a b hr.isPotential hr'.isPotential (sub_nonneg.2 hτ.2) hτ.1
        (sub_add_cancel 1 τ), hr.isGeneric_left, hr.isGeneric_right⟩
  obtain ⟨C, hC⟩ := hr.isPotential.exists_bound
  obtain ⟨C', hC'⟩ := hr'.isPotential.exists_bound
  have hγc : IsSupContinuous (fun τ => (potentialSegment r r' τ).potential) (Icc 0 1) :=
    isSupContinuous_segment continuousOn_id fun p hp =>
      (norm_sub_le _ _).trans (add_le_add (hC' p hp) (hC p hp))
  obtain ⟨σ, hσ⟩ := (stripModel d).exists_transportSign hr.isGeneric_left hr.isGeneric_right
    (fun τ hτ => (hγ τ hτ).isPotential) hγc f g
  have e0 := potentialSegment_zero r r'
  have e1 := potentialSegment_one hm hf hg
  have h1 := hs.transport _ f g σ (fun τ hτ => (hγ τ hτ).isPotential) hγc (by rwa [e0])
    (by rwa [e1]) hσ
  have h2 := o.sign_transport φ (fun _ => J) (potentialSegment r r') f g σ
    (fun τ hτ => ⟨hJ, (hγ τ hτ).isOver⟩) continuousOn_const
    (isContinuousFamily_potentialSegment hr.isOver hr'.isOver hm hf)
    (by rw [e0]; exact hr.isFraming hi hfr) (by rw [e1]; exact hr'.isFraming hi hgr) <| by
      have h3 (τ) : (potentialSegment r r' τ).operator J =
          modelOperator (potentialSegment r r' τ).potential :=
        operator_eq_modelOperator (r := potentialSegment r r' τ)
          (fun p hp => (hr.isOver.2.1 p hp).2) hr.map_smul_I hi
      simpa only [h3] using hσ
  rw [e0, e1] at h1 h2
  exact hr'.hasNormalRatio_of_framing hJ hi hs hgr (by rw [h2, h f hfr, h1, mul_left_comm])

end FloerAnalysis.Orientation

namespace SpinFloer

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {T₀ T₁ : Set M}
  {A₀ : SpinSubmanifold d T₀} {A₁ : SpinSubmanifold d T₁} {c : Caps A₀ A₁} {x y : ↥(T₀ ∩ T₁)}
  {φ : WhitneyClass T₀ T₁ (x : M) y} {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M)}
  {o : CoherentOrientation 𝒥 T₀ T₁}
  {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ} {k k' : ℤ} {e e' : ℤˣ}
  {q q' : StripRep d M}

/-- **Two strips with the same map** and spin frames have one ratio. -/
theorem IsSpinStrip.eq_of_map_eq (hJ : complexPath d M ∈ 𝒥)
    (hI : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexPath d M))
    (hs : ∀ k, IsModelSign (c.angle x) (shiftEnd k (c.angle y)) sgn)
    (hB : ∀ z ∈ T₀ ∩ T₁, ∃ B θ, IsEndBasis (d := d) T₀ T₁ z B θ) (hq : q.IsOver φ)
    (hq' : q'.IsOver φ) (hm : ∀ p ∈ strip, q'.map p = q.map p)
    (h : IsSpinStrip c o sgn φ k e q) (h' : IsSpinStrip c o sgn φ k' e' q') : e = e' := by
  have hi := fun (s : ℝ) (_ : s ∈ Icc (0 : ℝ) 1) => complexPath_apply (d := d) (X := M) s
  have hF : IsSpinFrame c q' x y k (frameChange q q' 0) :=
    h.isSpinFrame.reframe hq hq' (by simpa using hm)
  have hn : IsNormalStrip φ (c.angle x) (shiftEnd k (c.angle y)) q :=
    ⟨hq, h.isSpinFrame.map_smul_I, h.isPotential, c.isGeneric x, (c.isGeneric y).shiftEnd k⟩
  have hn' : IsNormalStrip φ (c.angle x) (shiftEnd k' (c.angle y)) q' :=
    ⟨hq', h'.isSpinFrame.map_smul_I, h'.isPotential, c.isGeneric x, (c.isGeneric y).shiftEnd k'⟩
  set F := frameChange q q' 0
  -- the first strip with the potential of the second one read in its frame
  let u : StripRep d M := (q.map, q.frame, q.coframe, gaugePotential q' F)
  have hG := hF.isStripGauge hq'
  have hx' : IsEndBasis (d := d) T₀ T₁ x (c.base x) (c.angle x) := by
    simpa [shiftEnd_zero] using c.isEndBasis x (hB x x.2) 0
  have hf (p) (hp : p ∈ strip) : q.frame p = q'.frame p * F p := ContinuousLinearMap.ext fun v => by
    show _ = q'.frame p (q'.coframe p (q.frame (p.1, p.2 - 0) v))
    rw [sub_zero]
    exact (DFunLike.congr_fun (hq'.2.1 p hp).1 _).symm
  have hu : IsNormalStrip φ (c.angle x) (shiftEnd k (c.angle y)) u := by
    refine isNormalStrip_of_gauge hq' hG hx' (c.isEndBasis y (hB y y.2) k) (fun p hp =>
      ⟨(hm p hp).symm, hf p hp, left_inv_eq_right_inv (a := q.frame p) (hq.2.1 p hp).2 ?_⟩)
      (isNormalStrip_regauge hI hq' hG hx' (c.isEndBasis y (hB y y.2) k)).isPotential
    rw [hf p hp, mul_assoc, Ring.mul_inverse_cancel_left _ _ (hG.isUnit p hp)]
    exact (hq'.2.1 p hp).1
  have hqr (p) (hp : p ∈ strip) : u.map p = q'.map p ∧ u.frame p = q'.frame p * F p ∧
      u.potential p = gaugePotential q' F p := ⟨(hm p hp).symm, hf p hp, rfl⟩
  obtain ⟨f, hfr⟩ := hn'.exists_isModelFraming
  have hb := hn'.isFraming hi hfr
  have h1 := sign_changeBorder (o := o) hJ hi hq' hu.isOver hG.contDiffOn hG.isUnit hqr hb
  have h2 := isFraming_changeBorder hi hq' hu.isOver hG.contDiffOn hG.isUnit hqr hb hI
  rw [hu.operator_eq hi] at h2
  have h3 := hF.sign_eq h'.isSpinFrame hq' (hB x x.2) (hB y y.2) hI (hs k) hb
  rw [Links5.gaugePotential_id, Links5.changeBorder_id] at h3
  rw [h.hasNormalRatio.of_frame_eq hJ hi (hs k) hn hu rfl rfl rfl _ h2, h'.hasNormalRatio f hfr,
    h3] at h1
  refine Units.ext (mul_right_cancel₀ ?_ h1)
  rcases (hs k).eq_one_or _ _ hu.isPotential h2 with h | h <;> simp [u, h]

/-- **Two strips over one class** with spin frames have one ratio. -/
theorem IsSpinStrip.eq [T2Space M] (hfl : HasFlatCharts (d := d) T₀ T₁)
    (hK : IsTamedPath T₀ T₁ (complexPath d M)) (hJ : complexPath d M ∈ 𝒥)
    (hs : ∀ k, IsModelSign (c.angle x) (shiftEnd k (c.angle y)) sgn)
    (hB : ∀ z ∈ T₀ ∩ T₁, ∃ B θ, IsEndBasis (d := d) T₀ T₁ z B θ) (hq : q.IsOver φ)
    (hq' : q'.IsOver φ) (h : IsSpinStrip c o sgn φ k e q) (h' : IsSpinStrip c o sgn φ k' e' q') :
    e = e' := by
  obtain ⟨u, u', hu, hu', hm, h1, h2⟩ := exists_isSpinStrip_map_eq hfl hK hJ hq hq' h h'
  exact h1.eq_of_map_eq hJ hK.1 hs hB hu hu' hm h2

end SpinFloer
