import Canon.Lemmas.FloerAnalysis.BP.FingerDisc
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Existence.Standard.Closed
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Drawing.CutDrawing

/-!
# The standard circles

The standard circle `i` is the rim of the left disc of the index `i`, run clockwise, which is also
the rim of the right disc run counterclockwise.  The circles do not separate: every other point is
joined to infinity along a vertical ray.

## Main definitions

* `FloerTheory.AbsoluteGrading.LineModel.circleAt i`: the standard circle.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineModel.hasDerivAt_chart`: the velocity of
  a curve given in a parametrisation.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineModel.isAttachingFamily_circleAt`: the
  circles form an attaching family. -/

noncomputable section

open Set Metric Filter Function FloerAnalysis HeegaardFloer

open scoped Topology Manifold ContDiff Real ComplexConjugate

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineModel

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

variable {n : ℕ} {i j : Fin n} {v w : ℂ}

/-- The parametrisations are smooth. -/
theorem contMDiffOn_param (k : Patch n) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (param k) (dom k) :=
  contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (chart_mem k))

variable {γ : ℝ → Point n} {f : ℝ → ℂ} {k : Patch n} {θ : ℝ} {D : ℂ}

/-- A curve given smoothly in a parametrisation is smooth. -/
theorem contMDiffAt_curve (hev : ∀ᶠ φ in 𝓝 θ, γ φ = param k (f φ)) (hf : f θ ∈ dom k)
    {m : ℕ∞} (hd : ContDiffAt ℝ m f θ) : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) m γ θ :=
  ((((contMDiffOn_param k).contMDiffAt ((isOpen_dom k).mem_nhds hf)).of_le
    (WithTop.coe_le_coe.2 le_top)).comp θ hd.contMDiffAt).congr_of_eventuallyEq hev

/-- **The velocity of a curve given in the parametrisation of its point.** -/
theorem hasDerivAt_chart (hev : ∀ᶠ φ in 𝓝 θ, γ φ = param k (f φ)) (hf : f θ ∈ dom k)
    (hk : patchAt (γ θ) = k) (hd : HasDerivAt f D θ) :
    HasDerivAt (fun φ => chartAt ℂ (γ θ) (γ φ)) D θ := by
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [hev, hd.continuousAt.preimage_mem_nhds ((isOpen_dom k).mem_nhds hf)]
    with φ hφ hfφ
  rw [chartAt_eq, hk, hφ, chart_param hfφ]

/-- The path velocity of such a curve. -/
theorem pathVelocity_eq (hev : ∀ᶠ φ in 𝓝 θ, γ φ = param k (f φ)) (hf : f θ ∈ dom k)
    (hk : patchAt (γ θ) = k) (hd : HasDerivAt f D θ) : pathVelocity γ θ = D :=
  (hasDerivAt_chart hev hf hk hd).deriv

/-- The velocity of a closed curve. -/
theorem velocity_eq {c : Circle → Point n} (hc : ∀ φ, c (Circle.exp φ) = γ φ)
    (hev : ∀ᶠ φ in 𝓝 θ, γ φ = param k (f φ)) (hf : f θ ∈ dom k)
    (hk : patchAt (γ θ) = k) (hd : HasDerivAt f D θ) : velocity c (Circle.exp θ) = D := by
  have e : (fun φ : ℝ => chartAt ℂ (c (Circle.exp θ)) (c (Circle.exp θ * Circle.exp φ))) =
      fun φ => chartAt ℂ (γ θ) (γ (θ + φ)) :=
    funext fun φ => by rw [← Circle.exp_add, hc, hc]
  rw [velocity, e, deriv_comp_const_add (fun φ => chartAt ℂ (γ θ) (γ φ)), add_zero]
  exact (hasDerivAt_chart hev hf hk hd).deriv

/-- A curve with a velocity that is not zero has a differential that is not zero. -/
theorem mfderiv_ne_zero_of_hasDerivAt (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ θ)
    (hd : HasDerivAt (fun φ => chartAt ℂ (γ θ) (γ φ)) D θ) (hD : D ≠ 0) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ θ ≠ 0 := fun e => by
  refine hD (hd.unique ?_)
  have h : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ θ = fderiv ℝ (fun φ => chartAt ℂ (γ θ) (γ φ)) θ := by
    rw [hγ.mfderiv]
    simp [writtenInExtChartAt, Function.comp_def, chartAt_self_eq]
    rfl
  rw [e] at h
  have h' := hd.differentiableAt.hasFDerivAt.hasDerivAt
  rw [← h] at h'
  exact h'.congr_deriv rfl

/-- Injective closed curves that are smooth and regular in parametrisations are embedded
circles. -/
theorem isSmoothEmbedding_of_curve {c : Circle → Point n} (hc : ∀ φ, c (Circle.exp φ) = γ φ)
    (hinj : Injective c)
    (h : ∀ θ, ∃ (k : Patch n) (f : ℝ → ℂ) (D : ℂ), (∀ᶠ φ in 𝓝 θ, γ φ = param k (f φ)) ∧
      f θ ∈ dom k ∧ patchAt (γ θ) = k ∧ ContDiffAt ℝ ∞ f θ ∧ HasDerivAt f D θ ∧ D ≠ 0) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c := by
  have hce : c = Manifold.circleDescent γ := funext fun t => by
    rw [Manifold.circleDescent, ← hc, Circle.exp_arg]
  rw [hce]
  have hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ γ := fun θ => by
    obtain ⟨k, f, D, hev, hf, -, hcd, -⟩ := h θ
    exact contMDiffAt_curve hev hf hcd
  refine Manifold.isSmoothEmbedding_circleDescent (by simp) hsm (fun φ => ?_) (fun θ => ?_)
    fun s t e => ?_
  · rw [← hc, ← hc, Circle.exp_add, Circle.exp_two_pi, mul_one]
  · obtain ⟨k, f, D, hev, hf, hk, -, hd, hD⟩ := h θ
    exact mfderiv_ne_zero_of_hasDerivAt (hsm.mdifferentiableAt (by simp))
      (hasDerivAt_chart hev hf hk hd) hD
  · rw [← hc, ← hc] at e
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hinj e)
    exact ⟨m, by linarith⟩

/-- **The standard circle**: the rim of the left disc, run clockwise. -/
def circleAt (i : Fin n) (t : Circle) : Point n := point n (-(mid n i : ℂ) + conj (t : ℂ))

/-- The coordinate of the circle is on the rim. -/
theorem norm_circleAt (i : Fin n) (t : Circle) :
    ‖-(mid n i : ℂ) + conj (t : ℂ) + mid n i‖ = 1 := by
  rw [show -(mid n i : ℂ) + conj (t : ℂ) + mid n i = conj (t : ℂ) by ring, RCLike.norm_conj,
    Circle.norm_coe]

/-- The circle in the chart across it. -/
theorem circleAt_eq (i : Fin n) (t : Circle) :
    circleAt i t = rimPoint i (-(mid n i : ℂ) + conj (t : ℂ)) :=
  (rimPoint_of_le (norm_circleAt i t).ge).symm

/-- Its coordinates are plane points. -/
theorem isPlanePoint_circleAt (i : Fin n) (t : Circle) :
    IsPlanePoint n (-(mid n i : ℂ) + conj (t : ℂ)) :=
  isPlanePoint_of_collar (mem_collar_of_eq_one (norm_circleAt i t)) (norm_circleAt i t).ge

/-- The points of a standard circle. -/
theorem point_mem_range_circleAt (h : IsPlanePoint n w) :
    point n w ∈ range (circleAt i) ↔ ‖w + mid n i‖ = 1 := by
  refine ⟨fun ⟨t, ht⟩ => ?_, fun hw => ?_⟩
  · rw [← point_injective (isPlanePoint_circleAt i t) h ht, norm_circleAt]
  · have hm : conj (w + mid n i) ∈ Submonoid.unitSphere ℂ := by
      rw [← SetLike.mem_coe, Submonoid.coe_unitSphere, mem_sphere_zero_iff_norm, RCLike.norm_conj,
        hw]
    refine ⟨⟨conj (w + mid n i), hm⟩, congrArg (point n) ?_⟩
    show -(mid n i : ℂ) + conj (conj (w + mid n i)) = w
    rw [Complex.conj_conj]
    ring

/-- The standard circles miss infinity. -/
theorem infinity_notMem_range_circleAt : infinity ∉ range (circleAt i) := fun ⟨t, ht⟩ =>
  point_ne_infinity (isPlanePoint_circleAt i t) ht

/-- The circles are injective. -/
theorem circleAt_injective (i : Fin n) : Injective (circleAt i) := fun s t e =>
  Circle.ext ((starRingEnd ℂ).injective
    (add_left_cancel (point_injective (isPlanePoint_circleAt i s) (isPlanePoint_circleAt i t) e)))

/-- The circle read on the angles. -/
theorem conj_exp (φ : ℝ) :
    conj (Circle.exp φ : ℂ) = Complex.exp (-(φ : ℂ) * Complex.I) := by
  rw [Circle.coe_exp, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  ring

/-- The derivative of the coordinate of a circle. -/
theorem hasDerivAt_circleAt (i : Fin n) (θ : ℝ) :
    HasDerivAt (fun φ : ℝ => -(mid n i : ℂ) + Complex.exp (-(φ : ℂ) * Complex.I))
      (-Complex.I * Complex.exp (-(θ : ℂ) * Complex.I)) θ := by
  have h := (((Complex.ofRealCLM.hasDerivAt (x := θ)).neg.mul_const Complex.I).cexp).const_add
    (-(mid n i : ℂ))
  simpa [mul_comm] using h

/-- Each circle is embedded. -/
theorem isSmoothEmbedding_circleAt (i : Fin n) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (circleAt i) := by
  refine isSmoothEmbedding_of_curve
    (γ := fun φ => point n (-(mid n i : ℂ) + Complex.exp (-(φ : ℂ) * Complex.I)))
    (fun φ => by rw [circleAt, conj_exp]) (circleAt_injective i) fun θ => ?_
  have he : ∀ φ : ℝ, ‖-(mid n i : ℂ) + Complex.exp (-(φ : ℂ) * Complex.I) + mid n i‖ = 1 :=
    fun φ => by rw [← conj_exp]; exact norm_circleAt i _
  exact ⟨.rim i, fun φ => -(mid n i : ℂ) + Complex.exp (-(φ : ℂ) * Complex.I),
    -Complex.I * Complex.exp (-(θ : ℂ) * Complex.I),
    .of_forall fun φ => (rimPoint_of_le (he φ).ge).symm, mem_collar_of_eq_one (he θ),
    patchAt_rim (he θ),
    (contDiff_const.add ((Complex.ofRealCLM.contDiff.neg.mul contDiff_const).cexp)).contDiffAt,
    hasDerivAt_circleAt i θ, mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) (Complex.exp_ne_zero _)⟩

/-- The velocity of a standard circle. -/
theorem velocity_circleAt (i : Fin n) (θ : ℝ) :
    velocity (circleAt i) (Circle.exp θ) = -Complex.I * Complex.exp (-(θ : ℂ) * Complex.I) := by
  have he : ∀ φ : ℝ, ‖-(mid n i : ℂ) + Complex.exp (-(φ : ℂ) * Complex.I) + mid n i‖ = 1 :=
    fun φ => by rw [← conj_exp]; exact norm_circleAt i _
  exact velocity_eq (k := .rim i) (γ := fun φ => point n (-(mid n i : ℂ) + Complex.exp (-(φ : ℂ) * Complex.I)))
    (fun φ => by rw [circleAt, conj_exp]) (.of_forall fun φ => (rimPoint_of_le (he φ).ge).symm)
    (mem_collar_of_eq_one (he θ)) (patchAt_rim (he θ)) (hasDerivAt_circleAt i θ)

/-- Off the standard circles and infinity lies the open plane. -/
theorem cutDomain_eq : cutDomain infinity (circleAt (n := n)) = point n '' openPlane n := by
  ext p
  simp only [cutDomain, mem_compl_iff, mem_insert_iff, mem_iUnion, not_or, not_exists, mem_image]
  rcases exists_eq p with rfl | ⟨w, hw, rfl⟩
  · exact iff_of_false (fun h => h.1 rfl) fun ⟨v, hv, e⟩ =>
      point_ne_infinity (isPlanePoint_of_mem_openPlane hv) e
  constructor
  · exact fun h => ⟨w, (rim_or_open hw).resolve_left fun ⟨i, hi⟩ =>
      h.2 i ((point_mem_range_circleAt hw).2 hi), rfl⟩
  · rintro ⟨v, hv, e⟩
    obtain rfl := point_injective (isPlanePoint_of_mem_openPlane hv) hw e
    exact ⟨point_ne_infinity hw, fun i hi =>
      (hv i).1.ne' ((point_mem_range_circleAt hw).1 hi)⟩

/-- The vertical ray from a point of the open plane away from the line stays there. -/
theorem ray_mem_openPlane (h : w ∈ openPlane n) {s : ℝ} (hs : 0 ≤ w.im * s) :
    w + s * Complex.I ∈ openPlane n := fun i =>
  ⟨(h i).1.trans_le (norm_add_le_ray _ hs),
    (isPlanePoint_ray (isPlanePoint_of_mem_openPlane h) hs i).2⟩

/-- **The standard circles form an attaching family.** -/
theorem isAttachingFamily_circleAt : IsAttachingFamily (circleAt (n := n)) infinity := by
  have hz : infinity ∉ Manifold3.circleSet (circleAt (n := n)) := fun h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact infinity_notMem_range_circleAt hi
  refine ⟨isSmoothEmbedding_circleAt, fun i j hij => disjoint_left.2 ?_, ?_, hz⟩
  · rintro _ ⟨t, rfl⟩ hj
    have h2 := (two_lt_of_add (i := i) ((norm_circleAt i t).trans_lt one_lt_two)).1 j (Ne.symm hij)
    rw [(point_mem_range_circleAt (isPlanePoint_circleAt i t)).1 hj] at h2
    linarith
  refine isPreconnected_of_forall infinity fun p hp => ?_
  rcases exists_eq p with rfl | ⟨w, hw, rfl⟩
  · exact ⟨{infinity}, singleton_subset_iff.2 hp, rfl, rfl, isPreconnected_singleton⟩
  have ho : w ∈ openPlane n := (rim_or_open hw).resolve_left fun ⟨i, hi⟩ =>
    hp (mem_iUnion.2 ⟨i, (point_mem_range_circleAt hw).2 hi⟩)
  obtain ⟨ε, hε, hεw⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ 0 ≤ ε * w.im := by
    rcases le_total 0 w.im with h | h
    · exact ⟨1, Or.inl rfl, by linarith⟩
    · exact ⟨-1, Or.inr rfl, by linarith⟩
  refine ⟨_, insert_subset hz ?_, mem_insert _ _, ?_, isPreconnected_ray hw hε hεw⟩
  · rintro _ ⟨s, hs, rfl⟩ hmem
    obtain ⟨i, hi⟩ := mem_iUnion.1 hmem
    have ho' := ray_mem_openPlane ho (show 0 ≤ w.im * (ε * s) by nlinarith [mem_Ici.1 hs])
    exact (ho' i).1.ne' ((point_mem_range_circleAt (isPlanePoint_of_mem_openPlane ho')).1 hi)
  · exact mem_insert_of_mem _ ⟨0, self_mem_Ici, by simp⟩

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineModel
