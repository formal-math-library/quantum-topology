/-
Transverse strips of the plane between the real axis and the unit circle, with a bigon among them.
-/
import Canon.HeegaardFloer.Holomorphic.KnotFiltered
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.SectionMaps
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Symmetries
import Canon.Lemmas.FloerAnalysis.Orientation.Model.Bigon
import Canon.Lemmas.FloerAnalysis.Orientation.OrbitShift
import Canon.Lemmas.HeegaardFloer.BigonModuli
import Canon.Lemmas.HeegaardFloer.FirstPower
import Canon.Lemmas.Supplements.HeegaardFloer.LiftedArc

/-!
# The strips of the bigon

In the plane let a set `A` consist of the real axis and, possibly, of some purely imaginary
numbers.  A holomorphic disc between `A` and the unit circle without `-i` from a corner to itself
is constant, as it does not wind around the circle.  The constant discs at the corners and all
translates of the bigon have surjective linearised operators.  When `A` has a second branch through
the origin the bigon has no representative, as its frame at that boundary point would carry a line
onto the two branches.

## Main results

* `FloerTheory.StripExamples.isTransverseClass_corner`: the classes from a corner to itself.
* `FloerTheory.StripExamples.isTransverseClass_bigon`: all classes for the real axis.
* `FloerTheory.StripExamples.exists_bigon_spiked_not_isOver`: no frame with a second branch.
-/

noncomputable section

open Set Metric Filter HeegaardFloer HeegaardFloer.PlaneModel FloerAnalysis.Orientation
open scoped Manifold ContDiff Topology Real

namespace FloerTheory.StripExamples

/-- The unit circle without `-i`. -/
abbrev arc : Fin 1 → Set ℂ := fun _ => {w | ‖w‖ = 1 ∧ w ≠ -Complex.I}

/-- The real axis. -/
abbrev axis : Fin 1 → Set ℂ := fun _ => {w | w.im = 0}

/-- The real axis with a segment of the imaginary one through the origin. -/
abbrev spikedAxis : Fin 1 → Set ℂ := fun _ => {w | w.im = 0 ∨ w.re = 0 ∧ |w.im| ≤ 1 / 2}

section Corner

variable {A : Set ℂ} (hA : ∀ w ∈ A, w.im = 0 ∨ w.re = 0) {f : ℂ → ℂ}
  (hc : ContinuousOn f (closedBall 0 1)) (hd : DifferentiableOn ℂ f (ball 0 1))
  (hα : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → f z ∈ A)
  (hβ : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → ‖f z‖ = 1 ∧ f z ≠ -Complex.I)
  (hend : f Complex.I = f (-Complex.I))

include hA hc hd hα hβ hend in
/-- **A holomorphic disc from a corner to itself is constant**: its values on the circle have an
argument between `-π / 2` and `3 π / 2`. -/
theorem eq_of_corner : ∀ z ∈ closedBall (0 : ℂ) 1, f z = f (-Complex.I) := by
  open Complex ModelDisk in
  have hβt : ∀ t ∈ Icc (π / 2) (3 * π / 2),
      ‖f (exp (t * I))‖ = 1 ∧ f (exp (t * I)) ≠ -I := fun t ht =>
    hβ _ (norm_exp_ofReal_mul_I t) (by
      rw [exp_ofReal_mul_I_re]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2]))
  have hs : ∀ t ∈ Icc (π / 2) (3 * π / 2), -I * f (exp (t * I)) ∈ slitPlane := fun t ht =>
    mem_slitPlane_of_norm_eq_one (by simp [(hβt t ht).1]) fun h => (hβt t ht).2 (by
      linear_combination I * h + f (exp (t * I)) * I_mul_I)
  refine Supplements.StripCount.eq_of_lift hc hd (fun z hz hre => hA _ (hα z hz hre))
    (a := fun t => arg (-I * f (exp (t * I))) + π / 2) (ContinuousOn.add ?_ continuousOn_const)
    (fun t ht => ?_) ?_
  · exact ContinuousOn.comp (fun z hz => (continuousAt_arg hz).continuousWithinAt)
      (continuous_const.mul ((hc.mono sphere_subset_closedBall).comp_continuous (by fun_prop)
        fun t => by simp [norm_exp_ofReal_mul_I])).continuousOn hs
  · push_cast
    rw [add_mul, Complex.exp_add, exp_arg_mul_I (slitPlane_ne_zero (hs t ht)), exp_pi_div_two_mul_I]
    simp only [norm_mul, norm_neg, norm_I, (hβt t ht).1, mul_one, ofReal_one, div_one]
    linear_combination f (exp (t * I)) * I_mul_I
  · simp only [exp_pi_div_two_mul_I', exp_three_pi_div_two_mul_I, hend]

end Corner

/-- At a real point off the origin the axis, with branches on the imaginary axis or without, has
the real vectors for velocities. -/
theorem tangentVectors_axis {A : Fin 1 → Set ℂ} (hR : ∀ w : ℂ, w.im = 0 → w ∈ A 0)
    (hA : ∀ w ∈ A 0, w.im = 0 ∨ w.re = 0) {z : ℂ} (hz : z.im = 0) (hz0 : z.re ≠ 0) :
    tangentVectors (torus.model (fun p : Fin 1 → ℂ => p) A) (single z) =
      {w : Fin 1 → ℂ | (w 0).im = 0} := by
  refine Subset.antisymm ?_ fun v hv => ?_
  · rintro v ⟨c, hc, hsub, hc0, rfl⟩
    have hcd := contMDiff_iff_contDiff.1 hc
    have hd : DifferentiableAt ℝ c 0 := (hcd.differentiable (by simp)).differentiableAt
    let L : (Fin 1 → ℂ) →L[ℝ] ℝ := Complex.imCLM.comp coord
    have hev : (fun τ => L (c τ)) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
      have hcr : ContinuousAt (fun τ => (c τ 0).re) 0 :=
        (Complex.continuous_re.comp ((continuous_apply 0).comp hcd.continuous)).continuousAt
      refine (hcr.eventually_ne (show (c 0 0).re ≠ 0 by rw [hc0]; simpa using hz0)).mono
        fun τ hτ => ?_
      exact (hA _ (FirstPower.mem_torus_model_iff.1 (hsub (mem_range_self τ)))).resolve_right hτ
    show L ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 1 → ℂ) c 0 : ℝ →L[ℝ] Fin 1 → ℂ) (1 : ℝ)) = 0
    rw [mfderiv_eq_fderiv]
    exact DFunLike.congr_fun ((L.hasFDerivAt.comp (0 : ℝ) hd.hasFDerivAt).unique
      ((hasFDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev)) (1 : ℝ)
  · refine ⟨fun τ : ℝ => single z + τ • v,
      contMDiff_iff_contDiff.2 (contDiff_const.add (contDiff_id.smul contDiff_const)), ?_,
      by simp, ?_⟩
    · rintro _ ⟨τ, rfl⟩
      refine FirstPower.mem_torus_model_iff.2 (hR _ ?_)
      simp [hz, mem_ofPred.1 hv]
    · show (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 1 → ℂ) (fun τ : ℝ => single z + τ • v) 0 :
        ℝ →L[ℝ] Fin 1 → ℂ) (1 : ℝ) = v
      rw [mfderiv_eq_fderiv]
      exact (DFunLike.congr_fun (((hasFDerivAt_id (0 : ℝ)).smul_const v).const_add _).fderiv
        (1 : ℝ)).trans (by simp)

/-- **From a corner to itself every class is cut out transversally**, for every set made of the
real axis and of imaginary numbers. -/
theorem isTransverseClass_corner {A : Fin 1 → Set ℂ} (hR : ∀ w : ℂ, w.im = 0 → w ∈ A 0)
    (hA : ∀ w ∈ A 0, w.im = 0 ∨ w.re = 0) {c : ℂ} (hc : c = -1 ∨ c = 1)
    (φ : WhitneyClass (torus.model (fun p : Fin 1 → ℂ => p) A)
      (torus.model (fun p : Fin 1 → ℂ => p) arc) (single c) (single c)) :
    IsKnotFilteredComplex.IsTransverseClass (fun p : Fin 1 → ℂ => p) A arc standardStructure φ := by
  rintro u ⟨-, hW, rfl, hhol⟩
  obtain ⟨h1, h2, h3, h4⟩ := hW
  have hWu : IsWhitneyDisk (torus.model (fun p : Fin 1 → ℂ => p) A)
      (torus.model (fun p : Fin 1 → ℂ => p) arc) (single c) (single c) u := ⟨h1, h2, h3, h4⟩
  let g : C(closedBall (0 : ℂ) 1, ℂ) := ⟨fun z => u z 0, by fun_prop⟩
  have hg : ∀ z : closedBall (0 : ℂ) 1, diskExtension g z = u z 0 := fun z => by
    rw [diskExtension_of_mem g z.2]; rfl
  rw [← planeDisk_eval u] at hhol
  have hm : ∀ z : ℂ, ‖z‖ = 1 → z ∈ closedBall (0 : ℂ) 1 := fun z hz =>
    mem_closedBall_zero_iff.2 hz.le
  have hval : ∀ z, u z = single c := fun z => by
    have hI := hg ⟨-Complex.I, hm _ (by simp)⟩
    have hI' := hg ⟨Complex.I, hm _ (by simp)⟩
    rw [h1 ⟨-Complex.I, hm _ (by simp)⟩ rfl] at hI
    rw [h2 ⟨Complex.I, hm _ (by simp)⟩ rfl] at hI'
    have h := eq_of_corner hA (f := diskExtension g) (continuousOn_diskExtension g)
      ((isHolomorphicDisk_planeDisk_iff _).1 hhol)
      (fun w hw hre => by rw [hg ⟨w, hm w hw⟩]; exact FirstPower.mem_torus_model_iff.1 (h3 _ hw hre))
      (fun w hw hre => by rw [hg ⟨w, hm w hw⟩]; exact FirstPower.mem_torus_model_iff.1 (h4 _ hw hre))
      (hI'.trans hI.symm) z z.2
    funext k
    rw [Subsingleton.elim k 0, ← hg z, h, hI]
  have hstrip : ∀ p ∈ HeegaardFloer.strip, diskExtension u (stripPoint p) = single c :=
    fun p hp => by
    have hz : stripPoint p ∈ closedBall (0 : ℂ) 1 := by
      rw [stripPoint_eq_stripMap]
      exact mem_closedBall_zero_iff.2 (norm_stripMap_le (by simpa using hp.1.1)
        (by simpa using hp.1.2))
    rw [diskExtension, dif_pos hz, hval]
  set r := planeRep (fun _ => c) crossingFrame crossingCoefficient.toFun
  have hend : ∀ σ : ℤˣ, r.HasEnd (single c) σ := fun σ =>
    hasEnd_planeRep (u := fun _ => c) (F := crossingFrame) (a := crossingCoefficient.toFun)
      (σ := σ) (c := 1) one_pos isOpen_univ (subset_univ _) (Gu := fun _ => c)
      (GF := crossingFrame) (Ga := fun _ => Complex.I * (π / 2 : ℝ)) contDiffOn_const
      contDiff_crossingFrame.contDiffOn contDiffOn_const (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) (L := fun s => crossingFrame (s, 0))
      (fun _ _ => Complex.exp_ne_zero _)
      (fun s => (contDiff_crossingFrame.comp (contDiff_id.prodMk contDiff_const)).differentiable
        (by simp) s) (fun _ _ => rfl) fun s _ => by
        have hd : HasDerivAt (fun s : ℝ => crossingFrame (s, 0))
            (crossingFrame (s, 0) * (Complex.I * (π / 2))) s := by
          have := (hasFDerivAt_crossingFrame (s, 0)).comp_hasDerivAt s
            ((hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ)))
          simpa [Function.comp_def] using this
        rw [hd.deriv]
        push_cast
        ring
  have hcr : c.re ≠ 0 ∧ c.im = 0 := by rcases hc with rfl | rfl <;> simp
  have hedge : ∀ t : ℝ,
      scalarMul (crossingFrame (1, t)) '' realVectors 1 =
          tangentVectors (torus.model (fun p : Fin 1 → ℂ => p) A) (single c) ∧
        scalarMul (crossingFrame (0, t)) '' realVectors 1 =
          tangentVectors (torus.model (fun p : Fin 1 → ℂ => p) arc) (single c) := fun t => by
    constructor
    · rw [crossingFrame_one, scalarMul_image_realVectors one_ne_zero,
        tangentVectors_axis hR hA hcr.2 hcr.1]
      simp
    · rw [crossingFrame_zero, scalarMul_image_realVectors (neg_ne_zero.2 Complex.I_ne_zero)]
      refine Eq.trans ?_ (tangentVectors_puncturedCircleTorus (z := c)
        (by rcases hc with rfl | rfl <;> simp)
        (fun h => by simpa [h] using hcr.1)).symm
      ext w
      rcases hc with rfl | rfl <;> simp
  refine ⟨r, (isSmoothlyOver_planeRep u hWu rfl hstrip contDiffOn_const
    contDiff_crossingFrame.contDiffOn contDiff_const (fun _ _ => Complex.exp_ne_zero _) hedge
    (hend _) (hend _) fun σ => ⟨fun s => crossingFrame (s, 0),
      contDiff_crossingFrame.comp (contDiff_id.prodMk contDiff_const),
      fun n => ⟨1, one_pos, 0, 0, fun p _ _ => by simp [crossingFrame]⟩⟩).1,
    fun p hp => (hstrip p hp).symm,
    isLinearization_planeRep (fun _ _ => Complex.exp_ne_zero _)
      (fun p _ => (hasFDerivAt_crossingFrame p).differentiableAt) (fun p _ => by
        rw [(hasFDerivAt_crossingFrame p).fderiv]
        simp [crossingCoefficient]
        ring),
    (isScalarRep_planeRep fun _ _ => Complex.exp_ne_zero _ :
      IsScalarRep r standardStructure crossingCoefficient.toFun).surjOn crossingCoefficient⟩

/-- The operator of a scalar representative in the fields of its coefficients. -/
theorem operator_eq_fieldOperator_of_isScalarRep {r : StripRep 1 (Fin 1 → ℂ)} {a : ℝ → ℝ}
    (h : IsScalarRep r standardStructure a) :
    r.operator standardStructure =
      fieldOperator (fun _ => scalarMul Complex.I) fun p => scalarMul (Complex.I * a p.2) := by
  funext ξ p
  by_cases hp : p ∈ HeegaardFloer.strip
  · simp only [StripRep.operator, fieldOperator, if_pos hp, h.potential_eq p hp, scalarMul_apply]
    erw [h.structure_eq p hp]
  · simp [StripRep.operator, fieldOperator, hp]

/-- A translate of the bigon has a surjective linearised operator. -/
theorem exists_stripRep_translate {v : C(closedBall (0 : ℂ) 1, Fin 1 → ℂ)}
    (hW : IsWhitneyDisk realAxisTorus puncturedCircleTorus (fun _ => -1) (fun _ => 1) v)
    (hv : IsTranslate (planeDisk bigonDisk) v) :
    ∃ r : StripRep 1 (Fin 1 → ℂ), r.IsOver (Quot.mk _ ⟨v, hW⟩ :
        WhitneyClass realAxisTorus puncturedCircleTorus _ _) ∧
      (∀ p ∈ HeegaardFloer.strip, r.map p = diskExtension v (stripPoint p)) ∧
      r.IsLinearization standardStructure ∧
      SurjOn (r.operator standardStructure) (stripSections 1) (stripTargets 1) := by
  obtain ⟨a, ha⟩ := exists_time_of_isTranslate hv
  set τ : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, p.2 - -a) with hτ
  have hτs : ∀ p ∈ HeegaardFloer.strip, τ p ∈ HeegaardFloer.strip := fun p hp => ⟨hp.1, trivial⟩
  have hτd : ContDiff ℝ ∞ τ := contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)
  have hD : ∀ p ∈ HeegaardFloer.strip,
      diskExtension v (stripPoint p) = single (bigonStrip (τ p)) := fun p hp => by
    rw [ha p hp, bigonMap_stripPoint (p := (p.1, p.2 + a)) ⟨hp.1, mem_univ _⟩]
    simp [τ]
  set r := planeRep (fun p => bigonStrip (τ p)) (fun p => bigonFrame (τ p))
    fun t => bigonFun (t - -a)
  have hend : ∀ σ : ℤˣ, r.HasEnd (single ((σ : ℤ) : ℂ)) σ := fun σ => by
    obtain ⟨l, l', h1, h2, -, h4, h5, h6⟩ := hasEnd_bigonRep σ
    refine ⟨l, l', h1, h2, ⟨0, fun p _ _ => by simp [chartAt_self_eq]⟩,
      convergesAtEnd_translate h4 (-a), ?_, convergesAtEnd_translate h6 (-a)⟩
    rw [frameInChart_eq_line] at h5 ⊢
    exact convergesAtEnd_translate h5 (-a)
  have hF : ∀ p ∈ HeegaardFloer.strip, bigonFrame (τ p) ≠ 0 := fun p hp =>
    bigonFrame_ne_zero (hτs p hp)
  have hover : r.IsSmoothlyOver (Quot.mk _ ⟨v, hW⟩ :
      WhitneyClass realAxisTorus puncturedCircleTorus _ _) := by
    refine isSmoothlyOver_planeRep v hW rfl hD
      (contDiffOn_bigonStrip.comp hτd.contDiffOn hτs)
      (contDiffOn_bigonFrame.comp hτd.contDiffOn hτs)
      (contDiff_bigonFun.comp (contDiff_id.sub contDiff_const)) hF
      (fun t => ⟨bigon_edge_one (t - -a), bigon_edge_zero (t - -a)⟩) ?_ ?_
      fun σ => ⟨endFrame σ, contDiff_endFrame σ,
        convergesAtEnd_translate (convergesAtEnd_bigonFrame σ) (-a)⟩
    · show r.HasEnd _ _
      convert hend (-1) using 2
      simp
    · show r.HasEnd _ _
      convert hend 1 using 2
      simp
  refine ⟨r, hover.1, fun p hp => (hD p hp).symm, isLinearization_planeRep hF ?_ ?_, ?_⟩
  · exact fun p hp => (bigonFrame_equation (hτs p hp)).1.comp p
      (hτd.differentiable (by simp) p)
  · intro p hp
    have he : (fun q => bigonFrame (τ q)) = fun q => bigonFrame (q + ((0 : ℝ), a)) := by
      funext q
      simp [τ, Prod.add_def]
    rw [he, fderiv_comp_add_right, show p + ((0 : ℝ), a) = τ p by simp [τ, Prod.add_def]]
    exact (bigonFrame_equation (hτs p hp)).2
  · intro g hg
    have hb : IsScalarRep bigonRep standardStructure bigonFun :=
      isScalarRep_planeRep fun q hq => bigonFrame_ne_zero hq
    have hr : IsScalarRep r standardStructure fun t => bigonFun (t - -a) :=
      isScalarRep_planeRep hF
    obtain ⟨ξ, hξ, he⟩ := bigon_rigid.1 (stripShift_mem_stripTargets (- -a) hg)
    refine ⟨stripShift (-a) ξ, stripShift_mem_stripSections (-a) hξ, ?_⟩
    rw [operator_eq_fieldOperator_of_isScalarRep hb] at he
    rw [operator_eq_fieldOperator_of_isScalarRep hr]
    exact ((fieldOperator_stripShift (fun _ => scalarMul Complex.I)
      (fun p => scalarMul (Complex.I * bigonFun p.2)) (-a) ξ).trans
        (congrArg _ he)).trans (by rw [stripShift_stripShift]; simp [stripShift_zero])

/-- **Between the real axis and the circle every class is cut out transversally**, the class of
the bigon included. -/
theorem isTransverseClass_bigon {x y : Fin 1 → ℂ} (hx : x ∈ realAxisTorus ∩ puncturedCircleTorus)
    (hy : y ∈ realAxisTorus ∩ puncturedCircleTorus)
    (φ : WhitneyClass realAxisTorus puncturedCircleTorus x y) :
    IsKnotFilteredComplex.IsTransverseClass (fun p : Fin 1 → ℂ => p) axis arc standardStructure
      φ := by
  rw [realAxisTorus_inter_puncturedCircleTorus] at hx hy
  have hsame : ∀ c : ℂ, c = -1 ∨ c = 1 → ∀ ψ : WhitneyClass realAxisTorus puncturedCircleTorus
      (fun _ => c) (fun _ => c),
      IsKnotFilteredComplex.IsTransverseClass (fun p : Fin 1 → ℂ => p) axis arc standardStructure
        ψ := fun c hc ψ =>
    isTransverseClass_corner (fun _ h => h) (fun _ h => Or.inl h) hc ψ
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact hsame _ (Or.inl rfl) φ
  · rintro u ⟨-, hW, rfl, hhol⟩
    exact exists_stripRep_translate hW (isTranslate_planeDisk_bigonDisk_of_isHolomorphicDisk hW hhol)
  · rintro u ⟨-, hW, -, hhol⟩
    exact absurd hhol (not_isHolomorphicDisk_of_isWhitneyDisk_reversed hW)
  · exact hsame _ (Or.inr rfl) φ

/-- **With a second branch through the origin the bigon has no representative**, whatever the
equation. -/
theorem exists_bigon_spiked_not_isOver :
    ∃ hW : IsWhitneyDisk (torus.model (fun p : Fin 1 → ℂ => p) spikedAxis)
        (torus.model (fun p : Fin 1 → ℂ => p) arc) (single (-1)) (single 1) (planeDisk bigonDisk),
      ∀ r : StripRep 1 (Fin 1 → ℂ),
        r.IsOver (Quot.mk _ ⟨_, hW⟩ : WhitneyClass (torus.model (fun p : Fin 1 → ℂ => p) spikedAxis)
            (torus.model (fun p : Fin 1 → ℂ => p) arc) (single (-1)) (single 1)) →
          ¬ ∀ p ∈ HeegaardFloer.strip,
            r.map p = diskExtension (planeDisk bigonDisk) (stripPoint p) := by
  obtain ⟨h1, h2, h3, h4⟩ := isWhitneyDisk_planeDisk_bigonDisk
  have hW : IsWhitneyDisk (torus.model (fun p : Fin 1 → ℂ => p) spikedAxis)
      (torus.model (fun p : Fin 1 → ℂ => p) arc) (single (-1)) (single 1)
      (planeDisk bigonDisk) :=
    ⟨fun z hz => (h1 z hz).trans (funext fun _ => rfl),
      fun z hz => (h2 z hz).trans (funext fun _ => rfl),
      fun z hz hre => FirstPower.mem_torus_model_iff.2 (Or.inl (FirstPower.mem_torus_model_iff.1 (h3 z hz hre))), h4⟩
  refine ⟨hW, fun r hr hmap => ?_⟩
  have hp : ((1 : ℝ), (0 : ℝ)) ∈ HeegaardFloer.strip := ⟨⟨zero_le_one, le_rfl⟩, trivial⟩
  have h0 : r.map (1, 0) = single 0 := by
    rw [hmap _ hp, bigonMap_stripPoint hp]
    congr 1
    simp [bigonStrip, bigonFunction, endCoord, halfExp]
  have hedge := (hr.2.2.2.2.1 0).1
  rw [h0] at hedge
  -- both lines are velocities at the origin
  have hmem : ∀ v : ℂ, (v = 1 ∨ v = Complex.I) →
      (fun _ : Fin 1 => v) ∈ r.frame (1, 0) '' realVectors 1 := by
    intro v hv
    rw [hedge]
    refine ⟨fun t : ℝ => single ((Real.sin (2 * t) / 2 : ℝ) * v), ?_, ?_, by simp, ?_⟩
    · exact contMDiff_iff_contDiff.2 (single.contDiff.comp ((Complex.ofRealCLM.contDiff.comp
        ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const 2)).mul
          contDiff_const))
    · rintro _ ⟨t, rfl⟩
      refine FirstPower.mem_torus_model_iff.2 ?_
      rcases hv with rfl | rfl
      · left
        simp [-Complex.ofReal_sin]
      · right
        refine ⟨by simp [-Complex.ofReal_sin], ?_⟩
        simpa [-Complex.ofReal_sin, abs_div] using
          div_le_div_of_nonneg_right (Real.abs_sin_le_one (2 * t)) (zero_le_two (α := ℝ))
    · show (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 1 → ℂ) _ 0 : ℝ →L[ℝ] Fin 1 → ℂ) (1 : ℝ) = _
      rw [mfderiv_eq_fderiv]
      have hd := single.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        ((((((hasDerivAt_id (0 : ℝ)).const_mul 2).sin).div_const 2).ofReal_comp).mul_const v)
      refine (DFunLike.congr_fun hd.hasFDerivAt.fderiv (1 : ℝ)).trans ?_
      funext k
      simp
  obtain ⟨e, he, hev⟩ := hmem 1 (Or.inl rfl)
  obtain ⟨e', he', hev'⟩ := hmem Complex.I (Or.inr rfl)
  -- real vectors of one dimension are multiples of each other
  have hne : (e 0).re ≠ 0 := fun h => by
    have : e = 0 := funext fun k => Subsingleton.elim k 0 ▸ Complex.ext (by simpa using h)
      (by simpa using he 0)
    rw [this, map_zero] at hev
    simpa using congrFun hev 0
  have hmul : e' = ((e' 0).re / (e 0).re) • e := by
    funext k
    rw [Subsingleton.elim k 0]
    refine Complex.ext ?_ ?_
    · simp
      field_simp
    · simp [he 0, he' 0]
  rw [hmul, map_smul, hev] at hev'
  simpa using congrArg Complex.im (congrFun hev' 0)

/-- So the class of the bigon is not cut out transversally. -/
theorem not_isTransverseClass_bigon_spiked :
    ∃ φ : WhitneyClass (torus.model (fun p : Fin 1 → ℂ => p) spikedAxis)
        (torus.model (fun p : Fin 1 → ℂ => p) arc) (single (-1)) (single 1),
      ¬ IsKnotFilteredComplex.IsTransverseClass (fun p : Fin 1 → ℂ => p) spikedAxis arc
        standardStructure φ := by
  obtain ⟨hW, hno⟩ := exists_bigon_spiked_not_isOver
  refine ⟨Quot.mk _ ⟨_, hW⟩, fun h => ?_⟩
  obtain ⟨r, hr, hmap, -⟩ := h _ ⟨isAlmostComplexPath_standardStructure, hW, rfl,
    isHolomorphicDisk_planeDisk_bigonDisk⟩
  exact hno r hr hmap

end FloerTheory.StripExamples

end
