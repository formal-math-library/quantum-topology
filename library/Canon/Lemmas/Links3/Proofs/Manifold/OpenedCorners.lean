import Canon.Lemmas.Checks.OpenClosed.CollarFaces
import Canon.Lemmas.Links3.Manifold.QuarterPlane
import Canon.Lemmas.OpenClosedTFT.Smoothing.Surface
import Canon.Published3.Manifold.CornerSmoothing

/-!
# Opened corners are smoothed corners

The corners of a surface with corners lie in collars of boundary intervals. Opening them
(`OpenClosedTFT.CornerOpenings.Opened`) gives the same space another smooth structure, for which
they are ordinary boundary points. This is the official smoothing of corners
(`Published3.SmoothsCorners`).

## Main results

* `Published3.Links.OpenedCorners.smoothsCorners`: the identity map to the surface with opened
  corners smooths the corners.
-/

noncomputable section

open OpenClosedTFT Set Topology
open scoped Manifold ContDiff

namespace Published3.Links.OpenedCorners

/-- The complex number `v + i u` of the point `(u, v)` of the quarter plane. -/
def cornerCoord (x : EuclideanQuadrant 2) : ℂ := ⟨x.1 1, x.1 0⟩

/-- The closed first quadrant of the complex numbers. -/
def quadrant : Set ℂ := {z | 0 ≤ z.re ∧ 0 ≤ z.im}

/-- The point of the quarter plane of a complex number, cut off to the quadrant. -/
def cornerPoint (z : ℂ) : EuclideanQuadrant 2 :=
  ⟨!₂[max z.im 0, max z.re 0], fun i => by fin_cases i <;> exact le_max_right _ _⟩

theorem cornerCoord_mem (x : EuclideanQuadrant 2) : cornerCoord x ∈ quadrant := ⟨x.2 1, x.2 0⟩

theorem cornerCoord_cornerPoint {z : ℂ} (hz : z ∈ quadrant) : cornerCoord (cornerPoint z) = z :=
  Complex.ext (max_eq_left hz.1) (max_eq_left hz.2)

theorem cornerPoint_cornerCoord (x : EuclideanQuadrant 2) : cornerPoint (cornerCoord x) = x := by
  apply Subtype.ext
  ext i
  fin_cases i
  exacts [max_eq_left (x.2 0), max_eq_left (x.2 1)]

/-- The homeomorphism `QuarterPlane.square` squares complex numbers. -/
theorem planeCoord_square (x : EuclideanQuadrant 2) :
    planeCoord (QuarterPlane.square x) = cornerCoord x ^ 2 := by
  rw [pow_two]
  exact Complex.ext rfl (by simp [planeCoord, QuarterPlane.square, cornerCoord]; ring)

/-- A complex number of the first quadrant is determined by its square. -/
theorem eq_of_sq_eq {z w : ℂ} (hz : z ∈ quadrant) (hw : w ∈ quadrant) (h : z ^ 2 = w ^ 2) :
    z = w := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | rfl
  · exact h
  · obtain ⟨h1, h2⟩ := hz
    obtain ⟨h3, h4⟩ := hw
    rw [Complex.neg_re] at h1
    rw [Complex.neg_im] at h2
    exact Complex.ext (by simp; linarith) (by simp; linarith)

/-- The complex coordinate of the quarter plane is smooth. -/
theorem contMDiff_cornerCoord :
    ContMDiff (modelWithCornersEuclideanQuadrant 2) 𝓘(ℝ, ℂ) ∞ cornerCoord := by
  have h : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 2) => Complex.equivRealProdCLM.symm
      (y 1, y 0) :=
    Complex.equivRealProdCLM.symm.contDiff.comp
      ((contDiff_piLp_apply 2).prodMk (contDiff_piLp_apply 2))
  exact (contMDiff_iff_contDiff.2 h).comp
    (ModelWithCorners.contMDiff (I := modelWithCornersEuclideanQuadrant 2) (n := ∞))

/-- The point of the quarter plane depends continuously on the complex number. -/
theorem continuous_cornerPoint : Continuous cornerPoint :=
  Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)) _

/-- A map into the quarter plane is smooth when its complex coordinate is. -/
theorem contMDiffAt_cornerPoint {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {f : M → ℂ} (hf : ∀ x, f x ∈ quadrant) {x : M}
    (hs : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f x) :
    ContMDiffAt I (modelWithCornersEuclideanQuadrant 2) ∞ (fun y => cornerPoint (f y)) x := by
  rw [contMDiffAt_iff_target]
  refine ⟨continuous_cornerPoint.continuousAt.comp hs.continuousAt, ?_⟩
  have h : ContDiff ℝ ∞ fun w : ℂ => (!₂[w.im, w.re] : EuclideanSpace ℝ (Fin 2)) :=
    (contDiff_piLp 2).2 fun i => by
      fin_cases i
      · exact Complex.imCLM.contDiff
      · exact Complex.reCLM.contDiff
  refine ((contMDiff_iff_contDiff.2 h).contMDiffAt.comp x hs).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y => ?_)
  have e : max (f y).im 0 = (f y).im := max_eq_left (hf y).2
  have e' : max (f y).re 0 = (f y).re := max_eq_left (hf y).1
  simp [cornerPoint, chartAt_self_eq, e, e']
  rfl

/-- The half plane moved along its edge. -/
def shift (a : ℝ) : EuclideanHalfSpace 2 ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ EuclideanHalfSpace 2 :=
  have h (a : ℝ) (x : EuclideanHalfSpace 2) : planeCoord x + a ∈ upperPlane := by
    have := planeCoord_mem x
    simpa [upperPlane] using this
  have hs (a : ℝ) : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ fun x => planePoint (planeCoord x + a) := fun x =>
    contMDiffAt_planePoint (h a) (contMDiff_planeCoord.contMDiffAt.add contMDiffAt_const)
  { toFun := fun x => planePoint (planeCoord x + (-a : ℝ))
    invFun := fun x => planePoint (planeCoord x + a)
    left_inv := fun x => by
      beta_reduce
      rw [planeCoord_planePoint (h _ x), Complex.ofReal_neg, neg_add_cancel_right,
        planePoint_planeCoord]
    right_inv := fun x => by
      beta_reduce
      rw [planeCoord_planePoint (h _ x), Complex.ofReal_neg, add_neg_cancel_right,
        planePoint_planeCoord]
    contMDiff_toFun := hs _
    contMDiff_invFun := hs _ }

theorem planeCoord_shift (a : ℝ) (x : EuclideanHalfSpace 2) :
    planeCoord (shift a x) = planeCoord x - a := by
  have := planeCoord_mem x
  refine (planeCoord_planePoint ?_).trans (by simp [sub_eq_add_neg])
  simpa [upperPlane] using this

/-- The homeomorphism of the collar of an interval onto the quarter plane that is the opening of the
collar, followed by the square root at the point `a` of the edge. -/
def root (a : ℝ) : EuclideanHalfSpace 1 × Icc (0 : ℝ) 1 ≃ₜ EuclideanQuadrant 2 :=
  (stripHomeomorph.trans (shift a).toHomeomorph).trans QuarterPlane.square.symm

theorem square_root (a : ℝ) (q : EuclideanHalfSpace 1 × Icc (0 : ℝ) 1) :
    QuarterPlane.square (root a q) = shift a (stripHomeomorph q) :=
  QuarterPlane.square.apply_symm_apply _

theorem cornerCoord_root_sq (a : ℝ) (q : EuclideanHalfSpace 1 × Icc (0 : ℝ) 1) :
    cornerCoord (root a q) ^ 2 = openCorners (stripCoord q) - a := by
  rw [← planeCoord_square, square_root, planeCoord_shift]
  exact congrArg (· - (a : ℂ)) (planeCoord_planePoint (mapsTo_openCorners (stripCoord_mem q)))

/-- If a square root of the opened point is smooth with a derivative that only vanishes at `b`, then
`root` is a local diffeomorphism away from `b`. -/
theorem isLocalDiffeomorphAt_root {a : ℝ} {b : ℂ} {F F' : ℂ → ℂ} (hF : ContDiff ℝ ∞ F)
    (hd : ∀ z, HasStrictDerivAt F (F' z) z) (hne : ∀ z ∈ halfStrip, z ≠ b → F' z ≠ 0)
    (hsq : ∀ z, F z ^ 2 = openCorners z - a) (hmem : MapsTo F halfStrip quadrant)
    {p : EuclideanHalfSpace 1 × Icc (0 : ℝ) 1} (hp : stripCoord p ≠ b) :
    IsLocalDiffeomorphAt Manifold.quarterPlane (modelWithCornersEuclideanQuadrant 2) ∞
      (root a) p := by
  have hroot : ∀ q, cornerCoord (root a q) = F (stripCoord q) := fun q =>
    eq_of_sq_eq (cornerCoord_mem _) (hmem (stripCoord_mem q))
      ((cornerCoord_root_sq a q).trans (hsq _).symm)
  have hopen : IsOpen {q : EuclideanHalfSpace 1 × Icc (0 : ℝ) 1 | stripCoord q ≠ b} :=
    isOpen_ne_fun continuous_stripCoord continuous_const
  refine ⟨{ (root a).toEquiv.toPartialEquiv.restr {q | stripCoord q ≠ b} with
    open_source := ?_
    open_target := ?_
    contMDiffOn_toFun := ?_
    contMDiffOn_invFun := ?_ }, ?_, fun _ _ => rfl⟩
  · simpa using hopen
  · simpa using hopen.preimage (root a).continuous_invFun
  · have e : ⇑(root a) = fun q => cornerPoint (F (stripCoord q)) := funext fun q => by
      rw [← hroot, cornerPoint_cornerCoord]
    have h : ContMDiff Manifold.quarterPlane (modelWithCornersEuclideanQuadrant 2) ∞ (root a) :=
      fun q => e ▸ contMDiffAt_cornerPoint (fun q => hmem (stripCoord_mem q))
        ((contMDiff_iff_contDiff.2 hF).comp contMDiff_stripCoord).contMDiffAt
    exact h.contMDiffOn
  · intro x hx
    have hx' : stripCoord ((root a).symm x) ≠ b := by simpa using hx
    let g : ℂ → ℂ := fun z => stripCoord ((root a).symm (cornerPoint z))
    have hg : g (cornerCoord x) = stripCoord ((root a).symm x) := by
      simp only [g, cornerPoint_cornerCoord]
    have h : ContDiffWithinAt ℝ ∞ g quadrant (cornerCoord x) :=
      contDiffWithinAt_of_rightInverse hF.contDiffAt (hd _)
        (hne _ (stripCoord_mem _) (hg.trans_ne hx'))
        (continuous_stripCoord.comp ((root a).symm.continuous.comp
          continuous_cornerPoint)).continuousWithinAt
        (fun v hv => by
          rw [← hroot, Homeomorph.apply_symm_apply, cornerCoord_cornerPoint hv]) (cornerCoord_mem x)
    have e : ⇑(root a).symm = fun x => stripPoint (g (cornerCoord x)) := funext fun x => by
      simp only [g, cornerPoint_cornerCoord, stripPoint_stripCoord]
    have h' : ContMDiffAt (modelWithCornersEuclideanQuadrant 2) Manifold.quarterPlane ∞
        (root a).symm x := e ▸ contMDiffAt_stripPoint (fun y => stripCoord_mem _)
      ((h.contMDiffWithinAt.comp x contMDiff_cornerCoord.contMDiffAt.contMDiffWithinAt
        fun y _ => cornerCoord_mem y).contMDiffAt Filter.univ_mem)
    exact h'.contMDiffWithinAt
  · simpa using hp

/-- The square of `√2 sin (π z / 2)` is the opened point moved by `1`. -/
theorem sin_sq_eq (z : ℂ) :
    (√2 * Complex.sin (Real.pi / 2 * z)) ^ 2 = openCorners z - (-1 : ℝ) := by
  have h2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two, Complex.ofReal_ofNat]
  rw [mul_pow, h2, Complex.sin_sq, openCorners, Complex.cos_sq]
  push_cast
  ring_nf

/-- The square of `√2 cos (π z / 2) i` is the opened point moved by `-1`. -/
theorem cos_sq_eq (z : ℂ) :
    (√2 * Complex.cos (Real.pi / 2 * z) * Complex.I) ^ 2 = openCorners z - (1 : ℝ) := by
  have h2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two, Complex.ofReal_ofNat]
  rw [mul_pow, mul_pow, h2, Complex.I_sq, openCorners, Complex.cos_sq]
  push_cast
  ring_nf

/-- On the half strip, the sine of `π z / 2` lies in the first quadrant and the cosine in the
fourth. -/
theorem sin_cos_mem {z : ℂ} (hz : z ∈ halfStrip) : Complex.sin (Real.pi / 2 * z) ∈ quadrant ∧
    0 ≤ (Complex.cos (Real.pi / 2 * z)).re ∧ (Complex.cos (Real.pi / 2 * z)).im ≤ 0 := by
  obtain ⟨h0, h1, h2⟩ := hz
  have hr : ((Real.pi / 2 : ℂ) * z).re = Real.pi / 2 * z.re := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.re_ofReal_mul]
  have hi : ((Real.pi / 2 : ℂ) * z).im = Real.pi / 2 * z.im := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.im_ofReal_mul]
  have hs : 0 ≤ Real.sin (Real.pi / 2 * z.re) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hc : 0 ≤ Real.cos (Real.pi / 2 * z.re) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hsh : 0 ≤ Real.sinh (Real.pi / 2 * z.im) := Real.sinh_nonneg_iff.2 (by positivity)
  have hch := (Real.cosh_pos (Real.pi / 2 * z.im)).le
  have e := Complex.sin_eq (Real.pi / 2 * z)
  have e' := Complex.cos_eq (Real.pi / 2 * z)
  rw [hr, hi, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh, ← Complex.ofReal_mul, ← Complex.ofReal_mul] at e e'
  generalize Real.sin (Real.pi / 2 * z.re) = a at *
  generalize Real.cos (Real.pi / 2 * z.re) = b at *
  generalize Real.sinh (Real.pi / 2 * z.im) = c at *
  generalize Real.cosh (Real.pi / 2 * z.im) = d at *
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · simpa [e] using mul_nonneg hs hch
  · simpa [e] using mul_nonneg hc hsh
  · simpa [e'] using mul_nonneg hc hch
  · simpa [e'] using mul_nonneg hs hsh

/-- At a corner of the collar the square root at the opened corner is a local diffeomorphism onto
the quarter plane. -/
theorem exists_isLocalDiffeomorphAt_root {p : EuclideanHalfSpace 1 × Icc (0 : ℝ) 1}
    (hp : p ∈ stripCorners) : ∃ a : ℝ, root a p = 0 ∧
      IsLocalDiffeomorphAt Manifold.quarterPlane (modelWithCornersEuclideanQuadrant 2) ∞
        (root a) p := by
  have h0 : ∀ a : ℝ, openCorners (stripCoord p) = a → root a p = 0 := fun a h => by
    have h1 := cornerCoord_root_sq a p
    rw [h, sub_self, sq_eq_zero_iff] at h1
    ext i
    fin_cases i
    exacts [congrArg Complex.im h1, congrArg Complex.re h1]
  rcases hp with hp | hp
  · refine ⟨-1, h0 _ (by rw [hp, openCorners_zero]; simp), ?_⟩
    refine isLocalDiffeomorphAt_root (b := 1)
      (F := fun z => √2 * Complex.sin (Real.pi / 2 * z))
      (F' := fun z => √2 * (Complex.cos (Real.pi / 2 * z) * (Real.pi / 2))) ?_ (fun z => ?_)
      (fun z hz hz' => ?_) sin_sq_eq (fun z hz => ?_) (hp.trans_ne zero_ne_one)
    · exact (contDiff_const.mul ((Complex.contDiff_sin (n := ∞)).comp
        (contDiff_const.mul contDiff_id))).restrict_scalars ℝ
    · exact (((Complex.hasStrictDerivAt_sin _).comp z
        ((hasStrictDerivAt_id z).const_mul _)).const_mul _).congr_deriv (by simp only [id]; ring)
    · intro h
      have h' : Complex.cos (Real.pi / 2 * z) = 0 := by simpa [Real.pi_ne_zero] using h
      have e := cos_sq_eq z
      rw [h', mul_zero, zero_mul, zero_pow two_ne_zero, eq_comm, sub_eq_zero, Complex.ofReal_one,
        ← openCorners_one] at e
      exact hz' (injOn_openCorners hz (by simp [halfStrip]) e)
    · exact ⟨by simpa using mul_nonneg (Real.sqrt_nonneg 2) (sin_cos_mem hz).1.1,
        by simpa using mul_nonneg (Real.sqrt_nonneg 2) (sin_cos_mem hz).1.2⟩
  · refine ⟨1, h0 _ (by rw [hp, openCorners_one]; simp), ?_⟩
    refine isLocalDiffeomorphAt_root (b := 0)
      (F := fun z => √2 * Complex.cos (Real.pi / 2 * z) * Complex.I)
      (F' := fun z => √2 * (-Complex.sin (Real.pi / 2 * z) * (Real.pi / 2)) * Complex.I) ?_
      (fun z => ?_) (fun z hz hz' => ?_) cos_sq_eq (fun z hz => ?_) (hp.trans_ne one_ne_zero)
    · exact ((contDiff_const.mul ((Complex.contDiff_cos (n := ∞)).comp
        (contDiff_const.mul contDiff_id))).mul contDiff_const).restrict_scalars ℝ
    · exact ((((Complex.hasStrictDerivAt_cos _).comp z
        ((hasStrictDerivAt_id z).const_mul _)).const_mul _).mul_const _).congr_deriv
          (by simp only [id]; ring)
    · intro h
      have h' : Complex.sin (Real.pi / 2 * z) = 0 := by simpa [Real.pi_ne_zero] using h
      have e := sin_sq_eq z
      rw [h', mul_zero, zero_pow two_ne_zero, eq_comm, sub_eq_zero, Complex.ofReal_neg,
        Complex.ofReal_one, ← openCorners_zero] at e
      exact hz' (injOn_openCorners hz (by simp [halfStrip]) e)
    · have h := mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg 2) (sin_cos_mem hz).2.2
      exact ⟨by simpa using h,
        by simpa using mul_nonneg (Real.sqrt_nonneg 2) (sin_cos_mem hz).2.1⟩

/-- The corners of the collar of an interval are its corner points. -/
theorem isCornerPoint_of_mem {p : EuclideanHalfSpace 1 × Icc (0 : ℝ) 1} (hp : p ∈ stripCorners) :
    Manifold.IsCornerPoint p := by
  rw [← Prod.mk.eta (p := p), Checks.isCornerPoint_prod_iff, boundary_Icc]
  have h (x : ℝ) (h : stripCoord p = x) : p.1 = Manifold.halfLineMk 0 ∧ p.2.1 = x :=
    ⟨Manifold.halfLine_ext ((congrArg Complex.im h).trans
      (Manifold.halfLineCoord_mk_of_nonneg le_rfl).symm), congrArg Complex.re h⟩
  rcases hp with hp | hp
  · exact ⟨(h 0 hp).1, .inl (Subtype.ext (h 0 hp).2)⟩
  · exact ⟨(h 1 (by rw [hp, Complex.ofReal_one])).1,
      .inr (Subtype.ext (h 1 (by rw [hp, Complex.ofReal_one])).2)⟩

variable {W : Type*} [TopologicalSpace W] [ChartedSpace QuarterSpace W] {ι : Type*}
  (C : CornerOpenings W ι)

/-- The identity, as a homeomorphism to the surface with opened corners. -/
def homeomorph : W ≃ₜ C.Opened where
  toFun := C.toOpened
  invFun := C.ofOpened
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_id
  continuous_invFun := continuous_id

/-- **Opened corners are smoothed corners.** The identity map from a surface with corners to the
surface with opened corners smooths the corners. -/
theorem smoothsCorners [Finite ι] [T1Space W] [IsManifold Manifold.quarterPlane ∞ W] :
    SmoothsCorners Manifold.quarterPlane (𝓡∂ 2) {x : W | Manifold.IsCornerPoint x}
      (homeomorph C) where
  isLocalDiffeomorphAt x hx := C.isLocalDiffeomorphAt_toOpened fun h => by
    obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 h
    exact hx ((C.isLocalDiffeomorph_collar i p).isCornerPoint_iff.2 (isCornerPoint_of_mem hp))
  exists_coordinates x hx := by
    obtain ⟨i, p, hp, rfl⟩ := C.exists_corner x hx
    obtain ⟨a, ha, hd⟩ := exists_isLocalDiffeomorphAt_root hp
    have hr : ∀ q, shift a (C.collarChart i (C.toOpened (C.collar i q))) =
        QuarterPlane.square (root a q) := fun q => by
      rw [← C.opened_stripHomeomorph, C.collarChart_opened, square_root]
    refine ⟨fun y => QuarterPlane.square.symm (shift a (C.collarChart i (C.toOpened y))),
      fun y => shift a (C.collarChart i y), ?_, ?_, ?_, .of_forall fun y => ⟨1, one_pos, ?_⟩⟩
    · exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (C.isLocalDiffeomorph_collar i p) hd
        (.of_forall fun q => by rw [hr, Homeomorph.symm_apply_apply])
    · exact (congrArg QuarterPlane.square.symm (hr p)).trans
        ((QuarterPlane.square.symm_apply_apply _).trans ha)
    · have h := Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
        (C.isLocalDiffeomorph_opened i (stripHomeomorph p)) ((shift a).isLocalDiffeomorph _)
        (ψ := fun y => shift a (C.collarChart i y)) (.of_forall fun y => by
          rw [C.collarChart_opened])
      rwa [C.opened_stripHomeomorph] at h
    · rw [one_smul]
      exact congrArg Subtype.val (QuarterPlane.square.apply_symm_apply _).symm

end Published3.Links.OpenedCorners

end
