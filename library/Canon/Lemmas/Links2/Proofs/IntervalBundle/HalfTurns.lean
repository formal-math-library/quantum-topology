/-
The half turns of a framing over a surface and the official count of half twists.
-/
import Canon.Lemmas.Analysis.AxisCrossings
import Canon.Lemmas.Export.Skein.BracketWitness.Values
import Canon.Lemmas.Links2.Proofs.FramedLink.Basic
import Canon.Lemmas.Links2.Proofs.IntervalBundle.CrossingWindow
import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Sum
import Canon.Other.Proofs.Lemmas.Skein.CurveVelocity
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.HalfTurns
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.TurnPhase
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.TurnTwist

/-!
# Half turns and half twists

Let `p : M → F` be a bundle of lines over a surface, and let a framed link in `M` have a regular
shadow on `F`.  The proofs measure how its framing turns against the fibres by an angle,
`Canon.Skein.halfTurns`.  The official count, `Export.IsFramingHalfTwists`, deforms the framing
until it is vertical at finitely many points only, transversely, and adds the signs of these points.

## Main results

* `Published2.Links.IntervalBundle.sum_sign_eq`: the degree of a periodic angle as a signed count of
  the zeros of its sine.
* `Published2.Links.IntervalBundle.halfTurns_eq_of_isFramingHalfTwists`: the two numbers agree.
-/

noncomputable section

open Set Filter Function Topology Module
open Canon Canon.Skein
open scoped Manifold ContDiff

namespace Published2.Links.IntervalBundle

/-- At a simple zero the derivative of a function times a continuous one needs no derivative of the
latter. -/
theorem hasDerivAt_mul_of_eq_zero {c f : ℝ → ℝ} {d z : ℝ} (hf : HasDerivAt f d z) (h0 : f z = 0)
    (hc : ContinuousAt c z) : HasDerivAt (fun s => c s * f s) (c z * d) z := by
  rw [hasDerivAt_iff_tendsto_slope] at hf ⊢
  refine ((hc.tendsto.mono_left nhdsWithin_le_nhds).mul hf).congr fun s => ?_
  simp only [slope, vsub_eq_sub, smul_eq_mul, h0]
  ring

/-- **The degree of a periodic angle as a signed count.**  If the angle `π f` grows by `n π` in one
period and its sine has simple zeros only, then `n` is the number of the zeros in one period, each
counted with the sign of the cosine times that of the derivative of the sine. -/
theorem sum_sign_eq {f : ℝ → ℝ} (hf : Continuous f) {n : ℤ} (hn : ∀ t, f (t + 1) = f t + n)
    (hs : ∀ t, Real.sin (Real.pi * f t) = 0 → deriv (fun s => Real.sin (Real.pi * f s)) t ≠ 0)
    {V : Finset ℝ} (hV : ∀ t, t ∈ V ↔ t ∈ Ico (0 : ℝ) 1 ∧ Real.sin (Real.pi * f t) = 0) :
    ∑ t ∈ V, (SignType.sign (Real.cos (Real.pi * f t)) : ℤ) *
      (SignType.sign (deriv (fun s => Real.sin (Real.pi * f s)) t) : ℤ) = n := by
  set D : ℝ → ℝ := fun s => Real.sin (Real.pi * f s) with hD
  set L : ℝ → ℝ := fun s => Real.cos (Real.pi * f s) with hL
  have hadd : ∀ t, Real.pi * f (t + 1) = Real.pi * f t + n * Real.pi := fun t => by rw [hn]; ring
  have hD1 : ∀ t, D (t + 1) = (-1) ^ n * D t := fun t => by
    simp only [hD, hadd, Real.sin_add_int_mul_pi]
  have hL1 : ∀ t, L (t + 1) = (-1) ^ n * L t := fun t => by
    simp only [hL, hadd, Real.cos_add_int_mul_pi]
  have hD1' : ∀ t, deriv D (t + 1) = (-1) ^ n * deriv D t := fun t => by
    rw [← deriv_comp_add_const, funext hD1, deriv_const_mul_field]
  obtain ⟨d, hd, hdV⟩ := (Ioo_infinite (zero_lt_one' ℝ)).exists_notMem_finset V
  have hD0 : D d ≠ 0 := fun h => hdV ((hV d).2 ⟨⟨hd.1.le, hd.2⟩, h⟩)
  have hε : ∀ x y : ℝ, (SignType.sign ((-1) ^ n * x) : ℤ) * (SignType.sign ((-1) ^ n * y) : ℤ) =
      (SignType.sign x : ℤ) * (SignType.sign y : ℤ) := fun x y => by
    rcases n.even_or_odd with h | h <;> simp [h.neg_one_zpow, Left.sign_neg]
  let m : ℝ → ℝ := fun t => if t < d then t + 1 else t
  have hm : ∀ t, (SignType.sign (L (m t)) : ℤ) * (SignType.sign (deriv D (m t)) : ℤ) =
      (SignType.sign (L t) : ℤ) * (SignType.sign (deriv D t) : ℤ) := fun t => by
    simp only [m]
    split_ifs
    · rw [hL1, hD1', hε]
    · rfl
  have hinj : InjOn m V := fun s hs t ht h => by
    have h1 := ((hV s).1 hs).1
    have h2 := ((hV t).1 ht).1
    simp only [m] at h
    simp only [mem_Ico] at h1 h2
    split_ifs at h <;> linarith
  have hπ := Real.pi_pos
  rw [← Finset.sum_congr rfl fun t _ => hm t, ← Finset.sum_image (f := fun t =>
      (SignType.sign (L t) : ℤ) * (SignType.sign (deriv D t) : ℤ)) hinj,
    AxisCrossings.sum_sign_eq_floor_sub (x := d) (y := d + 1) (ρ := fun _ => 1)
      (φ := fun s => Real.pi / 2 - Real.pi * f s) (by linarith) (by fun_prop) (fun _ _ => one_pos)
      (fun s _ => by rw [Real.cos_pi_div_two_sub, one_mul])
      (fun s _ => by rw [Real.sin_pi_div_two_sub, one_mul]) (fun s _ => hs s) hD0
      ((hD1 d).trans_ne (mul_ne_zero (zpow_ne_zero _ (by norm_num)) hD0))]
  · have e : ∀ t, (Real.pi / 2 - Real.pi * f t) / Real.pi - 1 / 2 = -f t := fun t => by
      field_simp
      ring
    rw [e, e, hn, neg_add, ← Int.cast_neg, Int.floor_add_intCast]
    ring
  · intro s
    have hz : ∀ t, D (t + 1) = 0 ↔ D t = 0 := fun t => by
      rw [hD1, mul_eq_zero, or_iff_right (zpow_ne_zero _ (by norm_num))]
    simp only [Finset.mem_image, m]
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨⟨h0, h1⟩, h⟩ := (hV t).1 ht
      split_ifs with hlt
      · exact ⟨⟨by linarith [hd.2], by linarith⟩, (hz t).2 h⟩
      · exact ⟨⟨not_lt.1 hlt, by linarith [hd.1]⟩, h⟩
    · rintro ⟨⟨h0, h1⟩, h⟩
      rcases lt_or_ge s 1 with hlt | hge
      · exact ⟨s, (hV s).2 ⟨⟨by linarith [hd.1], hlt⟩, h⟩, if_neg (not_lt.2 h0)⟩
      · have h' : D (s - 1) = 0 := by rw [← hz, sub_add_cancel]; exact h
        have hne : s - 1 ≠ d := fun e => hD0 (e ▸ h')
        exact ⟨s - 1, (hV _).2 ⟨⟨by linarith, by linarith [hd.2]⟩, h'⟩, by
          rw [if_pos (lt_of_le_of_ne (by linarith) hne), sub_add_cancel]⟩

section Space

open Diagram (planeDet)
open Reidemeister

variable (w : TurnForms (standardOrientation 3)) (q : EuclideanSpace ℝ (Fin 3))
  {ξ v : EuclideanSpace ℝ (Fin 3)}

/-- The standard frame of space has positive volume. -/
theorem vol_basisFun_pos : 0 < w.vol q (EuclideanSpace.basisFun (Fin 3) ℝ) := by
  refine lt_of_lt_of_eq (w.vol_pos q _ (PuncturedSum.isPositiveFrame_single 3 q)) ?_
  congr 1
  funext i
  simp

/-- The turn vector against the vertical direction is real where the shadows of the velocity and of
the framing are parallel. -/
theorem im_turnVector : (w.turnVector q ξ v vertical).im =
    -w.vol q (EuclideanSpace.basisFun (Fin 3) ℝ) * planeDet (shadowL ξ) (shadowL v) := by
  refine (congrArg (fun f : EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→ₗ[ℝ] ℝ => f ![ξ, vertical, v])
    ((w.vol q).eq_smul_basis_det (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis)).trans ?_
  simp [Basis.det_apply, Matrix.det_fin_three, Basis.toMatrix_apply, vertical, planeDet]
  ring

/-- There it has the sign of the height of the framing over the velocity. -/
theorem sign_re_turnVector (h : planeDet (shadowL ξ) (shadowL v) = 0) (hξ : shadowL ξ ≠ 0) :
    SignType.sign (w.turnVector q ξ v vertical).re = SignType.sign (v 2 -
      inner ℝ (shadowL v) (shadowL ξ) / inner ℝ (shadowL ξ) (shadowL ξ) * ξ 2) := by
  have hv := _root_.Skein.Fibred.shadowL_eq_smul_of_planeDet_eq_zero h hξ
  set a := inner ℝ (shadowL v) (shadowL ξ) / inner ℝ (shadowL ξ) (shadowL ξ)
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) hv
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) hv
  simp at h0 h1
  have e : v = a • ξ + (v 2 - a * ξ 2) • vertical := by
    ext i
    fin_cases i <;> simp [vertical, h0, h1]
  have hli : LinearIndependent ℝ ![ξ, vertical] := LinearIndependent.pair_iff.2 fun x y hxy => by
    have hx := congrArg shadowL hxy
    have hz : shadowL vertical = 0 := by ext i; fin_cases i <;> simp [vertical]
    rw [map_add, map_smul, map_smul, hz, smul_zero, add_zero, map_zero] at hx
    obtain rfl := (smul_eq_zero.1 hx).resolve_right hξ
    simpa [vertical] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) hxy
  conv_lhs => rw [e]
  rw [w.turnVector_add, w.turnVector_smul, w.turnVector_smul, w.turnVector_self,
    w.turnVector_fibre]
  have hK := div_pos (w.gram_sq_lt q hli)
    (Real.sqrt_pos.2 (w.gram_pos q ξ (hli.ne_zero (0 : Fin 2))))
  rw [mul_zero, zero_add, ← Complex.ofReal_mul, Complex.ofReal_re, sign_mul, sign_pos hK, mul_one]

/-- A velocity with a nonzero turn vector has a nonzero shadow. -/
theorem shadowL_ne_zero (h : w.turnVector q ξ v vertical ≠ 0) : shadowL ξ ≠ 0 := fun h0 => by
  have e : ξ = ξ 2 • vertical := by
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h0
    have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h0
    simp at h1 h2
    ext i
    fin_cases i <;> simp [vertical, h1, h2]
  refine h (Complex.ext ?_ (by rw [im_turnVector, h0]; simp [planeDet]))
  rw [e]
  simp only [TurnForms.turnVector, map_smul, LinearMap.smul_apply, smul_eq_mul, Complex.zero_re]
  ring

end Space

section Band

open _root_.Skein.Fibred Reidemeister Bundle
open _root_.Skein.OtherBridge (bandLink)

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {p : M → F}

/-- The core of a band with the transverse velocity of the band. -/
def framedCore (I : ModelWithCorners ℝ E H) (g : ℝ × ℝ → M) (s : ℝ) : TangentBundle I M :=
  tangentMap 𝓘(ℝ, ℝ × ℝ) I g ⟨(s, 0), ((0 : ℝ), (1 : ℝ))⟩

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- In the coordinates of a window the turn vector of a band is that of its picture in space. -/
theorem bandVector_framedCore {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    (W : FibreWindow (𝓡∂ 2) o.toOther p) (h : IsFibreChart o p e W.space) (w : TurnForms o.toOther)
    {g : ℝ × ℝ → M} (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ g) {s : ℝ} (hs : g (s, 0) ∈ range W.space) :
    W.bandVector w (framedCore I g) s =
      (w.pullback W.isPositiveEmbedding).turnVector (fibreInv W.space (g (s, 0)))
        (fderiv ℝ (fun y => fibreInv W.space (g y)) (s, 0) (1, 0))
        (fderiv ℝ (fun y => fibreInv W.space (g y)) (s, 0) (0, 1)) vertical := by
  rw [TurnForms.turnVector_pullback, h.apply_fibreInv hs]
  have hΦ := h.contDiffAt_fibreInv_comp hg hs
  have hev : W.space ∘ (fun y => fibreInv W.space (g y)) =ᶠ[𝓝 (s, 0)] g := by
    filter_upwards [hg.continuous.continuousAt.preimage_mem_nhds (h.isOpen_range.mem_nhds hs)]
      with y hy
    exact h.apply_fibreInv hy
  have hd : mfderiv 𝓘(ℝ, ℝ × ℝ) I g (s, 0) =
      (mfderiv (𝓡 3) I W.space (fibreInv W.space (g (s, 0)))).comp
        (fderiv ℝ (fun y => fibreInv W.space (g y)) (s, 0)) := by
    rw [← hev.mfderiv_eq, mfderiv_comp _ (h.contMDiff.mdifferentiable (by simp) _)
      (hΦ.contMDiffAt.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    rfl
  have hv : curveVelocity I (fun u => (framedCore I g u).proj) s =
      mfderiv 𝓘(ℝ, ℝ × ℝ) I g (s, 0) ((1 : ℝ), (0 : ℝ)) := by
    have h1 : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) (fun u : ℝ => (u, (0 : ℝ))) s
        (ContinuousLinearMap.inl ℝ ℝ ℝ) := (hasFDerivAt_prodMk_left s (0 : ℝ)).hasMFDerivAt
    exact DFunLike.congr_fun
      ((hg.mdifferentiable (by simp) (s, 0)).hasMFDerivAt.comp s h1).mfderiv (1 : ℝ)
  have hi : invFun W.space (g (s, 0)) = fibreInv W.space (g (s, 0)) := by
    obtain ⟨q, hq⟩ := hs
    rw [← hq, h.fibreInv_apply, leftInverse_invFun h.injective]
  rw [FibreWindow.bandVector, hv]
  show w.turnVector (g (s, 0)) _ (mfderiv 𝓘(ℝ, ℝ × ℝ) I g (s, 0) ((0 : ℝ), (1 : ℝ)))
    (differential (𝓡 3) I W.space (invFun W.space (g (s, 0))) vertical) = _
  rw [hi, hd]
  rfl

/-- A complex number is parallel to the unit vector whose double angle it has. -/
theorem cos_mul_im {z : ℂ} {x : ℝ} (h : Circle.exp (2 * x) = doubledAngle z) :
    Real.cos x * z.im = Real.sin x * z.re := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  obtain rfl : x = z.arg + m * Real.pi := by linarith
  rw [Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi, ← Complex.norm_mul_sin_arg,
    ← Complex.norm_mul_cos_arg]
  ring

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- **One vertical point.**  Let the double of the angle `π f` be that of a band against the fibres.
Where its sine vanishes the band is vertical, and at a transverse vertical point the zero is simple
and has the sign of the half twist. -/
theorem sin_eq_zero_iff_and_sign_eq {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    (hp : IsLineFibred (𝓡∂ 2) I p)
    (W : FibreWindow (𝓡∂ 2) o.toOther p) (h : IsFibreChart o p e W.space) {w : TurnForms o.toOther}
    {n : ℕ} {g : Fin n → ℝ × ℝ → M} (hg : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (g i)) {i : Fin n}
    (hb : ∀ s, IsShadowBandAt (𝓡∂ 2) p (framedCore I (g i)) s) {f : ℝ → ℝ} (hf : Continuous f)
    (hfe : ∀ s, Circle.exp (2 * (Real.pi * f s)) =
      bandTurn (𝓡∂ 2) w p (framedCore I (g i)) s) {t : ℝ} (ht : g i (t, 0) ∈ range W.space) :
    (Real.sin (Real.pi * f t) = 0 ↔ twistDet p e g i t = 0) ∧ (twistDet p e g i t = 0 →
      deriv (twistDet p e g i) t ≠ 0 → deriv (fun s => Real.sin (Real.pi * f s)) t ≠ 0 ∧
        (SignType.sign (Real.cos (Real.pi * f t)) : ℤ) *
          (SignType.sign (deriv (fun s => Real.sin (Real.pi * f s)) t) : ℤ) =
        twistSign p e W.space g i t) := by
  set Z : ℝ → ℂ := W.bandVector w (framedCore I (g i))
  set w₀ := w.pullback W.isPositiveEmbedding
  set Φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun y => fibreInv W.space (g i y)
  have hev : ∀ᶠ s in 𝓝 t, g i (s, 0) ∈ range W.space :=
    ((hg i).continuous.comp (by fun_prop : Continuous fun s : ℝ => (s, (0 : ℝ)))).continuousAt
      |>.preimage_mem_nhds (h.isOpen_range.mem_nhds ht)
  have hZ : ∀ s, g i (s, 0) ∈ range W.space → Z s =
      w₀.turnVector (Φ (s, 0)) (fderiv ℝ Φ (s, 0) (1, 0)) (fderiv ℝ Φ (s, 0) (0, 1)) vertical :=
    fun s hs => bandVector_framedCore W h w (hg i) hs
  have him : ∀ s, g i (s, 0) ∈ range W.space → (Z s).im =
      -w₀.vol (Φ (s, 0)) (EuclideanSpace.basisFun (Fin 3) ℝ) * twistDet p e g i s := fun s hs => by
    rw [hZ s hs, im_turnVector, h.twistDet_eq hg i hs]
  have hmem : ∀ s, g i (s, 0) ∈ range W.space → p (g i (s, 0)) ∈ range W.base := fun s hs =>
    W.range_space.subset hs
  have hne : ∀ s, g i (s, 0) ∈ range W.space → Z s ≠ 0 := fun s hs =>
    W.bandVector_ne_zero hp (hb s) (hmem s hs)
  have hcs : ∀ s, g i (s, 0) ∈ range W.space →
      Real.cos (Real.pi * f s) * (Z s).im = Real.sin (Real.pi * f s) * (Z s).re := fun s hs =>
    cos_mul_im ((hfe s).trans (W.bandTurn_eq_doubledAngle hp (hmem s hs)))
  have hc : ∀ s, 0 < w₀.vol (Φ (s, 0)) (EuclideanSpace.basisFun (Fin 3) ℝ) := fun s =>
    vol_basisFun_pos w₀ _
  have hre : twistDet p e g i t = 0 → (Z t).re ≠ 0 := fun h0 h1 =>
    hne t ht (Complex.ext h1 (by rw [him t ht, h0, mul_zero]; rfl))
  refine ⟨⟨fun h0 => ?_, fun h0 => ?_⟩, fun h0 hd => ?_⟩
  · have h1 := hcs t ht
    have hcos : Real.cos (Real.pi * f t) ≠ 0 := fun h2 => by
      simpa [h0, h2] using Real.sin_sq_add_cos_sq (Real.pi * f t)
    rw [h0, zero_mul, him t ht] at h1
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hcos)).resolve_left
      (neg_ne_zero.2 (hc t).ne')
  · have h1 := hcs t ht
    rw [him t ht, h0, mul_zero, mul_zero] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_right (hre h0)
  have hre := hre h0
  have hZc : ContinuousAt Z t := by
    obtain ⟨a, b, -, hab, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds hev
    have hle : a ≤ b := nonempty_Icc.1 ⟨t, mem_of_mem_nhds hab⟩
    refine ContinuousOn.continuousAt (W.continuousOn_bandVector (a := a) (b := b)
      (fun s _ => hb s) fun s hs => ?_) (by rwa [uIcc_of_le hle])
    exact hmem s (hsub (by rwa [uIcc_of_le hle] at hs))
  have hΦ := h.contDiffAt_fibreInv_comp (hg i) ht
  have hvol : ContinuousAt (fun s => w₀.vol (Φ (s, 0)) (EuclideanSpace.basisFun (Fin 3) ℝ)) t := by
    have h1 := w₀.continuousAt_vol (Φ (t, 0)) (EuclideanSpace.basisFun (Fin 3) ℝ)
    simp only [tangentCoordChange] at h1
    have h2 : ContinuousAt (fun s : ℝ => Φ (s, 0)) t :=
      ContinuousAt.comp (g := Φ) hΦ.continuousAt (by fun_prop)
    exact (h1.comp (f := fun s : ℝ => Φ (s, 0)) h2).congr (.of_forall fun s =>
      congrArg (w₀.vol (Φ (s, 0))) (funext fun i => by simp))
  have hD : HasDerivAt (fun s => Real.sin (Real.pi * f s)) (-(Real.cos (Real.pi * f t) *
      w₀.vol (Φ (t, 0)) (EuclideanSpace.basisFun (Fin 3) ℝ) / (Z t).re) *
      deriv (twistDet p e g i) t) t := by
    refine (hasDerivAt_mul_of_eq_zero (f := twistDet p e g i) (c := fun s =>
      -(Real.cos (Real.pi * f s) * w₀.vol (Φ (s, 0)) (EuclideanSpace.basisFun (Fin 3) ℝ) /
        (Z s).re)) (differentiableAt_of_deriv_ne_zero hd).hasDerivAt h0 ?_).congr_of_eventuallyEq ?_
    · exact (((by fun_prop : ContinuousAt (fun s => Real.cos (Real.pi * f s)) t).mul hvol).div
        (Complex.continuous_re.continuousAt.comp hZc) hre).neg
    · filter_upwards [hev, (Complex.continuous_re.continuousAt.comp hZc).eventually_ne hre]
        with s hs hs'
      have h1 := hcs s hs
      rw [him s hs] at h1
      simp only [comp_apply] at hs'
      field_simp
      linarith
  have hcos : Real.cos (Real.pi * f t) ≠ 0 := fun h2 => by
    have h1 := hcs t ht
    rw [him t ht, h0, mul_zero, mul_zero] at h1
    simpa [(mul_eq_zero.1 h1.symm).resolve_right hre, h2] using
      Real.sin_sq_add_cos_sq (Real.pi * f t)
  refine ⟨hD.deriv.trans_ne (mul_ne_zero (neg_ne_zero.2
    (div_ne_zero (mul_ne_zero hcos (hc t).ne') hre)) hd), ?_⟩
  have hξ := shadowL_ne_zero _ _ (hZ t ht ▸ hne t ht)
  have h1 := h0
  rw [h.twistDet_eq hg i ht] at h1
  rw [hD.deriv, twistSign, h.twistLift_eq hg i ht, ← sign_re_turnVector w₀ (Φ (t, 0)) h1 hξ,
    ← hZ t ht, sign_mul, Left.sign_neg, div_eq_mul_inv, sign_mul, sign_mul, sign_pos (hc t)]
  have h2 : SignType.sign (Z t).re⁻¹ = SignType.sign (Z t).re := by
    rcases hre.lt_or_gt with h | h
    · rw [sign_neg h, sign_neg (inv_lt_zero.2 h)]
    · rw [sign_pos h, sign_pos (inv_pos.2 h)]
  rw [h2]
  rcases hcos.lt_or_gt with h | h
  · simp [sign_neg h]
  · simp [sign_pos h]

/-- A closed band with transverse vertical points turns by the sum of their signs. -/
theorem framingTurn_framedCore_eq_sum [BoundarylessManifold I M] (hp : IsLineFibred (𝓡∂ 2) I p)
    (hfib : Export.IsVerticallyFibred o p) (w : TurnForms o.toOther)
    {n : ℕ} {g : Fin n → ℝ × ℝ → M} (hg : _root_.Skein.IsBandGerm I g) {i : Fin n}
    (hb : ∀ s, IsShadowBandAt (𝓡∂ 2) p (framedCore I (g i)) s)
    (hsimple : ∀ e ψ, Export.IsVerticalChart o p e ψ → ∀ s, p (g i (s, 0)) ∈ e.source →
      twistDet p e g i s = 0 → deriv (twistDet p e g i) s ≠ 0) {V : Finset ℝ} {σ : ℝ → ℤ}
    (hV : ∀ t, t ∈ V ↔ t ∈ Ico (0 : ℝ) 1 ∧ Export.IsVerticalPoint o p g i t)
    (hσ : ∀ t ∈ V, ∀ e ψ, Export.IsVerticalChart o p e ψ → p (g i (t, 0)) ∈ e.source →
      σ t = twistSign p e ψ g i t) :
    framingTurn (𝓡∂ 2) w p (framedCore I (g i)) 0 1 = ((∑ t ∈ V, σ t : ℤ) : ℝ) := by
  have hc : Continuous (bandTurn (𝓡∂ 2) w p (framedCore I (g i))) :=
    continuous_iff_continuousAt.2 fun t => (continuousOn_bandTurn hp (a := t - 1) (b := t + 1)
      fun u _ => hb u).continuousAt
      (by rw [uIcc_of_le (by linarith)]; exact Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨θ, hθ, hl⟩ := exists_continuous_circleExp_lift hc
  have hper : Periodic (bandTurn (𝓡∂ 2) w p (framedCore I (g i))) 1 :=
    periodic_bandTurn (L := bandLink hg) i
  have hint : ∀ t, ∃ m : ℤ, θ (t + 1) - θ t = m * (2 * Real.pi) := fun t => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((hl (t + 1)).trans ((hper t).trans (hl t).symm))
    exact ⟨m, by linarith⟩
  obtain ⟨n, hn⟩ := hint 0
  have hn' : ∀ t, θ (t + 1) = θ t + n * (2 * Real.pi) := fun t => by
    have := eq_of_forall_mem_two_pi_multiples (f := fun t => θ (t + 1) - θ t) (by fun_prop) hint t 0
    linarith
  have hpi := Real.pi_pos
  set f : ℝ → ℝ := fun t => θ t / (2 * Real.pi) with hf
  have hfe : ∀ s, Circle.exp (2 * (Real.pi * f s)) =
      bandTurn (𝓡∂ 2) w p (framedCore I (g i)) s := fun s => by
    rw [← hl s]
    congr 1
    simp only [hf]
    field_simp
  have hloc : ∀ t, (Real.sin (Real.pi * f t) = 0 ↔ Export.IsVerticalPoint o p g i t) ∧
      (Real.sin (Real.pi * f t) = 0 → deriv (fun s => Real.sin (Real.pi * f s)) t ≠ 0) ∧
      (t ∈ V → (SignType.sign (Real.cos (Real.pi * f t)) : ℤ) *
          (SignType.sign (deriv (fun s => Real.sin (Real.pi * f s)) t) : ℤ) = σ t) := fun t => by
    have hin := hg.2.2.2.2 i t
    obtain ⟨e, ψ, hv, hsrc⟩ := hfib.1 (g i (t, 0)) hin
    obtain ⟨W, rfl, -, hW⟩ := exists_window hp (by simp) hv
    have h := Export.BracketWitness.verticalChart_iff_fibreChart.1 hv
    obtain ⟨h1, h2⟩ := sin_eq_zero_iff_and_sign_eq hp W h hg.1 hb
      (hθ.div_const (2 * Real.pi)) hfe (h.mem_range _ hin hsrc)
    have hiff : Export.IsVerticalPoint o p g i t ↔ twistDet p e g i t = 0 := by
      rw [← h.isVerticalAt_iff hg.1 i hin hsrc]
      simp only [Export.IsVerticalPoint, IsVerticalAt,
        Export.BracketWitness.verticalChart_iff_fibreChart]
    refine ⟨h1.trans hiff.symm, fun h0 => (h2 (h1.1 h0) (hsimple e _ hv t hsrc (h1.1 h0))).1,
      fun ht => ?_⟩
    have h0 := hiff.1 ((hV t).1 ht).2
    rw [(h2 h0 (hsimple e _ hv t hsrc h0)).2, hσ t ht e _ hv hsrc]
  have key := sum_sign_eq (f := f) (hθ.div_const (2 * Real.pi)) (n := n) (fun t => by
    simp only [hf, hn']
    field_simp) (fun t => (hloc t).2.1) (V := V) fun t => by rw [hV, (hloc t).1]
  rw [← Finset.sum_congr rfl fun t ht => (hloc t).2.2 ht, key, framingTurn,
    angleChange_eq hθ.continuousOn fun t _ => hl t]
  have := hn' 0
  rw [zero_add] at this
  rw [this]
  field_simp
  ring

omit [IsManifold (𝓡∂ 2) ∞ F] [FiniteDimensional ℝ E] in
/-- Curves with regular shadows have moving shadows. -/
theorem shadowVelocity_ne_zero (hp : ContMDiff I (𝓡∂ 2) ∞ p) (hfib : Export.IsVerticallyFibred o p)
    [BoundarylessManifold I M] {L : Canon.FramedLink I M}
    (h : Export.HasRegularShadows o p L.curve) (i : Fin L.numComponents) (t : ℝ) :
    L.shadowVelocity (𝓡∂ 2) p i t ≠ 0 := by
  obtain ⟨e, ψ, hv, hsrc⟩ := hfib.1 (L.curve i t) BoundarylessManifold.isInteriorPoint
  have h1 : MDifferentiableAt (𝓡∂ 2) (𝓡 2) e (p (L.curve i t)) :=
    ((hfib.2 e ψ hv).1.contMDiffAt (e.open_source.mem_nhds hsrc)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 2) (fun t => p (L.curve i t)) t :=
    ((hp.comp (L.contMDiff_curve i)) t).mdifferentiableAt (by simp)
  have h3 : deriv (fun t => e (p (L.curve i t))) t = mfderiv (𝓡∂ 2) (𝓡 2) e (p (L.curve i t))
      (L.shadowVelocity (𝓡∂ 2) p i t : EuclideanSpace ℝ (Fin 2)) :=
    (curveVelocity_eq_deriv (fun t => e (p (L.curve i t))) t).symm.trans
      (DFunLike.congr_fun (mfderiv_comp t h1 h2) (1 : ℝ))
  exact fun h0 => h.1 e ψ hv i t hsrc (h3.trans (by rw [h0]; exact map_zero _))

/-- **The half turns are the official half twists.**  Let `b` be germs of bands along the curves of
`L` that leave them along the vector field of `L`.  Then the official count of the half twists of
`b` against the surface is the number of half turns of `L`. -/
theorem halfTurns_eq_of_isFramingHalfTwists [T2Space M] [BoundarylessManifold I M]
    (hp : IsLineFibred (𝓡∂ 2) I p) (w : TurnForms o.toOther) {L : Canon.FramedLink I M}
    {b : Fin L.numComponents → ℝ × ℝ → M} (hb : _root_.Skein.IsBandGerm I b)
    (hL : ∀ i t, framedCore I (b i) t = L.band i t) {h : ℤ}
    (hh : Export.IsFramingHalfTwists o p b h) : halfTurns (𝓡∂ 2) w p L = h := by
  obtain ⟨hfib, G, hG, hG0, hcore, hreg, hsimple, V, σ, hV, hσ, rfl⟩ := hh
  have hgerm := hG.isGermFamily (by rw [hG0]; exact hb.2.1)
  have h1 := hgerm.2 1 (right_mem_Icc.2 zero_le_one)
  have hT : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hne : ∀ {g : Fin L.numComponents → ℝ × ℝ → M} (hg : _root_.Skein.IsBandGerm I g),
      (∀ i t, g i (t, 0) = b i (t, 0)) → ∀ i t,
      (bandLink hg).shadowVelocity (𝓡∂ 2) p i t ≠ 0 := fun {g} hg hgb => by
    refine shadowVelocity_ne_zero hp.contMDiff hfib ?_
    have e : (bandLink hg).curve = fun i s => b i (s, 0) :=
      funext fun i => funext (hgb i)
    exact e ▸ hreg
  have hlink : halfTurns (𝓡∂ 2) w p L = halfTurns (𝓡∂ 2) w p (bandLink h1) := by
    refine halfTurns_eq_of_family hp (Equiv.refl _) (fun _ => false)
      (Φ := fun i q => framedCore I (G (Real.smoothTransition q.1) i) q.2) (fun i => ?_)
      (fun s => (bandLink (hgerm.2 _ (hT s))).isFramedLinkBand)
      (fun s _ => hne (hgerm.2 _ (hT s)) (hcore _ (hT s))) (fun i t => ?_) fun i t => ?_
    · exact Links.FramedLink.contMDiff_tangentMap_family hG.1 Real.smoothTransition.contDiff i
    · simp only [Real.smoothTransition.zero, hG0, hL]
    · simp only [Real.smoothTransition.one]
      rfl
  have hsh := hne h1 (hcore 1 (right_mem_Icc.2 zero_le_one))
  have hmem : ∀ {i t}, t ∈ (V.filter (·.1 = i)).image Prod.snd ↔ (i, t) ∈ V := fun {i t} => by
    simp
  have hturn : ∀ i, framingTurn (𝓡∂ 2) w p (framedCore I (G 1 i)) 0 1 =
      ((∑ t ∈ (V.filter (·.1 = i)).image Prod.snd, σ (i, t) : ℤ) : ℝ) := fun i => by
    refine framingTurn_framedCore_eq_sum hp hfib w h1
      (fun s => isShadowBandAt_band (L := bandLink h1) hp.contMDiff (hsh i s))
      (fun e ψ hv s => hsimple e ψ hv i s) (fun t => ?_) fun t ht e ψ hv hsrc => ?_
    · rw [hmem, hV]
    · exact hσ _ (hmem.1 ht) e ψ hv hsrc
  rw [hlink]
  show ∑ i : Fin L.numComponents, round (framingTurn (𝓡∂ 2) w p (framedCore I (G 1 i)) 0 1) = _
  rw [← Finset.sum_fiberwise V Prod.fst σ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hturn, round_intCast, Finset.sum_image]
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [← (Finset.mem_filter.1 hx).2]
  · intro x hx y hy hxy
    exact Prod.ext ((Finset.mem_filter.1 hx).2.trans (Finset.mem_filter.1 hy).2.symm) hxy

end Band
end Published2.Links.IntervalBundle
