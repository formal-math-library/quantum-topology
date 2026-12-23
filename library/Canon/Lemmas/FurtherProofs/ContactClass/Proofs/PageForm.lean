/-
The Liouville form of the page of an open book, over all pages.
-/
import Canon.Lemmas.Manifold.CechDeRham.WedgeDifferential
import Canon.Lemmas.Manifold.Propagator.FormsOn
import Canon.Lemmas.FurtherProofs.ContactClass.PageCoord
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.CoreForm

/-!
# The Liouville form over the pages

The coordinates over the explicit page of an open book carry the Liouville form of the page to the
other pages, off one of them and off the binding.  With a weight that vanishes near both it is a
smooth one-form, whose differential is positive on the pages away from the binding.

## Main definitions

* `ContactClass.pageForm`: the form with its weights.
* `ContactClass.tubeValue`: the value of the Liouville form along the tubes.

## Main results

* `ContactClass.IsBookPage.isSmoothForm_pageForm`: the form is smooth.
* `ContactClass.IsBookPage.extDeriv_pageForm_nonneg`: its differential on the pages.
* `ContactClass.IsBookPage.pageForm_tube`, `ContactClass.IsBookPage.pageForm_rotate`: its values in
  the tubes.
-/

open Set Filter Function Module Manifold3 GaugeAnalysis.ContactExistence FarFloer.Contact
open scoped Manifold ContDiff Topology ComplexConjugate

set_option maxSynthPendingDepth 3

noncomputable section

namespace ContactClass

/-- The derivative of a rotation. -/
theorem hasDerivAt_rotate (w : ℂ) (u : ℝ) : HasDerivAt
    (fun u : ℝ => Complex.exp (u * Complex.I) * w) (Complex.I * (Complex.exp (u * Complex.I) * w))
      u := by
  have h := ((Complex.ofRealCLM.hasDerivAt (x := u)).mul_const Complex.I).cexp.mul_const w
  refine h.congr_deriv ?_
  simp
  ring

variable {M : Type} [TopologicalSpace M] [ChartedSpace Space3 M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L}

/-- The weight of the pages: zero near the binding and one away from it. -/
def pageWeight (π : M → ℂ) (T : Knot.Tube L) (x : M) : ℝ :=
  Real.smoothTransition (50 * ‖bookFunction π T x‖ ^ 2 - 1)

/-- The weight of the pages in a tube depends on the radius only. -/
theorem pageWeight_rotate (i : Fin n) (t t' u : ℝ) (w : ℂ) :
    pageWeight π T (T i (t, Complex.exp (u * Complex.I) * w)) = pageWeight π T (T i (t', w)) := by
  rw [pageWeight, pageWeight, bookFunction_apply, bookFunction_apply, radialMap_exp_mul, norm_mul,
    Complex.norm_exp_ofReal_mul_I, one_mul]

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P]
  {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y]
  {H : ℝ → M → M} {j : P → M} {B : BandedPlane e Y}
  {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ} {φ : P → Y}

section Definitions

variable [Nonempty P]

/-- The form `lam` read in the coordinates of the pages off a seam, with the weight of the pages
and a weight `s` of the angle. -/
def pageForm (π : M → ℂ) (T : Knot.Tube L) (H : ℝ → M → M) (j : P → M)
    (lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ) (φ : P → Y) (c : ℂ) (s : ℂ → ℝ)
    (x : M) : TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ :=
  (pageWeight π T x * s (π x)) • Manifold.pullback (𝓡 3) (𝓡 2) (pageCoord π H j φ c) lam x

/-- The value of `lam` along a tube in the coordinates of the pages. -/
def tubeValue (π : M → ℂ) (T : Knot.Tube L) (H : ℝ → M → M) (j : P → M)
    (lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ) (φ : P → Y) (i : Fin n) (t r : ℝ) : ℝ :=
  lam (pageCoord π H j φ 1 (T i (t, (r : ℂ))))
    ![mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun s : ℝ => pageCoord π H j φ 1 (T i (s, (r : ℂ)))) t (1 : ℝ)]

end Definitions

namespace IsBookPage

/-- Off the solid tori of radius a half the weight of the pages is one. -/
theorem pageWeight_eq_one (h : IsBookPage o π T H j B lam φ) {x : M}
    (hx : ∀ i (p : ℝ × ℂ), T i p = x → 1 / 2 ≤ ‖p.2‖) : pageWeight π T x = 1 := by
  have h1 : 1 / 2 ≤ ‖bookFunction π T x‖ := not_lt.1 fun h1 => by
    obtain ⟨i, p, hp, hp1⟩ := exists_apply_eq_of_norm_lt (fun x hx => (h.isOpenBook.1 x hx).2.1)
      h.angle_tube h1
    exact (hx i p hp).not_gt hp1
  exact Real.smoothTransition.one_of_one_le (by nlinarith)

variable [T2Space M] {c : ℂ} {s : ℂ → ℝ}

/-- The book function is smooth. -/
theorem contMDiff_bookFunction (h : IsBookPage o π T H j B lam φ) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (bookFunction π T) :=
  ContactClass.contMDiff_bookFunction (fun x hx => (h.isOpenBook.1 x hx).1) h.angle_tube

/-- The coordinates are smooth on an open set. -/
theorem isOpen_setOf_slitPlane (h : IsBookPage o π T H j B lam φ) (c : ℂ) :
    IsOpen {x | x ∉ ⋃ i, range (L i) ∧ c * π x ∈ Complex.slitPlane} :=
  isOpen_iff_mem_nhds.2 fun _ hx => h.eventually_notMem hx.1 hx.2

variable [Nonempty P]

/-- The form `lam` in the coordinates is smooth off the binding and the seam. -/
theorem isSmoothFormOn_pageCoord (h : IsBookPage o π T H j B lam φ) (hc : ‖c‖ = 1) :
    Manifold.IsSmoothFormOn (𝓡 3) {x | x ∉ ⋃ i, range (L i) ∧ c * π x ∈ Complex.slitPlane}
      (Manifold.pullback (𝓡 3) (𝓡 2) (pageCoord π H j φ c) lam) :=
  (h.isLiouville.isSmoothForm.isSmoothFormOn univ).pullback (h.isOpen_setOf_slitPlane c)
    (fun _ hx => h.contMDiffAt_pageCoord hc hx.1 hx.2) (mapsTo_univ _ _)

/-- The form is smooth. -/
theorem isSmoothForm_pageForm (h : IsBookPage o π T H j B lam φ) (hc : ‖c‖ = 1)
    (hs : ContDiff ℝ ∞ s) (hsc : ∀ z ∈ tsupport s, ‖z‖ = 1 → c * z ∈ Complex.slitPlane) :
    Manifold.IsSmoothForm (𝓡 3) (pageForm π T H j lam φ c s) := by
  have hF := h.contMDiff_bookFunction
  have hw : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (pageWeight π T) :=
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub
      contDiff_const)).contMDiff.comp hF
  have h0 : ∀ x ∈ ⋃ i, range (L i), ∀ᶠ y in 𝓝 x, pageWeight π T y = 0 := fun x hx => by
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    have h1 : ‖bookFunction π T (L i t)‖ < 1 / 10 := by
      rw [← T.core i t, bookFunction_apply, radialMap_of_le (by simp)]
      simp
    filter_upwards [hF.continuous.norm.continuousAt.eventually (gt_mem_nhds h1)] with y hy
    exact Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg (bookFunction π T y)])
  have hρ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => pageWeight π T x * s (π x) := fun x => by
    by_cases hx : x ∈ ⋃ i, range (L i)
    · refine contMDiffAt_const.congr_of_eventuallyEq (f := fun _ => (0 : ℝ)) ?_
      filter_upwards [h0 x hx] with y hy
      rw [hy, zero_mul]
    · exact (hw x).mul (hs.contMDiff.contMDiffAt.comp x (h.isOpenBook.1 x hx).1)
  refine (((h.isSmoothFormOn_pageCoord hc).mono inter_subset_right).fun_smul (W := univ) hρ
    fun x hx => ?_).isSmoothForm
  have hxL : x ∉ ⋃ i, range (L i) := fun hxL => (notMem_tsupport_iff_eventuallyEq.2 <| by
    filter_upwards [h0 x hxL] with y hy
    rw [hy, zero_mul, Pi.zero_apply]) hx
  have hπ := h.isOpenBook.1 x hxL
  refine ⟨hxL, hsc _ (not_not.1 fun hxs => (notMem_tsupport_iff_eventuallyEq.2 ?_) hx) hπ.2.1⟩
  filter_upwards [hπ.1.continuousAt.eventually (notMem_tsupport_iff_eventuallyEq.1 hxs)] with y hy
  rw [hy, Pi.zero_apply, mul_zero, Pi.zero_apply]

/-- Where the weight is one the differential of the form is that of `lam` on the pages. -/
theorem extDeriv_pageForm_nonneg (h : IsBookPage o π T H j B lam φ) (hc : ‖c‖ = 1)
    (hs : ContDiff ℝ ∞ s) (hsc : ∀ z ∈ tsupport s, ‖z‖ = 1 → c * z ∈ Complex.slitPlane)
    (hs0 : ∀ z, 0 ≤ s z) {x : M} (hx : x ∉ ⋃ i, range (L i))
    (hF : 1 / 25 < ‖bookFunction π T x‖ ^ 2)
    {b : Basis (Fin (finrank ℝ Space3)) ℝ (TangentSpace (𝓡 3) x)} (hb : b.orientation = o.toFun x)
    (h0 : (conj (π x) * dC π x (frame b 0)).im = 0) (h1 : (conj (π x) * dC π x (frame b 1)).im = 0)
    (h2 : 0 < (conj (π x) * dC π x (frame b 2)).im) :
    0 ≤ Manifold.extDeriv (𝓡 3) (pageForm π T H j lam φ c s) x ![frame b 0, frame b 1] ∧
      (0 < s (π x) →
        0 < Manifold.extDeriv (𝓡 3) (pageForm π T H j lam φ c s) x ![frame b 0, frame b 1]) := by
  have hπ := (h.isOpenBook.1 x hx).1
  by_cases hxs : π x ∈ tsupport s
  · have hcx := hsc _ hxs (h.isOpenBook.1 x hx).2.1
    have he : ∀ᶠ y in 𝓝 x, pageForm π T H j lam φ c s y =
        (ContinuousLinearMap.mul ℝ ℝ (s (π y))).compContinuousAlternatingMap
          (Manifold.pullback (𝓡 3) (𝓡 2) (pageCoord π H j φ c) lam y) := by
      filter_upwards [((h.contMDiff_bookFunction.continuous.norm.pow 2).continuousAt).eventually
        (lt_mem_nhds hF)] with y (hy : 1 / 25 < ‖bookFunction π T y‖ ^ 2)
      rw [pageForm, pageWeight, Real.smoothTransition.one_of_one_le (by linarith), one_mul]
      rfl
    have hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => s (π y)) x :=
      (hs.contMDiff.contMDiffAt.comp x hπ).mdifferentiableAt (by simp)
    have hd : ∀ v, dC π x v = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => s (π y)) x v = (0 : ℝ) :=
      fun v hv => by
        refine (mfderiv_comp_apply x (hs.contMDiff.mdifferentiableAt (by simp))
          (hπ.mdifferentiableAt (by simp)) v).trans ?_
        exact (congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) s (π x)) hv).trans (map_zero _)
    have h3 := Manifold.extDeriv_bilinear_comp_apply (ContinuousLinearMap.mul ℝ ℝ) hf
      ((h.isSmoothFormOn_pageCoord hc x ⟨hx, hcx⟩).differentiableWithinAt (by simp))
      ![frame b 0, frame b 1]
    have h4 : Manifold.extDeriv (𝓡 3) (pageForm π T H j lam φ c s) x ![frame b 0, frame b 1] =
        s (π x) * Manifold.extDeriv (𝓡 2) lam (pageCoord π H j φ c x)
          ![mfderiv (𝓡 3) (𝓡 2) (pageCoord π H j φ c) x (frame b 0),
            mfderiv (𝓡 3) (𝓡 2) (pageCoord π H j φ c) x (frame b 1)] := by
      have hz : ∀ i : Fin 2, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => s (π y)) x
          (![frame b 0, frame b 1] i) = (0 : ℝ) := Fin.forall_fin_two.2
        ⟨hd _ (dC_eq_zero_of_im_eq_zero h.isOpenBook hx h0),
          hd _ (dC_eq_zero_of_im_eq_zero h.isOpenBook hx h1)⟩
      rw [Manifold.extDeriv_congr_of_eventuallyEq he, h3,
        (h.isLiouville.isSmoothForm.isSmoothFormOn univ).extDeriv_pullback
          (h.isOpen_setOf_slitPlane c) (fun _ hx => h.contMDiffAt_pageCoord hc hx.1 hx.2)
          (mapsTo_univ _ _) ⟨hx, hcx⟩]
      refine (congrArg₂ (· + ·) (Finset.sum_eq_zero fun i _ => ?_) ?_).trans (zero_add _)
      · refine (congrArg (fun r : ℝ => (-1 : ℤ) ^ (i : ℕ) • ContinuousLinearMap.mul ℝ ℝ r _)
          (hz i)).trans ?_
        rw [map_zero, zero_apply, smul_zero]
      · exact congrArg (fun r => s (π x) * r) ((Manifold.pullback_apply _ _ x _).trans
          (congrArg _ (funext fun i => by fin_cases i <;> rfl)))
    have h5 := h.extDeriv_pageCoord_pos hc hx hcx b hb h0 h1 h2
    rw [h4]
    exact ⟨mul_nonneg (hs0 _) h5.le, fun h6 => mul_pos h6 h5⟩
  · have he : ∀ᶠ y in 𝓝 x, pageForm π T H j lam φ c s y =
        (0 : (y : M) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ) y := by
      filter_upwards [hπ.continuousAt.eventually (notMem_tsupport_iff_eventuallyEq.1 hxs)] with y hy
      rw [pageForm, hy, Pi.zero_apply, mul_zero, zero_smul, Pi.zero_apply]
    rw [Manifold.extDeriv_congr_of_eventuallyEq he, CechDeRham.extDeriv_zero]
    exact ⟨le_rfl, fun h6 => (h6.ne' (image_eq_zero_of_notMem_tsupport hxs)).elim⟩

omit [T2Space M] in
/-- In a tube the coordinates depend on the radius only. -/
theorem pageCoord_tube_eq (h : IsBookPage o π T H j B lam φ) {c' : ℂ} (hc : ‖c‖ = 1)
    (hc' : ‖c'‖ = 1) (i : Fin n) (t : ℝ) {w w' : ℂ} (hw : w ≠ 0) (hw1 : ‖w‖ ≤ 1)
    (hww' : ‖w‖ = ‖w'‖) :
    pageCoord π H j φ c (T i (t, w)) = pageCoord π H j φ c' (T i (t, w')) := by
  obtain ⟨p, hp, hpc⟩ := h.pageCoord_tube hc i t hw hw1
  obtain ⟨p', hp', hpc'⟩ := h.pageCoord_tube hc' i t
    (norm_ne_zero_iff.1 (hww' ▸ norm_ne_zero_iff.2 hw)) (hww' ▸ hw1)
  rw [hpc, hpc', h.injective_page (hp.trans (hp'.trans (by rw [hww'])).symm)]

/-- The value of `lam` along a tube does not depend on the angle. -/
theorem apply_pageCoord_tube (h : IsBookPage o π T H j B lam φ) (hc : ‖c‖ = 1) (i : Fin n) (t : ℝ)
    {w : ℂ} (hw : w ≠ 0) (hw1 : ‖w‖ ≤ 1) (hs : c * π (T i (t, w)) ∈ Complex.slitPlane) :
    lam (pageCoord π H j φ c (T i (t, w)))
      ![mfderiv (𝓡 3) (𝓡 2) (pageCoord π H j φ c) (T i (t, w))
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, w) ((1 : ℝ), (0 : ℂ)))] =
      tubeValue π T H j lam φ i t ‖w‖ := by
  have key : ∀ γ γ' : ℝ → Y, γ = γ' → lam (γ t) ![mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t (1 : ℝ)] =
      lam (γ' t) ![mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ' t (1 : ℝ)] := by
    rintro γ _ rfl
    rfl
  have h2 := (HasMFDerivAt.comp t ((h.contMDiffAt_pageCoord hc (apply_notMem_binding T i t hw)
    hs).mdifferentiableAt (by simp)).hasMFDerivAt (HasMFDerivAt.comp t
      ((T.contMDiff_self i).mdifferentiableAt (by simp)).hasMFDerivAt
        (hasFDerivAt_prodMk_left t w).hasMFDerivAt)).mfderiv
  exact (congrArg (fun A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) =>
    lam (pageCoord π H j φ c (T i (t, w))) ![A 1]) h2).symm.trans
      (key _ _ (funext fun s => h.pageCoord_tube_eq hc norm_one i s hw hw1 (by simp)))

/-- The value along a tube is positive. -/
theorem tubeValue_pos (h : IsBookPage o π T H j B lam φ) (i : Fin n) (t : ℝ) {r : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) : 0 < tubeValue π T H j lam φ i t r := by
  have h0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hn : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr.le]
  have h1 := h.apply_pageCoord_pos norm_one i t h0 (hn.trans_le hr1)
    (by rw [one_mul]; exact Complex.ofReal_mem_slitPlane.2 hr)
  rwa [h.apply_pageCoord_tube norm_one i t h0 (hn.trans_le hr1), hn] at h1
  rw [h.angle_tube i t _ h0, hn, div_self h0, one_mul]
  exact Complex.one_mem_slitPlane

/-- The form along a tube. -/
theorem pageForm_tube (h : IsBookPage o π T H j B lam φ) (hc : ‖c‖ = 1)
    (hsc : ∀ z ∈ tsupport s, ‖z‖ = 1 → c * z ∈ Complex.slitPlane) (i : Fin n) (t : ℝ) {w : ℂ}
    (hw : w ≠ 0) (hw1 : ‖w‖ ≤ 1) : pageForm π T H j lam φ c s (T i (t, w))
      ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, w) ((1 : ℝ), (0 : ℂ))] =
      pageWeight π T (T i (t, w)) * s (π (T i (t, w))) * tubeValue π T H j lam φ i t ‖w‖ := by
  rw [pageForm, ContinuousAlternatingMap.smul_apply, Manifold.pullback_apply, smul_eq_mul]
  by_cases h0 : s (π (T i (t, w))) = 0
  · rw [h0, mul_zero, zero_mul, zero_mul]
  · rw [← h.apply_pageCoord_tube hc i t hw hw1 (hsc _ (subset_tsupport _ h0)
      (h.isOpenBook.1 _ (apply_notMem_binding T i t hw)).2.1)]
    exact congrArg _ (congrArg _ (funext fun k => by fin_cases k; rfl))

/-- The form vanishes on the direction in which a tube rotates. -/
theorem pageForm_rotate (h : IsBookPage o π T H j B lam φ) (hc : ‖c‖ = 1)
    (hsc : ∀ z ∈ tsupport s, ‖z‖ = 1 → c * z ∈ Complex.slitPlane) (i : Fin n) (t : ℝ) {w : ℂ}
    (hw : w ≠ 0) (hw1 : ‖w‖ ≤ 1) : pageForm π T H j lam φ c s (T i (t, w))
      ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, w) ((0 : ℝ), Complex.I * w)] = 0 := by
  rw [pageForm, ContinuousAlternatingMap.smul_apply, Manifold.pullback_apply, smul_eq_mul]
  by_cases h0 : s (π (T i (t, w))) = 0
  · rw [h0, mul_zero, zero_mul]
  · have hs := hsc _ (subset_tsupport _ h0)
      (h.isOpenBook.1 _ (apply_notMem_binding T i t hw)).2.1
    have key : ∀ w', w' = Complex.exp ((0 : ℝ) * Complex.I) * w → w' ≠ 0 →
        c * π (T i (t, w')) ∈ Complex.slitPlane → mfderiv (𝓡 3) (𝓡 2) (pageCoord π H j φ c)
          (T i (t, w')) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, w') ((0 : ℝ), Complex.I * w')) =
            (0 : EuclideanSpace ℝ (Fin 2)) := by
      rintro _ rfl hw' hs'
      have h1 := (HasMFDerivAt.comp (0 : ℝ) ((h.contMDiffAt_pageCoord hc
        (apply_notMem_binding T i t hw') hs').mdifferentiableAt (by simp)).hasMFDerivAt
          (HasMFDerivAt.comp (0 : ℝ) ((T.contMDiff_self i).mdifferentiableAt (by simp)).hasMFDerivAt
            ((hasDerivAt_const (0 : ℝ) t).prodMk
              (hasDerivAt_rotate w 0)).hasFDerivAt.hasMFDerivAt)).mfderiv
      have h2 : (pageCoord π H j φ c ∘ T i ∘ fun u : ℝ => (t, Complex.exp (u * Complex.I) * w)) =
          fun _ => pageCoord π H j φ c (T i (t, w)) := funext fun u =>
        h.pageCoord_tube_eq hc hc i t (mul_ne_zero (Complex.exp_ne_zero _) hw)
          (by simpa [Complex.norm_exp_ofReal_mul_I] using hw1)
          (by simp [Complex.norm_exp_ofReal_mul_I])
      rw [h2, mfderiv_const] at h1
      refine Eq.trans ?_ (congrArg (fun A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => A 1) h1).symm
      exact congrArg (fun v => mfderiv (𝓡 3) (𝓡 2) (pageCoord π H j φ c) _
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) _ v)) (one_smul ℝ _).symm
    have h1 := key w (by simp) hw hs
    refine mul_eq_zero_of_right _ ((lam _).map_coord_zero 0 ?_)
    exact h1

end IsBookPage

end ContactClass
