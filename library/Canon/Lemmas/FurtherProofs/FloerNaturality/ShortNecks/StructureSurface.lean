/-
The Riemann surface of an almost complex structure of an oriented surface.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.MarkedSurface
import Canon.Lemmas.HeegaardFloer.PathCoefficients

/-!
# The marked surface of a complex structure

A smooth almost complex structure of a surface that is compatible with the orientation has
isothermal coordinates near every point.  Such coordinates are the charts of a Riemann surface.

## Main definitions

* `FurtherProofs.FloerNaturality.IsStructureChart`: coordinates that turn a structure into `i`.

## Main results

* `FurtherProofs.FloerNaturality.exists_isStructureChart`: they exist.
* `FurtherProofs.FloerNaturality.exists_markedSurface_of_structure`: the marked surface.
-/

open Set Function Filter FloerAnalysis FloerAnalysis.Beltrami HeegaardFloer
open FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- A real-linear map that carries a structure to `i` on one vector does so on all vectors. -/
theorem map_structure_eq {L A : ℂ →L[ℝ] ℂ} (hA : ∀ v, A (A v) = -v) {v : ℂ}
    (hv : 0 < (conj v * A v).im) (h : L (A v) = Complex.I * L v) (u : ℂ) :
    L (A u) = Complex.I * L u := by
  obtain ⟨a, b, rfl⟩ : ∃ a b : ℝ, u = a • v + b • A v := by
    generalize A v = w at hv
    refine ⟨(conj u * w).im / (conj v * w).im, (conj v * u).im / (conj v * w).im,
      Complex.ext ?_ ?_⟩ <;>
    · simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hv.ne']
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
  simp only [map_add, map_smul, hA, h, map_neg]
  simp only [Complex.real_smul]
  linear_combination -b * L v * Complex.I_mul_I

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {P : EndomorphismField 𝓘(ℝ, ℂ) S}

/-- A smooth coordinate of positive determinant that turns the structure `P` into `i`. -/
structure IsStructureChart (P : EndomorphismField 𝓘(ℝ, ℂ) S) (e : OpenPartialHomeomorph S ℂ) :
    Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e e.source
  contMDiffOn_symm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e.symm e.target
  det_pos : ∀ x ∈ e.source, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det
  map_eq : ∀ x ∈ e.source, ∀ u : ℂ, (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x (P x u)) =
    Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x u)

/-- **Isothermal coordinates** of a smooth structure near a point. -/
theorem exists_isStructureChart (hP : IsAlmostComplexPath 𝓘(ℝ, ℂ) fun _ => P)
    (hpos : ∀ (x : S) (u : ℂ), u ≠ 0 → 0 < (conj u * (show ℂ from P x u)).im) (x₀ : S) :
    ∃ e : OpenPartialHomeomorph S ℂ, x₀ ∈ e.source ∧ IsStructureChart P e := by
  set φ := chartAt ℂ x₀
  set α : ℝ × ℂ → ℂ := fun q => PathCoefficients.coefficients (fun _ => P) x₀ (0, q.2) 1 with hα
  have hαs : ContDiffOn ℝ ∞ α (univ ×ˢ φ.target) := by
    have h1 := (PathCoefficients.contDiffOn_coefficients (J := fun _ => P) hP.2 x₀).clm_apply
      (contDiffOn_const (c := (1 : ℂ)))
    refine h1.comp (contDiff_const.prodMk contDiff_snd).contDiffOn fun q hq =>
      ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
    simpa using hq.2
  have hval : ∀ x ∈ φ.source, ∃ c : ℂ, c ≠ 0 ∧
      (∀ v : ℂ, (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ x v) = c * v) ∧
        ∀ t, α (t, φ x) = c * (show ℂ from P x (c⁻¹ : ℂ)) := fun x hx => by
    obtain ⟨hmd, c, hc0, hc⟩ := mfderiv_chartAt_apply (p₀ := x₀) hx
    refine ⟨c, hc0, hc, fun t => ?_⟩
    obtain ⟨hs, c', -, hc'⟩ := MarkedSurface.exists_mfderiv_chart_symm x₀ (φ.map_source hx)
    have hcc : c * c' = 1 := by
      have hev : (φ ∘ φ.symm : ℂ → ℂ) =ᶠ[𝓝 (φ x)] id := by
        filter_upwards [φ.open_target.mem_nhds (φ.map_source hx)] with w hw using φ.right_inv hw
      have h1 := mfderiv_comp (φ x) (g := φ) (by rwa [φ.left_inv hx]) hs
      rw [hev.mfderiv_eq, mfderiv_id, φ.left_inv hx] at h1
      have h2 : (1 : ℂ) = c * (c' * 1) := (ContinuousLinearMap.ext_iff.1 h1 (1 : ℂ)).trans
        ((hc _).trans (congrArg (c * ·) (hc' 1)))
      rw [h2, mul_one]
    rw [eq_inv_of_mul_eq_one_right hcc] at hc'
    show (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (φ.symm (φ x)) (P (φ.symm (φ x))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm (φ x) (1 : ℂ)))) = _
    rw [φ.left_inv hx]
    exact (hc _).trans (congrArg (fun v : ℂ => c * (show ℂ from P x v))
      ((hc' 1).trans (mul_one _)))
  -- the coefficient
  have him : ∀ x ∈ φ.source, ∀ t, 0 < (α (t, φ x)).im := fun x hx t => by
    obtain ⟨c, hc0, -, hc⟩ := hval x hx
    have h1 := hpos x c⁻¹ (inv_ne_zero hc0)
    have h2 : α (t, φ x) = Complex.normSq c * (conj c⁻¹ * (show ℂ from P x (c⁻¹ : ℂ))) := by
      rw [hc t, Complex.normSq_eq_conj_mul_self, map_inv₀]
      have : conj c ≠ 0 := by simpa using hc0
      field_simp
    rw [h2, Complex.im_ofReal_mul]
    exact mul_pos (Complex.normSq_pos.2 hc0) h1
  have hlt : ∀ a : ℂ, 0 < a.im → conj a - Complex.I ≠ 0 ∧
      ‖(Complex.I - a) / (conj a - Complex.I)‖ < 1 := fun a ha => by
    have h1 : Complex.normSq (Complex.I - a) < Complex.normSq (conj a - Complex.I) := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im,
        Complex.conj_re, Complex.conj_im]
      nlinarith
    have h2 := (Complex.normSq_nonneg _).trans_lt h1
    refine ⟨Complex.normSq_pos.1 h2, ?_⟩
    rw [← sq_lt_one_iff₀ (norm_nonneg _), ← Complex.normSq_eq_norm_sq, map_div₀, div_lt_one h2]
    exact h1
  set μ : ℝ × ℂ → ℂ := fun q => (Complex.I - α q) / (conj (α q) - Complex.I) with hμ
  have him' : ∀ q ∈ univ ×ˢ φ.target, 0 < (α q).im := fun q hq => by
    have h := him _ (φ.map_target hq.2) q.1
    rwa [φ.right_inv hq.2] at h
  have hμs : ContDiffOn ℝ ∞ μ (univ ×ˢ φ.target) := by
    simp only [hμ, div_eq_mul_inv]
    exact (contDiffOn_const.sub hαs).mul (((Complex.conjCLE.contDiff.comp_contDiffOn hαs).sub
      contDiffOn_const).inv fun q hq => (hlt _ (him' q hq)).1)
  have hx₀ : x₀ ∈ φ.source := mem_chart_source ℂ x₀
  obtain ⟨e, he₀, hesub, hes, -, he⟩ := exists_isothermal (isOpen_univ.prod φ.open_target) hμs
    (show ((0 : ℝ), φ x₀) ∈ univ ×ˢ φ.target from ⟨trivial, φ.map_source hx₀⟩)
    (hlt _ (him x₀ hx₀ 0)).2
  set F : ℂ → ℂ := fun z => (e (0, z)).2 with hF
  set O : Set ℂ := {z | ((0 : ℝ), z) ∈ e.source} with hO
  have hOo : IsOpen O := e.open_source.preimage (Continuous.prodMk_right 0)
  have hFs : ContDiffOn ℝ ∞ F O := contDiff_snd.comp_contDiffOn
    (hes.comp (contDiff_prodMk_right (0 : ℝ)).contDiffOn fun z hz => hz)
  set N : Set S := φ.source ∩ φ ⁻¹' O with hN
  have hNo : IsOpen N := φ.isOpen_inter_preimage hOo
  have hfs : ∀ x ∈ N, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (F ∘ φ) x := fun x hx =>
    ((hFs.contDiffAt (hOo.mem_nhds hx.2)).contMDiffAt).comp x
      ((contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (n := ∞)).contMDiffAt (φ.open_source.mem_nhds hx.1))
  have hfd : ∀ x ∈ N, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (F ∘ φ) x : ℂ →L[ℝ] ℂ).det ∧ ∀ u : ℂ,
      (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (F ∘ φ) x (P x u)) =
        Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (F ∘ φ) x u) := fun x hx => by
    obtain ⟨c, hc0, hc, hcα⟩ := hval x hx.1
    obtain ⟨-, hμ1, hz, hb⟩ := he _ hx.2
    set a := dzAt (fun q => (e q).2) (0, φ x)
    have hd : HasFDerivAt F ((fderiv ℝ (fun q => (e q).2) (0, φ x)).comp
        (ContinuousLinearMap.inr ℝ ℝ ℂ)) (φ x) :=
      ((hes.differentiableOn (by simp)).differentiableAt
        (e.open_source.mem_nhds hx.2)).snd.hasFDerivAt.comp (φ x) (hasFDerivAt_prodMk_right 0 (φ x))
    set L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (F ∘ φ) x with hL
    have hLv : ∀ v, L v = a * (c * v + μ (0, φ x) * conj (c * v)) := fun v => by
      have h1 := mfderiv_comp x hd.differentiableAt.mdifferentiableAt (mfderiv_chartAt_apply hx.1).1
      rw [hL, h1, mfderiv_eq_fderiv, hd.fderiv]
      refine (congrArg (fun w : ℂ => fderiv ℝ (fun q => (e q).2) (0, φ x) (0, w)) (hc v)).trans ?_
      rw [fderiv_zero_apply, hb]
      ring
    obtain ⟨h1, h2⟩ := dz_dbar_of_eq (L := L) (a := a * c) (b := a * μ (0, φ x) * conj c)
      fun ζ => by
        rw [hLv, map_mul]
        ring
    refine ⟨lt_of_lt_of_eq ?_ (det_eq L).symm, fun u => map_structure_eq (L := L) (A := P x)
      (v := (c⁻¹ : ℂ)) (fun v => hP.1 0 ⟨le_rfl, zero_le_one⟩ x v)
      (hpos x _ (inv_ne_zero hc0)) ?_ u⟩
    · rw [h1, h2, norm_mul, norm_mul, norm_mul, Complex.norm_conj]
      have h3 : 0 < ‖a‖ * ‖c‖ := mul_pos (norm_pos_iff.2 hz) (norm_pos_iff.2 hc0)
      nlinarith [mul_pos h3 h3, norm_nonneg (μ (0, φ x)), mul_pos (mul_pos h3 h3)
        (show 0 < 1 - ‖μ (0, φ x)‖ ^ 2 by nlinarith [norm_nonneg (μ (0, φ x))])]
    · have h3 := (hlt _ (him x hx.1 0)).1
      refine (hLv _).trans (Eq.trans ?_ (congrArg (Complex.I * ·) (hLv _)).symm)
      rw [mul_inv_cancel₀ hc0, map_one, mul_one]
      refine (congrArg (fun w : ℂ => a * (w + μ (0, φ x) * conj w)) (hcα 0).symm).trans ?_
      simp only [hμ]
      field_simp
      ring
  set L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (F ∘ φ) x₀
  have hL : Bijective L := (LinearMap.equivOfDetNeZero (L : ℂ →ₗ[ℝ] ℂ)
    (hfd x₀ ⟨hx₀, he₀⟩).1.ne').bijective
  obtain ⟨Φ, h1, h2⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (I := 𝓘(ℝ, ℂ))
    (J := 𝓘(ℝ, ℂ)) (n := ∞) (f := F ∘ φ) (by simp) BoundarylessManifold.isInteriorPoint
    (eventually_of_mem (hNo.mem_nhds ⟨hx₀, he₀⟩) hfs) hL
  have hev : ∀ x ∈ Φ.source, Φ =ᶠ[𝓝 x] F ∘ φ := fun x hx =>
    (h2.eventuallyEq_of_mem (Φ.open_source.mem_nhds hx)).symm
  have hder : ∀ x ∈ Φ.source, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ x : ℂ →L[ℝ] ℂ) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (F ∘ φ) x := fun x hx => (hev x hx).mfderiv_eq
  refine ⟨Φ.toOpenPartialHomeomorph.restrOpen N hNo, ⟨h1, hx₀, he₀⟩,
    Φ.contMDiffOn_toFun.mono fun x hx => hx.1, Φ.contMDiffOn_invFun.mono fun z hz => hz.1,
    fun x hx => (hfd x hx.2).1.trans_eq (congrArg ContinuousLinearMap.det (hder x hx.1)).symm,
    fun x hx u => ?_⟩
  exact (DFunLike.congr_fun (hder x hx.1) _).trans (((hfd x hx.2).2 u).trans
    (congrArg (Complex.I * ·) (DFunLike.congr_fun (hder x hx.1) u).symm))

/-- **A complex structure with coordinates** near every point is that of a marked surface. -/
theorem exists_markedSurface_of_structure
    (hP : ∀ x₀ : S, ∃ e : OpenPartialHomeomorph S ℂ, x₀ ∈ e.source ∧ IsStructureChart P e) :
    ∃ X : MarkedSurface S, ∀ (x : S) (u : ℂ),
      (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X.map x (P x u)) =
        Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X.map x u) := by
  obtain ⟨T, _, ⟨h⟩⟩ : ∃ (T : Type) (_ : TopologicalSpace T), Nonempty (S ≃ₜ T) :=
    ⟨S, inferInstance, ⟨Homeomorph.refl S⟩⟩
  have : T2Space T := h.t2Space
  choose e hmem he using hP
  have htrans : ∀ a b : S, ∀ z ∈ ((e a).symm ≫ₕ e b).source,
      DifferentiableAt ℂ (e b ∘ (e a).symm) z := fun a b z hz => by
    set x := (e a).symm z
    have hxa : x ∈ (e a).source := (e a).map_target hz.1
    have hxb : x ∈ (e b).source := hz.2
    have hzx : e a x = z := (e a).right_inv hz.1
    have hm : ∀ a, ∀ x ∈ (e a).source, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e a) x := fun a x hx =>
      ((he a).contMDiffOn.contMDiffAt ((e a).open_source.mem_nhds hx)).mdifferentiableAt (by simp)
    have ha := hm a x hxa
    have hT : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e b ∘ (e a).symm) z := (hm b x hxb).comp z
      (((he a).contMDiffOn_symm.contMDiffAt ((e a).open_target.mem_nhds hz.1)).mdifferentiableAt
        (by simp))
    refine differentiableAt_complex_of_dbarMap hT.differentiableAt ?_
    set A : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e a) x
    have hA : Bijective A :=
      (LinearMap.equivOfDetNeZero (A : ℂ →ₗ[ℝ] ℂ) ((he a).det_pos x hxa).ne').bijective
    have hev : e b =ᶠ[𝓝 x] (e b ∘ (e a).symm) ∘ e a := by
      filter_upwards [(e a).open_source.mem_nhds hxa] with y hy
      exact congrArg (e b) ((e a).left_inv hy).symm
    have h1 : ∀ u : ℂ, (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e b) x u) =
        fderiv ℝ (e b ∘ (e a).symm) z (A u) := fun u => by
      rw [hev.mfderiv_eq, mfderiv_comp x (by rwa [hzx]) ha, hzx, mfderiv_eq_fderiv]
      rfl
    obtain ⟨u, hu⟩ := hA.2 1
    have hAI : A (P x u) = Complex.I :=
      ((he a).map_eq x hxa u).trans ((congrArg (Complex.I * ·) hu).trans (mul_one _))
    have h2 : fderiv ℝ (e b ∘ (e a).symm) z (A (P x u)) =
        Complex.I * fderiv ℝ (e b ∘ (e a).symm) z (A u) :=
      (h1 (P x u)).symm.trans (((he b).map_eq x hxb u).trans (congrArg (Complex.I * ·) (h1 u)))
    rw [hAI, hu] at h2
    rw [dbarMap, h2, ← mul_assoc, Complex.I_mul_I]
    ring
  let c : T → OpenPartialHomeomorph T ℂ := fun y => h.symm.toOpenPartialHomeomorph ≫ₕ e (h.symm y)
  let _ : ChartedSpace ℂ T := ⟨range c, c, fun y => ⟨trivial, hmem _⟩, mem_range_self⟩
  have : RiemannSurface T :=
    { toIsManifold := by
        refine isManifold_of_contDiffOn _ _ T ?_
        rintro _ _ ⟨y, rfl⟩ ⟨y', rfl⟩
        have hd' : DifferentiableOn ℂ (c y' ∘ (c y).symm) ((c y).symm ≫ₕ c y').source :=
          fun z hz => by
            have hz' : (e (h.symm y)).symm z ∈ (e (h.symm y')).source := by
              have h1 : h.symm (h ((e (h.symm y)).symm z)) ∈ (e (h.symm y')).source := hz.2.2
              rwa [h.symm_apply_apply] at h1
            exact ((htrans _ _ z ⟨hz.1.1, hz'⟩).congr_of_eventuallyEq (.of_forall fun w =>
              congrArg (e (h.symm y')) (h.symm_apply_apply _))).differentiableWithinAt
        simpa using (hd'.analyticOnNhd ((c y).symm ≫ₕ c y').open_source).contDiffOn
          (n := ω) ((c y).symm ≫ₕ c y').open_source.uniqueDiffOn
      toT2Space := inferInstance }
  have hs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ h := fun x => by
    obtain ⟨y, rfl⟩ := h.symm.surjective x
    have h1 := (contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (n := ∞) (x := y)).contMDiffAt
      ((chartAt ℂ y).open_target.mem_nhds ((chartAt ℂ y).map_source (mem_chart_source ℂ y)))
    refine (h1.comp (h.symm y) ((he (h.symm y)).contMDiffOn.contMDiffAt
      ((e (h.symm y)).open_source.mem_nhds (hmem _)))).congr_of_eventuallyEq ?_
    filter_upwards [(e (h.symm y)).open_source.mem_nhds (hmem _)] with x hx
    exact congrArg h ((e (h.symm y)).left_inv hx).symm
  have hs' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ h.symm := fun y => by
    have h1 := (contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (n := ∞) (x := y)).contMDiffAt
      ((chartAt ℂ y).open_source.mem_nhds (mem_chart_source ℂ y))
    refine (((he (h.symm y)).contMDiffOn_symm.contMDiffAt ((e (h.symm y)).open_target.mem_nhds
      ((e (h.symm y)).map_source (hmem _)))).comp y h1).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt ℂ y).open_source.mem_nhds (mem_chart_source ℂ y)] with y' hy'
    exact ((e (h.symm y)).left_inv hy'.2).symm
  have key : ∀ x : S, ∃ (a : S) (k : ℂ), x ∈ (e a).source ∧ k ≠ 0 ∧ ∀ u : ℂ,
      (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h x u) =
        k * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e a) x u) := fun x => by
    obtain ⟨y, rfl⟩ := h.symm.surjective x
    have hy : h (h.symm y) ∈ (chartAt ℂ y).source := by
      rw [h.apply_symm_apply]
      exact mem_chart_source ℂ y
    obtain ⟨hm, k, hk, hk'⟩ := mfderiv_chartAt_apply hy
    refine ⟨h.symm y, k⁻¹, hmem _, inv_ne_zero hk, fun u => ?_⟩
    have hev : chartAt ℂ y ∘ h =ᶠ[𝓝 (h.symm y)] e (h.symm y) :=
      .of_forall fun x => congrArg (e (h.symm y)) (h.symm_apply_apply x)
    have h1 := mfderiv_comp (h.symm y) hm ((hs _).mdifferentiableAt (by simp))
    rw [hev.mfderiv_eq] at h1
    rw [eq_inv_mul_iff_mul_eq₀ hk]
    exact ((ContinuousLinearMap.ext_iff.1 h1 u).trans (hk' _)).symm
  refine ⟨⟨T, ⟨h.toEquiv, hs, hs'⟩, fun x _ => ?_⟩, fun x u => ?_⟩
  · obtain ⟨a, k, hx, hk, hk'⟩ := key x
    set L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h x
    set A : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e a) x
    obtain ⟨h1, h2⟩ := dz_dbar_of_comp_left (L := L) (M := A) hk'
    have h3 : 0 < A.det := (he a).det_pos x hx
    refine lt_of_lt_of_eq ?_ (det_eq L).symm
    rw [h1, h2, norm_mul, norm_mul, mul_pow, mul_pow, ← mul_sub, ← det_eq]
    exact mul_pos (pow_pos (norm_pos_iff.2 hk) 2) h3
  · obtain ⟨a, k, hx, hk, hk'⟩ := key x
    refine (hk' _).trans (Eq.trans ?_ (congrArg (Complex.I * ·) (hk' u)).symm)
    refine (congrArg (k * ·) ((he a).map_eq x hx u)).trans ?_
    ring

end FurtherProofs.FloerNaturality

end
