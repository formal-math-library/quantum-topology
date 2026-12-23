/-
Tubes about the oval of a birth of indices one and two.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Birth.FourModel
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.LinearZeros
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.OvalModel
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.Crossing

/-!
# Tubes about the oval

In the coordinates `(w, p₁, y)` which are linear at the new point of index two, the zero level of
the new cut over a small `y` is the oval of the radius `ovalRadius`.  A positive scaling of the
normal coordinate which grows along the rays turns this parametrisation into a tube in the level.

## Main definitions

* `HandleCalculus.Cerf.ovalPoint`: the point of the oval over an angle and a normal coordinate.
* `HandleCalculus.IsBirth.ovalChart`: the coordinates `(w, p₁, y)`.
* `HandleCalculus.IsBirth.radialTube`: the tube of a scaling.

## Main results

* `HandleCalculus.IsBirth.ovalPoint_spec`: where the oval lies in the chart of the birth.
* `HandleCalculus.IsBirth.isTubeSystem_ovalFiber`: tubes over the oval.
* `HandleCalculus.IsBirth.isTubeSystem_radialTube`: the tube of a good scaling.
-/

noncomputable section

open Set Filter Function Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

open HandleCalculus.BirthModel

/-- The point of the oval over the angle and the normal coordinate. -/
def ovalPoint (p : ℝ × ℂ) : ℂ × ℂ :=
  (ovalRadius p.1 (‖p.2‖ ^ 2) • (Circle.exp p.1 : ℂ), p.2)

/-- The coordinates of the birth of a point given in the linearising ones. -/
def ovalModel (q : ℂ × ℂ) : Space 3 := axisMapInv (-1) (boxCoords q)

/-- A small normal coordinate is in the range of the radius. -/
theorem norm_sq_mem_Ioo {y : ℂ} (hy : ‖y‖ < 1 / 2) : ‖y‖ ^ 2 ∈ Ioo (-(1 / 20) : ℝ) (1 / 4) :=
  ⟨by linarith [sq_nonneg ‖y‖], by nlinarith [norm_nonneg y]⟩

/-- The oval has the period `2π`. -/
theorem ovalPoint_add_two_pi (s : ℝ) {y : ℂ} (hy : ‖y‖ < 1 / 2) :
    ovalPoint (s + 2 * Real.pi, y) = ovalPoint (s, y) := by
  simp [ovalPoint, ovalRadius_add_two_pi s (norm_sq_mem_Ioo hy), Circle.exp_add]

/-- The oval is smooth. -/
theorem contDiffAt_ovalPoint {p : ℝ × ℂ} (hp : ‖p.2‖ < 1 / 2) :
    ContDiffAt ℝ ∞ ovalPoint p := by
  have hr : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => ovalRadius q.1 (‖q.2‖ ^ 2)) p :=
    have hi : ContDiff ℝ ∞ fun q : ℝ × ℂ => (q.1, ‖q.2‖ ^ 2) :=
      contDiff_fst.prodMk ((contDiff_norm_sq ℝ).comp contDiff_snd)
    have ho : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => ovalRadius q.1 q.2) (p.1, ‖p.2‖ ^ 2) :=
      contDiffAt_ovalRadius (norm_sq_mem_Ioo hp)
    ContDiffAt.comp (g := fun q : ℝ × ℝ => ovalRadius q.1 q.2)
      (f := fun q : ℝ × ℂ => (q.1, ‖q.2‖ ^ 2)) p ho hi.contDiffAt
  have he : ContDiff ℝ ∞ fun q : ℝ × ℂ => (Circle.exp q.1 : ℂ) := by
    simp only [Circle.coe_exp]
    exact ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const).cexp
  exact (hr.smul he.contDiffAt).prodMk contDiffAt_snd

/-- The oval is immersed. -/
theorem injective_fderiv_ovalPoint {p : ℝ × ℂ} (hp : ‖p.2‖ < 1 / 2) :
    Injective (fderiv ℝ ovalPoint p) := by
  set K : ℂ × ℂ → ℝ × ℂ := fun q => ((q.1 * (Circle.exp (-p.1) : ℂ)).im / ‖q.1‖, q.2)
  obtain ⟨⟨h1, -, -⟩, -⟩ := ovalRadius_spec p.1 (norm_sq_mem_Ioo hp)
  have hne : (ovalPoint p).1 ≠ 0 := smul_ne_zero (by linarith) (Circle.coe_ne_zero _)
  have hK : DifferentiableAt ℝ K (ovalPoint p) := by
    refine ContDiffAt.differentiableAt (n := (∞ : WithTop ℕ∞)) ?_ (by simp)
    exact ((Complex.imCLM.contDiff.contDiffAt.comp _ (contDiffAt_fst.mul contDiffAt_const)).div
      (contDiffAt_fst.norm ℝ hne) (norm_ne_zero_iff.2 hne)).prodMk contDiffAt_snd
  have heq : (fun q : ℝ × ℂ => (Real.sin (q.1 - p.1), q.2)) =ᶠ[𝓝 p] K ∘ ovalPoint := by
    filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds hp] with q hq
    obtain ⟨⟨h1, -, -⟩, -⟩ := ovalRadius_spec q.1 (norm_sq_mem_Ioo hq)
    have h0 : 0 < ovalRadius q.1 (‖q.2‖ ^ 2) := by linarith
    refine Prod.ext ?_ rfl
    simp only [K, ovalPoint, comp_apply, norm_smul, Circle.norm_coe, mul_one,
      Real.norm_of_nonneg h0.le, smul_mul_assoc, ← Circle.coe_mul, ← Circle.exp_add,
      ← sub_eq_add_neg]
    rw [Complex.smul_im, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, smul_eq_mul,
      mul_div_cancel_left₀ _ h0.ne']
  have hd : HasFDerivAt (fun q : ℝ × ℂ => (Real.sin (q.1 - p.1), q.2))
      (ContinuousLinearMap.id ℝ (ℝ × ℂ)) p := by
    have h1 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).sub_const p.1).sin
    have h2 := h1.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
    simpa [ContinuousLinearMap.fst_prod_snd] using h2
  have h3 := ((hK.hasFDerivAt.comp p
    ((contDiffAt_ovalPoint hp).differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq
      heq).unique hd
  intro u v huv
  have h4 : ∀ x, fderiv ℝ K (ovalPoint p) (fderiv ℝ ovalPoint p x) = x :=
    fun x => DFunLike.congr_fun h3 x
  exact ((h4 u).symm.trans (congrArg (fderiv ℝ K (ovalPoint p)) huv)).trans (h4 v)

/-- The coordinates of a pair of complex numbers. -/
theorem boxCoords_apply (q : ℂ × ℂ) :
    boxCoords q = !₂[q.1.re, q.1.im, q.2.re, q.2.im] := rfl

/-- The coordinates of a point given in the linearising ones. -/
theorem ovalModel_apply (q : ℂ × ℂ) :
    ovalModel q 0 = -1 * (1 + q.1.re) / (1 - q.1.re) ∧ ovalModel q 1 = q.1.im ∧
      ovalModel q 2 = q.2.re ∧ ovalModel q 3 = q.2.im :=
  ⟨by simp [ovalModel, boxCoords_apply],
    (axisMapInv_apply_succ _ _ 0).trans (by simp [boxCoords_apply]),
    (axisMapInv_apply_succ _ _ 1).trans (by simp [boxCoords_apply]),
    (axisMapInv_apply_succ _ _ 2).trans (by simp [boxCoords_apply])⟩

/-- The squared norm of the coordinates of the birth. -/
theorem norm_sq_ovalModel (q : ℂ × ℂ) :
    ‖ovalModel q‖ ^ 2 =
      (-1 * (1 + q.1.re) / (1 - q.1.re)) ^ 2 + q.1.im ^ 2 + ‖q.2‖ ^ 2 := by
  obtain ⟨h0, h1, h2, h3⟩ := ovalModel_apply q
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, h0, h1, h2, h3, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  simp only [Real.norm_eq_abs, sq_abs]
  ring

/-- The height with the pair in the linearising coordinates. -/
theorem height_ovalModel {q : ℂ × ℂ} (hq : ‖ovalModel q‖ ^ 2 ≤ 1024) :
    height (morseSign 1) 0 (ovalModel q) = ovalCubic q.1.re - q.1.im ^ 2 + ‖q.2‖ ^ 2 := by
  obtain ⟨h0, h1, h2, h3⟩ := ovalModel_apply q
  rw [height, coeff, cutoff_eq_one hq, transForm, Fin.sum_univ_three]
  rw [show (0 : Fin 3).succ = (1 : Fin 4) from rfl, show (1 : Fin 3).succ = (2 : Fin 4) from rfl,
    show (2 : Fin 3).succ = (3 : Fin 4) from rfl, h0, h1, h2, h3, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  simp [morseSign, ovalCubic]
  ring

/-- In a large region the model point lies in the ball of radius `47`. -/
theorem norm_ovalModel_lt {q : ℂ × ℂ} (hw : q.1.re ≤ 3 / 4) (hu : ‖q.1‖ ≤ 6)
    (hz : ‖q.2‖ ≤ 2) : ‖ovalModel q‖ < 47 := by
  have h1 := Complex.abs_re_le_norm q.1
  have h2 := Complex.abs_im_le_norm q.1
  rw [abs_le] at h1 h2
  set w := q.1.re
  have hlo : -7 ≤ -1 * (1 + w) / (1 - w) := by rw [le_div_iff₀ (by linarith)]; linarith
  have hhi : -1 * (1 + w) / (1 - w) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have := norm_sq_ovalModel q
  nlinarith [norm_nonneg q.2, norm_nonneg (ovalModel q), sq_nonneg (q.1.im)]

/-- The oval lies in the ball of radius four where the first coordinate is less than one half. -/
theorem ovalModel_bounds {p : ℝ × ℂ} (hp : ‖p.2‖ ≤ 1 / 4) :
    (ovalPoint p).1.re < 1 ∧ ‖ovalModel (ovalPoint p)‖ < 4 ∧
      ovalModel (ovalPoint p) 0 < 1 / 2 ∧
      height (morseSign 1) 0 (ovalModel (ovalPoint p)) = 0 := by
  obtain ⟨⟨hρ1, hρ4, hρc⟩, heq⟩ := ovalRadius_spec p.1 (norm_sq_mem_Ioo (y := p.2) (by linarith))
  set ρ := ovalRadius p.1 (‖p.2‖ ^ 2)
  have hre : (ovalPoint p).1.re = ρ * Real.cos p.1 := by
    simp [ovalPoint, ρ, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.smul_re,
      -Complex.real_smul]
  have him : (ovalPoint p).1.im = ρ * Real.sin p.1 := by
    simp [ovalPoint, ρ, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Complex.smul_im,
      -Complex.real_smul]
  have hn := norm_sq_ovalModel (ovalPoint p)
  rw [ovalHeight, ovalCubic] at heq
  set q0 := -1 * (1 + ρ * Real.cos p.1) / (1 - ρ * Real.cos p.1) with hq0
  have hd : 0 < 1 - ρ * Real.cos p.1 := by linarith
  have hq1 : q0 < 1 := by rw [hq0, div_lt_one hd]; linarith
  have hp2 : ‖p.2‖ ^ 2 ≤ 1 / 16 := by nlinarith [norm_nonneg p.2]
  have hP : -1 / 16 ≤ q0 ^ 3 / 3 - q0 := by nlinarith [sq_nonneg (ρ * Real.sin p.1)]
  have hq2 : q0 < 1 / 2 := by
    by_contra! h
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hq1.le))
      (show (0 : ℝ) ≤ q0 + 1 by linarith)]
  have hq3 : -2 < q0 := by
    by_contra! h
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h))
      (show (0 : ℝ) ≤ -q0 by linarith),
      mul_nonneg (sub_nonneg.2 h) (show (0 : ℝ) ≤ -q0 by linarith)]
  have hP2 : q0 ^ 3 / 3 - q0 ≤ 2 / 3 := by
    nlinarith [mul_nonneg (sq_nonneg (q0 + 1)) (show (0 : ℝ) ≤ 2 - q0 by linarith)]
  have hsq : q0 ^ 2 < 4 := by nlinarith
  have hN : ‖ovalModel (ovalPoint p)‖ ^ 2 < 16 := by
    rw [hn, hre, him, show (ovalPoint p).2 = p.2 from rfl, ← hq0]
    nlinarith
  refine ⟨by rw [hre]; exact hρc, by nlinarith [norm_nonneg (ovalModel (ovalPoint p))], ?_, ?_⟩
  · rw [(ovalModel_apply _).1, hre, ← hq0]
    exact hq2
  · rw [height_ovalModel (by linarith), hre, him, show (ovalPoint p).2 = p.2 from rfl, ovalCubic,
      ← hq0]
    linarith

/-- The scaled cylinder is immersed. -/
theorem injective_fderiv_scale {η : ℝ × ℂ → ℝ} (hη : ContDiff ℝ ∞ η) (hpos : ∀ p, 0 < η p)
    (hray : ∀ s w, 0 < rayDeriv (fun v => η (s, v)) w) (p : ℝ × ℂ) :
    Injective (fderiv ℝ (fun p : ℝ × ℂ => (p.1, η p • p.2)) p) := by
  have hd := hη.differentiable (by simp)
  have hG : HasFDerivAt (fun p : ℝ × ℂ => η p • p.2)
      (fderiv ℝ (fun p : ℝ × ℂ => η p • p.2) p) p :=
    ((hd p).smul differentiableAt_snd).hasFDerivAt
  rw [(hasFDerivAt_fst.prodMk hG).fderiv, injective_iff_map_eq_zero]
  rintro ⟨a, v⟩ h
  obtain ⟨rfl, h2⟩ : a = 0 ∧ fderiv ℝ (fun p : ℝ × ℂ => η p • p.2) p (a, v) = 0 := by
    simpa [Prod.ext_iff] using h
  have hi := (injective_radial (η := fun w => η (p.1, w))
    (hη.comp (contDiff_const.prodMk contDiff_id)) (fun w => hpos _) (hray p.1)).2 p.2
  have hc := (HasFDerivAt.comp (g := fun p : ℝ × ℂ => η p • p.2) p.2 hG
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)).fderiv
  rw [comp_def] at hc
  rw [hc] at hi
  rw [show v = 0 from hi (by simpa [Prod.mk_zero_zero] using h2)]
  rfl

end HandleCalculus.Cerf

namespace HandleCalculus

open HandleCalculus.BirthModel Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {G G' : M → ℝ} {a c : ℝ}
  {ψ : OpenPartialHomeomorph M (Space 3)} {η : ℝ × ℂ → ℝ}

namespace IsBirth

variable (hb : IsBirth G G' 1 a c ψ)

/-- The coordinates which are linear at the new point of index two. -/
def ovalChart : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4)) :=
  hb.axisZeroChart (u := -1) (neg_ne_zero.2 one_ne_zero) 1

/-- The tube about the oval with a given scaling of the normal coordinate. -/
def radialTube (η : ℝ × ℂ → ℝ) (p : ℝ × ℂ) : M :=
  hb.ovalChart.symm (boxCoords (ovalPoint (p.1, η p • p.2)))

include hb

omit [IsManifold (𝓡 4) ∞ M] in
/-- A point given in the linearising coordinates, read in the chart of the birth. -/
theorem ovalChart_symm_spec {q : ℂ × ℂ} (hq : q.1.re < 1) (hn : ‖ovalModel q‖ < 47) :
    boxCoords q ∈ hb.ovalChart.target ∧ hb.ovalChart.symm (boxCoords q) ∈ ψ.source ∧
      ψ (hb.ovalChart.symm (boxCoords q)) = ovalModel q := by
  have ht : ovalModel q ∈ ψ.target :=
    hb.closedBall_subset (mem_closedBall_zero_iff.2 (by linarith))
  have hd : (0 : ℝ) < 1 - q.1.re := by linarith
  have h0 : ovalModel q 0 + -1 ≠ 0 := by
    rw [(ovalModel_apply q).1, div_add' _ _ _ hd.ne']
    exact div_ne_zero (by ring_nf; norm_num) hd.ne'
  set x := ψ.symm (ovalModel q)
  have hx : ψ x = ovalModel q := ψ.right_inv ht
  have hxs : x ∈ hb.ovalChart.source := (hb.mem_axisZeroChart_source _ 1 x).2
    ⟨ψ.map_target ht, by rwa [hx], by rwa [hx]⟩
  have hval : hb.ovalChart x = boxCoords q := by
    ext l
    rw [ovalChart, hb.axisZeroChart_apply, hx, Equiv.Perm.one_apply]
    have hq0 : boxCoords q 0 = q.1.re := by simp [boxCoords_apply]
    refine Fin.cases ?_ (fun i => ?_) l
    · rw [axisMap_apply_zero, (ovalModel_apply q).1, hq0]
      field_simp
      ring
    · rw [axisMap_apply_succ, ovalModel, axisMapInv_apply_succ]
  refine ⟨hval ▸ hb.ovalChart.map_source hxs, ?_⟩
  rw [← hval, hb.ovalChart.left_inv hxs]
  exact ⟨ψ.map_target ht, hx⟩

omit [IsManifold (𝓡 4) ∞ M] in
/-- Where the oval lies in the chart of the birth. -/
theorem ovalPoint_spec {p : ℝ × ℂ} (hp : ‖p.2‖ ≤ 1 / 4) :
    boxCoords (ovalPoint p) ∈ hb.ovalChart.target ∧
      hb.ovalChart.symm (boxCoords (ovalPoint p)) ∈ ψ.source ∧
      ψ (hb.ovalChart.symm (boxCoords (ovalPoint p))) = ovalModel (ovalPoint p) := by
  obtain ⟨h1, h2, -⟩ := ovalModel_bounds hp
  exact hb.ovalChart_symm_spec h1 (by linarith)

variable {Y : M → EuclideanSpace ℝ (Fin 4)}
  (hread : ∀ x ∈ ψ.source, ‖ψ x‖ ≤ 110 →
    differential (𝓡 4) (𝓡 4) ψ x (Y x) = flowField (morseSign 1) (ψ x))
include hread

/-- The coordinates are linear for a field reading as `flowField`. -/
theorem isLinearChart_ovalChart :
    IsLinearChart Y (ψ.symm (axisPoint 3 (-1))) 2 hb.ovalChart :=
  hb.isLinearChart_axis (u := -1) (σ := 1) (i := 2) (by norm_num)
    (fun l => cons_neg_one_morseSign 1 l) hread

/-- The tube over the oval of a family of embeddings of the plane in the disc of radius one
quarter. -/
theorem isTubeSystem_ovalFiber {h : M → ℝ} {b : ℝ}
    (hcut : ∀ x ∈ ψ.source, h x = b * height (morseSign 1) 0 (ψ x)) {V : ℝ × ℂ → ℂ}
    (hV : ContDiff ℝ ∞ V) (hper : ∀ s w, V (s + 2 * Real.pi, w) = V (s, w))
    (himm : ∀ p, Injective (fderiv ℝ (fun p : ℝ × ℂ => (p.1, V p)) p))
    (hinj : ∀ s, Injective fun w => V (s, w)) (hle : ∀ p, ‖V p‖ ≤ 1 / 4) :
    IsTubeSystem {x | h x = 0}
      fun _ : Fin 1 => fun p => hb.ovalChart.symm (boxCoords (ovalPoint (p.1, V p))) := by
  have he := (hb.isLinearChart_ovalChart hread).mem_atlas
  set S : ℝ × ℂ → ℝ × ℂ := fun p => (p.1, V p)
  set F : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) := fun p => boxCoords (ovalPoint (S p))
  have hlt : ∀ p, ‖(S p).2‖ < 1 / 2 := fun p => (hle p).trans_lt (by norm_num)
  have hS : ContDiff ℝ ∞ S := contDiff_fst.prodMk hV
  have hF : ContDiff ℝ ∞ F := contDiff_iff_contDiffAt.2 fun p =>
    boxCoords.contDiff.contDiffAt.comp p ((contDiffAt_ovalPoint (hlt p)).comp p hS.contDiffAt)
  have hFt : ∀ p, F p ∈ hb.ovalChart.target := fun p => (hb.ovalPoint_spec (p := S p) (hle p)).1
  refine ⟨fun _ => ?_, fun _ t w => ?_, fun _ p => ?_, fun i j s t w w' h => ?_, fun _ p => ?_⟩
  · have h' : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 4) ∞ (hb.ovalChart.symm ∘ F) := fun p =>
      (isLocalDiffeomorphAt_symm_of_mem_maximalAtlas he (hFt p)).contMDiffAt.comp p
        hF.contMDiff.contMDiffAt
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h'
    exact h'
  · simp only [hper]
    rw [ovalPoint_add_two_pi _ (hlt (t, w))]
  · have hl := isLocalDiffeomorphAt_symm_of_mem_maximalAtlas he (hFt p)
    have hinj : Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 4) (hb.ovalChart.symm ∘ F) p) := by
      rw [mfderiv_comp p (hl.mdifferentiableAt (by simp))
        (hF.contMDiff.mdifferentiable (by simp) p)]
      refine (hl.mfderivToContinuousLinearEquiv (by simp)).injective.comp ?_
      have hd : HasFDerivAt F ((boxCoords : ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)).comp
          ((fderiv ℝ ovalPoint (S p)).comp (fderiv ℝ S p))) p :=
        boxCoords.hasFDerivAt.comp p
          (((contDiffAt_ovalPoint (hlt p)).differentiableAt (by simp)).hasFDerivAt.comp p
            (hS.differentiable (by simp) p).hasFDerivAt)
      rw [mfderiv_eq_fderiv, hd.fderiv]
      exact boxCoords.injective.comp ((injective_fderiv_ovalPoint (hlt p)).comp (himm p))
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hinj
    exact hinj
  · have he' := boxCoords.injective
      (hb.ovalChart.symm.injOn (hFt (s, w)) (hFt (t, w')) h)
    obtain ⟨h1, h2 : V (s, w) = V (t, w')⟩ := Prod.ext_iff.1 he'
    have hr : ∀ p, 0 < ovalRadius (S p).1 (‖(S p).2‖ ^ 2) := fun p => by
      linarith [(ovalRadius_spec (S p).1 (norm_sq_mem_Ioo (hlt p))).1.1]
    have hn := congrArg norm h1
    simp only [ovalPoint, norm_smul, Circle.norm_coe, mul_one] at hn
    rw [Real.norm_of_nonneg (hr (s, w)).le, Real.norm_of_nonneg (hr (t, w')).le] at hn
    simp only [ovalPoint] at h1
    rw [← hn] at h1
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1
      (Subtype.ext (smul_right_injective ℂ (hr (s, w)).ne' h1))
    have hst : s = t + k * (2 * Real.pi) := by linarith
    have hVs : V (s, w) = V (t, w) := by
      rw [hst]
      exact (Function.Periodic.int_mul (f := fun t => V (t, w)) (fun t => hper t w) k) t
    rw [hVs] at h2
    exact ⟨Subsingleton.elim i j, hinj t h2, k, by linarith⟩
  · obtain ⟨-, hs, hψ⟩ := hb.ovalPoint_spec (p := S p) (hle p)
    show h (hb.ovalChart.symm (F p)) = 0
    rw [hcut _ hs, hψ, (ovalModel_bounds (p := S p) (hle p)).2.2.2, mul_zero]

/-- The tube of a positive scaling which grows along the rays and keeps the plane in the disc of
radius one quarter. -/
theorem isTubeSystem_radialTube {h : M → ℝ} {b : ℝ}
    (hcut : ∀ x ∈ ψ.source, h x = b * height (morseSign 1) 0 (ψ x)) (hη : ContDiff ℝ ∞ η)
    (hpos : ∀ p, 0 < η p) (hper : ∀ s w, η (s + 2 * Real.pi, w) = η (s, w))
    (hray : ∀ s w, 0 < rayDeriv (fun v => η (s, v)) w)
    (hle : ∀ p, ‖η p • p.2‖ ≤ 1 / 4) :
    IsTubeSystem {x | h x = 0} fun _ : Fin 1 => hb.radialTube η :=
  hb.isTubeSystem_ovalFiber hread hcut (V := fun p => η p • p.2) (hη.smul contDiff_snd)
    (fun s w => by simp [hper]) (injective_fderiv_scale hη hpos hray)
    (fun s => (injective_radial (η := fun v => η (s, v))
      (hη.comp (contDiff_const.prodMk contDiff_id)) (fun v => hpos _) (hray s)).1) hle

end IsBirth

end HandleCalculus

end
