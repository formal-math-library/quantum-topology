/-
The model at two crossings of opposite signs.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Whitney.Arc
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Whitney.Basic
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Whitney.Signs
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The model at two crossings of opposite signs

An arc on each sphere joins the two crossings.  Along each the sphere has its coordinates; at the
crossings those of the other sphere give germs which fix the first plane, and as the signs are
opposite they extend along the arc.  The two halves agree about the crossings and so make a model
of the Whitney circle.

## Main results

* `HandleCalculus.Wall.exists_model_of_arcs`: the model along given arcs.
* `HandleCalculus.Wall.exists_model`: the model.
-/

open Set Function Filter Topology Metric Manifold
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The coordinates along the axis: the crossings become the planes over `-1` and `1`. -/
private def axisCoords (x : ℂ × ℂ) : ℂ × ℂ :=
  (⟨x.1.re / Real.sqrt (1 - x.1.im), x.2.re⟩, ⟨x.1.im, x.2.im⟩)

/-- The inverse of those coordinates. -/
private def axisInv (p : ℂ × ℂ) : ℂ × ℂ :=
  (⟨p.1.re * Real.sqrt (1 - p.2.re), p.2.re⟩, ⟨p.1.im, p.2.im⟩)

/-- The coordinates along the parabola. -/
private def parabolaCoords (x : ℂ × ℂ) : ℂ × ℂ :=
  (⟨x.1.re, x.2.im⟩, ⟨x.1.im - (1 - x.1.re ^ 2), x.2.re⟩)

/-- The inverse of those coordinates. -/
private def parabolaInv (p : ℂ × ℂ) : ℂ × ℂ :=
  (⟨p.1.re, p.2.re + (1 - p.1.re ^ 2)⟩, ⟨p.2.im, p.1.im⟩)

/-- The inverse inverts. -/
private theorem parabolaInv_parabolaCoords (x : ℂ × ℂ) : parabolaInv (parabolaCoords x) = x := by
  refine Prod.ext (Complex.ext rfl ?_) (Complex.ext rfl rfl)
  show x.1.im - (1 - x.1.re ^ 2) + (1 - x.1.re ^ 2) = x.1.im
  ring

/-- The number with two smooth parts is smooth. -/
private theorem contDiffAt_mk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ}
    {x : E} (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun y => (⟨f y, g y⟩ : ℂ)) x :=
  Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp x (hf.prodMk hg)

/-- The real part of the first coordinate is smooth. -/
private theorem contDiff_re₁ : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.1.re :=
  Complex.reCLM.contDiff.comp contDiff_fst

/-- The imaginary part of the first coordinate is smooth. -/
private theorem contDiff_im₁ : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.1.im :=
  Complex.imCLM.contDiff.comp contDiff_fst

/-- The real part of the second coordinate is smooth. -/
private theorem contDiff_re₂ : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.2.re :=
  Complex.reCLM.contDiff.comp contDiff_snd

/-- The imaginary part of the second coordinate is smooth. -/
private theorem contDiff_im₂ : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.2.im :=
  Complex.imCLM.contDiff.comp contDiff_snd

/-- The axis coordinates are smooth below height one. -/
private theorem contDiffAt_axisCoords {x : ℂ × ℂ} (hx : x.1.im < 1) :
    ContDiffAt ℝ ∞ axisCoords x :=
  (contDiffAt_mk (contDiff_re₁.contDiffAt.div
    ((contDiffAt_const.sub contDiff_im₁.contDiffAt).sqrt (sub_pos.2 hx).ne')
      (Real.sqrt_ne_zero'.2 (sub_pos.2 hx))) contDiff_re₂.contDiffAt).prodMk
    (contDiffAt_mk contDiff_im₁.contDiffAt contDiff_im₂.contDiffAt)

/-- The parabola coordinates are smooth. -/
private theorem contDiff_parabolaCoords : ContDiff ℝ ∞ parabolaCoords :=
  contDiff_iff_contDiffAt.2 fun _ =>
    (contDiffAt_mk contDiff_re₁.contDiffAt contDiff_im₂.contDiffAt).prodMk
      (contDiffAt_mk (contDiff_im₁.sub (contDiff_const.sub (contDiff_re₁.pow 2))).contDiffAt
        contDiff_re₂.contDiffAt)

/-- Their inverse is smooth. -/
private theorem contDiff_parabolaInv : ContDiff ℝ ∞ parabolaInv :=
  contDiff_iff_contDiffAt.2 fun _ =>
    (contDiffAt_mk contDiff_re₁.contDiffAt
      (contDiff_re₂.add (contDiff_const.sub (contDiff_re₁.pow 2))).contDiffAt).prodMk
      (contDiffAt_mk contDiff_im₂.contDiffAt contDiff_im₁.contDiffAt)

/-- A map smooth near a point with a smooth left inverse is a local diffeomorphism. -/
private theorem isLocalDiffeomorphAt_of_eventually_inverse {f g : ℂ × ℂ → ℂ × ℂ} {x : ℂ × ℂ}
    (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) (hg : ContDiffAt ℝ ∞ g (f x))
    (hgf : ∀ᶠ y in 𝓝 x, g (f y) = y) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ f x := by
  refine isLocalDiffeomorphAt_of_injective_fderiv hf fun v w e => ?_
  have hid := (((hg.differentiableAt (by simp)).hasFDerivAt.comp x
    (hf.self_of_nhds.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq
      (hgf.mono fun y hy => hy.symm)).unique (hasFDerivAt_id x)
  have h := congrArg (fderiv ℝ g (f x)) e
  have hv := congrArg (fun L : ℂ × ℂ →L[ℝ] ℂ × ℂ => L v) hid
  have hw := congrArg (fun L : ℂ × ℂ →L[ℝ] ℂ × ℂ => L w) hid
  exact (hv.symm.trans h).trans hw

/-- The axis coordinates are a local diffeomorphism below height one. -/
private theorem isLocalDiffeomorphAt_axisCoords {x : ℂ × ℂ} (hx : x.1.im < 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ axisCoords x := by
  have hn : ∀ᶠ y : ℂ × ℂ in 𝓝 x, y.1.im < 1 :=
    contDiff_im₁.continuous.continuousAt.eventually_lt_const hx
  refine isLocalDiffeomorphAt_of_eventually_inverse (g := axisInv)
    (hn.mono fun y hy => contDiffAt_axisCoords hy) ?_ (hn.mono fun y hy => ?_)
  · exact (contDiffAt_mk (contDiff_re₁.contDiffAt.mul
      ((contDiffAt_const.sub contDiff_re₂.contDiffAt).sqrt (sub_pos.2 hx).ne'))
        contDiff_re₂.contDiffAt).prodMk
      (contDiffAt_mk contDiff_im₁.contDiffAt contDiff_im₂.contDiffAt)
  · refine Prod.ext (Complex.ext ?_ rfl) (Complex.ext rfl rfl)
    exact div_mul_cancel₀ _ (Real.sqrt_ne_zero'.2 (sub_pos.2 hy))

/-- The parabola coordinates are a local diffeomorphism. -/
private theorem isLocalDiffeomorphAt_parabolaCoords (x : ℂ × ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ parabolaCoords x :=
  isLocalDiffeomorphAt_of_eventually_inverse (Eventually.of_forall fun _ =>
    contDiff_parabolaCoords.contDiffAt) contDiff_parabolaInv.contDiffAt
    (Eventually.of_forall parabolaInv_parabolaCoords)

variable {M : ClosedFour} {F F' : SphereModel → M.carrier}

/-- The map of `ℂ × ℂ` into the manifold along an arc `ψ` of a sphere. -/
private def arcMap (F : SphereModel → M.carrier) (o : S2) (ψ : ℂ → ℂ) (K q : ℂ × ℂ → ℂ × ℂ)
    (x : ℂ × ℂ) : M.carrier :=
  chartTube F o (ψ (K (q x)).1, (K (q x)).2)

/-- The map along an arc, at a point over the arc. -/
private theorem arcMap_at (hF : IsSphereTube M F) {o : S2} (ψ : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ)
    {K q : ℂ × ℂ → ℂ × ℂ} {x : ℂ × ℂ} {σ : ℂ} (hx : q x = (σ, 0))
    (hq : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ q x)
    (hK : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ K (σ, 0))
    (hiff : ∀ᶠ y in 𝓝 ((σ, 0) : ℂ × ℂ), ((K y).2 = 0 ↔ y.2 = 0) ∧ (y.2 = 0 → K y = y)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (arcMap F o ψ K q) x ∧
      (∀ᶠ y in 𝓝 x, (arcMap F o ψ K q y ∈ sphereCore F ↔ (q y).2 = 0)) ∧
      arcMap F o ψ K q x = chartTube F o (ψ σ, 0) := by
  have hψ : ∀ w : ℂ × ℂ, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞
      (fun w => (ψ w.1, w.2)) w := fun w => by
    have h := (ψ.isLocalDiffeomorph w.1).prodMap
      ((Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph w.2)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h
  refine ⟨?_, ?_, ?_⟩
  · exact IsLocalDiffeomorphAt.comp (f := q) (g := fun w => chartTube F o (ψ (K w).1, (K w).2))
      _ _ hq (hx ▸ IsLocalDiffeomorphAt.comp (f := K)
        (g := fun w => chartTube F o (ψ w.1, w.2)) _ _ hK
        (IsLocalDiffeomorphAt.comp (f := fun w : ℂ × ℂ => (ψ w.1, w.2)) (g := chartTube F o)
          _ _ (hψ _) (hF.isLocalDiffeomorph_chartTube o _)))
  · filter_upwards [hq.contMDiffAt.continuousAt.eventually (hx.symm ▸ hiff)] with y hy
    exact (hF.chartTube_mem_core_iff o).trans hy.1
  · rw [arcMap, hx, hiff.self_of_nhds.2 rfl]

/-- The linear map scaling the real part. -/
private def scaleRe (c : ℝ) : ℂ →L[ℝ] ℂ :=
  (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp ((c • Complex.reCLM).prod Complex.imCLM)

/-- Its determinant. -/
private theorem det_scaleRe (c : ℝ) : (scaleRe c).det = c := by
  show LinearMap.det (scaleRe c : ℂ →ₗ[ℝ] ℂ) = c
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [scaleRe, LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr]

/-- A curve of real parts with a given derivative gives that scaling. -/
private theorem hasFDerivAt_mk_re {φ : ℝ → ℝ} {c : ℝ} (hφ : HasDerivAt φ c 0) :
    HasFDerivAt (fun v : ℂ => (⟨φ v.re, v.im⟩ : ℂ)) (scaleRe c) 0 :=
  (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).hasFDerivAt.comp 0
    ((hφ.comp_hasFDerivAt_of_eq (0 : ℂ) Complex.reCLM.hasFDerivAt (by simp)).prodMk
      Complex.imCLM.hasFDerivAt)

/-- The determinant of a composite. -/
private theorem det_comp (A B : ℂ →L[ℝ] ℂ) : (A.comp B).det = A.det * B.det :=
  LinearMap.det_comp (A : ℂ →ₗ[ℝ] ℂ) (B : ℂ →ₗ[ℝ] ℂ)

/-- The chain rule at a named point. -/
private theorem hasFDerivAt_comp {E G G' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup G'] [NormedSpace ℝ G']
    {g : G → G'} {g' : G →L[ℝ] G'} {f : E → G} {f' : E →L[ℝ] G} {x : E} {y : G}
    (hg : HasFDerivAt g g' y) (hf : HasFDerivAt f f' x) (he : f x = y) :
    HasFDerivAt (fun v => g (f v)) (g'.comp f') x := by
  subst he
  exact hg.comp x hf

/-- At a crossing the normal coordinate vanishes along the fibre and has derivative `D`. -/
private theorem crossingNormal_at (hF : IsSphereTube M F) (hF' : IsSphereTube M F') {o o' : S2}
    {z u : ℂ} {C D : ℂ →L[ℝ] ℂ} (h : IsCrossingAt F F' o o' z u C D) :
    (∀ᶠ v in 𝓝 (0 : ℂ), crossingNormal F F' o o' (z, v) = 0) ∧
      HasFDerivAt (crossingNormal F F' o o') (D.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) (z, 0) := by
  have hr : chartTube F o (z, 0) ∈ range (chartTube F' o') := h.apply_eq ▸ mem_range_self _
  have hc : ContinuousAt (fun v : ℂ => (z, v)) 0 := by fun_prop
  have hzero : ∀ᶠ v in 𝓝 (0 : ℂ), crossingNormal F F' o o' (z, v) = 0 := by
    filter_upwards [hc.eventually h.fibre, hc.eventually
      (((hF'.isOpen_range_chartTube o').preimage
        (hF.isLocalDiffeomorph_chartTube o).contMDiff.continuous).mem_nhds hr)] with v hv hv'
    exact (hF'.chartTube_mem_core_iff o').1 ((hF'.chartTube_tubeCoords hv').symm ▸ hv.2 rfl)
  refine ⟨hzero, ?_⟩
  have hd : HasFDerivAt (crossingNormal F F' o o')
      (fderiv ℝ (crossingNormal F F' o o') (z, 0)) (z, 0) :=
    ((contDiffAt_snd.comp _ (contDiffAt_tubeCoords_chartTube hF hF' hr)).differentiableAt
      (by simp)).hasFDerivAt
  have hl := (hd.comp (f := fun w : ℂ => (w, (0 : ℂ))) z
    ((hasFDerivAt_id z).prodMk (hasFDerivAt_const (0 : ℂ) z))).unique h.hasFDerivAt_normal
  have hv := ((hd.comp (f := fun v : ℂ => (z, v)) 0
    ((hasFDerivAt_const z (0 : ℂ)).prodMk (hasFDerivAt_id (0 : ℂ)))).congr_of_eventuallyEq
      (hzero.mono fun v hv => hv.symm)).unique (hasFDerivAt_const 0 0)
  refine hd.congr_fderiv (ContinuousLinearMap.ext fun x => ?_)
  have h1 := congrArg (fun L : ℂ →L[ℝ] ℂ => L x.1) hl
  have h2 := congrArg (fun L : ℂ →L[ℝ] ℂ => L x.2) hv
  simp at h1 h2
  rw [show x = (x.1, 0) + (0, x.2) by simp, map_add, h1, h2]
  simp

/-- The germ along the axis at a crossing: it puts the foot in the second sphere where the
parabola wants it. -/
private theorem exists_axisGerm (hF : IsSphereTube M F) (hF' : IsSphereTube M F') {o o' : S2}
    {z u : ℂ} {C D : ℂ →L[ℝ] ℂ} (h : IsCrossingAt F F' o o' z u C D)
    {ψ : ℂ → ℂ} (hψ : ContDiff ℝ ∞ ψ) {s : ℝ} (hu : ψ s = u) :
    ∃ (b : ℂ → ℂ) (A : ℂ →L[ℝ] ℂ), (∀ᶠ v in 𝓝 0, ContDiffAt ℝ ∞ b v) ∧ b 0 = 0 ∧
      (∀ᶠ v in 𝓝 (0 : ℂ), (tubeCoords F' o' (chartTube F o (z, b v))).1 =
        ψ ⟨s * Real.sqrt (1 - v.re), v.im⟩) ∧
      HasFDerivAt b A 0 ∧ C.det * A.det = (fderiv ℝ ψ s).det * (-s / 2) := by
  let g : ℂ → ℂ := fun v => (tubeCoords F' o' (chartTube F o (z, v))).1
  have hg : ∀ᶠ v in 𝓝 (0 : ℂ), ContDiffAt ℝ ∞ g v := by
    have hr : chartTube F o (z, 0) ∈ range (chartTube F' o') := h.apply_eq ▸ mem_range_self _
    have hc : ContinuousAt (fun v : ℂ => (z, v)) 0 := by fun_prop
    filter_upwards [hc.eventually (((hF'.isOpen_range_chartTube o').preimage
      (hF.isLocalDiffeomorph_chartTube o).contMDiff.continuous).mem_nhds hr)] with v hv
    exact ((contDiffAt_fst.comp _ (contDiffAt_tubeCoords_chartTube hF hF' hv)).comp v
      (contDiffAt_const.prodMk contDiffAt_id))
  have hg0 : g 0 = u := by simp only [g, h.apply_eq, hF'.tubeCoords_chartTube]
  have hgl : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g 0 :=
    isLocalDiffeomorphAt_of_injective_fderiv hg (by
      rw [h.hasFDerivAt_fibre.fderiv]
      exact (LinearMap.equivOfDetNeZero (C : ℂ →ₗ[ℝ] ℂ) h.det_fibre_ne).injective)
  let r : ℂ → ℂ := fun v => ψ ⟨s * Real.sqrt (1 - v.re), v.im⟩
  have hr0 : r 0 = g 0 := by
    rw [hg0, ← hu]
    exact congrArg ψ (Complex.ext (by simp) rfl)
  have hn : ∀ᶠ v : ℂ in 𝓝 0, v.re < 1 :=
    Complex.continuous_re.continuousAt.eventually_lt_const (by simp)
  have hr : ∀ᶠ v in 𝓝 (0 : ℂ), ContDiffAt ℝ ∞ r v := hn.mono fun v hv =>
    hψ.contDiffAt.comp v (contDiffAt_mk (contDiffAt_const.mul
      ((contDiffAt_const.sub Complex.reCLM.contDiff.contDiffAt).sqrt (sub_pos.2 hv).ne'))
        Complex.imCLM.contDiff.contDiffAt)
  have hrt : Tendsto r (𝓝 0) (𝓝 (g 0)) := hr0 ▸ hr.self_of_nhds.continuousAt
  have hb : ∀ᶠ v in 𝓝 (0 : ℂ), ContDiffAt ℝ ∞ (hgl.localInverse ∘ r) v := by
    obtain ⟨Φ, hΦ, hΦe⟩ := hgl.localInverse_isLocalDiffeomorphAt
    filter_upwards [hr, hrt.eventually (Φ.open_source.mem_nhds hΦ)] with v hv hv'
    exact (contMDiffAt_iff_contDiffAt.1 (IsLocalDiffeomorphAt.contMDiffAt
      ⟨Φ, hv', hΦe⟩)).comp v hv
  have heq : ∀ᶠ v in 𝓝 (0 : ℂ), g (hgl.localInverse (r v)) = r v :=
    hrt.eventually hgl.localInverse_eventuallyEq_right
  refine ⟨hgl.localInverse ∘ r, fderiv ℝ (hgl.localInverse ∘ r) 0, hb, ?_, heq, ?_, ?_⟩
  · rw [comp_apply, hr0]
    exact hgl.localInverse_eventuallyEq_left.self_of_nhds
  · exact (hb.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  · have hs : HasDerivAt (fun t : ℝ => s * Real.sqrt (1 - t)) (-s / 2) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_sub 1).sqrt (by simp)).const_mul s |>.congr_deriv
        (by simp; ring)
    have h1 : HasFDerivAt r ((fderiv ℝ ψ s).comp (scaleRe (-s / 2))) 0 :=
      hasFDerivAt_comp (hψ.differentiable (by simp) (s : ℂ)).hasFDerivAt (hasFDerivAt_mk_re hs)
        (Complex.ext (by simp) rfl)
    have hb0 : (hgl.localInverse ∘ r) 0 = 0 := by
      rw [comp_apply, hr0]
      exact hgl.localInverse_eventuallyEq_left.self_of_nhds
    have h2 := ((hasFDerivAt_comp h.hasFDerivAt_fibre
      (hb.self_of_nhds.differentiableAt (by simp)).hasFDerivAt hb0).congr_of_eventuallyEq
        (heq.mono fun v hv => hv.symm)).unique h1
    rw [← det_comp, h2, det_comp, det_scaleRe]

/-- The germ along the parabola at a crossing. -/
private theorem exists_parabolaGerm (hF : IsSphereTube M F) (hF' : IsSphereTube M F') {o o' : S2}
    {z u : ℂ} {C D : ℂ →L[ℝ] ℂ} (h : IsCrossingAt F F' o o' z u C D)
    (ψ ψ' : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ) {s : ℝ} (hs : s = 1 ∨ s = -1) (hz : ψ s = z)
    {b : ℂ → ℂ} (hb : ∀ᶠ v in 𝓝 0, ContDiffAt ℝ ∞ b v) (hb0 : b 0 = 0)
    (hbe : ∀ᶠ v in 𝓝 (0 : ℂ), (tubeCoords F' o' (chartTube F o (z, b v))).1 =
      ψ' ⟨s * Real.sqrt (1 - v.re), v.im⟩) :
    ∃ (G : ℂ × ℂ → ℂ × ℂ) (A : ℂ →L[ℝ] ℂ),
      (∀ᶠ p in 𝓝 ((s : ℂ), (0 : ℂ)), ContDiffAt ℝ ∞ G p ∧ (p.2 = 0 → G p = p)) ∧
      HasFDerivAt (fun n => (G ((s : ℂ), n)).2) A 0 ∧
      A.det = D.det * ((fderiv ℝ ψ s).det * (s / 2)) ∧
      ∀ᶠ x in 𝓝 ((s : ℂ), (0 : ℂ)), arcMap F' o' ψ' G parabolaCoords x =
        arcMap F o ψ (fun y => (y.1, b y.2)) axisCoords x := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  let X : ℂ × ℂ → ℂ × ℂ := fun p => axisCoords (parabolaInv p)
  let τ : ℂ × ℂ → ℂ × ℂ := tubeCoords F' o' ∘ chartTube F o
  let J : ℂ × ℂ → ℂ × ℂ := fun p => (ψ (X p).1, b (X p).2)
  let G : ℂ × ℂ → ℂ × ℂ := fun p => (ψ'.symm (τ (J p)).1, (τ (J p)).2)
  set p₀ : ℂ × ℂ := ((s : ℂ), (0 : ℂ))
  have hP0 : parabolaInv p₀ = p₀ :=
    Prod.ext (Complex.ext rfl (by simp [parabolaInv, p₀, hs2])) (Complex.ext rfl rfl)
  have hA0 : axisCoords p₀ = p₀ :=
    Prod.ext (Complex.ext (by simp [axisCoords, p₀]) rfl) (Complex.ext rfl rfl)
  have hX0 : X p₀ = p₀ := (congrArg axisCoords hP0).trans hA0
  have hJ0 : J p₀ = (z, 0) := by simp only [J, hX0, p₀, hz, hb0]
  have him : ∀ᶠ p in 𝓝 p₀, (parabolaInv p).1.im < 1 :=
    (contDiff_im₁.continuous.comp contDiff_parabolaInv.continuous).continuousAt.eventually_lt_const
      (by rw [comp_apply, hP0]; simp [p₀])
  have hX : ∀ᶠ p in 𝓝 p₀, ContDiffAt ℝ ∞ X p := him.mono fun p hp =>
    (contDiffAt_axisCoords hp).comp p contDiff_parabolaInv.contDiffAt
  have hX2 : Tendsto (fun p => (X p).2) (𝓝 p₀) (𝓝 0) := by
    have h : ContinuousAt (fun p => (X p).2) p₀ :=
      continuousAt_snd.comp hX.self_of_nhds.continuousAt
    rwa [ContinuousAt, hX0] at h
  have hJ : ∀ᶠ p in 𝓝 p₀, ContDiffAt ℝ ∞ J p := by
    filter_upwards [hX, hX2.eventually hb] with p hp hp'
    exact (ψ.contMDiff.contDiff.contDiffAt.comp p (contDiffAt_fst.comp p hp)).prodMk
      (hp'.comp p (contDiffAt_snd.comp p hp))
  have hr : chartTube F o (z, 0) ∈ range (chartTube F' o') := h.apply_eq ▸ mem_range_self _
  have hJr : ∀ᶠ p in 𝓝 p₀, chartTube F o (J p) ∈ range (chartTube F' o') := by
    have hc : ContinuousAt (chartTube F o ∘ J) p₀ :=
      (hF.isLocalDiffeomorph_chartTube o).contMDiff.continuous.continuousAt.comp
        hJ.self_of_nhds.continuousAt
    exact hc.eventually_mem ((hF'.isOpen_range_chartTube o').mem_nhds (by rwa [comp_apply, hJ0]))
  obtain ⟨hzero, hND⟩ := crossingNormal_at hF hF' h
  have hpos : ∀ᶠ p in 𝓝 p₀, 0 < s * p.1.re :=
    (continuous_const.mul contDiff_re₁.continuous).continuousAt.eventually_const_lt
      (by show 0 < s * s; nlinarith)
  have hbX : Tendsto (fun p => b (X p).2) (𝓝 p₀) (𝓝 0) := by
    have h := hb.self_of_nhds.continuousAt.tendsto.comp hX2
    rwa [hb0] at h
  refine ⟨G, D.comp ((fderiv ℝ ψ s).comp (scaleRe (s / 2))), ?_, ?_, ?_, ?_⟩
  · filter_upwards [hJ, hJr, hpos, hX2.eventually hbe,
      hbX.eventually hzero]
      with p hp hpr hps hpe hpn
    have hτ : ContDiffAt ℝ ∞ (τ ∘ J) p := (contDiffAt_tubeCoords_chartTube hF hF' hpr).comp p hp
    refine ⟨(ψ'.symm.contMDiff.contDiff.contDiffAt.comp p (contDiffAt_fst.comp p hτ)).prodMk
      (contDiffAt_snd.comp p hτ), fun h2 => ?_⟩
    have hsq : Real.sqrt (p.1.re ^ 2) = s * p.1.re := by
      rw [Real.sqrt_sq_eq_abs]
      rcases hs with rfl | rfl
      · rw [one_mul, abs_of_pos (by linarith)]
      · rw [neg_one_mul, abs_of_neg (by linarith)]
    have hX1 : X p = ((s : ℂ), ⟨1 - p.1.re ^ 2, p.1.im⟩) := by
      refine Prod.ext (Complex.ext ?_ (by simp [X, axisCoords, parabolaInv, h2]))
        (Complex.ext (by simp [X, axisCoords, parabolaInv, h2]) rfl)
      have hne : p.1.re ≠ 0 := fun h0 => by simp [h0] at hps
      simp only [X, axisCoords, parabolaInv, h2, Complex.zero_re, zero_add, sub_sub_cancel, hsq,
        Complex.ofReal_re]
      rw [div_eq_iff (mul_ne_zero (by rcases hs with rfl | rfl <;> norm_num) hne)]
      linear_combination -p.1.re * hs2
    have hJp : J p = (z, b (X p).2) := by simp only [J, hX1, hz]
    refine Prod.ext ?_ ?_
    · show ψ'.symm (τ (J p)).1 = p.1
      rw [hJp, show (τ (z, b (X p).2)).1 = _ from hpe, hX1]
      refine (congrArg ψ'.symm (congrArg ψ' ?_)).trans (ψ'.symm_apply_apply p.1)
      refine Complex.ext ?_ rfl
      show s * Real.sqrt (1 - (1 - p.1.re ^ 2)) = p.1.re
      rw [sub_sub_cancel, hsq]
      linear_combination p.1.re * hs2
    · show (τ (J p)).2 = p.2
      rw [hJp, h2]
      exact hpn
  · have hX' : ∀ n : ℂ, X ((s : ℂ), n) =
        (⟨s / Real.sqrt (1 - n.re), n.im⟩, ⟨n.re, 0⟩) := fun n =>
      Prod.ext (Complex.ext (by simp [X, axisCoords, parabolaInv, hs2]) rfl)
        (Complex.ext (by simp [X, axisCoords, parabolaInv, hs2]) rfl)
    have hd : HasDerivAt (fun t : ℝ => s / Real.sqrt (1 - t)) (s / 2) 0 :=
      ((hasDerivAt_const (0 : ℝ) s).div (((hasDerivAt_id (0 : ℝ)).const_sub 1).sqrt (by simp))
        (by simp)).congr_deriv (by simp; ring)
    have h1 : HasFDerivAt (fun n : ℂ => ψ ⟨s / Real.sqrt (1 - n.re), n.im⟩)
        ((fderiv ℝ ψ s).comp (scaleRe (s / 2))) 0 :=
      hasFDerivAt_comp (ψ.contMDiff.contDiff.differentiable (by simp) (s : ℂ)).hasFDerivAt
        (hasFDerivAt_mk_re hd) (Complex.ext (by simp) rfl)
    have h2 : DifferentiableAt ℝ (fun n : ℂ => b ⟨n.re, 0⟩) 0 :=
      DifferentiableAt.comp (g := b) (f := fun n : ℂ => (⟨n.re, 0⟩ : ℂ)) (0 : ℂ)
        (show DifferentiableAt ℝ b ((⟨(0 : ℂ).re, 0⟩ : ℂ)) from
          (show (⟨(0 : ℂ).re, 0⟩ : ℂ) = 0 from rfl) ▸ hb.self_of_nhds.differentiableAt (by simp))
        ((contDiffAt_mk Complex.reCLM.contDiff.contDiffAt contDiffAt_const).differentiableAt
          (n := ∞) (by simp))
    refine ((hasFDerivAt_comp hND (h1.prodMk h2.hasFDerivAt) ?_).congr_fderiv
      (ContinuousLinearMap.ext fun _ => rfl)).congr_of_eventuallyEq
        (Eventually.of_forall fun n => ?_)
    · refine Prod.ext ((congrArg ψ (show (⟨s / Real.sqrt (1 - (0 : ℂ).re), (0 : ℂ).im⟩ : ℂ) =
        (s : ℂ) from Complex.ext (by simp) (by simp))).trans hz) ?_
      exact (congrArg b (show (⟨(0 : ℂ).re, 0⟩ : ℂ) = 0 from rfl)).trans hb0
    · show (τ (J ((s : ℂ), n))).2 = _
      simp only [J, hX', τ, comp_apply, crossingNormal]
  · rw [det_comp, det_comp, det_scaleRe]
  · have hc : Tendsto parabolaCoords (𝓝 p₀) (𝓝 p₀) := by
      have h := contDiff_parabolaCoords.continuous.continuousAt (x := p₀)
      have he : parabolaCoords p₀ = p₀ :=
        Prod.ext (Complex.ext rfl rfl) (Complex.ext (by simp [parabolaCoords, p₀, hs2]) rfl)
      rwa [ContinuousAt, he] at h
    filter_upwards [hc.eventually hJr] with x hx
    simp only [arcMap, G, ψ'.apply_symm_apply]
    exact (hF'.chartTube_tubeCoords hx).trans (by
      simp only [J, X, parabolaInv_parabolaCoords])

/-- The points over the axis. -/
private def axisPoint (t : ℝ) : ℂ × ℂ := ((t : ℂ), 0)

/-- The points over the parabola. -/
private def parabolaPoint (t : ℝ) : ℂ × ℂ := (⟨t, 1 - t ^ 2⟩, 0)

/-- **Two crossings of opposite signs have a model along given arcs.**  The arcs are segments in
coordinates of the planes of positive Jacobian and meet the other sphere only at their ends; the
model carries the axis and the parabola of the disc to them. -/
theorem exists_model_of_arcs (hF : IsSphereTube M F) (hF' : IsSphereTube M F') {o o' : S2}
    {z₁ z₂ u₁ u₂ : ℂ} {C₁ C₂ D₁ D₂ : ℂ →L[ℝ] ℂ} (h₁ : IsCrossingAt F F' o o' z₁ u₁ C₁ D₁)
    (h₂ : IsCrossingAt F F' o o' z₂ u₂ C₂ D₂) (hC : C₁.det * C₂.det < 0)
    (hD : D₁.det * D₂.det < 0) (ψ ψ' : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ) (hψ1 : ψ (-1) = z₁)
    (hψ2 : ψ 1 = z₂) (hψd : ∀ w, 0 < (fderiv ℝ ψ w).det)
    (hψP : ∀ t : ℝ, t ∈ Icc (-1) 1 → chartTube F o (ψ t, 0) ∈ sphereCore F' → t = -1 ∨ t = 1)
    (hψ1' : ψ' (-1) = u₁) (hψ2' : ψ' 1 = u₂) (hψd' : ∀ w, 0 < (fderiv ℝ ψ' w).det)
    (hψP' : ∀ t : ℝ, t ∈ Icc (-1) 1 → chartTube F' o' (ψ' t, 0) ∈ sphereCore F →
      t = -1 ∨ t = 1) :
    ∃ Θ N, IsWhitneyModel F F' (planeChart o z₁) (planeChart o z₂) Θ N ∧
      (∀ x ∈ whitneyEdge, x.im = 0 → Θ (x, 0) = chartTube F o (ψ x.re, 0)) ∧
      ∀ x ∈ whitneyEdge, x.im = 1 - x.re ^ 2 → Θ (x, 0) = chartTube F' o' (ψ' x.re, 0) := by
  have e1 : ((-1 : ℝ) : ℂ) = -1 := by simp
  have e2 : ((1 : ℝ) : ℂ) = 1 := by simp
  obtain ⟨b₁, A₁, hb₁, hb₁0, hbe₁, hA₁, hdA₁⟩ := exists_axisGerm hF hF' h₁
    ψ'.contMDiff.contDiff (s := -1) (e1.symm ▸ hψ1')
  obtain ⟨b₂, A₂, hb₂, hb₂0, hbe₂, hA₂, hdA₂⟩ := exists_axisGerm hF hF' h₂
    ψ'.contMDiff.contDiff (s := 1) (e2.symm ▸ hψ2')
  obtain ⟨G₁, B₁, hG₁, hB₁, hdB₁, hagree₁⟩ := exists_parabolaGerm hF hF' h₁ ψ ψ' (s := -1)
    (Or.inr rfl) (e1.symm ▸ hψ1) hb₁ hb₁0 hbe₁
  obtain ⟨G₂, B₂, hG₂, hB₂, hdB₂, hagree₂⟩ := exists_parabolaGerm hF hF' h₂ ψ ψ' (s := 1)
    (Or.inl rfl) (e2.symm ▸ hψ2) hb₂ hb₂0 hbe₂
  rw [e1] at hdA₁ hdB₁ hG₁ hB₁ hagree₁
  rw [e2] at hdA₂ hdB₂ hG₂ hB₂ hagree₂
  have hsm : ∀ {b : ℂ → ℂ} (σ : ℂ), (∀ᶠ v in 𝓝 0, ContDiffAt ℝ ∞ b v) → b 0 = 0 →
      ∀ᶠ y in 𝓝 ((σ, 0) : ℂ × ℂ), ContDiffAt ℝ ∞ (fun y : ℂ × ℂ => (y.1, b y.2)) y ∧
        (y.2 = 0 → (y.1, b y.2) = y) := fun {b} σ hb hb0 =>
    ((continuous_snd.tendsto ((σ, 0) : ℂ × ℂ)).eventually hb).mono fun y hy =>
      ⟨contDiffAt_fst.prodMk (hy.comp y contDiffAt_snd), fun h0 => Prod.ext rfl (by
        show b y.2 = y.2
        rw [h0, hb0])⟩
  have hA : 0 < A₁.det * A₂.det := by
    by_contra hle
    have : 0 ≤ (C₁.det * C₂.det) * (A₁.det * A₂.det) := by
      nlinarith [mul_nonneg (neg_nonneg.2 hC.le) (neg_nonneg.2 (not_lt.1 hle))]
    have := mul_pos (hψd' (-1)) (hψd' 1)
    have h12 : (C₁.det * C₂.det) * (A₁.det * A₂.det) =
        -((fderiv ℝ ψ' (-1)).det * (fderiv ℝ ψ' 1).det) / 4 := by
      linear_combination (C₂.det * A₂.det) * hdA₁ +
        (fderiv ℝ ψ' (-1)).det * (-(-1) / 2) * hdA₂
    linarith
  have hB : 0 < B₁.det * B₂.det := by
    rw [hdB₁, hdB₂]
    have := mul_neg_of_neg_of_pos hD (mul_pos (hψd (-1)) (hψd 1))
    nlinarith
  obtain ⟨K₁, hK₁l, hK₁r, hK₁⟩ := exists_blend (hsm (-1) hb₁ hb₁0) (hsm 1 hb₂ hb₂0) hA₁ hA₂ hA
  obtain ⟨K₂, hK₂l, hK₂r, hK₂⟩ := exists_blend hG₁ hG₂ hB₁ hB₂ hB
  let Φ₁ := arcMap F o ψ K₁ axisCoords
  let Φ₂ := arcMap F' o' ψ' K₂ parabolaCoords
  let Θ : ℂ × ℂ → M.carrier := fun x =>
    if |x.1.im| < |x.1.im - (1 - x.1.re ^ 2)| then Φ₁ x else Φ₂ x
  have hqa : ∀ t, axisCoords (axisPoint t) = ((t : ℂ), 0) := fun t =>
    Prod.ext (Complex.ext (by simp [axisCoords, axisPoint]) rfl) (Complex.ext rfl rfl)
  have hqe : ∀ t, parabolaCoords (parabolaPoint t) = ((t : ℂ), 0) := fun t =>
    Prod.ext (Complex.ext rfl rfl)
      (Complex.ext (by simp [parabolaCoords, parabolaPoint]) rfl)
  have hae : ∀ t : ℝ, t = -1 ∨ t = 1 → axisPoint t = parabolaPoint t := by
    rintro t (rfl | rfl) <;> refine Prod.ext (Complex.ext rfl ?_) rfl <;>
      simp [axisPoint, parabolaPoint]
  have hcross : ∀ t : ℝ, t = -1 ∨ t = 1 → ∀ᶠ x in 𝓝 (axisPoint t), Φ₁ x = Φ₂ x := by
    intro t ht
    have h1 : Tendsto axisCoords (𝓝 (axisPoint t)) (𝓝 ((t : ℂ), (0 : ℂ))) := by
      have h := (contDiffAt_axisCoords (x := axisPoint t) (by simp [axisPoint])).continuousAt
      rwa [ContinuousAt, hqa] at h
    have h2 : Tendsto parabolaCoords (𝓝 (axisPoint t)) (𝓝 ((t : ℂ), (0 : ℂ))) := by
      have h := contDiff_parabolaCoords.continuous.continuousAt (x := parabolaPoint t)
      rw [ContinuousAt, hqe] at h
      rwa [hae t ht]
    rcases ht with rfl | rfl
    · rw [e1] at h1 h2
      filter_upwards [h1.eventually hK₁l, h2.eventually hK₂l,
        (show 𝓝 (axisPoint (-1)) = 𝓝 ((-1 : ℂ), (0 : ℂ)) by simp [axisPoint]) ▸ hagree₁]
        with x hx1 hx2 hx3
      simp only [Φ₁, Φ₂, arcMap, hx1, hx2] at hx3 ⊢
      exact hx3.symm
    · rw [e2] at h1 h2
      filter_upwards [h1.eventually hK₁r, h2.eventually hK₂r,
        (show 𝓝 (axisPoint 1) = 𝓝 ((1 : ℂ), (0 : ℂ)) by simp [axisPoint]) ▸ hagree₂]
        with x hx1 hx2 hx3
      simp only [Φ₁, Φ₂, arcMap, hx1, hx2] at hx3 ⊢
      exact hx3.symm
  have hgap : ∀ t : ℝ, t ∈ Icc (-1) 1 → t ≠ -1 → t ≠ 1 → 0 < 1 - t ^ 2 := fun t ht h1 h2 => by
    nlinarith [mul_pos (sub_pos.2 (lt_of_le_of_ne ht.2 h2))
      (sub_pos.2 (lt_of_le_of_ne ht.1 (Ne.symm h1)))]
  -- the two halves
  have hna : ∀ t ∈ Icc (-1 : ℝ) 1, ∀ᶠ x in 𝓝 (axisPoint t), Θ x = Φ₁ x := fun t ht => by
    by_cases htc : t = -1 ∨ t = 1
    · exact (hcross t htc).mono fun x hx => by simp only [Θ, ← hx, ite_self]
    · have hg := hgap t ht (fun h => htc (Or.inl h)) fun h => htc (Or.inr h)
      have hlt : ∀ᶠ x in 𝓝 (axisPoint t), |x.1.im| < |x.1.im - (1 - x.1.re ^ 2)| :=
        ContinuousAt.eventually_lt contDiff_im₁.continuous.abs.continuousAt
          (contDiff_im₁.sub (contDiff_const.sub (contDiff_re₁.pow 2))).continuous.abs.continuousAt
          (by simp [axisPoint]; exact fun h => hg.ne' (by linarith))
      exact hlt.mono fun x hx => if_pos hx
  have hne : ∀ t ∈ Icc (-1 : ℝ) 1, ∀ᶠ x in 𝓝 (parabolaPoint t), Θ x = Φ₂ x := fun t ht => by
    by_cases htc : t = -1 ∨ t = 1
    · rw [← hae t htc]
      exact (hcross t htc).mono fun x hx => by simp only [Θ, hx, ite_self]
    · have hg := hgap t ht (fun h => htc (Or.inl h)) fun h => htc (Or.inr h)
      have hlt : ∀ᶠ x in 𝓝 (parabolaPoint t), |x.1.im - (1 - x.1.re ^ 2)| < |x.1.im| :=
        ContinuousAt.eventually_lt
          (contDiff_im₁.sub (contDiff_const.sub (contDiff_re₁.pow 2))).continuous.abs.continuousAt
          contDiff_im₁.continuous.abs.continuousAt
          (by simp [parabolaPoint]; exact fun h => hg.ne' (by linarith))
      exact hlt.mono fun x hx => if_neg hx.not_gt
  have hA' : ∀ t ∈ Icc (-1 : ℝ) 1,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ Θ (axisPoint t) ∧
      (∀ᶠ x in 𝓝 (axisPoint t), (Θ x ∈ sphereCore F ↔ x ∈ sheet)) ∧
      Θ (axisPoint t) = chartTube F o (ψ t, 0) := fun t ht => by
    obtain ⟨hl, hi, hv⟩ := arcMap_at hF (o := o) ψ (hqa t)
      (isLocalDiffeomorphAt_axisCoords (by simp [axisPoint])) (hK₁ t ht).1 (hK₁ t ht).2
    refine ⟨Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq hl
      ((hna t ht).mono fun x hx => hx.symm), ?_, (hna t ht).self_of_nhds.trans hv⟩
    filter_upwards [hna t ht, hi] with x hx hx'
    rw [hx, hx']
    exact ⟨fun h => ⟨congrArg Complex.re h, congrArg Complex.im h⟩,
      fun h => Complex.ext h.1 h.2⟩
  have hE' : ∀ t ∈ Icc (-1 : ℝ) 1,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ Θ (parabolaPoint t) ∧
      (∀ᶠ x in 𝓝 (parabolaPoint t), (Θ x ∈ sphereCore F' ↔ x ∈ sheet')) ∧
      Θ (parabolaPoint t) = chartTube F' o' (ψ' t, 0) := fun t ht => by
    obtain ⟨hl, hi, hv⟩ := arcMap_at hF' (o := o') ψ' (hqe t)
      (isLocalDiffeomorphAt_parabolaCoords _) (hK₂ t ht).1 (hK₂ t ht).2
    refine ⟨Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq hl
      ((hne t ht).mono fun x hx => hx.symm), ?_, (hne t ht).self_of_nhds.trans hv⟩
    filter_upwards [hne t ht, hi] with x hx hx'
    rw [hx, hx']
    exact ⟨fun h => ⟨sub_eq_zero.1 (congrArg Complex.re h), congrArg Complex.im h⟩,
      fun h => Complex.ext (sub_eq_zero.2 h.1) h.2⟩
  let S : Set (ℂ × ℂ) := axisPoint '' Icc (-1) 1 ∪ parabolaPoint '' Icc (-1) 1
  have hgood : ∀ x ∈ S, ∀ᶠ y in 𝓝 x,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ Θ y ∧
        (Θ y ∈ sphereCore F ↔ y ∈ sheet) ∧ (Θ y ∈ sphereCore F' ↔ y ∈ sheet') := by
    have hopen : ∀ {x}, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ Θ x →
        ∀ᶠ y in 𝓝 x, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ Θ y :=
      fun ⟨Φ, hx, he⟩ => eventually_of_mem (Φ.open_source.mem_nhds hx) fun y hy => ⟨Φ, hy, he⟩
    rintro x (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · obtain ⟨hl, hi, hv⟩ := hA' t ht
      refine (hopen hl).and (hi.and ?_)
      by_cases htc : t = -1 ∨ t = 1
      · rw [hae t htc]
        exact (hE' t ht).2.1
      have hg := hgap t ht (fun h => htc (Or.inl h)) fun h => htc (Or.inr h)
      have h1 : Θ (axisPoint t) ∉ sphereCore F' := fun h => by
        rw [hv] at h
        exact htc (hψP t ht h)
      have h2 : ∀ᶠ y in 𝓝 (axisPoint t), y.1.im < 1 - y.1.re ^ 2 :=
        ContinuousAt.eventually_lt contDiff_im₁.continuous.continuousAt
          (contDiff_const.sub (contDiff_re₁.pow 2)).continuous.continuousAt
          (by simpa [axisPoint] using hg)
      filter_upwards [hl.contMDiffAt.continuousAt.eventually_mem
        (hF'.isClosed_core.isOpen_compl.mem_nhds h1), h2] with y hy hy2
      exact iff_of_false hy fun h => hy2.ne h.1
    · obtain ⟨hl, hi, hv⟩ := hE' t ht
      refine (hopen hl).and (Eventually.and ?_ hi)
      by_cases htc : t = -1 ∨ t = 1
      · rw [← hae t htc]
        exact (hA' t ht).2.1
      have hg := hgap t ht (fun h => htc (Or.inl h)) fun h => htc (Or.inr h)
      have h1 : Θ (parabolaPoint t) ∉ sphereCore F := fun h => by
        rw [hv] at h
        exact htc (hψP' t ht h)
      have h2 : ∀ᶠ y in 𝓝 (parabolaPoint t), 0 < y.1.im :=
        contDiff_im₁.continuous.continuousAt.eventually_const_lt (by simpa [parabolaPoint] using hg)
      filter_upwards [hl.contMDiffAt.continuousAt.eventually_mem
        (hF.isClosed_core.isOpen_compl.mem_nhds h1), h2] with y hy hy2
      exact iff_of_false hy fun h => hy2.ne' h.1
  have hS : IsCompact S :=
    (isCompact_Icc.image (Complex.continuous_ofReal.prodMk continuous_const)).union
      (isCompact_Icc.image ((Complex.equivRealProdCLM.symm.continuous.comp
        (continuous_id.prodMk (continuous_const.sub (continuous_id.pow 2)))).prodMk
          continuous_const))
  have hinj : InjOn Θ S := by
    have hae' : ∀ t ∈ Icc (-1 : ℝ) 1, ∀ t' ∈ Icc (-1 : ℝ) 1,
        Θ (axisPoint t) = Θ (parabolaPoint t') → axisPoint t = parabolaPoint t' := by
      intro t ht t' ht' he
      rw [(hA' t ht).2.2, (hE' t' ht').2.2] at he
      have htc : t = -1 ∨ t = 1 := hψP t ht (show chartTube F o (ψ t, 0) ∈ sphereCore F' from
        he.symm ▸ (hF'.chartTube_mem_core_iff o').2 rfl)
      have h := (hE' t ht).2.2
      rw [← hae t htc, (hA' t ht).2.2, he] at h
      have ht2 : t' = t := Complex.ofReal_injective
        (ψ'.injective (congrArg Prod.fst (hF'.injective_chartTube o' h)))
      rw [ht2, hae t htc]
    rintro x (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) y (⟨t', ht', rfl⟩ | ⟨t', ht', rfl⟩) he
    · rw [(hA' t ht).2.2, (hA' t' ht').2.2] at he
      rw [Complex.ofReal_injective (ψ.injective (congrArg Prod.fst (hF.injective_chartTube o he)))]
    · exact hae' t ht t' ht' he
    · exact (hae' t' ht' t ht he.symm).symm
    · rw [(hE' t ht).2.2, (hE' t' ht').2.2] at he
      rw [Complex.ofReal_injective
        (ψ'.injective (congrArg Prod.fst (hF'.injective_chartTube o' he)))]
  obtain ⟨U, hU, hSU, hUinj⟩ := hinj.exists_isOpen_superset hS
    (fun x hx => (hgood x hx).self_of_nhds.1.contMDiffAt.continuousAt) fun x hx => by
      obtain ⟨Φ, hxΦ, he⟩ := (hgood x hx).self_of_nhds.1
      exact ⟨Φ.source, Φ.open_source.mem_nhds hxΦ, Φ.toPartialEquiv.injOn.congr he.symm⟩
  let W : Set (ℂ × ℂ) := {y | IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ Θ y ∧
    (Θ y ∈ sphereCore F ↔ y ∈ sheet) ∧ (Θ y ∈ sphereCore F' ↔ y ∈ sheet')}
  have hedge : whitneyEdge ×ˢ {0} ⊆ S := by
    rintro ⟨x, y⟩ ⟨⟨⟨h0, h1⟩, hx⟩, rfl : y = 0⟩
    have hre : x.re ∈ Icc (-1 : ℝ) 1 :=
      abs_le.1 ((sq_le_one_iff_abs_le_one _).1 (by linarith))
    rcases hx with hx | hx
    · exact Or.inl ⟨x.re, hre, Prod.ext (Complex.ext (by simp [axisPoint]) (by
        simpa [axisPoint] using hx.symm)) rfl⟩
    · exact Or.inr ⟨x.re, hre, Prod.ext (Complex.ext rfl hx.symm) rfl⟩
  have hmem : ∀ y ∈ U ∩ interior W, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ Θ y ∧
      (Θ y ∈ sphereCore F ↔ y ∈ sheet) ∧ (Θ y ∈ sphereCore F' ↔ y ∈ sheet') :=
    fun y hy => (interior_subset hy.2 : y ∈ W)
  have hre : ∀ x ∈ whitneyEdge, x.re ∈ Icc (-1 : ℝ) 1 := fun x hx =>
    abs_le.1 ((sq_le_one_iff_abs_le_one _).1 (by linarith [hx.1.1, hx.1.2]))
  refine ⟨Θ, U ∩ interior W, ⟨hU.inter isOpen_interior, fun y hy => ⟨hSU (hedge hy),
    mem_interior_iff_mem_nhds.2 (hgood y (hedge hy))⟩, fun y hy => (hmem y hy).1,
    hUinj.mono inter_subset_left, fun y hy => (hmem y hy).2.1, fun y hy => (hmem y hy).2.2, ?_, ?_⟩,
    fun x hx h0 => ?_, fun x hx h0 => ?_⟩
  · have h := (hA' (-1) ⟨le_rfl, by norm_num⟩).2.2
    rw [axisPoint, e1, hψ1, chartTube_zero] at h
    exact h
  · have h := (hA' 1 ⟨by norm_num, le_rfl⟩).2.2
    rw [axisPoint, e2, hψ2, chartTube_zero] at h
    exact h
  · rw [show ((x, 0) : ℂ × ℂ) = axisPoint x.re from Prod.ext (Complex.ext rfl h0) rfl]
    exact (hA' _ (hre x hx)).2.2
  · rw [show ((x, 0) : ℂ × ℂ) = parabolaPoint x.re from Prod.ext (Complex.ext rfl h0) rfl]
    exact (hE' _ (hre x hx)).2.2

/-- **Two crossings of opposite signs have a model.** -/
theorem exists_model (hF : IsSphereTube M F) (hF' : IsSphereTube M F')
    (hfin : (sphereCore F ∩ sphereCore F').Finite) {o o' : S2} {z₁ z₂ u₁ u₂ : ℂ}
    {C₁ C₂ D₁ D₂ : ℂ →L[ℝ] ℂ} (h₁ : IsCrossingAt F F' o o' z₁ u₁ C₁ D₁)
    (h₂ : IsCrossingAt F F' o o' z₂ u₂ C₂ D₂) (hz : z₁ ≠ z₂) (hC : C₁.det * C₂.det < 0)
    (hD : D₁.det * D₂.det < 0) :
    ∃ Θ N, IsWhitneyModel F F' (planeChart o z₁) (planeChart o z₂) Θ N := by
  have hu : u₁ ≠ u₂ := fun he => hz (congrArg Prod.fst (hF.injective_chartTube o
    ((h₁.apply_eq.trans (by rw [he])).trans h₂.apply_eq.symm)))
  have hP : {w : ℂ | chartTube F o (w, 0) ∈ sphereCore F'}.Finite :=
    (hfin.preimage ((hF.injective_chartTube o).comp (Prod.mk_left_injective (0 : ℂ))).injOn).subset
      fun w hw => ⟨(hF.chartTube_mem_core_iff o).2 rfl, hw⟩
  have hP' : {w : ℂ | chartTube F' o' (w, 0) ∈ sphereCore F}.Finite :=
    (hfin.preimage ((hF'.injective_chartTube o').comp
      (Prod.mk_left_injective (0 : ℂ))).injOn).subset
      fun w hw => ⟨hw, (hF'.chartTube_mem_core_iff o').2 rfl⟩
  obtain ⟨ψ, hψ1, hψ2, hψP, hψd⟩ := exists_arc hP hz
  obtain ⟨ψ', hψ1', hψ2', hψP', hψd'⟩ := exists_arc hP' hu
  obtain ⟨Θ, N, h, -, -⟩ := exists_model_of_arcs hF hF' h₁ h₂ hC hD ψ ψ' hψ1 hψ2 hψd hψP
    hψ1' hψ2' hψd' hψP'
  exact ⟨Θ, N, h⟩

end HandleCalculus.Wall
