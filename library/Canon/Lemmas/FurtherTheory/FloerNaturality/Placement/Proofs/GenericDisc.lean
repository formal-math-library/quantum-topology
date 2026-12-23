/-
A complex structure on a surface for which given points are rigid and a given disc is holomorphic.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Placement.RigidPoints
import Canon.Lemmas.FloerAnalysis.BP.DiscCarry
import Canon.Lemmas.FloerAnalysis.Diag.ComplexOrientation
import Canon.Lemmas.FloerAnalysis.Diag.HyperellipticModelForms
import Canon.Lemmas.FloerAnalysis.Diag.HyperellipticType
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.GenericStructure
import Canon.Lemmas.FloerAnalysis.SURG.PositiveJacobian
import Canon.Lemmas.FloerAnalysis.Stab.LocalGerm
import Canon.Lemmas.FloerAnalysis.Stab.ModelDiagram
import Canon.Lemmas.FloerAnalysis.Stab.SupportedDiffeo
import Canon.Lemmas.PlanarDomain.Diffeo.Scale

/-!
# Complex structures with rigid points and a holomorphic disc

A closed Riemann surface with finitely many points and a smooth disc off them goes, by an
orientation preserving diffeomorphism, to a Riemann surface on which the disc is holomorphic and
every tuple of as many of the points as the genus is rigid.

## Main results

* `FurtherTheory.FloerNaturality.Placement.exists_diffeomorph_isRigid`: rigid points.
* `FurtherTheory.FloerNaturality.Placement.exists_diffeomorph_isRigid_disc`: the theorem.
-/

open Set Function Metric Filter Topology FloerAnalysis FloerAnalysis.Diag
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.FloerNaturality.Placement

/-- Finitely many points of a hyperelliptic surface are carried, by a diffeomorphism that preserves
every orientation, to points of which any `g` are rigid. -/
theorem exists_diffeomorph_isRigid_model {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [CompactSpace S] [ConnectedSpace S] {g : ℕ} {p q : Polynomial ℂ}
    {x y u v : S → ℂ} {U₀ U₁ : Set S} (h : IsHyperellipticModel g p q x y u v U₀ U₁) {P : Set S}
    (hP : P.Finite) :
    ∃ ψ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S,
      (∀ o : Manifold.Orientation 𝓘(ℝ, ℂ) S, o.Preserves o ψ) ∧
      ∀ a : Fin g → S, Injective a → (∀ i, ψ (a i) ∈ P) → IsRigid a := by
  obtain ⟨n, e, he, her⟩ := hP.fin_param
  obtain ⟨b, hb, hbx⟩ := h.exists_injective_comp n
  obtain ⟨ψ, hψ, -, hψo, -⟩ := Manifold.exists_diffeomorph_forall_apply_eq_of_isPreconnected
    (I := 𝓘(ℝ, ℂ)) (M := S) (by simp [Complex.finrank_real_complex]) isOpen_univ
    isPreconnected_univ (fun z _ => BoundarylessManifold.isInteriorPoint) (x := b) (y := e)
    (fun i j hij => hbx (congrArg x hij)) he (fun _ => mem_univ _) (fun _ => mem_univ _)
  refine ⟨ψ, hψo, fun a ha haP => ?_⟩
  have hab : ∀ i, ∃ j, a i = b j := fun i => by
    obtain ⟨j, hj⟩ := her.ge (haP i)
    exact ⟨j, ψ.injective (hj.symm.trans (hψ j).symm)⟩
  choose j hj using hab
  choose H hH hH' using h.exists_isPrimitiveSystem
  refine isRigid_of_det_ne_zero ha hH ?_
  have hU : ∀ i, a i ∈ U₀ := fun i => hj i ▸ (hb _).1
  have hy : ∀ i, y (a i) ≠ 0 := fun i => hj i ▸ (hb _).2
  rw [show (Matrix.of fun i k => coordDeriv (H i (a k)) (a k)) = Matrix.of fun i k =>
      (coordDeriv x (a k) / y (a k)) * (Matrix.vandermonde fun j => x (a j)).transpose i k by
    ext i k
    refine (hH' i (a k) (hU k) (hy k)).trans ?_
    simp [Matrix.vandermonde_apply]
    ring, Matrix.det_mul_row, Matrix.det_transpose]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ =>
    div_ne_zero (h.coordDeriv_ne_zero _ (hU k) (hy k)) (hy k))
    (Matrix.det_vandermonde_ne_zero_iff.2 fun i i' hii => ha ?_)
  rw [hj i, hj i']
  exact congrArg b (hbx (by simpa [hj] using hii))

/-- **Rigid points.**  For a finite set of a closed Riemann surface of genus `g`, an orientation
preserving diffeomorphism onto a Riemann surface makes any `g` of its points rigid. -/
theorem exists_diffeomorph_isRigid {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {g : ℕ} (hS : Surface.IsOfType S g 0 0) {P : Set S} (hP : P.Finite) :
    ∃ (T : Type) (_ : TopologicalSpace T) (_ : ChartedSpace ℂ T) (_ : RiemannSurface T)
      (_ : Nonempty T) (φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T),
      (∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ x : ℂ →L[ℝ] ℂ).det) ∧
      ∀ a : Fin g → S, Injective a → (∀ i, a i ∈ P) → IsRigid (φ ∘ a) := by
  obtain ⟨oS, hoS⟩ := Diag.exists_complexPositive_orientation S
  obtain ⟨X, _, _, _, oX, Ψ, hΨ⟩ := oS.exists_overEuclidean Complex.finrank_real_complex
  obtain ⟨p, q, h⟩ := Hyperelliptic.exists_isHyperellipticModel g
  obtain ⟨oT, hoT⟩ := exists_complexPositive_orientation (Hyperelliptic.Curve g)
  obtain ⟨Y, _, _, _, oY, Ψ', hΨ'⟩ := oT.exists_overEuclidean Complex.finrank_real_complex
  obtain ⟨e, he⟩ := Surface.exists_diffeomorph_of_isOfType oX oY
    (hS.of_homeomorph Ψ.toHomeomorph)
    ((Hyperelliptic.isOfType g).of_homeomorph Ψ'.toHomeomorph)
  set θ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Hyperelliptic.Curve g := (Ψ.trans e).trans Ψ'.symm
  obtain ⟨ψ, hψo, hψ⟩ := exists_diffeomorph_isRigid_model h (hP.image θ)
  refine ⟨Hyperelliptic.Curve g, inferInstance, inferInstance, inferInstance, inferInstance,
    θ.trans ψ.symm, fun x => Surgery.det_mfderiv_pos_of_preserves hoS hoT
      (((hΨ.diffeomorph_trans he).diffeomorph_trans hΨ'.diffeomorph_symm).diffeomorph_trans
        (hψo oT).diffeomorph_symm x), fun a ha haP => hψ _ ((θ.trans ψ.symm).injective.comp ha)
      fun i => ⟨a i, haP i, (ψ.apply_symm_apply _).symm⟩⟩

/-- **Rigid points and a holomorphic disc.**  For a finite set of a closed Riemann surface of
genus `g` and a smooth disc off it, an orientation preserving diffeomorphism onto a Riemann surface
makes any `g` of the points rigid and a smaller disc holomorphic. -/
theorem exists_diffeomorph_isRigid_disc {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {g : ℕ} (hS : Surface.IsOfType S g 0 0) {P : Set S} (hP : P.Finite)
    {ζ : OpenPartialHomeomorph S ℂ} (hζ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ζ ζ.source)
    (hζ' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ζ.symm ζ.target)
    (hor : IsOrientationPreservingOn ζ ζ.source) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hR : ball 0 R ⊆ ζ.target) (hdis : Disjoint (ζ.symm '' ball 0 R) P) :
    ∃ (T : Type) (_ : TopologicalSpace T) (_ : ChartedSpace ℂ T) (_ : RiemannSurface T)
      (_ : Nonempty T) (φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T),
      (∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ x : ℂ →L[ℝ] ℂ).det) ∧
      (∀ a : Fin g → S, Injective a → (∀ i, a i ∈ P) → IsRigid (φ ∘ a)) ∧
      ∃ z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω T, z.target = ball 0 r ∧
        ∀ v ∈ ball (0 : ℂ) r, z.symm v = φ (ζ.symm v) := by
  obtain ⟨T, tT, cT, rT, nT, φ₀, hφ₀, hrig⟩ := exists_diffeomorph_isRigid hS hP
  have h0t : (0 : ℂ) ∈ ζ.target := hR (mem_ball_self (hr.trans hrR))
  set p₀ := ζ.symm 0
  have hp₀ : p₀ ∈ ζ.source := ζ.map_target h0t
  set w := chartAt ℂ (φ₀ p₀)
  set h₀ := w (φ₀ p₀)
  have hw : w ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω T := IsManifold.chart_mem_maximalAtlas _
  have hh₀ : h₀ ∈ w.target := w.map_source (mem_chart_source ℂ _)
  -- the change of the disc near its centre
  set G' : ℂ → ℂ := fun v => ζ (φ₀.symm (w.symm v)) with hG'
  have hw0 : w.symm h₀ = φ₀ p₀ := w.left_inv (mem_chart_source ℂ _)
  have hws := Stab.contMDiffOn_real (contMDiffOn_symm_of_mem_maximalAtlas hw)
  have hnear : ∀ᶠ v in 𝓝 h₀, v ∈ w.target ∧ φ₀.symm (w.symm v) ∈ ζ.source := by
    refine Filter.Eventually.and (w.open_target.mem_nhds hh₀) ?_
    refine (φ₀.symm.continuous.continuousAt.comp (w.continuousAt_symm hh₀)).eventually ?_
    rw [comp_apply, hw0, φ₀.symm_apply_apply]
    exact ζ.open_source.mem_nhds hp₀
  have hsm : ∀ v, v ∈ w.target ∧ φ₀.symm (w.symm v) ∈ ζ.source →
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ w.symm v ∧
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ζ (φ₀.symm (w.symm v)) := fun v hv =>
    ⟨hws.contMDiffAt (w.open_target.mem_nhds hv.1), hζ.contMDiffAt (ζ.open_source.mem_nhds hv.2)⟩
  have ht : Tendsto (fun v : ℂ => h₀ + v) (𝓝 0) (𝓝 h₀) :=
    (continuous_const.add continuous_id).tendsto' _ _ (add_zero _)
  have hGs : ∀ᶠ v in 𝓝 (0 : ℂ), ContDiffAt ℝ ∞ (fun v => G' (h₀ + v)) v := by
    filter_upwards [ht.eventually hnear] with v hv
    obtain ⟨h1, h2⟩ := hsm _ hv
    have h3 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ G' (h₀ + v) :=
      h2.comp (h₀ + v) (φ₀.symm.contMDiff.contMDiffAt.comp _ h1)
    exact h3.contDiffAt.comp v (contDiffAt_const.add contDiffAt_id)
  have hG0 : G' (h₀ + 0) = 0 := by
    rw [add_zero, hG']
    show ζ (φ₀.symm (w.symm h₀)) = 0
    rw [hw0, φ₀.symm_apply_apply, ζ.right_inv h0t]
  have hdet : 0 < (fderiv ℝ (fun v => G' (h₀ + v)) 0).det := by
    obtain ⟨h1, h2⟩ := hsm _ hnear.self_of_nhds
    rw [fderiv_comp_add_left, add_zero, ← mfderiv_eq_fderiv]
    refine ((mul_pos ?_ (mul_pos ?_ ?_)).trans_eq (congrArg _ (det_mfderiv_comp
      (φ₀.symm.mdifferentiable (by simp) _) (h1.mdifferentiableAt (by simp))).symm)).trans_eq
      (det_mfderiv_comp (g := ζ) (f := φ₀.symm ∘ w.symm) (x := h₀)
        (h2.mdifferentiableAt (by simp)) ((φ₀.symm.mdifferentiable (by simp) _).comp _
          (h1.mdifferentiableAt (by simp)))).symm
    · exact hor _ hnear.self_of_nhds.2
    · exact BP.det_mfderiv_symm_pos φ₀ hφ₀ _
    · exact det_mfderiv_chartAt_symm_pos hh₀
  set R' := (r + R) / 2 with hR'
  obtain ⟨F₁, hF₁, hF₁G, hF₁i⟩ := exists_germDiffeo hGs hG0 hdet (ρ := R') (by linarith)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hF₁G.and (ht.eventually hnear))
  set c := min 1 (δ / (2 * r)) with hc
  have hc0 : 0 < c := lt_min one_pos (by positivity)
  have hcr : c * r < δ := by
    have : c * r ≤ δ / (2 * r) * r := mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le
    have h2 : δ / (2 * r) * r = δ / 2 := by field_simp
    linarith
  obtain ⟨F₂, hF₂, hF₂c, hF₂i⟩ := PlaneDiffeo.exists_isOrientedDiffeo_dilation (0 : ℂ) hc0 hr
    (R := R') (by linarith) (lt_of_le_of_lt (mul_le_of_le_one_left hr.le (min_le_left _ _))
      (by linarith))
  set e : OpenPartialHomeomorph S ℂ := (ζ.symm.restrOpen (ball 0 R) isOpen_ball).symm
  have het : e.target = ball 0 R := inter_eq_right.2 hR
  have hes : e.source ⊆ ζ.source := fun x hx => hx.1
  have hid : ∀ v ∉ closedBall (0 : ℂ) R', (F₂.trans F₁) v = v := fun v hv => by
    have hv' : R' ≤ dist v 0 := (not_le.1 hv).le
    rw [Homeomorph.trans_apply, hF₂i v hv', hF₁i v hv']
  have hR'R : closedBall (0 : ℂ) R' ⊆ ball 0 R := closedBall_subset_ball (by linarith)
  obtain ⟨Θ, hΘ, hΘF, hΘi⟩ := exists_supportedDiffeo (e := e) (hζ.mono hes)
    (hζ'.mono (het.subset.trans hR)) (by rw [het]; exact (convex_ball _ _).isPreconnected)
    (hF₂.trans hF₁) (isCompact_closedBall 0 R') (het ▸ hR'R) hid
  -- the holomorphic coordinate
  have hcC : (c : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.2 hc0.ne')
  have hcv : ∀ v ∈ ball (0 : ℂ) r, (c : ℂ) * v ∈ ball (0 : ℂ) δ := fun v hv => by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0.le]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hv) hc0).trans hcr
  set z : OpenPartialHomeomorph T ℂ := w ≫ₕ ((Homeomorph.subRight h₀).trans
    (Homeomorph.mulLeft₀ _ hcC)).toOpenPartialHomeomorph ≫ₕ
    OpenPartialHomeomorph.ofSet (ball 0 r) isOpen_ball
  have hzs : ∀ v, z.symm v = w.symm (h₀ + (c : ℂ) * v) := fun v => by
    show w.symm ((c : ℂ)⁻¹⁻¹ * v + h₀) = _
    rw [inv_inv, add_comm]
  have hzt : z.target ⊆ ball 0 r := fun v hv => hv.1.1
  refine ⟨T, tT, cT, rT, nT, Θ.trans φ₀, fun x => ?_, fun a ha haP => ?_, z, ?_,
    hzt.antisymm fun v hv => ⟨⟨hv, mem_univ _⟩, ?_⟩, fun v hv => ?_⟩
  · exact (mul_pos (hφ₀ _) (hΘ x (mem_univ x))).trans_eq (det_mfderiv_comp (g := φ₀) (f := Θ)
      (φ₀.mdifferentiable (by simp) _) (Θ.mdifferentiable (by simp) _)).symm
  · have : (Θ.trans φ₀ : S → T) ∘ a = φ₀ ∘ a := funext fun i => congrArg φ₀
      (hΘi _ fun h => disjoint_left.1 hdis (image_mono hR'R h) (haP i))
    rw [this]
    exact hrig a ha haP
  · refine z.mem_maximalAtlas_of_contMDiffOn ?_ ?_
    · exact ((contDiff_const.mul (contDiff_id.sub contDiff_const)).contMDiff.comp_contMDiffOn
        ((contMDiffOn_of_mem_maximalAtlas hw).mono inter_subset_left)).congr fun x _ => rfl
    · exact ((contMDiffOn_symm_of_mem_maximalAtlas hw).comp
        ((contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff.contMDiffOn
          (f := fun v : ℂ => h₀ + c * v)) fun v hv => (hball _ (hcv v (hzt hv))).2.1).congr
            fun v _ => hzs v
  · show (c : ℂ)⁻¹⁻¹ * v + h₀ ∈ w.target
    rw [inv_inv, add_comm]
    exact (hball _ (hcv v hv)).2.1
  · have hvR : v ∈ e.target := het ▸ ball_subset_ball hrR.le hv
    have h1 : (F₂.trans F₁) v = G' (h₀ + c * v) := by
      rw [Homeomorph.trans_apply, hF₂c v (mem_ball.1 hv).le, zero_add, sub_zero, Complex.real_smul]
      exact (hball _ (hcv v hv)).1
    refine (hzs v).trans (Eq.symm ((congrArg φ₀ (hΘF v hvR)).trans ?_))
    rw [h1]
    exact (congrArg φ₀ (ζ.left_inv (hball _ (hcv v hv)).2.2)).trans (φ₀.apply_symm_apply _)

end FurtherTheory.FloerNaturality.Placement

end
