/-
A normal filling crosses a large bidisc sphere along an end link.
-/
import Canon.Lemmas.Lasagna.FrameCombination
import Canon.Lemmas.Lasagna.SphereSquare.Cut.EndDiscs
import Canon.Lemmas.Lasagna.Transport.Pushforward

/-!
# Crossing of a large bidisc sphere

For a radius above that of the end datum a normal filling meets the bidisc sphere in the circles
`‖ξ‖ = 1 / R` of its discs, transversely and with the framing of the end link, and outside the
ball it consists of the discs `‖ξ‖ ≤ 1 / R`.

## Main results

* `Lasagna.SphereSquare.EndData.crosses_bidiscBall`: the crossing.
* `Lasagna.SphereSquare.EndData.carrier_sdiff_bidiscBall`: the surface outside.
-/

open scoped Manifold ContDiff ComplexConjugate Topology
open Metric Set Function Filter

noncomputable section

namespace Lasagna

namespace SphereSquare

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The tangent of a curve in a normed space. -/
theorem tangentMap_curve {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {γ : ℝ → V}
    {w : V} {t : ℝ} (h : HasDerivAt γ w t) :
    tangentMap 𝓘(ℝ, ℝ) 𝓘(ℝ, V) γ ⟨t, (1 : ℝ)⟩ = ⟨γ t, w⟩ := by
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  show mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) γ t (1 : ℝ) = w
  rw [mfderiv_eq_fderiv, h.hasFDerivAt.fderiv]
  exact one_smul ℝ w

/-- Curves that agree near a time have the same tangent there. -/
theorem tangentMap_congr_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
    [ChartedSpace H W] {f g : ℝ → W} {t : ℝ} (h : f =ᶠ[𝓝 t] g) :
    tangentMap 𝓘(ℝ, ℝ) I f ⟨t, (1 : ℝ)⟩ = tangentMap 𝓘(ℝ, ℝ) I g ⟨t, (1 : ℝ)⟩ := by
  refine Bundle.TotalSpace.ext h.eq_of_nhds (heq_of_eq ?_)
  show mfderiv 𝓘(ℝ, ℝ) I f t (1 : ℝ) = mfderiv 𝓘(ℝ, ℝ) I g t (1 : ℝ)
  rw [h.mfderiv_eq]
  rfl

/-- The sphere of the bidisc through the rays of points of gauge `R`. -/
theorem sphereMap_unitPoint_smul {R c : ℝ} (hR : 0 < R) (hc : 0 < c) {z : ℂ × ℂ}
    (hg : bidiscRadius z = R) :
    (bidiscBall R hR).sphereMap (unitPoint (c • z)) = plainChart z := by
  have hz : z ≠ 0 := by
    rintro rfl
    rw [← zero_smul ℝ (0 : ℂ × ℂ), bidiscRadius_smul le_rfl, zero_mul] at hg
    exact hR.ne hg
  rw [bidiscBall_sphereMap_unitPoint hR (smul_ne_zero hc.ne' hz), bidiscRadius_smul hc.le, hg,
    smul_smul, show R / (c * R) * c = 1 by field_simp, one_smul]

/-- The differential of the sphere along a curve of rays. -/
theorem tangentMap_sphereMap_unitPoint {R : ℝ} (hR : 0 < R) {γ δ : ℝ → ℂ × ℂ}
    {e : ℂ × ℂ → S2 × S2} {w w' : ℂ × ℂ} {t : ℝ} (hγ : HasDerivAt γ w t) (h0 : γ t ≠ 0)
    {x : ℂ × ℂ} (hδ : HasDerivAt δ w' t) (hx : δ t = x)
    (he : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) ((𝓡 2).prod (𝓡 2)) e (δ t))
    (heq : ∀ᶠ s in 𝓝 t, (bidiscBall R hR).sphereMap (unitPoint (γ s)) = e (δ s)) :
    tangentMap (𝓡 3) ((𝓡 2).prod (𝓡 2)) (bidiscBall R hR).sphereMap
        (tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 3) unitPoint ⟨γ t, w⟩) =
      tangentMap 𝓘(ℝ, ℂ × ℂ) ((𝓡 2).prod (𝓡 2)) e ⟨x, w'⟩ := by
  subst hx
  have hu : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓡 3) unitPoint (γ t) :=
    (contMDiffOn_unitPoint.contMDiffAt (isOpen_ne.mem_nhds h0)).mdifferentiableAt (by simp)
  have h1 : tangentMap 𝓘(ℝ, ℝ) (𝓡 3) (unitPoint ∘ γ) ⟨t, (1 : ℝ)⟩ =
      tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 3) unitPoint ⟨γ t, w⟩ := by
    rw [← tangentMap_curve hγ]
    exact tangentMap_comp_at (f := γ) _ hu hγ.differentiableAt.mdifferentiableAt
  have h2 : tangentMap 𝓘(ℝ, ℝ) ((𝓡 2).prod (𝓡 2)) (e ∘ δ) ⟨t, (1 : ℝ)⟩ =
      tangentMap 𝓘(ℝ, ℂ × ℂ) ((𝓡 2).prod (𝓡 2)) e ⟨δ t, w'⟩ := by
    rw [← tangentMap_curve hδ]
    exact tangentMap_comp_at (f := δ) _ he hδ.differentiableAt.mdifferentiableAt
  rw [← h1, ← h2]
  exact (tangentMap_comp_at (f := unitPoint ∘ γ) (g := (bidiscBall R hR).sphereMap) ⟨t, (1 : ℝ)⟩
    ((bidiscBall R hR).mdifferentiableAt_sphereMap _)
    (hu.comp t hγ.differentiableAt.mdifferentiableAt)).symm.trans (tangentMap_congr_curve heq)

namespace EndData

variable {k₁ k₂ : ℕ} (D : EndData k₁ k₂)

/-- The disc charts are smooth. -/
theorem contMDiff_discChart (j : Fin k₁ ⊕ Fin k₂) :
    ContMDiff 𝓘(ℝ, ℂ) ((𝓡 2).prod (𝓡 2)) ∞ (D.discChart j) := by
  rcases j with a | b
  · exact contMDiff_fibreEndChart.comp (ContDiff.contMDiff (contDiff_id.prodMk contDiff_const))
  · exact contMDiff_sectionEndChart.comp (ContDiff.contMDiff (contDiff_const.prodMk contDiff_id))

/-- The plain coordinates are differentiable along a disc off its centre. -/
theorem differentiableAt_discPlain (j : Fin k₁ ⊕ Fin k₂) {ξ : ℂ} (h0 : ξ ≠ 0)
    (hξ : ‖ξ‖ < D.radius⁻¹) : DifferentiableAt ℝ (D.discPlain j) ξ := by
  rcases j with a | b
  · obtain ⟨hne, -⟩ := endHeight_dominated (D.fibre_lt a) h0 hξ
    have hc : DifferentiableAt ℝ (fun z : ℂ => conj z) ξ := Complex.conjCLE.differentiableAt
    refine ((differentiableAt_id.inv h0)).prodMk ?_
    exact ((differentiableAt_id.sub_const _).mul hc).mul
      ((differentiableAt_id.mul ((hc.const_mul _).add_const _)).inv (mul_ne_zero h0 hne))
  · exact (differentiableAt_const _).prodMk (differentiableAt_id.inv h0)

variable {D} {ι : Type} [Finite ι] {L : ι → SphereLink}
  {F : Filling productOrientation (OrientedFramedLink.empty ((𝓡 2).prod (𝓡 2)) (S2 × S2)) L}

/-- Two tangent vectors of a disc that turn in the direction of its sign form a frame. -/
theorem mem_frames_discChart (hF : D.IsNormalFilling F) (j : Fin k₁ ⊕ Fin k₂) {ξ : ℂ}
    (hξ : ‖ξ‖ < D.radius⁻¹) {α β : ℂ} (h : 0 < D.discSign j * (conj α * β).im) :
    (tangentMap 𝓘(ℝ, ℂ) ((𝓡 2).prod (𝓡 2)) (D.discChart j) ⟨ξ, α⟩,
      tangentMap 𝓘(ℝ, ℂ) ((𝓡 2).prod (𝓡 2)) (D.discChart j) ⟨ξ, β⟩) ∈ F.surface.frames := by
  set σ := D.discSign j with hσdef
  have hbase : (tangentMap 𝓘(ℝ, ℂ) ((𝓡 2).prod (𝓡 2)) (D.discChart j) ⟨ξ, (1 : ℂ)⟩,
      tangentMap 𝓘(ℝ, ℂ) ((𝓡 2).prod (𝓡 2)) (D.discChart j) ⟨ξ, (σ : ℂ) * Complex.I⟩) ∈
        F.surface.frames := by
    rcases j with a | b
    · have hd : ∀ u : ℂ, tangentMap 𝓘(ℝ, ℂ) ((𝓡 2).prod (𝓡 2)) (D.discChart (.inl a)) ⟨ξ, u⟩ =
          tangentMap 𝓘(ℝ, ℂ × ℂ) ((𝓡 2).prod (𝓡 2)) fibreEndChart
            ⟨(ξ, D.fibre a), ((u, 0) : ℂ × ℂ)⟩ := fun u => by
        refine (tangentMap_comp_at (f := fun z : ℂ => (z, D.fibre a)) _
          (contMDiff_fibreEndChart.mdifferentiableAt (by simp))
          (differentiableAt_id.prodMk (differentiableAt_const _)).mdifferentiableAt).trans ?_
        refine congrArg _ (Bundle.TotalSpace.ext rfl (heq_of_eq ?_))
        show mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) (fun z : ℂ => (z, D.fibre a)) ξ u = _
        rw [mfderiv_eq_fderiv]
        exact congrArg (fun L : ℂ →L[ℝ] ℂ × ℂ => L u) ((hasFDerivAt_id (𝕜 := ℝ) ξ).prodMk
          (hasFDerivAt_const (𝕜 := ℝ) (D.fibre a) ξ)).fderiv
      rw [hd, hd]
      exact hF.fibre_frames a (ξ, D.fibre a) ⟨hξ, rfl⟩
    · have hd : ∀ u : ℂ, tangentMap 𝓘(ℝ, ℂ) ((𝓡 2).prod (𝓡 2)) (D.discChart (.inr b)) ⟨ξ, u⟩ =
          tangentMap 𝓘(ℝ, ℂ × ℂ) ((𝓡 2).prod (𝓡 2)) sectionEndChart
            ⟨(D.antidiag b, ξ), ((0, u) : ℂ × ℂ)⟩ := fun u => by
        refine (tangentMap_comp_at (f := fun z : ℂ => (D.antidiag b, z)) _
          (contMDiff_sectionEndChart.mdifferentiableAt (by simp))
          ((differentiableAt_const _).prodMk differentiableAt_id).mdifferentiableAt).trans ?_
        refine congrArg _ (Bundle.TotalSpace.ext rfl (heq_of_eq ?_))
        show mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) (fun z : ℂ => (D.antidiag b, z)) ξ u = _
        rw [mfderiv_eq_fderiv]
        exact congrArg (fun L : ℂ →L[ℝ] ℂ × ℂ => L u) ((hasFDerivAt_const (𝕜 := ℝ)
          (D.antidiag b) ξ).prodMk (hasFDerivAt_id (𝕜 := ℝ) ξ)).fderiv
      rw [hd, hd]
      exact hF.antidiag_frames b (D.antidiag b, ξ) ⟨rfl, hξ⟩
  have hσ : σ * σ = 1 := by rcases D.discSign_eq j with h | h <;> rw [hσdef, h] <;> norm_num
  have key : ∀ u : ℂ, tangentMap 𝓘(ℝ, ℂ) ((𝓡 2).prod (𝓡 2)) (D.discChart j) ⟨ξ, u⟩ =
      ⟨D.discChart j ξ, u.re • mfderiv 𝓘(ℝ, ℂ) ((𝓡 2).prod (𝓡 2)) (D.discChart j) ξ (1 : ℂ) +
        (σ * u.im) • mfderiv 𝓘(ℝ, ℂ) ((𝓡 2).prod (𝓡 2)) (D.discChart j) ξ
          ((σ : ℂ) * Complex.I)⟩ := fun u => by
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    show mfderiv 𝓘(ℝ, ℂ) ((𝓡 2).prod (𝓡 2)) (D.discChart j) ξ u = _
    have hu : u = u.re • (1 : ℂ) + (σ * u.im) • ((σ : ℂ) * Complex.I) := by
      apply Complex.ext
      · simp
      · simp only [Complex.add_im, Complex.smul_im, Complex.one_im, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, smul_eq_mul]
        linear_combination -(u.im) * hσ
    conv_lhs => rw [hu]
    exact (map_add _ _ _).trans (congrArg₂ (· + ·) (map_smul _ _ _) (map_smul _ _ _))
  rw [key, key]
  refine F.surface.mem_frames_of_combination hbase (h.trans_eq ?_)
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- The sphere meets the disc `j` in the circle of radius `1 / R`. -/
theorem sphereMap_endCurve {R : ℝ} (h : D.radius < R) (j : Fin k₁ ⊕ Fin k₂) (t : ℝ) :
    (bidiscBall R (D.radius_pos.trans h)).sphereMap
        (unitPoint ((D.withRadius h.le).endCurve j t)) = D.discChart j (D.circleParam R j t) := by
  have hR : 0 < R := D.radius_pos.trans h
  have hn := D.norm_circleParam hR j t
  obtain ⟨h1, h2, -⟩ := D.discPlain_spec j (D.circleParam_ne_zero hR j t)
    (hn ▸ inv_strictAnti₀ D.radius_pos h)
  rw [D.endCurve_withRadius, sphereMap_unitPoint_smul hR (inv_pos.2 hR)
    (h2.trans (by rw [hn, inv_inv])), h1]

/-- The outward vector along the disc at a point of the end link. -/
theorem exists_outward {R : ℝ} (h : D.radius < R) (j : Fin k₁ ⊕ Fin k₂) (t : ℝ) :
    ∃ a : EuclideanSpace ℝ (Fin 4),
      0 < inner ℝ a (unitPoint ((D.withRadius h.le).endCurve j t) : EuclideanSpace ℝ (Fin 4)) ∧
      (tangentMap (𝓡 4) ((𝓡 2).prod (𝓡 2)) (bidiscBall R (D.radius_pos.trans h)).toFun
          ⟨(unitPoint ((D.withRadius h.le).endCurve j t) : EuclideanSpace ℝ (Fin 4)), a⟩) =
        tangentMap 𝓘(ℝ, ℂ) ((𝓡 2).prod (𝓡 2)) (D.discChart j)
          ⟨D.circleParam R j t, -D.circleParam R j t⟩ := by
  have hR : 0 < R := D.radius_pos.trans h
  set ξ := D.circleParam R j t
  have hn : ‖ξ‖ = R⁻¹ := D.norm_circleParam hR j t
  have h0 : ξ ≠ 0 := D.circleParam_ne_zero hR j t
  have hsmall : ‖ξ‖ < D.radius⁻¹ := hn ▸ inv_strictAnti₀ D.radius_pos h
  have hcurve : HasDerivAt (fun u : ℝ => u⁻¹ • ξ) (-ξ) 1 := by
    simpa using (hasDerivAt_inv (one_ne_zero (α := ℝ))).smul_const ξ
  set P : ℝ → EuclideanSpace ℝ (Fin 4) := fun u =>
    ‖complexCoords.symm (R⁻¹ • D.discPlain j (u⁻¹ • ξ))‖⁻¹ •
      complexCoords.symm (R⁻¹ • D.discPlain j (u⁻¹ • ξ))
  have hgood : ∀ᶠ u : ℝ in 𝓝 1, 1 / 2 ≤ u ∧ ‖u⁻¹ • ξ‖ < D.radius⁻¹ := by
    refine (eventually_ge_nhds (by norm_num)).and ?_
    exact (hcurve.continuousAt.norm).eventually_lt continuousAt_const (by simpa using hsmall)
  have hp : ∀ u : ℝ, 1 / 2 ≤ u → ‖u⁻¹ • ξ‖ < D.radius⁻¹ →
      R⁻¹ • D.discPlain j (u⁻¹ • ξ) ≠ 0 := fun u hu hs =>
    smul_ne_zero (inv_ne_zero hR.ne') (D.discPlain_spec j
      (smul_ne_zero (inv_ne_zero (by linarith)) h0) hs).2.2
  have hP1 : P 1 = (unitPoint ((D.withRadius h.le).endCurve j t) : EuclideanSpace ℝ (Fin 4)) := by
    have h1 := hp 1 (by norm_num) (by simpa using hsmall)
    simp only [P, inv_one, one_smul] at h1 ⊢
    rw [D.endCurve_withRadius, coe_unitPoint_eq h1]
  have hPd : DifferentiableAt ℝ P 1 := by
    have h1 := hp 1 (by norm_num) (by simpa using hsmall)
    have hd : DifferentiableAt ℝ (fun u : ℝ => complexCoords.symm
        (R⁻¹ • D.discPlain j (u⁻¹ • ξ))) 1 :=
      complexCoords.symm.differentiableAt.comp (1 : ℝ)
        (((D.differentiableAt_discPlain j (by simpa using h0) (by simpa using hsmall)).comp (1 : ℝ)
          hcurve.differentiableAt).const_smul R⁻¹)
    have hne : complexCoords.symm (R⁻¹ • D.discPlain j ((1 : ℝ)⁻¹ • ξ)) ≠ 0 := fun e =>
      h1 (complexCoords.symm.map_eq_zero_iff.1 e)
    exact ((hd.norm ℝ hne).inv (norm_ne_zero_iff.2 hne)).smul hd
  have hunit : (fun u => inner ℝ (P u) (P u)) =ᶠ[𝓝 1] fun _ => (1 : ℝ) := by
    filter_upwards [hgood] with u hu
    have hne : complexCoords.symm (R⁻¹ • D.discPlain j (u⁻¹ • ξ)) ≠ 0 := fun e =>
      hp u hu.1 hu.2 (complexCoords.symm.map_eq_zero_iff.1 e)
    rw [real_inner_self_eq_norm_sq, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hne), one_pow]
  have horth : inner ℝ (deriv P 1) (P 1) = 0 := by
    have h1 := (hPd.hasDerivAt.inner ℝ hPd.hasDerivAt).congr_of_eventuallyEq hunit.symm
    have h2 := h1.unique (hasDerivAt_const (1 : ℝ) (1 : ℝ))
    linarith [real_inner_comm (P 1) (deriv P 1)]
  have hγ : HasDerivAt (fun u : ℝ => u • P u) (P 1 + deriv P 1) 1 := by
    exact ((hasDerivAt_id (1 : ℝ)).smul hPd.hasDerivAt).congr_deriv (by simp [add_comm])
  refine ⟨P 1 + deriv P 1, ?_, ?_⟩
  · rw [← hP1, inner_add_left, horth, real_inner_self_eq_norm_sq, hP1, norm_eq_of_mem_sphere]
    norm_num
  · have hb : MDifferentiableAt (𝓡 4) ((𝓡 2).prod (𝓡 2)) (bidiscBall R hR).toFun
        ((fun u : ℝ => u • P u) 1) :=
      (bidiscBall R hR).mdifferentiableAt_toFun (mem_closedBall_zero_iff.2 (by
        show ‖(1 : ℝ) • P 1‖ ≤ 1
        rw [one_smul, hP1, norm_eq_of_mem_sphere]))
    have e1 : tangentMap 𝓘(ℝ, ℝ) (𝓡 4) (fun u : ℝ => u • P u) ⟨1, (1 : ℝ)⟩ =
        ⟨P 1, P 1 + deriv P 1⟩ :=
      (tangentMap_curve hγ).trans (Bundle.TotalSpace.ext (one_smul ℝ _) HEq.rfl)
    rw [← hP1]
    refine (congrArg (tangentMap (𝓡 4) ((𝓡 2).prod (𝓡 2)) (bidiscBall R hR).toFun) e1.symm).trans ?_
    rw [← tangentMap_comp_at _ hb hγ.differentiableAt.mdifferentiableAt]
    have e2 : tangentMap 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun u : ℝ => u⁻¹ • ξ) ⟨1, (1 : ℝ)⟩ = ⟨ξ, -ξ⟩ :=
      (tangentMap_curve hcurve).trans (Bundle.TotalSpace.ext (by simp) HEq.rfl)
    refine Eq.trans ?_ (congrArg (tangentMap 𝓘(ℝ, ℂ) ((𝓡 2).prod (𝓡 2)) (D.discChart j)) e2)
    rw [← tangentMap_comp_at _ ((D.contMDiff_discChart j).mdifferentiableAt (by simp))
      hcurve.differentiableAt.mdifferentiableAt]
    refine tangentMap_congr_curve ?_
    filter_upwards [hgood] with u hu
    have hu0 : 0 < u := by linarith [hu.1]
    obtain ⟨s1, s2, s3⟩ := D.discPlain_spec j (smul_ne_zero (inv_ne_zero hu0.ne') h0) hu.2
    have hne := hp u hu.1 hu.2
    show (bidiscBall R hR).toFun (u • P u) = D.discChart j (u⁻¹ • ξ)
    rw [show P u = (unitPoint (R⁻¹ • D.discPlain j (u⁻¹ • ξ)) : EuclideanSpace ℝ (Fin 4)) from
      (coe_unitPoint_eq hne).symm, bidiscBall_toFun_smul_unitPoint hR hu.1 hne, ← s1,
      bidiscRadius_smul (inv_nonneg.2 hR.le), s2, norm_smul, norm_inv,
      Real.norm_of_nonneg hu0.le, hn, smul_smul,
      show u * R / (R⁻¹ * (u⁻¹ * R⁻¹)⁻¹) * R⁻¹ = 1 by field_simp, one_smul]

/-- The framing of the end link is the constant normal field of the discs. -/
theorem sphereMap_endVec_mem (hF : D.IsNormalFilling F) {R : ℝ} (h : D.radius < R)
    (j : Fin k₁ ⊕ Fin k₂) (t : ℝ) :
    tangentMap (𝓡 3) ((𝓡 2).prod (𝓡 2)) (bidiscBall R (D.radius_pos.trans h)).sphereMap
        (tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 3) unitPoint
          ⟨(D.withRadius h.le).endCurve j t, (D.withRadius h.le).endVec j t⟩) ∈
      F.surface.normal := by
  have hR : 0 < R := D.radius_pos.trans h
  set ξ := D.circleParam R j t with hξdef
  have hn : ‖ξ‖ = R⁻¹ := D.norm_circleParam hR j t
  have h0 : ξ ≠ 0 := D.circleParam_ne_zero hR j t
  have hsmall : ‖ξ‖ < D.radius⁻¹ := hn ▸ inv_strictAnti₀ D.radius_pos h
  have hne0 : (D.withRadius h.le).endCurve j t ≠ 0 := by
    rw [D.endCurve_withRadius]
    exact smul_ne_zero (inv_ne_zero hR.ne') (D.discPlain_spec j h0 hsmall).2.2
  rcases j with a | b
  · obtain ⟨hne, -⟩ := endHeight_dominated (D.fibre_lt a) h0 hsmall
    set d := D.fibre a
    set v := D.fibreVec a
    have hden : HasDerivAt (fun z : ℂ => ξ * ((d + z * v) * conj ξ + 1)) (ξ * (v * conj ξ)) 0 := by
      simpa using (((((hasDerivAt_id (0 : ℂ)).mul_const v).const_add d).mul_const
        (conj ξ)).add_const 1).const_mul ξ
    have hnum : HasDerivAt (fun z : ℂ => (ξ - (d + z * v)) * conj ξ) (-v * conj ξ) 0 := by
      simpa using ((((hasDerivAt_id (0 : ℂ)).mul_const v).const_add d).const_sub ξ).mul_const
        (conj ξ)
    have hH : HasDerivAt (fun u : ℝ => endHeight ξ (d + u * v))
        (-(1 + ξ * conj ξ) * conj ξ / (ξ * (d * conj ξ + 1) ^ 2) * v) 0 := by
      have h1 := hnum.div hden (by simpa using mul_ne_zero h0 hne)
      refine (HasDerivAt.comp_ofReal (z := (0 : ℝ)) (by simpa using h1)).congr_deriv ?_
      obtain ⟨m, hm⟩ : ∃ m, d * conj ξ + 1 = m := ⟨_, rfl⟩
      rw [hm] at hne ⊢
      field_simp
      subst hm
      ring
    have hγ : HasDerivAt (fun u : ℝ => R⁻¹ • ((ξ⁻¹, endHeight ξ (d + u * v)) : ℂ × ℂ))
        ((D.withRadius h.le).endVec (.inl a) t) 0 := by
      refine (((hasDerivAt_const (0 : ℝ) ξ⁻¹).prodMk hH).const_smul R⁻¹).congr_deriv ?_
      refine Prod.ext (by simp [endVec]) ?_
      simp only [Prod.smul_mk, endVec, withRadius, Complex.real_smul, Complex.ofReal_inv]
      rw [hξdef]
      simp only [circleParam, EndLinkModel.circleAt, discSign, Sum.elim_inl]
      ring
    have hδ : HasDerivAt (fun u : ℝ => ((ξ, d + u * v) : ℂ × ℂ)) ((0, v) : ℂ × ℂ) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) ξ).prodMk
        ((((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const v).const_add d)
    have h00 : (D.withRadius h.le).endCurve (.inl a) t =
        (fun u : ℝ => R⁻¹ • ((ξ⁻¹, endHeight ξ (d + u * v)) : ℂ × ℂ)) 0 := by
      rw [D.endCurve_withRadius]
      simp [discPlain, d, ξ]
    rw [h00, tangentMap_sphereMap_unitPoint hR hγ (by simpa only [← h00] using hne0) hδ
      (x := (ξ, D.fibre a)) (by simp [d])
      (contMDiff_fibreEndChart.mdifferentiableAt (by simp)) ?_]
    · exact hF.fibre_normal a (ξ, D.fibre a) ⟨hsmall, rfl⟩
    · have hev : ∀ᶠ u : ℝ in 𝓝 0, 4 * (‖d + u * v‖ + 1) < D.radius := by
        refine ContinuousAt.eventually_lt (by fun_prop) continuousAt_const ?_
        simpa using D.fibre_lt a
      filter_upwards [hev] with u hu
      obtain ⟨hne', hdom⟩ := endHeight_dominated hu h0 hsmall
      rw [sphereMap_unitPoint_smul hR (inv_pos.2 hR), plainChart_eq_fibreEndChart h0 hne']
      rw [bidiscRadius_eq_fst hdom, norm_inv, hn, inv_inv]
  · set s := D.antidiag b
    set v := D.antidiagVec b
    have hδ : HasDerivAt (fun u : ℝ => ((s + u * v, ξ) : ℂ × ℂ)) ((v, 0) : ℂ × ℂ) 0 := by
      simpa using ((((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const v).const_add s).prodMk
        (hasDerivAt_const (0 : ℝ) ξ)
    have hγ : HasDerivAt (fun u : ℝ => R⁻¹ • ((s + u * v, ξ⁻¹) : ℂ × ℂ))
        ((D.withRadius h.le).endVec (.inr b) t) 0 := by
      have h1 : HasDerivAt (fun u : ℝ => ((s + u * v, ξ⁻¹) : ℂ × ℂ)) ((v, 0) : ℂ × ℂ) 0 := by
        simpa using ((((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const v).const_add s).prodMk
          (hasDerivAt_const (0 : ℝ) ξ⁻¹)
      refine (h1.const_smul R⁻¹).congr_deriv ?_
      simp [endVec, withRadius, v, Complex.real_smul]
    have h00 : (D.withRadius h.le).endCurve (.inr b) t =
        (fun u : ℝ => R⁻¹ • ((s + u * v, ξ⁻¹) : ℂ × ℂ)) 0 := by
      rw [D.endCurve_withRadius]
      simp [discPlain, s, ξ]
    rw [h00, tangentMap_sphereMap_unitPoint hR hγ (by simpa only [← h00] using hne0) hδ
      (x := (D.antidiag b, ξ)) (by simp [s])
      (contMDiff_sectionEndChart.mdifferentiableAt (by simp)) ?_]
    · exact hF.antidiag_normal b (D.antidiag b, ξ) ⟨rfl, hsmall⟩
    · have hev : ∀ᶠ u : ℝ in 𝓝 0, 2 * ‖s + u * v‖ < R := by
        refine ContinuousAt.eventually_lt (by fun_prop) continuousAt_const ?_
        simp only [Complex.ofReal_zero, zero_mul, add_zero]
        linarith [D.antidiag_lt b, norm_nonneg s]
      filter_upwards [hev] with u hu
      rw [sphereMap_unitPoint_smul hR (inv_pos.2 hR), plainChart_eq_sectionEndChart h0]
      rw [bidiscRadius_eq_snd, norm_inv, hn, inv_inv]
      show 2 * ‖s + u * v‖ ≤ ‖ξ⁻¹‖
      rw [norm_inv, hn, inv_inv]
      exact hu.le

/-- **A normal filling crosses a large bidisc sphere along an end link.** -/
theorem crosses_bidiscBall (hF : D.IsNormalFilling F) {R : ℝ} (h : D.radius < R) {K : SphereLink}
    (hK : (D.withRadius h.le).IsEndLink K) :
    F.surface.Crosses (bidiscBall R (D.radius_pos.trans h)) K := by
  have hR : 0 < R := D.radius_pos.trans h
  have hlt : R⁻¹ < D.radius⁻¹ := inv_strictAnti₀ D.radius_pos h
  refine ⟨Subset.antisymm ?_ ?_, fun v hv => ?_, ?_⟩
  · rintro _ ⟨hx, p, rfl⟩
    obtain ⟨z, hz⟩ := image_bidiscBall_subset hR (mem_image_of_mem
      (bidiscBall R hR).toFun (sphere_subset_closedBall p.2))
    have hzR : bidiscRadius z = R :=
      (mem_range_bidiscBall_sphereMap_iff hR z).1 ⟨p, hz.symm⟩
    change plainChart z = (bidiscBall R hR).sphereMap p at hz
    rw [← hz] at hx ⊢
    obtain ⟨j, ξ, hξ, he⟩ := exists_carrier_eq hF hx fun w hw => by
      rw [plainChart_injective hw, hzR]
      exact h
    have h0 : ξ ≠ 0 := fun e => D.discChart_zero_notMem j ⟨z, by rw [← e, he]⟩
    obtain ⟨s1, s2, -⟩ := D.discPlain_spec j h0 hξ
    have hzd : D.discPlain j ξ = z := plainChart_injective (s1.trans he)
    rw [hzd, hzR] at s2
    obtain ⟨t, ht⟩ := D.exists_circleParam_eq hR j (inv_eq_iff_eq_inv.1 s2.symm)
    refine ⟨unitPoint ((D.withRadius h.le).endCurve j t), ⟨⟨_, (1 : ℝ) •
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => unitPoint ((D.withRadius h.le).endCurve j s)) t (1 : ℝ)⟩,
      by rw [hK.1]; exact ⟨j, t, 1, one_pos, rfl⟩, rfl⟩, ?_⟩
    rw [sphereMap_endCurve h, ht, he]
  · rintro _ ⟨p, ⟨v, hv, rfl⟩, rfl⟩
    rw [hK.1] at hv
    obtain ⟨j, t, c, -, rfl⟩ := hv
    refine ⟨?_, mem_range_self _⟩
    show (bidiscBall R hR).sphereMap (unitPoint _) ∈ _
    rw [sphereMap_endCurve h]
    exact discChart_mem hF j ((D.norm_circleParam hR j t).trans_lt hlt)
  · rw [hK.1] at hv
    obtain ⟨j, t, c, hc, rfl⟩ := hv
    obtain ⟨a, ha, he⟩ := exists_outward h j t
    refine ⟨a, ha, ?_⟩
    have hsmall : ‖D.circleParam R j t‖ < D.radius⁻¹ :=
      (D.norm_circleParam hR j t).trans_lt hlt
    have hcur := mem_frames_discChart hF j hsmall (α := -D.circleParam R j t)
      (β := c • -((D.discSign j : ℂ) * Complex.I * D.circleParam R j t)) ?_
    · have hd : DifferentiableAt ℝ ((D.withRadius h.le).endCurve j) t := by
        rw [funext fun s => D.endCurve_withRadius h.le j s]
        exact ((D.differentiableAt_discPlain j (D.circleParam_ne_zero hR j t) hsmall).comp t
          (D.hasDerivAt_circleParam R j t).differentiableAt).const_smul R⁻¹
      have hu : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓡 3) unitPoint
          ((D.withRadius h.le).endCurve j t) := by
        refine (contMDiffOn_unitPoint.contMDiffAt (isOpen_ne.mem_nhds ?_)).mdifferentiableAt
          (by simp)
        rw [D.endCurve_withRadius]
        exact smul_ne_zero (inv_ne_zero hR.ne')
          (D.discPlain_spec j (D.circleParam_ne_zero hR j t) hsmall).2.2
      have hm : mfderiv (𝓡 3) ((𝓡 2).prod (𝓡 2)) (bidiscBall R hR).sphereMap
          (unitPoint ((D.withRadius h.le).endCurve j t))
            (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => unitPoint ((D.withRadius h.le).endCurve j s)) t
              (1 : ℝ)) =
          mfderiv 𝓘(ℝ, ℂ) ((𝓡 2).prod (𝓡 2)) (D.discChart j) (D.circleParam R j t)
            (-((D.discSign j : ℂ) * Complex.I * D.circleParam R j t)) := by
        refine (mfderiv_comp_apply (f := fun s => unitPoint ((D.withRadius h.le).endCurve j s)) t
          ((bidiscBall R hR).mdifferentiableAt_sphereMap _) (hu.comp t hd.mdifferentiableAt)
          (1 : ℝ)).symm.trans ?_
        rw [show (bidiscBall R hR).sphereMap ∘
            (fun s => unitPoint ((D.withRadius h.le).endCurve j s)) =
          D.discChart j ∘ D.circleParam R j from funext fun s => sphereMap_endCurve h j s]
        refine (mfderiv_comp_apply t ((D.contMDiff_discChart j).mdifferentiableAt (by simp))
          (D.hasDerivAt_circleParam R j t).differentiableAt.mdifferentiableAt (1 : ℝ)).trans ?_
        rw [mfderiv_eq_fderiv, (D.hasDerivAt_circleParam R j t).hasFDerivAt.fderiv]
        exact congrArg _ (one_smul ℝ _)
      refine (Prod.ext ?_ ?_ : _ = (_, _)) ▸ hcur
      · exact he.symm
      · refine Bundle.TotalSpace.ext (sphereMap_endCurve h j t).symm (heq_of_eq ?_)
        exact (map_smul _ _ _).trans ((congrArg (c • ·) hm.symm).trans (map_smul _ _ _).symm)
    · have hξ : 0 < Complex.normSq (D.circleParam R j t) :=
        Complex.normSq_pos.2 (D.circleParam_ne_zero hR j t)
      have hval : (conj (-D.circleParam R j t) *
          (c • -((D.discSign j : ℂ) * Complex.I * D.circleParam R j t))).im =
          c * D.discSign j * Complex.normSq (D.circleParam R j t) := by
        simp [Complex.normSq_apply, Complex.real_smul]
        ring
      rw [hval]
      rcases D.discSign_eq j with hs | hs <;> rw [hs] <;> nlinarith
  · rintro _ ⟨v, hv, rfl⟩
    rw [hK.2] at hv
    obtain ⟨j, t, rfl⟩ := hv
    exact sphereMap_endVec_mem hF h j t

/-- **Outside a large bidisc a normal surface consists of the discs.** -/
theorem carrier_sdiff_bidiscBall (hF : D.IsNormalFilling F) {R : ℝ} (h : D.radius < R) :
    F.surface.carrier \ (bidiscBall R (D.radius_pos.trans h)).toFun '' Metric.ball 0 1 =
      ⋃ j, D.discChart j '' closedBall 0 R⁻¹ := by
  have hR : 0 < R := D.radius_pos.trans h
  have hlt : R⁻¹ < D.radius⁻¹ := inv_strictAnti₀ D.radius_pos h
  ext x
  constructor
  · rintro ⟨hx, hn⟩
    have hge : ∀ z, plainChart z = x → R ≤ bidiscRadius z := fun z hz =>
      not_lt.1 fun hl => hn (hz ▸ (mem_image_bidiscBall_ball_iff hR z).2 hl)
    obtain ⟨j, ξ, hξ, rfl⟩ := exists_carrier_eq hF hx fun z hz => h.trans_le (hge z hz)
    refine mem_iUnion.2 ⟨j, ξ, mem_closedBall_zero_iff.2 ?_, rfl⟩
    rcases eq_or_ne ξ 0 with rfl | h0
    · simpa using hR.le
    · obtain ⟨s1, s2, -⟩ := D.discPlain_spec j h0 hξ
      exact (le_inv_comm₀ hR (norm_pos_iff.2 h0)).1 (s2 ▸ hge _ s1)
  · intro hx
    obtain ⟨j, ξ, hξ, rfl⟩ := mem_iUnion.1 hx
    rw [mem_closedBall_zero_iff] at hξ
    refine ⟨discChart_mem hF j (hξ.trans_lt hlt), fun hb => ?_⟩
    obtain ⟨z, hz⟩ := image_bidiscBall_subset hR (image_mono ball_subset_closedBall hb)
    have hzR := (mem_image_bidiscBall_ball_iff hR z).1 (hz ▸ hb)
    have h0 : ξ ≠ 0 := fun e => D.discChart_zero_notMem j ⟨z, by rw [← e]; exact hz⟩
    obtain ⟨s1, s2, -⟩ := D.discPlain_spec j h0 (hξ.trans_lt hlt)
    rw [← plainChart_injective (s1.trans hz.symm), s2] at hzR
    exact absurd hzR (not_lt.2 ((le_inv_comm₀ (norm_pos_iff.2 h0) hR).1 hξ))

end EndData

end SphereSquare

end Lasagna

end
