/-
A knot of Euclidean 3-space that bounds an embedded bordism equivalent to the disc is unknotted.
-/
import Canon.Lemmas.Bordism.CollarCurves
import Canon.Lemmas.Bordism.TwoDim
import Canon.Lemmas.Knot.SpanningDisc

/-!
# Knots that bound an embedded disc, in the language of bordisms

Let `W` be a two-dimensional bordism from the empty manifold to the circle which is equivalent
to the standard disc (`BordismB.disc`), and let `e` be a smooth injective map of `W` into `ℝ³`
with injective differential whose restriction to the bottom of the collar of the circle is a
knot `K`, with its own parametrisation.  Then `K` is isotopic to the unknot
(`Knot.isotopic_unknot_of_equiv_disc`).

The equivalence with the disc and the standard embedding of the disc in the plane turn `e`
into a smooth embedding of a neighbourhood of a closed round disc of the plane, whose boundary
circle is a level circle of the collar; the knot is isotopic to the image of that circle through
the level circles of the collar (`BordismB.deriv_comp_outCollar_exp_ne_zero`), and the image of
the circle is unknotted because it bounds the image of the round disc
(`Knot.SpanningDisc.exists_isotopic_flat`).  The map is extended from the closed disc to the
plane by composing it with a smooth map of the plane into the closed unit disc which is a
scaling near that disc (`BordismB.exists_contDiff_scale_near_closedBall`).
-/

open Set Filter Topology
open scoped ContDiff Manifold

namespace BordismB

/-- A smooth self-map of the plane with values in the closed unit disc which is the scaling by
`r` near the closed unit disc, for `0 < r < 1`. -/
theorem exists_contDiff_scale_near_closedBall {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ c : ℂ → ℂ, ContDiff ℝ ∞ c ∧ (∀ w, ‖c w‖ ≤ 1) ∧
      ∀ w ∈ Metric.closedBall (0 : ℂ) 1, c =ᶠ[𝓝 w] fun w => (r : ℂ) * w := by
  have hR : 1 < 1 / r ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  set m : ℝ := (1 + 1 / r ^ 2) / 2 with hm
  have hm1 : 1 < m := by rw [hm]; linarith
  have hmR : m < 1 / r ^ 2 := by rw [hm]; linarith
  obtain ⟨χ, hχ⟩ : ∃ χ : ℂ → ℝ, χ = fun w =>
      Real.smoothTransition ((1 / r ^ 2 - ‖w‖ ^ 2) / (1 / r ^ 2 - m)) := ⟨_, rfl⟩
  have hχw : ∀ w, χ w = Real.smoothTransition ((1 / r ^ 2 - ‖w‖ ^ 2) / (1 / r ^ 2 - m)) :=
    fun w => by rw [hχ]
  have hχsm : ContDiff ℝ ∞ χ := by
    rw [hχ]
    exact Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)
  have hχ0 : ∀ w, 0 ≤ χ w := fun w => by rw [hχw]; exact Real.smoothTransition.nonneg _
  have hχ1 : ∀ w, χ w ≤ 1 := fun w => by rw [hχw]; exact Real.smoothTransition.le_one _
  refine ⟨fun w => ((χ w * r : ℝ) : ℂ) * w, ?_, fun w => ?_, fun w hw => ?_⟩
  · exact (Complex.ofRealCLM.contDiff.comp (hχsm.mul contDiff_const)).mul contDiff_id
  · show ‖((χ w * r : ℝ) : ℂ) * w‖ ≤ 1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (hχ0 w) hr0.le)]
    by_cases hw : 1 / r ^ 2 ≤ ‖w‖ ^ 2
    · have h0 : χ w = 0 := by
        rw [hχw]
        refine Real.smoothTransition.zero_of_nonpos ?_
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      rw [h0, zero_mul, zero_mul]
      exact zero_le_one
    · rw [not_le] at hw
      have h3 : r * ‖w‖ ≤ 1 := by
        have h4 : (r * ‖w‖) ^ 2 ≤ 1 := by
          rw [mul_pow]
          rw [lt_div_iff₀ (by positivity)] at hw
          nlinarith
        have h5 : 0 ≤ r * ‖w‖ := by positivity
        nlinarith
      calc χ w * r * ‖w‖ = χ w * (r * ‖w‖) := by ring
        _ ≤ 1 * 1 := mul_le_mul (hχ1 w) h3 (by positivity) zero_le_one
        _ = 1 := one_mul 1
  · have hopen : IsOpen {w : ℂ | ‖w‖ ^ 2 < m} :=
      isOpen_lt (continuous_norm.pow 2) continuous_const
    have hwm : w ∈ {w : ℂ | ‖w‖ ^ 2 < m} := by
      rw [Metric.mem_closedBall, dist_zero_right] at hw
      show ‖w‖ ^ 2 < m
      nlinarith [norm_nonneg w]
    filter_upwards [hopen.mem_nhds hwm] with z hz
    have h1 : χ z = 1 := by
      rw [hχw]
      refine Real.smoothTransition.one_of_one_le ?_
      rw [le_div_iff₀ (by linarith)]
      have hz' : ‖z‖ ^ 2 < m := hz
      linarith
    show ((χ z * r : ℝ) : ℂ) * z = (r : ℂ) * z
    rw [h1, one_mul]

variable {W : BordismB (ClosedOrientedManifold.empty 1) circle}
  {e : W.carrier → EuclideanSpace ℝ (Fin 3)}

/-- The circle of the out-collar at a level `σ` is mapped by a smooth map with injective
differential to a curve with nowhere vanishing velocity. -/
theorem deriv_comp_outCollar_exp_ne_zero
    (he : ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ e)
    (himm : ∀ x, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) e x))
    (σ θ : ℝ) :
    deriv (fun θ' : ℝ => e (W.outCollar (Manifold.halfLineMk σ, Circle.exp θ'))) θ ≠ 0 := by
  intro hd
  obtain ⟨ι, hι⟩ : ∃ ι : ℝ → EuclideanHalfSpace 1 × Circle,
      ι = fun θ' => (Manifold.halfLineMk σ, Circle.exp θ') := ⟨_, rfl⟩
  have hιsm : ContMDiff 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod (𝓡 1)) ∞ ι := by
    rw [hι]
    exact contMDiff_const.prodMk contMDiff_circleExp
  have hιd : MDifferentiableAt 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod (𝓡 1)) ι θ := hιsm.mdifferentiableAt (by simp)
  have hιinj : Function.Injective (mfderiv 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod (𝓡 1)) ι θ) := by
    have h1 : Function.Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ) :=
      ((Manifold.isLocalDiffeomorph_circleExp (n := ∞) θ).bijective_mfderiv (by simp)).1
    have h2 : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (Prod.snd ∘ ι) θ =
        (mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡 1) Prod.snd (ι θ)).comp
          (mfderiv 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod (𝓡 1)) ι θ) :=
      mfderiv_comp θ mdifferentiableAt_snd hιd
    have h3 : (Prod.snd ∘ ι : ℝ → Circle) = Circle.exp := by rw [hι]; rfl
    rw [h3] at h2
    rw [h2] at h1
    exact Function.Injective.of_comp h1
  have hcd : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) W.outCollar (ι θ) :=
    W.isLocalDiffeomorph_outCollar.contMDiff.mdifferentiableAt (by simp)
  have hcinj : Function.Injective (mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) W.outCollar (ι θ)) :=
    ((W.isLocalDiffeomorph_outCollar (ι θ)).bijective_mfderiv (by simp)).1
  have hed : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) e (W.outCollar (ι θ)) :=
    he.mdifferentiableAt (by simp)
  have hcιd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (W.outCollar ∘ ι) θ := hcd.comp θ hιd
  have hinj : Function.Injective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (e ∘ (W.outCollar ∘ ι)) θ) := by
    rw [mfderiv_comp θ hed hcιd, mfderiv_comp θ hcd hιd]
    exact (himm _).comp (hcinj.comp hιinj)
  have hT : (e ∘ (W.outCollar ∘ ι)) =
      fun θ' : ℝ => e (W.outCollar (Manifold.halfLineMk σ, Circle.exp θ')) := by
    funext θ'
    rw [hι]
    rfl
  rw [hT, mfderiv_eq_fderiv] at hinj
  have h0 : fderiv ℝ (fun θ' : ℝ => e (W.outCollar (Manifold.halfLineMk σ, Circle.exp θ'))) θ 1 =
      fderiv ℝ (fun θ' : ℝ => e (W.outCollar (Manifold.halfLineMk σ, Circle.exp θ'))) θ 0 := by
    rw [map_zero, fderiv_apply_one_eq_deriv, hd]
  exact (one_ne_zero : (1 : ℝ) ≠ 0) (hinj h0)

end BordismB

namespace Knot

open BordismB

/-- **A knot which bounds a smooth disc is trivial.**  Let `W` be a bordism from the empty
manifold to the circle which is equivalent to the disc, and let `e` be a smooth injective map of
`W` into `ℝ³` with injective differential, whose restriction to the boundary circle is the knot
`K`.  Then `K` is isotopic to the unknot. -/
theorem isotopic_unknot_of_equiv_disc {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {W : BordismB (ClosedOrientedManifold.empty 1) circle}
    {e : W.carrier → EuclideanSpace ℝ (Fin 3)}
    (he : ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ e) (hinj : Function.Injective e)
    (himm : ∀ x, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) e x))
    (hK : ∀ t : ℝ, e (W.outCollar (Manifold.halfLineMk 0, Circle.exp t)) = K 0 t)
    (hW : W.Equiv disc) : K.IsotopicB unknot := by
  obtain ⟨ψ, -, -, ε, hε, hψ⟩ := hW
  obtain ⟨ι, hι, hrange, hcollar⟩ := disc_spec
  -- the level of the collar and the radius of the corresponding circle of the disc
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℝ, s₀ = ε / 2 := ⟨_, rfl⟩
  have hs₀0 : 0 < s₀ := by rw [hs₀]; linarith
  have hs₀ε : s₀ < ε := by rw [hs₀]; linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 1 - Real.arctan s₀ / Real.pi := ⟨_, rfl⟩
  have hr1 : r < 1 := by
    rw [hr]
    have := div_pos (Real.arctan_pos.2 hs₀0) Real.pi_pos
    linarith
  have hr0 : 0 < r := by
    rw [hr]
    have h1 : Real.arctan s₀ / Real.pi < 1 := by
      rw [div_lt_one Real.pi_pos]
      linarith [Real.arctan_lt_pi_div_two s₀, Real.pi_pos]
    linarith
  obtain ⟨c, hc, hc1, hcnear⟩ := exists_contDiff_scale_near_closedBall hr0 hr1
  have hceq : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, c w = (r : ℂ) * w := fun w hw =>
    (hcnear w hw).eq_of_nhds
  -- the disc in the plane, scaled into the standard disc
  have hex : ∀ w : ℂ, ∃ x : disc.carrier, ι x = c w := fun w => by
    have h1 : c w ∈ Set.range ι := by
      rw [hrange]
      exact mem_closedBall_zero_iff.2 (hc1 w)
    exact h1
  choose g hg using hex
  have hιg : ι ∘ g = c := funext hg
  have hgsm : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ g := fun w =>
    hι.2.2.1 𝓘(ℝ, ℂ) g w (by rw [hιg]; exact hc.contMDiff.contMDiffAt)
  obtain ⟨d, hd⟩ : ∃ d : ℂ → EuclideanSpace ℝ (Fin 3), d = fun w => e (ψ.symm (g w)) := ⟨_, rfl⟩
  have hdm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ d := by
    rw [hd]
    exact he.comp (ψ.symm.contMDiff.comp hgsm)
  have hdsm : ContDiff ℝ ∞ d := contMDiff_iff_contDiff.1 hdm
  have hdinj : Set.InjOn d (Metric.closedBall 0 1) := by
    intro w hw w' hw' h
    rw [hd] at h
    have h1 : g w = g w' := ψ.symm.injective (hinj h)
    have h2 : c w = c w' := by rw [← hg w, ← hg w', h1]
    rw [hceq w hw, hceq w' hw'] at h2
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr0.ne') h2
  have hdimm : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, Function.Injective (fderiv ℝ d w) := by
    intro w hw
    -- the differential of the scaling
    have hcd : Function.Injective (fderiv ℝ c w) := by
      have h1 : HasFDerivAt (fun w : ℂ => (r : ℂ) * w) (ContinuousLinearMap.mul ℝ ℂ (r : ℂ)) w :=
        (ContinuousLinearMap.mul ℝ ℂ (r : ℂ)).hasFDerivAt
      rw [(hcnear w hw).fderiv_eq, h1.fderiv]
      intro a b hab
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr0.ne') hab
    have hgd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡∂ 2) g w := hgsm.mdifferentiableAt (by simp)
    have hιd : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ι (g w) := hι.2.1.mdifferentiableAt (by simp)
    have hginj : Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) g w) := by
      have h2 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ι ∘ g) w =
          (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) ι (g w)).comp (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) g w) :=
        mfderiv_comp w hιd hgd
      rw [hιg, mfderiv_eq_fderiv] at h2
      rw [h2] at hcd
      exact Function.Injective.of_comp hcd
    have hψd : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) ψ.symm (g w) :=
      ψ.symm.contMDiff.mdifferentiableAt (by simp)
    have hψinj : Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ.symm (g w)) :=
      ((ψ.symm.isLocalDiffeomorph (g w)).bijective_mfderiv (by simp)).1
    have hed : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) e (ψ.symm (g w)) :=
      he.mdifferentiableAt (by simp)
    have hψgd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡∂ 2) (ψ.symm ∘ g) w := hψd.comp w hgd
    have hcomp : Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (e ∘ (ψ.symm ∘ g)) w) := by
      rw [mfderiv_comp w hed hψgd, mfderiv_comp w hψd hgd]
      exact (himm _).comp (hψinj.comp hginj)
    have hT : (e ∘ (ψ.symm ∘ g)) = d := by rw [hd]; rfl
    rwa [hT, mfderiv_eq_fderiv] at hcomp
  -- the boundary circle of the disc is the collar curve at the level `s₀`
  have hcurve : ∀ t : ℝ, d (Complex.exp (t * Complex.I)) =
      e (W.outCollar (Manifold.halfLineMk s₀, Circle.exp t)) := by
    intro t
    have hp : ((Manifold.halfLineMk s₀, Circle.exp t) :
        EuclideanHalfSpace 1 × circle.carrier).1.1 0 = s₀ :=
      Manifold.halfLineCoord_mk_of_nonneg hs₀0.le
    have h0 : ι (disc.outCollar (Manifold.halfLineMk s₀, Circle.exp t)) =
        (r : ℂ) * Complex.exp (t * Complex.I) := by
      have h3 := hcollar (Manifold.halfLineMk s₀, Circle.exp t)
      have h4 : ((Manifold.halfLineMk s₀, Circle.exp t) :
          EuclideanHalfSpace 1 × Circle).1.1 0 = s₀ :=
        Manifold.halfLineCoord_mk_of_nonneg hs₀0.le
      rw [h4, ← hr, Circle.coe_exp] at h3
      exact h3
    have h1 : g (Complex.exp (t * Complex.I)) =
        disc.outCollar (Manifold.halfLineMk s₀, Circle.exp t) := by
      apply hι.1
      rw [hg, hceq _ (by simp [Complex.norm_exp_ofReal_mul_I]), h0]
    have h2 : ψ.symm (disc.outCollar (Manifold.halfLineMk s₀, Circle.exp t)) =
        W.outCollar (Manifold.halfLineMk s₀, Circle.exp t) := by
      rw [← hψ _ (by rw [hp]; exact hs₀ε), ψ.symm_apply_apply]
    rw [hd]
    show e (ψ.symm (g (Complex.exp (t * Complex.I)))) = _
    rw [h1, h2]
  -- the collar curves, from the knot at the level `0` to the level `s₀`
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ → ℝ, τ = fun u => s₀ * ((1 - Real.cos (Real.pi * u)) / 2) := ⟨_, rfl⟩
  have hτsm : ContDiff ℝ ∞ τ := by
    rw [hτ]
    exact contDiff_const.mul ((contDiff_const.sub
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).div_const _)
  have hτ0 : ∀ u, 0 ≤ τ u := fun u => by
    rw [hτ]
    exact mul_nonneg hs₀0.le (by linarith [Real.cos_le_one (Real.pi * u)])
  have hτ_zero : τ 0 = 0 := by
    rw [hτ]
    simp
  have hτ_one : τ 1 = s₀ := by
    rw [hτ]
    simp
  have hjoint := contMDiff_comp_outCollar_exp (W := W) he hτsm hτ0
  have hsm : ∀ u, ContDiff ℝ ∞
      fun θ : ℝ => e (W.outCollar (Manifold.halfLineMk (τ u), Circle.exp θ)) := fun u =>
    contMDiff_iff_contDiff.1 (he.comp (W.isLocalDiffeomorph_outCollar.contMDiff.comp
      (contMDiff_const.prodMk contMDiff_circleExp)))
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      ∀ u i θ, Γ u i θ = e (W.outCollar (Manifold.halfLineMk (τ u), Circle.exp θ)) :=
    ⟨fun u => Link.ofContDiff
      (fun _ θ => e (W.outCollar (Manifold.halfLineMk (τ u), Circle.exp θ))) (fun _ => hsm u)
      (fun _ θ => by
        show e (W.outCollar (Manifold.halfLineMk (τ u), Circle.exp (θ + 2 * Real.pi))) = _
        rw [Circle.periodic_exp θ])
      (fun _ θ => deriv_comp_outCollar_exp_ne_zero he himm (τ u) θ)
      (fun i j a b hab => ⟨Subsingleton.elim i j, by
        have h2 : Circle.exp a = Circle.exp b :=
          (Prod.mk.inj (W.injective_outCollar (hinj hab))).2
        obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h2
        exact ⟨m, by linarith⟩⟩), fun u i θ => rfl⟩
  have hiso : K.IsotopicB (Γ 1) := by
    refine ⟨Γ, fun i => ?_, ?_, rfl⟩
    · have h1 : (fun p : ℝ × ℝ => Γ p.1 i p.2) = fun p : ℝ × ℝ =>
          e (W.outCollar (Manifold.halfLineMk (τ p.1), Circle.exp p.2)) :=
        funext fun p => hΓ p.1 i p.2
      rw [h1]
      exact hjoint
    · refine Link.ext fun i θ => ?_
      rw [hΓ, hτ_zero, hK, Subsingleton.elim i 0]
  -- the disc brings the collar curve to the unknot
  obtain ⟨L', hL', hL'0, -⟩ := SpanningDisc.exists_isotopic_flat (Γ 1) 0 hdsm hdinj hdimm
    (fun t => by rw [hcurve, hΓ, hτ_one])
    (fun j hj => absurd (Subsingleton.elim j 0) hj)
  have hunknot : L' = unknot := by
    refine Link.ext fun i t => ?_
    rw [Subsingleton.elim i 0, hL'0]
    rfl
  exact hiso.trans (hunknot ▸ hL')

end Knot
