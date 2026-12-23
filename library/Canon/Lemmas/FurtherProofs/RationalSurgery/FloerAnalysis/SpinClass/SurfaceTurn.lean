/-
Turns round a point of the surface, in any chart and against a point of a lower circle.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Straightening
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.PointTurning
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.SurfaceSign

/-!
# Turns on the surface

The turns of a function without zeros round an isolated point of a surface are those round it in
any positive chart.  At a point of a lower circle on a Riemann surface which is the level, the
turn between a lift off a small disc and a lift on a disc is the sign of the field at the surface:
it neither depends on the point nor on the circle.

## Main results

* `FloerAnalysis.SpinClass.winds_straightening`: the turns in a straightening chart.
* `FloerAnalysis.SpinClass.LowerFlow.winds_factor_crossing`: the turn at a point of a circle.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric Function PoleDegree EulerVect ComplexConjugate

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass

open _root_.FloerAnalysis _root_.FloerAnalysis.SpinClass
open FurtherProofs.RationalSurgery

/-- The determinant of a linear map of the plane is that of the images of `1` and `i`. -/
theorem det_eq_im (A : ℂ →L[ℝ] ℂ) : A.det = (conj (A 1) * A Complex.I).im := by
  rw [← det_reCLM_smulRight_add]
  congr 1
  refine ContinuousLinearMap.ext fun v => ?_
  conv_lhs => rw [← Complex.re_add_im v]
  simp only [map_add, _root_.add_apply, ContinuousLinearMap.smulRight_apply]
  rw [show ((v.re : ℂ)) = v.re • (1 : ℂ) by simp, show (v.im : ℂ) * Complex.I =
    v.im • Complex.I by simp, map_smul, map_smul]
  simp

/-- A circle about a point is a loop in every larger disc about it. -/
theorem norm_mul_rim {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) : ‖(t : ℂ) * rim θ‖ = t := by
  rw [norm_mul, norm_rim, mul_one, Complex.norm_real, Real.norm_of_nonneg ht]

/-- A circle goes once round. -/
theorem winds_mul_rim {a : ℂ} (ha : a ≠ 0) : Winds (fun θ => a * rim θ) 1 := by
  have hc : Winds (fun _ : ℝ => a) 0 :=
    ⟨fun _ => Complex.log a, continuous_const, fun _ => Complex.exp_log ha, by simp⟩
  simpa using hc.mul winds_rim

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- **The turns in a straightening chart.** -/
theorem winds_straightening {n : ℕ∞} (hn : n ≠ 0) {p : S} {Ψ : OpenPartialHomeomorph S ℂ}
    (hΨ : IsStraightening n p Ψ) {ρ : ℝ} (hρ : 0 < ρ)
    (hρt : closedBall (chartAt ℂ p p) ρ ⊆ (chartAt ℂ p).target) {h : S → ℂ}
    (hh : ContinuousOn h
      (((chartAt ℂ p).symm '' closedBall (chartAt ℂ p p) ρ ∪ Ψ.source) \ {p}))
    (h0 : ∀ q ∈ ((chartAt ℂ p).symm '' closedBall (chartAt ℂ p p) ρ ∪ Ψ.source) \ {p}, h q ≠ 0)
    {m : ℤ} (hm : Winds (fun θ => h ((chartAt ℂ p).symm (chartAt ℂ p p + ρ * rim θ))) m) :
    Winds (fun θ => h (Ψ.symm ((1 + Complex.I) / 2 * rim θ))) m := by
  set φ := chartAt ℂ p
  set u₀ := φ p with hu₀
  have hps : p ∈ φ.source := mem_chart_source ℂ p
  set D := ((φ.symm '' closedBall u₀ ρ) ∪ Ψ.source) \ {p}
  -- the function in the two charts
  set f : ℂ → ℂ := fun ζ => h (φ.symm (u₀ + ζ))
  have hfm : ∀ ζ ∈ closedBall (0 : ℂ) ρ \ {0}, φ.symm (u₀ + ζ) ∈ D := fun ζ hζ => by
    have hb : u₀ + ζ ∈ closedBall u₀ ρ := by simpa [dist_eq_norm] using hζ.1
    refine ⟨Or.inl (mem_image_of_mem _ hb), fun e => hζ.2 ?_⟩
    have e' := congrArg φ (mem_singleton_iff.1 e)
    rw [φ.right_inv (hρt hb), ← hu₀] at e'
    simpa using e'
  have hfc : ContinuousOn f (closedBall (0 : ℂ) ρ \ {0}) :=
    hh.comp (φ.continuousOn_symm.comp (f := fun ζ : ℂ => u₀ + ζ) (by fun_prop)
      fun ζ hζ => hρt (by simpa [dist_eq_norm] using hζ.1)) hfm
  set g : ℂ → ℂ := fun ξ => h (Ψ.symm ξ)
  have hball : ∀ ξ ∈ closedBall (0 : ℂ) (√2 / 2) \ {0}, ξ ∈ Ψ.target ∧ Ψ.symm ξ ∈ D :=
    fun ξ hξ => by
    have hs : √2 < 2 := (Real.sqrt_lt' two_pos).2 (by norm_num)
    have ht : ξ ∈ Ψ.target := hΨ.target_eq ▸ mem_ball_zero_iff.2
      ((mem_closedBall_zero_iff.1 hξ.1).trans_lt (by linarith))
    refine ⟨ht, Or.inr (Ψ.map_target ht), fun e => hξ.2 ?_⟩
    rw [mem_singleton_iff, ← Ψ.right_inv ht, mem_singleton_iff.1 e, hΨ.map_self]
  have hgc : ContinuousOn g (closedBall (0 : ℂ) (√2 / 2) \ {0}) :=
    hh.comp (Ψ.continuousOn_symm.mono fun ξ hξ => (hball ξ hξ).1) fun ξ hξ => (hball ξ hξ).2
  -- the change of coordinates
  set G : ℂ → ℂ := fun ζ => Ψ (φ.symm (u₀ + ζ)) with hG
  have himg : IsOpen (φ '' Ψ.source) :=
    φ.isOpen_image_of_subset_source Ψ.open_source hΨ.source_subset
  have hmem : u₀ ∈ φ '' Ψ.source := mem_image_of_mem _ hΨ.mem_source
  have hd1 : DifferentiableAt ℝ (Ψ ∘ φ.symm) u₀ :=
    (hΨ.contDiffOn_symm.differentiableOn (by exact_mod_cast hn)).differentiableAt
      (himg.mem_nhds hmem)
  have hd2 : DifferentiableAt ℝ (φ ∘ Ψ.symm) 0 :=
    (hΨ.contDiffOn.differentiableOn (by exact_mod_cast hn)).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have h0Ψ : Ψ.symm 0 = p := by rw [← hΨ.map_self, Ψ.left_inv hΨ.mem_source]
  have h00 : (φ ∘ Ψ.symm) 0 = u₀ := congrArg φ h0Ψ
  set A := fderiv ℝ (Ψ ∘ φ.symm) u₀
  set B := fderiv ℝ (φ ∘ Ψ.symm) 0
  have hcomp : A.comp B = ContinuousLinearMap.id ℝ ℂ := by
    have hid : (Ψ ∘ φ.symm) ∘ (φ ∘ Ψ.symm) =ᶠ[𝓝 0] id := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with ξ hξ
      have ht : ξ ∈ Ψ.target := hΨ.target_eq ▸ hξ
      simp only [comp_apply, id_eq, φ.left_inv (hΨ.source_subset (Ψ.map_target ht)),
        Ψ.right_inv ht]
    have hc : HasFDerivAt ((Ψ ∘ φ.symm) ∘ (φ ∘ Ψ.symm)) (A.comp B) 0 :=
      (h00.symm ▸ hd1.hasFDerivAt : HasFDerivAt (Ψ ∘ φ.symm) A ((φ ∘ Ψ.symm) 0)).comp 0
        hd2.hasFDerivAt
    exact (hc.congr_of_eventuallyEq hid.symm).unique (hasFDerivAt_id 0)
  have hdet : 0 < ((1 : ℤ) : ℝ) * (conj (A 1) * A Complex.I).im := by
    rw [Int.cast_one, one_mul, ← det_eq_im]
    have e : A.det * B.det = 1 := by
      rw [← LinearMap.det_id (A := ℝ) (M := ℂ)]
      exact (LinearMap.det_comp (A : ℂ →ₗ[ℝ] ℂ) (B : ℂ →ₗ[ℝ] ℂ)).symm.trans
        (congrArg (fun T : ℂ →L[ℝ] ℂ => LinearMap.det (T : ℂ →ₗ[ℝ] ℂ)) hcomp)
    exact pos_of_mul_pos_left (e.symm ▸ one_pos) (hΨ.det_pos 0 (mem_ball_self one_pos)).le
  have hA : HasFDerivAt G A 0 := by
    have h2 : HasFDerivAt (fun ζ : ℂ => u₀ + ζ) (ContinuousLinearMap.id ℝ ℂ) 0 :=
      (hasFDerivAt_id 0).const_add u₀
    exact (by simpa using hd1.hasFDerivAt : HasFDerivAt (Ψ ∘ φ.symm) A
      ((fun ζ : ℂ => u₀ + ζ) 0)).comp 0 h2
  set U : Set ℂ := {ζ | u₀ + ζ ∈ φ '' Ψ.source}
  have hU : U ∈ 𝓝 (0 : ℂ) :=
    (himg.preimage (by fun_prop : Continuous fun ζ : ℂ => u₀ + ζ)).mem_nhds (by simpa using hmem)
  have hGc : ContinuousOn G U := hΨ.contDiffOn_symm.continuousOn.comp
    (f := fun ζ : ℂ => u₀ + ζ) (by fun_prop) fun ζ hζ => hζ
  have hG0 : G 0 = 0 := by simp [hG, hu₀, φ.left_inv hps, hΨ.map_self]
  obtain ⟨t, ⟨hne, hw⟩, ⟨htρ, hin⟩, ht⟩ := ((eventually_winds_fderiv hU hGc hA
    (σ := 1) (Or.inl rfl) hdet).and ((((eventually_nhdsWithin_of_eventually_nhds
      (eventually_le_nhds hρ))).and (show ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ θ,
        (t : ℂ) * rim θ ∈ U ∧ ‖G (t * rim θ)‖ ≤ √2 / 2 from by
      have hGn : ∀ᶠ ζ in 𝓝 (0 : ℂ), ζ ∈ U ∧ ‖G ζ‖ ≤ √2 / 2 :=
        (eventually_mem_set.2 hU).and ((hA.continuousAt.norm.eventually_le_const
          (show ‖G 0‖ < √2 / 2 by rw [hG0, norm_zero]; positivity)))
      obtain ⟨r, hr, hrG⟩ := Metric.eventually_nhds_iff.1 hGn
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)] with t ht
        htr θ
      refine hrG ?_
      rw [dist_zero_right, norm_mul_rim (le_of_lt ht)]
      exact htr)).and self_mem_nhdsWithin)).exists
  replace ht : 0 < t := ht
  simp only [zero_add, hG0, sub_zero] at hne hw
  -- the turns
  have hsmall : Winds (fun θ => f (t * rim θ)) m := by
    simpa using winds_comp_punctured hfc (fun ζ hζ => h0 _ (hfm ζ hζ)) hρ le_rfl
      (n := m) hm (η := fun θ => (t : ℂ) * rim θ) (fun θ => by simp only [periodic_rim θ])
      (fun θ => (norm_mul_rim ht.le θ).le.trans htρ)
      (winds_mul_rim (Complex.ofReal_ne_zero.2 ht.ne'))
  have hη : ∀ θ, ‖(1 + Complex.I) / 2 * rim θ‖ = √2 / 2 := fun θ => by
    rw [norm_mul, norm_rim, mul_one, norm_div, Complex.norm_def,
      show Complex.normSq (1 + Complex.I) = 2 by norm_num [Complex.normSq_apply]]
    norm_num
  have hr : 0 < √2 / 2 := by positivity
  obtain ⟨k, hk⟩ := exists_winds (g := fun θ => g ((√2 / 2 : ℝ) * rim θ))
    (hgc.comp_continuous (by fun_prop [rim]) fun θ =>
      ⟨mem_closedBall_zero_iff.2 (norm_mul_rim hr.le θ).le, fun e => by
        have := norm_mul_rim hr.le θ
        rw [mem_singleton_iff.1 e, norm_zero] at this
        linarith⟩)
    (fun θ => h0 _ (hball _ ⟨mem_closedBall_zero_iff.2 (norm_mul_rim hr.le θ).le, fun e => by
      have := norm_mul_rim hr.le θ
      rw [mem_singleton_iff.1 e, norm_zero] at this
      linarith⟩).2) (fun θ => by simp only [periodic_rim θ])
  have hgG : Winds (fun θ => g (G (t * rim θ))) (k * 1) := winds_comp_punctured hgc
    (fun ξ hξ => h0 _ (hball ξ hξ).2) hr le_rfl hk
    (fun θ => by simp only [periodic_rim θ]) (fun θ => (hin θ).2) hw
  have e : k * 1 = m := by
    refine hgG.unique ((congrArg (Winds · m) (funext fun θ => ?_)).mp hsmall)
    obtain ⟨x, hx, hxe⟩ := (hin θ).1
    simp only [f, g, hG, ← hxe, φ.left_inv (hΨ.source_subset hx), Ψ.left_inv hx]
  have hfin := winds_comp_punctured hgc (fun ξ hξ => h0 _ (hball ξ hξ).2) hr le_rfl hk
    (η := fun θ => (1 + Complex.I) / 2 * rim θ) (fun θ => by simp only [periodic_rim θ])
    (fun θ => (hη θ).le) (winds_mul_rim (by
      intro e0
      have := hη 0
      rw [e0, zero_mul, norm_zero] at this
      exact hr.ne this))
  rwa [e] at hfin

namespace LowerFlow

open _root_.FloerAnalysis.SpinClass.LowerFlow

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {w : ∀ q : M, TangentSpace (𝓡 3) q} {F : LowerFlow w g}
  {i : Fin g} {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ} {R ε : ℝ}
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → M}

/-- **The turn at a point of a circle on the surface.**  A lift off a small enough disc on the
band and the two caps turns `τ` times against a lift on a disc, round the rim of the latter. -/
theorem winds_factor_crossing (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι)
    (hemb : Topology.IsEmbedding ι) (hdι : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι x))
    (hrange : range ι = F.level) (hR : F.IsRadius i R) (hε : ε ≤ R / 2)
    (hcr : ∀ δ θ, |δ| ≤ ε → F.cyl i R (δ, θ) ∈ F.crossing)
    (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2) (hLi : ∀ q, Injective (L q))
    (hε0 : 0 < ε)
    (hinj : ∀ δ θ δ' θ', |δ| ≤ ε → |δ'| ≤ ε → F.annulus i R (δ, θ) = F.annulus i R (δ', θ') →
      cylPoint R δ θ = cylPoint R δ' θ')
    {τ : ℤ} (hτ : τ = 1 ∨ τ = -1)
    (hside : ∀ (p₀ : S), ∀ u ∈ (chartAt ℂ p₀).target,
      0 < (τ : ℝ) * surfaceTriple ι L w (chartAt ℂ p₀) u)
    {p : S} {θ₀ : ℝ} (hp : F.annulus i R (0, θ₀) = ι p) {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁)
    (hρt : closedBall (chartAt ℂ p p) ρ₁ ⊆ (chartAt ℂ p).target) :
    ∃ ρ₀, 0 < ρ₀ ∧ ρ₀ < ρ₁ ∧ ∀ {Q : Set M},
      F.band i R ε \ (fun u => ι ((chartAt ℂ p).symm u)) '' ball (chartAt ℂ p p) ρ₀ ⊆ Q →
      (∀ δ, |δ| = ε → F.capSet i R (sideLoop R δ) ⊆ Q) →
      (fun u => ι ((chartAt ℂ p).symm u)) ''
        (closedBall (chartAt ℂ p p) ρ₁ \ ball (chartAt ℂ p p) ρ₀) ⊆ Q →
      ∀ {s r : M → ℂ × ℂ}, ContinuousOn s Q →
      (∀ q ∈ Q, IsSpinor (L q (w q)) (s q) ∧ s q ≠ 0) →
      ContinuousOn r ((fun u => ι ((chartAt ℂ p).symm u)) '' closedBall (chartAt ℂ p p) ρ₁) →
      (∀ q ∈ (fun u => ι ((chartAt ℂ p).symm u)) '' closedBall (chartAt ℂ p p) ρ₁,
        IsSpinor (L q (w q)) (r q) ∧ r q ≠ 0) →
      Winds (fun θ =>
        spinorFactor (r (ι ((chartAt ℂ p).symm (chartAt ℂ p p + ρ₁ * rim θ))))
          (s (ι ((chartAt ℂ p).symm (chartAt ℂ p p + ρ₁ * rim θ))))) τ := by
  set φ := chartAt ℂ p
  set u₀ := φ p
  set j : ℂ → M := fun u => ι (φ.symm u)
  have hu₀ : u₀ ∈ φ.target := mem_chart_target ℂ p
  have hj0 : j u₀ = ι p := congrArg ι (φ.left_inv (mem_chart_source ℂ p))
  set Z := F.discMap i R θ₀ with hZ
  have hZ0 : Z 0 = ι p := by simpa [hZ, discMap] using hp
  obtain ⟨hZd, hZ1, hZI⟩ := discMap_spec L hR hε hcr hε0 θ₀
  have hZdom : ∀ ζ : ℂ, |ζ.re| ≤ ε → Z ζ ∈ F.level := fun ζ hζ =>
    F.exit_mem_level (hcr ζ.re (θ₀ + ζ.im) hζ)
  have hev : ∀ᶠ ζ in 𝓝 (0 : ℂ), |ζ.re| ≤ ε :=
    (Complex.continuous_re.abs.continuousAt.eventually_le_const (by simpa using hε0))
  obtain ⟨G, A, hG0, hGA, hGe, hGv⟩ := exists_chart_reading (L := L) hι hemb hdι hZd hZ0
    (hev.mono fun ζ hζ => hrange ▸ hZdom ζ hζ)
  -- the derivative of the reading is invertible, and its sign
  set κ := (conj (A 1) * A Complex.I).im with hκ
  set T := triple (L (F.exitMap i (axes (sideLoop R 0 θ₀)))
    (w (F.exitMap i (axes (sideLoop R 0 θ₀)))))
    (F.levelVector i L (sideLoop R 0 θ₀) (1, 0))
    (F.levelVector i L (sideLoop R 0 θ₀) (sideVel R θ₀))
  have hT : T = κ * surfaceTriple ι L w φ u₀ := by
    have hb : F.exitMap i (axes (sideLoop R 0 θ₀)) = ι (φ.symm u₀) := by
      rw [F.exitMap_sideLoop i R 0 θ₀]
      exact hp.trans hj0.symm
    have key : ∀ q, q = ι (φ.symm u₀) → L q (w q) = L (ι (φ.symm u₀)) (w (ι (φ.symm u₀))) := by
      rintro q rfl
      rfl
    show triple _ _ _ = _
    rw [key _ hb, hZ1.symm.trans (hGv (1 : ℂ)), hZI.symm.trans (hGv Complex.I)]
    exact triple_change _ ((L (ι (φ.symm u₀))).comp
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun u => ι (φ.symm u)) u₀).toLinearMap) _ _
  have hT0 : T ≠ 0 := by
    obtain ⟨hY, hc⟩ := sideLoop_mem hR hε hcr (δ := 0) (θ := θ₀) (by simpa using hε0.le)
    obtain ⟨o, -, hoY⟩ := F.exists_orientation i L hLc hLi (C := {sideLoop R 0 θ₀})
      isPreconnected_singleton (by simpa using hY)
    obtain ⟨d, hd, htr⟩ := F.exists_triple_levelVector i L hLc hLi hY hc (hoY _ rfl)
    have hd0 : d ≠ 0 := fun e => by simp [e] at hd
    show triple _ _ _ ≠ 0
    rw [htr (1, 0) (sideVel R θ₀)]
    refine mul_ne_zero hd0 ?_
    have e : conj (Complex.exp (θ₀ * Complex.I)) * Complex.exp (θ₀ * Complex.I) = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
      simp
    have e' : conj (sideVel R θ₀).2 * (saddleField (sideLoop R 0 θ₀)).2 =
        -((R * R : ℝ) : ℂ) * Complex.I := by
      simp only [saddleField, sideLoop, sideVel, map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      linear_combination -(R : ℂ) * R * Complex.I * e
    simp only [triple]
    rw [e']
    simp [saddleField, sideLoop, sideVel, hR.1.ne']
  have hκ0 : κ ≠ 0 := fun e => hT0 (by rw [hT, e, zero_mul])
  obtain ⟨σ, hσ, hσκ⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ 0 < (σ : ℝ) * κ := by
    rcases lt_or_gt_of_ne hκ0 with h | h
    · exact ⟨-1, Or.inr rfl, by push_cast; linarith⟩
    · exact ⟨1, Or.inl rfl, by simpa using h⟩
  -- a small circle of the band
  have hgood : ∀ᶠ ζ in 𝓝 (0 : ℂ),
      |ζ.re| ≤ ε ∧ G ζ ∈ ball u₀ ρ₁ ∧ ι (φ.symm (G ζ)) = Z ζ := by
    have h2 : ∀ᶠ ζ in 𝓝 (0 : ℂ), G ζ ∈ ball u₀ ρ₁ :=
      hGA.continuousAt.eventually_mem (by rw [hG0]; exact ball_mem_nhds _ hρ₁)
    filter_upwards [hev, h2, hGe] with ζ h1 h2 h3
    exact ⟨h1, h2, h3.2⟩
  obtain ⟨b, hb, hbgood⟩ := Metric.eventually_nhds_iff.1 hgood
  have hGc : ContinuousOn G (ball (0 : ℂ) b) := by
    have hZc : ContinuousOn Z (ball (0 : ℂ) b) := fun ζ hζ => by
      have hd := (hbgood (mem_ball.1 hζ)).1
      have h := (F.continuousAt_exit (hcr ζ.re (θ₀ + ζ.im) hd)).comp (f := F.cyl i R)
        (x := (ζ.re, θ₀ + ζ.im)) (continuousAt_cyl hR (le_trans hd (by linarith [hR.1])))
      exact (h.comp (f := fun ζ : ℂ => (ζ.re, θ₀ + ζ.im)) (by fun_prop)).continuousWithinAt
    have hq : ContinuousOn (fun ζ => φ.symm (G ζ)) (ball (0 : ℂ) b) :=
      hemb.isInducing.continuousOn_iff.2 (hZc.congr fun ζ hζ => (hbgood (mem_ball.1 hζ)).2.2)
    have ht : ∀ ζ ∈ ball (0 : ℂ) b, G ζ ∈ φ.target := fun ζ hζ =>
      hρt (ball_subset_closedBall (hbgood (mem_ball.1 hζ)).2.1)
    exact (φ.continuousOn.comp hq fun ζ hζ => φ.map_target (ht ζ hζ)).congr fun ζ hζ =>
      (φ.right_inv (ht ζ hζ)).symm
  obtain ⟨t, ⟨hne, hw⟩, ⟨htb, htε, htπ⟩, ht⟩ :=
    ((eventually_winds_fderiv (ball_mem_nhds _ hb) hGc hGA
    hσ hσκ).and (((eventually_nhdsWithin_of_eventually_nhds
      ((eventually_lt_nhds hb).and ((eventually_le_nhds hε0).and
        (eventually_lt_nhds Real.pi_pos))))).and self_mem_nhdsWithin)).exists
  replace ht : 0 < t := ht
  simp only [zero_add, hG0] at hne hw
  have hrim : ∀ θ, (t : ℂ) * rim θ ∈ ball (0 : ℂ) b := fun θ =>
    mem_ball_zero_iff.2 ((norm_mul_rim ht.le θ).le.trans_lt htb)
  have hGr : Continuous fun θ => G (t * rim θ) :=
    hGc.comp_continuous (continuous_const.mul continuous_rim) hrim
  obtain ⟨θm, -, hθm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 Real.two_pi_pos.le)
    (hGr.dist continuous_const).continuousOn (f := fun θ => dist (G (t * rim θ)) u₀)
  set ρ₀ := min (dist (G (t * rim θm)) u₀) (ρ₁ / 2)
  have hρ₀ : 0 < ρ₀ := lt_min (dist_pos.2 (hne θm)) (half_pos hρ₁)
  have hfar : ∀ θ, ρ₀ ≤ dist (G (t * rim θ)) u₀ := fun θ => by
    have hp : Periodic (fun θ => dist (G (t * rim θ)) u₀) (2 * π) :=
      fun θ => by simp only [periodic_rim θ]
    obtain ⟨θ', hθ', e⟩ := hp.exists_mem_Ico₀ Real.two_pi_pos θ
    exact (min_le_left _ _).trans ((hθm ⟨hθ'.1, hθ'.2.le⟩).trans e.ge)
  refine ⟨ρ₀, hρ₀, (min_le_right _ _).trans_lt (half_lt_self hρ₁), ?_⟩
  intro Q hQb hQc hQa s r hs hsp hr hrp
  -- the small disc holds the small ball of the chart
  have hcover : ball u₀ ρ₀ ⊆ G '' ball (0 : ℂ) t := fun u hu => by
    by_contra hno
    have hcb : closedBall (0 : ℂ) t ⊆ ball 0 b := closedBall_subset_ball htb
    have hline : ∀ x ∈ Icc (0 : ℝ) 1, ∀ θ,
        G (t * rim θ) - (u₀ + (x : ℂ) * (u - u₀)) ≠ 0 := fun x hx θ e => by
      have h1 := hfar θ
      rw [sub_eq_zero.1 e, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hx.1] at h1
      have h2 := mem_ball_iff_norm.1 hu
      nlinarith [norm_nonneg (u - u₀), hx.2]
    have h1 := winds_of_homotopy (G := fun x θ => G (t * rim θ) - (u₀ + (x : ℂ) * (u - u₀)))
      ((hGr.comp continuous_snd).sub (by fun_prop)).continuousOn hline
      (fun x _ θ => by simp only [periodic_rim θ]) (n := σ) (by simpa using hw)
    have h2 := winds_zero_of_convex (μ := fun ζ => G ζ - u) (convex_closedBall (0 : ℂ) t)
      ((hGc.mono hcb).sub continuousOn_const) (fun ζ hζ e => by
        rcases (mem_closedBall_zero_iff.1 hζ).lt_or_eq with h | h
        · exact hno ⟨ζ, mem_ball_zero_iff.2 h, sub_eq_zero.1 e⟩
        · refine hline 1 (right_mem_Icc.2 zero_le_one) (Complex.arg ζ) ?_
          rw [← h, rim, Complex.norm_mul_exp_arg_mul_I]
          simpa using e)
      (continuous_const.mul continuous_rim)
      (fun θ => mem_closedBall_zero_iff.2 (norm_mul_rim ht.le θ).le)
      (fun θ => congrArg (fun z => (t : ℂ) * z) (periodic_rim θ))
    have h12 := h1.unique ((congrArg (Winds · 0) (funext fun θ => by simp)).mp h2)
    rcases hσ with rfl | rfl <;> omega
  have hQband : F.band i R ε \ Z '' ball 0 t ⊆ Q := fun q hq => hQb ⟨hq.1, by
    rintro ⟨u, hu, rfl⟩
    obtain ⟨ζ, hζ, rfl⟩ := hcover hu
    exact hq.2 ⟨ζ, hζ, ((hbgood ((mem_ball.1 hζ).trans htb)).2.2).symm⟩⟩
  have hZsub : Z '' closedBall 0 t ⊆ j '' closedBall u₀ ρ₁ := by
    rintro _ ⟨ζ, hζ, rfl⟩
    have h := hbgood (lt_of_le_of_lt (mem_closedBall.1 hζ) htb)
    exact ⟨G ζ, ball_subset_closedBall h.2.1, h.2.2⟩
  obtain ⟨c, hc, hcw, hcT⟩ := winds_factor_point L hR hε hcr hLc hLi hε0 hinj θ₀ ht htε htπ
    hQband hQc hs hsp (hr.mono hZsub) fun q hq => hrp q (hZsub hq)
  -- the factor drawn to the rim of the small ball
  set μ : ℂ → ℂ := fun u => spinorFactor (r (j u)) (s (j u))
  have hjc : ContinuousOn j (closedBall u₀ ρ₁) :=
    hι.continuous.comp_continuousOn (φ.continuousOn_symm.mono hρt)
  have hμ : ContinuousOn μ (closedBall u₀ ρ₁ \ ball u₀ ρ₀) :=
    continuousOn_spinorFactor (hr.comp (hjc.mono sdiff_subset) fun u hu => mem_image_of_mem _ hu.1)
      (hs.comp (hjc.mono sdiff_subset) fun u hu => hQa (mem_image_of_mem _ hu))
      fun u hu => (hrp _ (mem_image_of_mem _ hu.1)).2
  have hμ0 : ∀ u ∈ closedBall u₀ ρ₁ \ ball u₀ ρ₀, μ u ≠ 0 := fun u hu e => by
    have hq : j u ∈ j '' closedBall u₀ ρ₁ := mem_image_of_mem _ hu.1
    have hq' : j u ∈ Q := hQa (mem_image_of_mem _ hu)
    have hL0 : L (j u) (w (j u)) ≠ 0 := fun e0 =>
      F.ne_zero_of_level (hrange ▸ mem_range_self (φ.symm u)) (hLi _ (e0.trans (map_zero _).symm))
    have h := eq_spinorFactor hL0 (hrp _ hq).1 (hrp _ hq).2 (hsp _ hq').1
    refine (hsp _ hq').2 (h.trans ?_)
    rw [show spinorFactor (r (j u)) (s (j u)) = 0 from e]
    simp
  set out : ℂ → ℂ := fun ζ => u₀ + ((max (ρ₀ / ‖ζ‖) 1 : ℝ) : ℂ) * ζ
  have hout : ∀ ζ ∈ closedBall (0 : ℂ) ρ₁ \ {0}, out ζ ∈ closedBall u₀ ρ₁ \ ball u₀ ρ₀ :=
    fun ζ hζ => by
    have hn : 0 < ‖ζ‖ := norm_pos_iff.2 hζ.2
    have hm : (0 : ℝ) ≤ max (ρ₀ / ‖ζ‖) 1 := zero_le_one.trans (le_max_right _ _)
    have e : ‖out ζ - u₀‖ = max ρ₀ ‖ζ‖ := by
      simp only [out, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hm,
        max_mul_of_nonneg _ _ hn.le, div_mul_cancel₀ _ hn.ne', one_mul]
    exact ⟨mem_closedBall_iff_norm.2 (e.le.trans (max_le ((min_le_right _ _).trans
        (half_le_self hρ₁.le)) (mem_closedBall_zero_iff.1 hζ.1))),
      fun hb => (mem_ball_iff_norm.1 hb).not_ge (e ▸ le_max_left _ _)⟩
  have houtc : ContinuousOn out (closedBall (0 : ℂ) ρ₁ \ {0}) :=
    continuousOn_const.add ((Complex.continuous_ofReal.comp_continuousOn
      ((continuousOn_const.div continuous_norm.continuousOn fun ζ hζ =>
        (norm_pos_iff.2 hζ.2).ne').sup
        continuousOn_const)).mul continuousOn_id)
  have houteq : ∀ ζ : ℂ, ρ₀ ≤ ‖ζ‖ → out ζ = u₀ + ζ := fun ζ hζ => by
    simp [out, max_eq_right ((div_le_one (hρ₀.trans_le hζ)).2 hζ)]
  have hrρ : ρ₀ ≤ ρ₁ := (min_le_right _ _).trans (half_le_self hρ₁.le)
  have hg0 : ∀ ζ ∈ closedBall (0 : ℂ) ρ₁ \ {0}, μ (out ζ) ≠ 0 := fun ζ hζ => hμ0 _ (hout ζ hζ)
  have hrim₁ : ∀ θ, (ρ₁ : ℂ) * rim θ ∈ closedBall (0 : ℂ) ρ₁ \ {0} := fun θ =>
    ⟨mem_closedBall_zero_iff.2 (norm_mul_rim hρ₁.le θ).le, fun e => by
      have := norm_mul_rim hρ₁.le θ
      rw [mem_singleton_iff.1 e, norm_zero] at this
      linarith⟩
  obtain ⟨n, hn⟩ := exists_winds (g := fun θ => μ (out (ρ₁ * rim θ)))
    ((hμ.comp houtc hout).comp_continuous (continuous_const.mul continuous_rim) hrim₁)
    (fun θ => hg0 _ (hrim₁ θ)) (fun θ => by simp only [periodic_rim θ])
  have hcomp := winds_comp_punctured (g := fun ζ => μ (out ζ)) (hμ.comp houtc hout) hg0 hρ₁ le_rfl
    hn (η := fun θ => G (t * rim θ) - u₀) (fun θ => by simp only [periodic_rim θ])
    (fun θ => (dist_eq_norm _ _).ge.trans (mem_ball.1 (hbgood (mem_ball.1 (hrim θ))).2.1).le) hw
  have hnc : n * σ = c := by
    refine hcomp.unique ((congrArg (Winds · c) (funext fun θ => ?_)).mp hcw)
    rw [houteq _ (by rw [← dist_eq_norm]; exact hfar θ), add_sub_cancel]
    simp only [μ, j, (hbgood (mem_ball.1 (hrim θ))).2.2]
    rfl
  have hpos : 0 < (c : ℝ) * σ * τ := by
    rw [show triple _ _ _ = T from rfl, hT] at hcT
    have := mul_pos (mul_pos hcT hσκ) (hside p u₀ hu₀)
    have e : (c : ℝ) * (κ * surfaceTriple ι L w φ u₀) * (σ * κ) * (τ * surfaceTriple ι L w φ u₀) =
        (c : ℝ) * σ * τ * (κ * surfaceTriple ι L w φ u₀) ^ 2 := by ring
    rw [e] at this
    exact pos_of_mul_pos_left this (sq_nonneg _)
  have hnτ : n = τ := by
    have hpos' : 0 < c * σ * τ := by exact_mod_cast hpos
    subst hnc
    rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> omega
  refine (congrArg (Winds · τ) (funext fun θ => ?_)).mp (hnτ ▸ hn)
  rw [houteq _ ((norm_mul_rim hρ₁.le θ).ge.trans' hrρ)]

end LowerFlow

end FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass
