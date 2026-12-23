/-
Metrics of a long neck that are the given ones on both sides of its middle circle.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Isothermal.SameAreaMetric
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.InnerChart
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.StabPathExists
import Canon.Lemmas.FurtherProofs.FloerNaturality.Summand.AreaGluing

/-!
# The metric of a long neck

A neck of size `l` between a closed surface and the torus has a middle circle `‖ζ‖ = √l`, in whose
neighbourhood both metrics have area of the order of `l`.  So there are metrics of the sewn surface
equal to that of the surface outside this circle and to that of the torus inside it, off the
annulus `√l / 2 ≤ ‖ζ‖ ≤ 2 √l`, with one area bound for all `l`.  In the coordinate of the torus
they are bounded below on the whole neck.

## Main results

* `FurtherProofs.FloerNaturality.areaJacobian_comp_deriv`: change of the variable.
* `FurtherProofs.FloerNaturality.mul_sq_norm_le_inner_of_inversion`: the metric after an
  inversion.
* `FurtherProofs.FloerNaturality.exists_neckMetric`: the metric.
-/

open MeasureTheory Set Metric Function FloerAnalysis FloerAnalysis.Stab HeegaardFloer
open FloerAnalysis.PairBlend
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

section Deriv

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  (hg : IsInvariantI g)
include hg

/-- The lengths of the images of vectors under a holomorphic map. -/
theorem inner_derivAt_self {f : ℂ → S} {w : ℂ} (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f w) (c : ℂ) :
    g.inner (f w) (derivAt f w c) (derivAt f w c) = ‖c‖ ^ 2 * areaJacobian g f w := by
  set L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f w with hL
  have hI : L Complex.I = Complex.I * L 1 := by
    have h : L (Complex.I * 1) = Complex.I * L 1 :=
      HeegaardFloer.ModuliTransport.mfderiv_real_smul_I hf 1
    rwa [mul_one] at h
  have hc : L c = c * L 1 := by
    conv_lhs => rw [show c = c.re • (1 : ℂ) + c.im • Complex.I by simp [Complex.real_smul]]
    rw [map_add, map_smul, map_smul, hI, Complex.real_smul, Complex.real_smul]
    linear_combination L 1 * Complex.re_add_im c
  rw [areaJacobian_eq_inner_self hg hf]
  have key : ∀ B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ, (∀ a b, B a b = B b a) →
      (∀ a b, B (Complex.I * a) (Complex.I * b) = B a b) →
      B (L c) (L c) = ‖c‖ ^ 2 * B (L 1) (L 1) := fun B hs hi => by
    rw [Beltrami.hermitian_apply hs hi (L c), Beltrami.hermitian_apply hs hi (L 1), hc,
      ← Complex.normSq_apply, ← Complex.normSq_apply, map_mul, Complex.normSq_eq_norm_sq]
    ring
  exact key (g.inner (f w)) (g.symm (f w)) (hg (f w))

/-- **Change of the variable** in the pulled-back area form of a holomorphic map. -/
theorem areaJacobian_comp_deriv {f : ℂ → S} {ψ : ℂ → ℂ} {w c : ℂ} (hψ : HasDerivAt ψ c w)
    (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f (ψ w)) :
    areaJacobian g (f ∘ ψ) w = ‖c‖ ^ 2 * areaJacobian g f (ψ w) := by
  have hψ' : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) ψ w :=
    mdifferentiableAt_iff_differentiableAt.2 hψ.differentiableAt
  have hd : derivAt ψ w 1 = c := by
    rw [derivAt, mfderiv_eq_fderiv]
    exact (congrArg (fun M : ℂ →L[ℝ] ℂ => M 1) (hψ.hasFDerivAt.restrictScalars ℝ).fderiv).trans
      (by simp)
  rw [areaJacobian_comp hg hf hψ', hd]
  exact inner_derivAt_self hg hf c

/-- A map that is a coordinate after the inversion `t ↦ b / t` is longer than the identity where
`‖t‖² ≤ b`, up to the size of the metric in the coordinate. -/
theorem mul_sq_norm_le_inner_of_inversion {f F : ℂ → S} {b : ℝ} (hb : 0 < b) {t : ℂ} (ht : t ≠ 0)
    (htb : ‖t‖ ^ 2 ≤ b) (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f (b / t))
    (hF : F =ᶠ[𝓝 t] f ∘ fun t => b / t) {μ : ℝ} (hμ : 0 ≤ μ)
    (h : μ ≤ g.inner (f (b / t)) (derivAt f (b / t) 1) (derivAt f (b / t) 1)) (v : ℂ) :
    μ * ‖v‖ ^ 2 ≤ g.inner (F t) (derivAt F t v) (derivAt F t v) := by
  have hd : HasDerivAt (fun t : ℂ => (b : ℂ) / t) (b * -(t ^ 2)⁻¹) t := by
    simpa only [div_eq_mul_inv] using (hasDerivAt_inv ht).const_mul (b : ℂ)
  have hFd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F t :=
    (hf.comp t (mdifferentiableAt_iff_differentiableAt.2 hd.differentiableAt)).congr_of_eventuallyEq
      hF
  have hn : 1 ≤ ‖(b : ℂ) * -(t ^ 2)⁻¹‖ := by
    rw [norm_mul, norm_neg, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hb.le,
      ← div_eq_mul_inv, one_le_div (by positivity)]
    exact htb
  rw [inner_derivAt_self hg hFd, areaJacobian_congr hF, areaJacobian_comp_deriv hg hd hf,
    areaJacobian_eq_inner_self hg hf, mul_comm μ]
  refine mul_le_mul_of_nonneg_left (h.trans ?_) (sq_nonneg _)
  exact le_mul_of_one_le_left (hμ.trans h) (one_le_pow₀ hn)

end Deriv

/-- **The metric of a long neck.** -/
theorem exists_neckMetric {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
    [CompactSpace X] {c₀ : BoundaryCoordinates X 1} (hc₀ : (c₀.coord 0).target = ball 0 4)
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : X => TangentSpace 𝓘(ℝ, ℂ) p}
    (hg : IsInvariantI g)
    {gT : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : AngleTorus => TangentSpace 𝓘(ℝ, ℂ) p} (hgT : IsInvariantI gT) {κ : ℝ≥0}
    (hκ : ∀ (y : AngleTorus) (v : ℂ), ‖v‖ ^ 2 ≤ κ * gT.inner y v v) :
    ∃ K : ℝ≥0, ∀ (l : ℝ) (c : BoundaryCoordinates X 1), IsShrunkCoordinate c c₀ l → 64 * l ≤ 1 →
      ∀ e : OpenPartialHomeomorph AngleTorus (ModelSurface c),
      e.source = {y | l / 4 < ‖centredLift y‖} → e.target = innerSide c c₀ 1 →
      ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source → ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target →
      (∀ ζ : ℂ, l < ‖ζ‖ → ‖ζ‖ < 1 →
        e (centredProj (((l / 4 : ℝ) : ℂ) / ζ)) = oldMap c ((c₀.coord 0).symm ζ)) →
      ∃ g' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
          fun p : ModelSurface c => TangentSpace 𝓘(ℝ, ℂ) p,
        IsInvariantI g' ∧
        (∀ x ∈ (oldMap c).source, oldMap c x ∉ innerSide c c₀ (2 * √l) → ∀ v w : ℂ,
          g'.inner (oldMap c x) (Stab.planeDeriv (oldMap c) x v)
            (Stab.planeDeriv (oldMap c) x w) = g.inner x v w) ∧
        (∀ y ∈ e.source, e y ∈ innerSide c c₀ (√l / 2) → ∀ v w : ℂ,
          g'.inner (e y) (Stab.planeDeriv e y v) (Stab.planeDeriv e y w) = gT.inner y v w) ∧
        (∀ y ∈ e.source, ∀ v : ℂ,
          ‖v‖ ^ 2 ≤ K * g'.inner (e y) (Stab.planeDeriv e y v) (Stab.planeDeriv e y v)) ∧
        HasAreaBound g' K := by
  set eT := torusCoordinates.coord 0 with heT
  have heTa := contMDiffOn_symm_of_mem_maximalAtlas (torusCoordinates.coord_mem 0)
  have hea := contMDiffOn_symm_of_mem_maximalAtlas (c₀.coord_mem 0)
  obtain ⟨C, hC0, hC⟩ := exists_areaJacobian_le hg (c₀.coord 0).open_target hea
    (isCompact_closedBall 0 2) (hc₀ ▸ closedBall_subset_ball (by norm_num))
  obtain ⟨CT, hCT0, hCT⟩ := exists_areaJacobian_le hgT eT.open_target heTa
    (isCompact_closedBall 0 2)
    (heT ▸ torusCoordinates_target ▸ closedBall_subset_ball (by norm_num))
  obtain ⟨K, hK⟩ := exists_hermitianMetric_hasAreaBound hg hgT (C + CT)
  obtain ⟨μ, M, hμ, -, hsize⟩ := exists_neckSize hc₀ hg
  refine ⟨K + κ + (μ⁻¹).toNNReal, fun l c hc hl e hes het he he' hed => ?_⟩
  have := compactSpace_modelSurface c hc.target
  set m : ℝ := √l with hm
  have hm0 : 0 < m := Real.sqrt_pos.2 hc.pos
  have hmm : m * m = l := Real.mul_self_sqrt hc.pos.le
  have hm8 : m ≤ 1 / 8 := by nlinarith
  set disc : Set X := (c₀.coord 0).symm '' closedBall 0 (m / 2) with hdisc
  have hdiscm : ∀ x, x ∈ disc ↔ x ∈ (c₀.coord 0).source ∧ ‖c₀.coord 0 x‖ ≤ m / 2 := by
    refine fun x => ⟨?_, fun h => ⟨_, mem_closedBall_zero_iff.2 h.2, (c₀.coord 0).left_inv h.1⟩⟩
    rintro ⟨w, hw, rfl⟩
    have hwt : w ∈ (c₀.coord 0).target := hc₀ ▸ closedBall_subset_ball (by linarith) hw
    exact ⟨(c₀.coord 0).map_target hwt, by
      rw [(c₀.coord 0).right_inv hwt]; exact mem_closedBall_zero_iff.1 hw⟩
  set f₁ := (oldMap c).restrOpen discᶜ (isClosed_disc hc₀ (by linarith)).isOpen_compl with hf₁
  set f₂ := (e.symm.restrOpen (innerSide c c₀ (2 * m)) (isOpen_innerSide c c₀ _)).symm with hf₂
  have hin : innerSide c c₀ (2 * m) ⊆ e.target := by
    rw [het]
    exact union_subset_union subset_rfl (image_mono (inter_subset_inter_right _
      (inter_subset_inter_right _ (preimage_mono (ball_subset_ball (by linarith))))))
  have hf₁t : ∀ x ∈ (oldMap c).source, oldMap c x ∈ f₁.target ↔ x ∉ disc := fun x hx => by
    constructor
    · intro h
      have h1 := f₁.map_target h
      rw [show f₁.symm (oldMap c x) = x from (oldMap c).left_inv hx] at h1
      exact h1.2
    · exact fun h => f₁.map_source ⟨hx, h⟩
  have hf₂t : ∀ y, y ∈ f₂.target ↔ y ∈ innerSide c c₀ (2 * m) := fun y =>
    ⟨fun h => h.2, fun h => ⟨hin h, h⟩⟩
  -- the middle annulus
  have hφ : ∀ w : ℂ, 1 / 2 < ‖w‖ → ‖w‖ < 2 → ‖(m : ℂ) * w‖ = m * ‖w‖ ∧
      (c₀.coord 0).symm (m * w) ∈ (oldMap c).source ∧
      (c₀.coord 0).symm (m * w) ∈ (c₀.coord 0).source ∧
      c₀.coord 0 ((c₀.coord 0).symm (m * w)) = m * w := fun w h₁ h₂ => by
    have hn : ‖(m : ℂ) * w‖ = m * ‖w‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hm0.le]
    exact ⟨hn, hc.symm_mem_oldMap_source (by rw [hn]; nlinarith) (by rw [hn]; nlinarith)⟩
  set φ : ℂ → ModelSurface c := fun w => oldMap c ((c₀.coord 0).symm ((m : ℂ) * w)) with hφdef
  have hcov : ∀ y, (y ∈ f₁.target ∧ y ∉ f₂.target) ∨ (y ∈ f₂.target ∧ y ∉ f₁.target) ∨
      ∃ w : ℂ, 1 / 2 < ‖w‖ ∧ ‖w‖ < 2 ∧ φ w = y := fun y => by
    by_cases hy : y ∈ innerSide c c₀ (2 * m)
    · by_cases hy₁ : y ∈ f₁.target
      · right; right
        obtain ⟨x, hx, rfl⟩ : ∃ x ∈ (oldMap c).source, oldMap c x = y :=
          ⟨_, (oldMap c).map_target hy₁.1, (oldMap c).right_inv hy₁.1⟩
        obtain ⟨hx₀, hx2⟩ := (hc.oldMap_mem_innerSide_iff (by nlinarith) hx).1 hy
        have hx3 : m / 2 < ‖c₀.coord 0 x‖ := not_le.1 fun h =>
          (hf₁t x hx).1 hy₁ ((hdiscm x).2 ⟨hx₀, h⟩)
        have hn : ‖c₀.coord 0 x / (m : ℂ)‖ = ‖c₀.coord 0 x‖ / m := by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hm0.le]
        refine ⟨c₀.coord 0 x / m, ?_, ?_, ?_⟩
        · rw [hn, lt_div_iff₀ hm0]; linarith
        · rw [hn, div_lt_iff₀ hm0]; linarith
        · rw [hφdef]
          simp only
          rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hm0.ne'), (c₀.coord 0).left_inv hx₀]
      · exact Or.inr (Or.inl ⟨(hf₂t y).2 hy, hy₁⟩)
    · refine Or.inl ⟨?_, fun h => hy ((hf₂t y).1 h)⟩
      obtain ⟨x, hx, rfl⟩ : ∃ x ∈ (oldMap c).source, oldMap c x = y := by
        rcases mem_oldMap_target_or c y with h | h
        · exact ⟨_, (oldMap c).map_target h, (oldMap c).right_inv h⟩
        · exact absurd (Or.inl h) hy
      refine (hf₁t x hx).2 fun h => hy ((hc.oldMap_mem_innerSide_iff (by nlinarith) hx).2 ?_)
      exact ⟨((hdiscm x).1 h).1, by linarith [((hdiscm x).1 h).2]⟩
  have hann : ∀ w : ℂ, 1 / 2 < ‖w‖ → ‖w‖ < 2 → φ w ∈ f₁.target ∧ φ w ∈ f₂.target ∧
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ w ∧ derivAt φ w 1 ≠ 0 ∧
      areaJacobian g (f₁.symm ∘ φ) w ≤ C + CT ∧ areaJacobian gT (f₂.symm ∘ φ) w ≤ C + CT := by
    intro w h₁ h₂
    obtain ⟨hn, hx, hx₀, hxv⟩ := hφ w h₁ h₂
    have hw0 : w ≠ 0 := norm_pos_iff.1 (by linarith)
    have hm0' : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm0.ne'
    have hann : {v : ℂ | 1 / 2 < ‖v‖ ∧ ‖v‖ < 2} ∈ 𝓝 w :=
      ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨h₁, h₂⟩
    have hmt : (m : ℂ) * w ∈ (c₀.coord 0).target := by
      rw [hc₀, mem_ball_zero_iff, hn]; nlinarith
    have hψ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (c₀.coord 0).symm ((m : ℂ) * w) :=
      (hea.contMDiffAt ((c₀.coord 0).open_target.mem_nhds hmt)).mdifferentiableAt (by simp)
    have hlin : HasDerivAt (fun v : ℂ => (m : ℂ) * v) m w := by
      simpa using (hasDerivAt_id w).const_mul (m : ℂ)
    set Φ := (c₀.coord 0).symm.trans (oldMap c) with hΦ
    have hΦs : (m : ℂ) * w ∈ Φ.source := ⟨hmt, hx⟩
    have hΦ1 : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω Φ Φ.source := (contMDiffOn_oldMap c).1.comp
      (hea.mono inter_subset_left) fun v hv => hv.2
    have hΦ2 : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω Φ.symm Φ.target :=
      (contMDiffOn_of_mem_maximalAtlas (c₀.coord_mem 0)).comp
        ((contMDiffOn_oldMap c).2.mono inter_subset_left) fun v hv => hv.2
    have hΦd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) Φ ((m : ℂ) * w) :=
      (hΦ1.contMDiffAt (Φ.open_source.mem_nhds hΦs)).mdifferentiableAt (by simp)
    have hlinC : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun v : ℂ => (m : ℂ) * v) w :=
      mdifferentiableAt_iff_differentiableAt.2 hlin.differentiableAt
    refine ⟨(hf₁t _ hx).2 fun h => ?_, (hf₂t _).2 ((hc.oldMap_mem_innerSide_iff (by nlinarith)
      hx).2 ⟨hx₀, ?_⟩), hΦd.comp w hlinC, ?_, ?_, ?_⟩
    · have h' := ((hdiscm _).1 h).2
      rw [hxv, hn] at h'
      nlinarith
    · rw [hxv, hn]; nlinarith
    · have hd : derivAt (fun v : ℂ => (m : ℂ) * v) w 1 = m • (1 : ℂ) := by
        rw [derivAt, mfderiv_eq_fderiv]
        exact (congrArg (fun L : ℂ →L[ℝ] ℂ => L 1)
          (hlin.hasFDerivAt.restrictScalars ℝ).fderiv).trans (by simp)
      rw [show φ = Φ ∘ fun v => (m : ℂ) * v from rfl, derivAt_comp
        (mdifferentiableAt_real_of_complex hΦd) (mdifferentiableAt_real_of_complex hlinC), hd]
      exact fun h => derivAt_ne_zero Φ hΦ1 hΦ2 hΦs ((smul_eq_zero.1
        (((derivAt Φ ((m : ℂ) * w)).map_smul m 1).symm.trans h)).resolve_left hm0.ne')
    · have hcong : f₁.symm ∘ φ =ᶠ[𝓝 w] (c₀.coord 0).symm ∘ fun v => (m : ℂ) * v := by
        filter_upwards [hann] with v hv
        exact (oldMap c).left_inv (hφ v hv.1 hv.2).2.1
      rw [areaJacobian_congr hcong, areaJacobian_comp_deriv hg hlin hψ, Complex.norm_real,
        Real.norm_of_nonneg hm0.le]
      have hJ := hC _ (mem_closedBall_zero_iff.2 (show ‖(m : ℂ) * w‖ ≤ 2 by rw [hn]; nlinarith))
      have : m ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg m]
    · have hu : ∀ v : ℂ, 1 / 2 < ‖v‖ → ‖v‖ < 2 → m / 2 < ‖(m : ℂ) / v‖ ∧ ‖(m : ℂ) / v‖ < 2 * m :=
        fun v hv₁ hv₂ => by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hm0.le]
          constructor
          · rw [lt_div_iff₀ (by linarith)]; nlinarith
          · rw [div_lt_iff₀ (by linarith)]; nlinarith
      have hut : ∀ v : ℂ, 1 / 2 < ‖v‖ → ‖v‖ < 2 → (m : ℂ) / v ∈ eT.target := fun v hv₁ hv₂ => by
        rw [heT, torusCoordinates_target, mem_ball_zero_iff]
        linarith [(hu v hv₁ hv₂).2]
      have hcong : f₂.symm ∘ φ =ᶠ[𝓝 w] eT.symm ∘ fun v => (m : ℂ) / v := by
        filter_upwards [hann] with v hv
        obtain ⟨hvn, -⟩ := hφ v hv.1 hv.2
        have hv0 : v ≠ 0 := norm_pos_iff.1 (by linarith [hv.1])
        have h1 := hed (m * v) (by rw [hvn]; nlinarith [hv.1]) (by rw [hvn]; nlinarith [hv.2])
        rw [← torusCoord_symm_div, show (l : ℂ) / (m * v) = m / v by
          rw [← hmm]; push_cast; field_simp] at h1
        have h2 : eT.symm ((m : ℂ) / v) ∈ e.source := by
          have h3 := congrArg norm (coord_torusCoordinates (eT.symm ((m : ℂ) / v)))
          rw [eT.right_inv (hut v hv.1 hv.2), norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num] at h3
          rw [hes]
          show l / 4 < _
          nlinarith [(hu v hv.1 hv.2).1]
        show e.symm (φ v) = _
        rw [hφdef]
        simp only
        rw [← h1]
        exact e.left_inv h2
      have hinv : HasDerivAt (fun v : ℂ => (m : ℂ) / v) (m * -(w ^ 2)⁻¹) w := by
        simpa only [div_eq_mul_inv] using (hasDerivAt_inv hw0).const_mul (m : ℂ)
      have hψT : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) eT.symm ((m : ℂ) / w) :=
        (heTa.contMDiffAt (eT.open_target.mem_nhds (hut w h₁ h₂))).mdifferentiableAt (by simp)
      have hnd : ‖(m : ℂ) * -(w ^ 2)⁻¹‖ ≤ 4 * m := by
        rw [norm_mul, norm_neg, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hm0.le,
          ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
        have h4 : 1 / 4 ≤ ‖w‖ ^ 2 := by nlinarith
        nlinarith [mul_nonneg hm0.le (sub_nonneg.2 h4)]
      rw [areaJacobian_congr hcong, areaJacobian_comp_deriv hgT hinv hψT]
      have hJ := hCT _ (mem_closedBall_zero_iff.2 (show ‖(m : ℂ) / w‖ ≤ 2 by
        linarith [(hu w h₁ h₂).2]))
      have h3 : ‖(m : ℂ) * -(w ^ 2)⁻¹‖ ^ 2 ≤ 1 := by
        nlinarith [norm_nonneg ((m : ℂ) * -(w ^ 2)⁻¹)]
      nlinarith [sq_nonneg ‖(m : ℂ) * -(w ^ 2)⁻¹‖]
  have hf₁h : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f₁ f₁.source :=
    (contMDiffOn_oldMap c).1.mono inter_subset_left
  have hf₁h' : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f₁.symm f₁.target :=
    (contMDiffOn_oldMap c).2.mono inter_subset_left
  have hf₂h : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f₂ f₂.source := he.mono inter_subset_left
  have hf₂h' : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f₂.symm f₂.target := he'.mono inter_subset_left
  obtain ⟨g', hg', hcomb, harea⟩ := hK (ModelSurface c) f₁ f₂ φ hf₁h hf₁h' hf₂h hf₂h' hann hcov
  obtain ⟨hold, hnew⟩ := inner_of_mem_combinedForms hcomb hf₁h hf₁h' hf₂h hf₂h'
  refine ⟨g', hg', fun x hx hxi v w => hold x ⟨hx, fun hd => hxi ?_⟩ (fun h => hxi h.2) v w,
    fun y hy hyi v w => hnew y ?_ (fun h => ?_) v w, fun y hy v => ?_,
    harea.mono (le_self_add.trans le_self_add)⟩
  · exact (hc.oldMap_mem_innerSide_iff (by nlinarith) hx).2
      ⟨((hdiscm x).1 hd).1, by linarith [((hdiscm x).1 hd).2]⟩
  · refine ⟨hy, union_subset_union subset_rfl (image_mono (inter_subset_inter_right _
      (inter_subset_inter_right _ (preimage_mono (ball_subset_ball ?_))))) hyi⟩
    linarith
  · have h' : e y ∈ f₁.target := h
    obtain ⟨x, hx, hxy⟩ : ∃ x ∈ (oldMap c).source, oldMap c x = e y :=
      ⟨_, (oldMap c).map_target h'.1, (oldMap c).right_inv h'.1⟩
    rw [← hxy] at h' hyi
    have h2 := (hc.oldMap_mem_innerSide_iff (by nlinarith) hx).1 hyi
    exact (hf₁t x hx).1 h' ((hdiscm x).2 ⟨h2.1, h2.2.le⟩)
  · have key₁ : e y ∈ f₁.target → μ * ‖v‖ ^ 2 ≤
        pullbackForm g f₁.symm (e y) (Stab.planeDeriv e y v) (Stab.planeDeriv e y v) := fun h => by
      obtain ⟨x, hx, hxy⟩ : ∃ x ∈ (oldMap c).source, oldMap c x = e y :=
        ⟨_, (oldMap c).map_target h.1, (oldMap c).right_inv h.1⟩
      have hxi : oldMap c x ∈ innerSide c c₀ 1 := hxy ▸ het ▸ e.map_source hy
      obtain ⟨hx₀, hx1⟩ := (hc.oldMap_mem_innerSide_iff (by nlinarith) hx).1 hxi
      have hxm : m / 2 < ‖c₀.coord 0 x‖ := not_le.1 fun h3 =>
        (hf₁t x hx).1 (hxy ▸ h) ((hdiscm x).2 ⟨hx₀, h3⟩)
      set ζ := c₀.coord 0 x with hζ
      have hζ0 : 0 < ‖ζ‖ := by linarith
      have hb : (0 : ℝ) < l / 4 := by linarith [hc.pos]
      have hb0 : ((l / 4 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb.ne'
      have hbt : ((l / 4 : ℝ) : ℂ) / (((l / 4 : ℝ) : ℂ) / ζ) = ζ := div_div_cancel₀ hb0
      have ht : ((l / 4 : ℝ) : ℂ) / ζ ≠ 0 := div_ne_zero hb0 (norm_pos_iff.1 hζ0)
      have htn : ‖((l / 4 : ℝ) : ℂ) / ζ‖ = l / 4 / ‖ζ‖ := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hb.le]
      have hsrc : ∀ t : ℂ, l / 4 < ‖t‖ → ‖t‖ < 1 → centredProj t ∈ e.source := fun t h1 h2 => by
        rw [hes]
        show l / 4 < ‖centredLift (centredProj t)‖
        rwa [centredLift_centredProj (h2.trans (by linarith [Real.pi_gt_three]))]
      have hty : centredProj (((l / 4 : ℝ) : ℂ) / ζ) = y := by
        refine e.injOn (hsrc _ ?_ ?_) hy ((hed ζ (by nlinarith) hx1).trans ?_)
        · rw [htn, lt_div_iff₀ hζ0]; nlinarith
        · rw [htn, div_lt_one hζ0]; nlinarith
        · rw [hζ, (c₀.coord 0).left_inv hx₀, hxy]
      have hζt : ζ ∈ (c₀.coord 0).target := (c₀.coord 0).map_source hx₀
      have hF : f₁.symm ∘ e ∘ centredProj =ᶠ[𝓝 (((l / 4 : ℝ) : ℂ) / ζ)]
          (c₀.coord 0).symm ∘ fun t => ((l / 4 : ℝ) : ℂ) / t := by
        have hcont : ContinuousAt (fun t : ℂ => ‖((l / 4 : ℝ) : ℂ) / t‖) (((l / 4 : ℝ) : ℂ) / ζ) :=
          (continuousAt_const.div continuousAt_id ht).norm
        have hmem : ‖((l / 4 : ℝ) : ℂ) / (((l / 4 : ℝ) : ℂ) / ζ)‖ ∈ Ioo l 1 := by
          rw [hbt]; exact ⟨by nlinarith, hx1⟩
        filter_upwards [hcont.eventually (isOpen_Ioo.mem_nhds hmem)] with t ht'
        have h1 := hed _ ht'.1 ht'.2
        rw [div_div_cancel₀ hb0] at h1
        show (oldMap c).symm (e (centredProj t)) = _
        rw [h1]
        exact (oldMap c).left_inv (hc.symm_mem_oldMap_source (by linarith [ht'.1, hc.pos])
          (by linarith [ht'.2])).1
      have hs := hsize ζ (mem_closedBall_zero_iff.2 (by linarith))
      have h1 := mul_sq_norm_le_inner_of_inversion hg (f := (c₀.coord 0).symm) hb ht
        (by
          have h4 : l / 4 ≤ ‖ζ‖ ^ 2 := by nlinarith
          rw [htn, div_pow, div_le_iff₀ (by positivity), sq (l / 4)]
          exact mul_le_mul_of_nonneg_left h4 hb.le)
        (by
          rw [hbt]
          exact (hea.contMDiffAt ((c₀.coord 0).open_target.mem_nhds hζt)).mdifferentiableAt
            (by simp)) hF hμ.le (by rw [hbt]; exact hs.1) v
      subst hty
      have hed' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (centredProj (((l / 4 : ℝ) : ℂ) / ζ)) :=
        mdifferentiableAt_real_of_complex
          ((he.contMDiffAt (e.open_source.mem_nhds hy)).mdifferentiableAt (by simp))
      have hc' := hasMFDerivAt_centredProj (((l / 4 : ℝ) : ℂ) / ζ)
      have hd : derivAt (f₁.symm ∘ e ∘ centredProj) (((l / 4 : ℝ) : ℂ) / ζ) v =
          Stab.planeDeriv f₁.symm (e (centredProj (((l / 4 : ℝ) : ℂ) / ζ)))
            (Stab.planeDeriv e (centredProj (((l / 4 : ℝ) : ℂ) / ζ)) v) := by
        rw [derivAt_comp (mdifferentiableAt_real_of_complex
            ((hf₁h'.contMDiffAt (f₁.open_target.mem_nhds h)).mdifferentiableAt (by simp)))
          (hed'.comp _ hc'.mdifferentiableAt), derivAt_comp hed' hc'.mdifferentiableAt, derivAt,
          hc'.mfderiv]
        rfl
      rw [hd] at h1
      exact h1
    have key₂ : e y ∈ f₂.target →
        pullbackForm gT f₂.symm (e y) (Stab.planeDeriv e y v) (Stab.planeDeriv e y v) =
          gT.inner y v v := fun h => pullbackForm_symm_apply f₂ hf₂h hf₂h' gT
        ((e.left_inv hy) ▸ f₂.map_target h) v v
    obtain ⟨a, b, ha, hb, hab, h1, h2, hB⟩ := hcomb (e y)
    refine le_of_le_of_eq ?_ (congrArg (((K + κ + (μ⁻¹).toNNReal : ℝ≥0) : ℝ) * ·) (hB _ _).symm)
    set p := pullbackForm g f₁.symm (e y) (Stab.planeDeriv e y v) (Stab.planeDeriv e y v)
    set q := pullbackForm gT f₂.symm (e y) (Stab.planeDeriv e y v) (Stab.planeDeriv e y v)
    have hA : 0 ≤ a * p ∧ a * ‖v‖ ^ 2 ≤ μ⁻¹ * (a * p) := by
      by_cases h : e y ∈ f₁.target
      · have hp := key₁ h
        refine ⟨mul_nonneg ha ((by positivity : (0 : ℝ) ≤ μ * ‖v‖ ^ 2).trans hp), ?_⟩
        rw [mul_left_comm]
        refine mul_le_mul_of_nonneg_left ?_ ha
        rwa [le_inv_mul_iff₀ hμ]
      · simp [h1 h]
    have hA' : 0 ≤ b * q ∧ b * ‖v‖ ^ 2 ≤ κ * (b * q) := by
      by_cases h : e y ∈ f₂.target
      · have hq : q = gT.inner y v v := key₂ h
        have hq0 : 0 ≤ q := by
          rw [hq]
          by_cases hv : v = 0
          · subst hv; exact (map_zero (gT.inner y 0)).ge
          · exact (gT.pos y v hv).le
        refine ⟨mul_nonneg hb hq0, ?_⟩
        rw [mul_left_comm, hq]
        exact mul_le_mul_of_nonneg_left (hκ y v) hb
      · simp [h2 h]
    push_cast
    rw [Real.coe_toNNReal _ (inv_pos.2 hμ).le]
    have hμ' := inv_pos.2 hμ
    nlinarith [mul_nonneg K.coe_nonneg hA.1, mul_nonneg K.coe_nonneg hA'.1,
      mul_nonneg κ.coe_nonneg hA.1, mul_nonneg hμ'.le hA'.1]

end FurtherProofs.FloerNaturality
