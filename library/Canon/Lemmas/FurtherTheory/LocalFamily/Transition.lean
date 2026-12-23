/-
Local universal families of smooth curves: restriction, automorphisms and changes of parameters.
-/
import Canon.AlgebraicGeometry.Moduli.StableCurve.DeligneMumford
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Existence
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.IntegralUnique
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.InjectiveHolomorphic
import Canon.Lemmas.StableMappingClass.Recon.Framed.Reparametrise
import Canon.Lemmas.StableMappingClass.Recon.Framed.Transition.PointLift

/-!
# Local universal families of smooth curves

The classifying map of a holomorphic family of smooth stable curves over a ball is continuous, and
the family is a local universal family if and only if it has the universal property: every other
family is near a common curve classified by exactly one map of the parameters, which is holomorphic.
Along a local universal family the group of every centred orbifold chart acts trivially, so the
number of automorphisms is constant.  Two local universal families differ by a biholomorphism and
induce the same orientation.

## Main results

* `continuous_mk_of_isBallFamily`, `IsLocalFamily.restrict`.
* `IsLocalFamily.automorphismCount_eq`: automorphisms act trivially on the parameters.
* `IsLocalFamily.dim_eq`: the dimension is `3g - 3 + n`.
* `isLocalFamily_iff`: the universal property.
* `isLocalFamily_iff_injective`: in this dimension it suffices that no two curves are isomorphic.
* `IsLocalFamily.det_fderiv_pos`: changes of parameters preserve orientation.
* `exists_isLocalFamily_mem`: centres are dense in the space of stable curves.
-/

open Set Metric Filter Topology Function
open StableMappingClass StableMappingClass.Moduli StableMappingClass.Recon

noncomputable section

namespace FurtherTheory

open StableNodalCurve (IsBallFamily IsLocalFamily)

variable {g n : ℕ}

/-- A stable curve exists only in the stable range. -/
theorem stable_range (C : StableNodalCurve g n) : 2 < 2 * g + n := by
  by_contra h
  exact (isEmpty_moduli_of_le_two (g := g) (n := n) (not_lt.1 h)).false
    (StableNodalCurve.Moduli.mk C)

/-- The number of automorphisms of a smooth curve depends only on its class. -/
theorem automorphismCount_eq_of_mk_eq {C D : StableNodalCurve g n} (hC : C.nodes = 0)
    (hD : D.nodes = 0)
    (h : StableNodalCurve.Moduli.mk C = StableNodalCurve.Moduli.mk D) :
    C.automorphismCount = D.automorphismCount := by
  obtain ⟨weight, chart, -, hweight, -⟩ := exists_isOrbifoldAtlas_moduli
    (fun g n h C => (exists_orbifoldChart h C).imp fun _ hc =>
      ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩) g n
  rw [← hweight C hC, ← hweight D hD, h]

/-- Inside the unit ball there is a ball around every point. -/
theorem exists_ball_subset_unitBall {d : ℕ} (b : BallBase d) :
    ∃ r > (0 : ℝ), ball (b : Fin d → ℂ) r ⊆ ball 0 1 :=
  Metric.isOpen_iff.1 isOpen_ball _ b.2

/-- The affine map onto a smaller ball sends the centre to its centre. -/
theorem ballShift_centre {d : ℕ} (b : BallBase d) {r : ℝ} (hr : 0 < r)
    (h : ball (b : Fin d → ℂ) r ⊆ ball 0 1) : ballShift hr h (ballCentre d) = b :=
  Subtype.ext (by simp [ballShift])

/-- A ball family restricts to every smaller ball. -/
theorem IsBallFamily.restrict {d : ℕ} {C : BallBase d → StableNodalCurve g n}
    (h : IsBallFamily d C) {c : Fin d → ℂ} {r : ℝ} (hr : 0 < r) (hsub : ball c r ⊆ ball 0 1) :
    IsBallFamily d (C ∘ ballShift hr hsub) := by
  obtain ⟨B, rfl⟩ := BallFamilyData.exists_of_isBallFamily h
  exact (B.restrict hr hsub).isBallFamily

/-- The affine map onto a smaller ball is an open embedding. -/
theorem isOpenEmbedding_ballShift {d : ℕ} {c : Fin d → ℂ} {r : ℝ} (hr : 0 < r)
    (hsub : ball c r ⊆ ball 0 1) : IsOpenEmbedding (ballShift hr hsub) := by
  have h : IsOpenEmbedding ((Subtype.val : BallBase d → Fin d → ℂ) ∘ ballShift hr hsub) :=
    (((Homeomorph.smulOfNeZero (r : ℂ) (Complex.ofReal_ne_zero.2 hr.ne')).trans
      (Homeomorph.addLeft c)).isOpenEmbedding.comp isOpen_ball.isOpenEmbedding_subtypeVal)
  exact (IsOpenEmbedding.of_comp_iff _ isOpen_ball.isOpenEmbedding_subtypeVal).1 h

/-- A local universal family restricts to every smaller ball. -/
theorem IsLocalFamily.restrict {d : ℕ} {φ : BallBase d → StableNodalCurve.Moduli g n}
    {C : BallBase d → StableNodalCurve g n} (h : IsLocalFamily d φ C) {c : Fin d → ℂ} {r : ℝ}
    (hr : 0 < r) (hsub : ball c r ⊆ ball 0 1) :
    IsLocalFamily d (φ ∘ ballShift hr hsub) (C ∘ ballShift hr hsub) :=
  ⟨h.1.comp (isOpenEmbedding_ballShift hr hsub), fun _ => h.2.1 _,
    IsBallFamily.restrict h.2.2 hr hsub⟩

/-- Every stable curve is the centre of an orbifold chart into which the classifying map of every
holomorphic family lifts, over balls of all dimensions.  If the curve is smooth, the chart carries
a holomorphic family near its centre. -/
theorem exists_orbifoldChart_lift (C : StableNodalCurve g n) :
    ∃ c : OrbifoldChart (3 * g + n - 3) (StableNodalCurve.Moduli g n),
      c.toFun 0 = StableNodalCurve.Moduli.mk C ∧ LiftsFamilies c ∧
      (∀ (m : ℕ) (B : BallBase m → StableNodalCurve g n), IsBallFamily m B →
        StableNodalCurve.Moduli.mk (B (ballCentre m)) = StableNodalCurve.Moduli.mk C →
          ∃ ρ > (0 : ℝ), ∃ ψ : (Fin m → ℂ) → Fin (3 * g + n - 3) → ℂ,
            DifferentiableOn ℂ ψ (ball 0 ρ) ∧ MapsTo ψ (ball 0 ρ) c.source ∧ ψ 0 = 0 ∧
              ∀ b : BallBase m, (b : Fin m → ℂ) ∈ ball 0 ρ →
                c.toFun (ψ b) = StableNodalCurve.Moduli.mk (B b)) ∧
      (C.nodes = 0 → ∃ ε > (0 : ℝ), ∃ K : BallBase (3 * g + n - 3) → StableNodalCurve g n,
        IsBallFamily (3 * g + n - 3) K ∧
          ∀ v, StableNodalCurve.Moduli.mk (K v) = c.toFun ((ε : ℂ) • v)) := by
  have := t2Space g n
  obtain ⟨F, hN, k, h, Λ, U, H, -, -, f, P, r, hF, hf0, hdim⟩ :=
    exists_modelSliceData (stable_range C) C
  obtain ⟨c, ⟨hc0, -, -, hc, -⟩, σ, -, hσd, hσU, hσ, -, O, lift, hO, h0O, hlift0, hliftd, hliftm,
    hlift, -⟩ := H.exists_sliceChart
  refine ⟨c, hc0, hc, fun m B hB hBC => ?_, fun hC => ?_⟩
  · obtain ⟨e, he, -⟩ := H.base
    obtain ⟨ρ, hρ, ψ, hψd, hψ0, hψ⟩ := hF.exists_lift_curveFamily hf0 hB (a := 0) (by simp) hdim
      (mk_eq_mk_iff.1 ((mk_eq_mk_iff.2 ⟨e, he⟩).symm.trans hBC.symm))
    have hψc : ContinuousAt ψ 0 := hψd.continuousOn.continuousAt (ball_mem_nhds _ hρ)
    obtain ⟨ρ', hρ', hball⟩ := Metric.eventually_nhds_iff_ball.1
      ((hψc.eventually (hO.eventually_mem (by rwa [hψ0]))).and
        (isOpen_ball.eventually_mem (mem_ball_self hρ)))
    exact ⟨ρ', hρ', lift ∘ ψ, hliftd.comp (hψd.mono fun b hb => (hball b hb).2)
      fun b hb => (hball b hb).1, fun b hb => hliftm (hball b hb).1,
      by rw [comp_apply, hψ0, hlift0],
      fun b hb => by rw [comp_apply, hlift _ (hball b hb).1, hψ b b.2 (hball b hb).2]⟩
  · obtain ⟨ε, hε, hεs⟩ := Metric.isOpen_iff.1 c.isOpen_source 0 c.zero_mem
    have hm : MapsTo (fun v : Fin (3 * g + n - 3) → ℂ => (ε : ℂ) • v) (ball 0 1) c.source :=
      fun v hv => hεs (by
        rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg hε.le]
        exact mul_lt_of_lt_one_right hε (mem_ball_zero_iff.1 hv))
    exact ⟨ε, hε, _, H.ballFamily (fun v => σ ((ε : ℂ) • v))
      (hσd.comp (differentiable_id.fun_const_smul _).differentiableOn hm)
      fun v hv => ⟨hσU (hm hv), fun i => (Fin.cast hC i).elim0⟩, fun v => (hσ _ (hm v.2)).symm⟩

/-- **The classifying map of a holomorphic family is continuous.** -/
theorem continuous_mk_of_isBallFamily {d : ℕ} {C : BallBase d → StableNodalCurve g n}
    (h : IsBallFamily d C) : Continuous fun b => StableNodalCurve.Moduli.mk (C b) := by
  refine continuous_iff_continuousAt.2 fun b₀ => ?_
  obtain ⟨r, hr, hsub⟩ := exists_ball_subset_unitBall b₀
  set S := ballShift hr hsub
  have hS0 : S (ballCentre _) = b₀ := ballShift_centre b₀ hr hsub
  obtain ⟨c, -, -, hlift, -⟩ := exists_orbifoldChart_lift (C b₀)
  obtain ⟨ρ, hρ, ψ, hψd, hψm, -, hψ⟩ := hlift d (C ∘ S) (IsBallFamily.restrict h hr hsub)
    (congrArg (fun b => StableNodalCurve.Moduli.mk (C b)) hS0)
  rw [← hS0, ← (isOpenEmbedding_ballShift hr hsub).continuousAt_iff]
  have hev : ∀ᶠ b : BallBase d in 𝓝 (ballCentre _), (b : Fin d → ℂ) ∈ ball 0 ρ :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hρ)
  refine ContinuousAt.congr ?_ (hev.mono fun b hb => hψ b hb)
  exact ContinuousAt.comp (g := c.toFun ∘ ψ) (f := Subtype.val)
    ((c.continuousOn.comp hψd.continuousOn hψm).continuousAt (ball_mem_nhds _ hρ))
    continuous_subtype_val.continuousAt

/-- Local universal families exist only over balls of dimension `3g - 3 + n`. -/
theorem IsLocalFamily.dim_eq {d : ℕ} {φ : BallBase d → StableNodalCurve.Moduli g n}
    {C : BallBase d → StableNodalCurve g n} (h : IsLocalFamily d φ C) : d = 3 * g + n - 3 := by
  obtain ⟨c, hc0, -, hlift, -⟩ := exists_orbifoldChart_lift (C (ballCentre d))
  obtain ⟨ρ, hρ, ψ, hψd, hψm, hψ0, hψ⟩ := hlift d C h.2.2 rfl
  have hρ1 : 0 < min ρ 1 := lt_min hρ one_pos
  have hb : ∀ v ∈ ball (0 : Fin d → ℂ) (min ρ 1), ∃ hv : v ∈ ball 0 1, c.toFun (ψ v) = φ ⟨v, hv⟩ :=
    fun v hv => ⟨ball_subset_ball (min_le_right _ _) hv,
      (hψ ⟨v, _⟩ (ball_subset_ball (min_le_left _ _) hv)).trans (h.2.1 _).symm⟩
  have hψd' := hψd.mono (ball_subset_ball (min_le_left ρ 1))
  have hinj : InjOn ψ (ball 0 (min ρ 1)) := fun v hv w hw hvw => by
    obtain ⟨hv1, hv⟩ := hb v hv
    obtain ⟨hw1, hw⟩ := hb w hw
    exact congrArg Subtype.val (h.1.injective (hv.symm.trans ((congrArg c.toFun hvw).trans hw)))
  have hfin : ∀ k : ℕ, Module.finrank ℝ (Fin k → ℂ) = k * 2 := fun k => by
    simp [Module.finrank_pi_fintype, Complex.finrank_real_complex]
  refine le_antisymm ?_ ?_
  · have := Brouwer.finrank_le_of_continuousOn_injOn isOpen_ball ⟨0, mem_ball_self hρ1⟩
      hψd'.continuousOn hinj
    rw [hfin, hfin] at this
    omega
  · -- the translates of the image of the ball cover a neighbourhood of the centre
    have hW : IsOpen (φ '' (Subtype.val ⁻¹' ball (0 : Fin d → ℂ) (min ρ 1))) :=
      h.1.isOpenMap _ (isOpen_ball.preimage continuous_subtype_val)
    have h0 := c.isOpen_source.mem_nhds c.zero_mem
    have hcov : (⋃ γ : c.G, c.act γ '' (ψ '' ball 0 (min ρ 1))) ∈ 𝓝 0 := by
      filter_upwards [h0, (c.continuousOn.continuousAt h0).eventually
        (hW.mem_nhds ⟨ballCentre d, mem_ball_self hρ1, by rw [hc0, h.2.1]⟩)] with w hw ⟨u, hu, huw⟩
      obtain ⟨hu1, hu'⟩ := hb u hu
      obtain ⟨γ, hγ⟩ := (c.eq_iff _ (hψm (ball_subset_ball (min_le_left _ _) hu)) w hw).1
        (hu'.trans huw)
      exact mem_iUnion.2 ⟨γ, _, ⟨u, hu, rfl⟩, hγ⟩
    have hdim := (Real.dimH_of_mem_nhds hcov).symm.trans (dimH_iUnion _)
    have hle : ∀ γ, dimH (c.act γ '' (ψ '' ball 0 (min ρ 1))) ≤ Module.finrank ℝ (Fin d → ℂ) :=
      fun γ => by
        rw [← image_comp, ← Real.dimH_of_mem_nhds (ball_mem_nhds (0 : Fin d → ℂ) hρ1)]
        exact (((contDiffOn_of_differentiableOn isOpen_ball
          ((c.act γ).differentiable.comp_differentiableOn hψd')).restrict_scalars ℝ).of_le
            (mod_cast le_top)).dimH_image_le (convex_ball _ _) subset_rfl
    have := hdim.trans_le (iSup_le hle)
    rw [hfin, hfin, Nat.cast_le] at this
    omega

variable {φ : BallBase (3 * g + n - 3) → StableNodalCurve.Moduli g n}
  {C : BallBase (3 * g + n - 3) → StableNodalCurve g n}

/-- The lift of a local universal family into a chart at its centre is injective on a small
ball. -/
theorem IsLocalFamily.exists_injective_lift (h : IsLocalFamily (3 * g + n - 3) φ C)
    {c : OrbifoldChart (3 * g + n - 3) (StableNodalCurve.Moduli g n)}
    (hc0 : c.toFun 0 = φ (ballCentre _)) (hlift : LiftsFamilies c) :
    ∃ ρ ∈ Ioc (0 : ℝ) 1, ∃ ψ : (Fin (3 * g + n - 3) → ℂ) → Fin (3 * g + n - 3) → ℂ,
      DifferentiableOn ℂ ψ (ball 0 ρ) ∧ MapsTo ψ (ball 0 ρ) c.source ∧ InjOn ψ (ball 0 ρ) ∧
        ψ 0 = 0 ∧ ∀ (b : Fin (3 * g + n - 3) → ℂ) (hb : b ∈ ball 0 1), b ∈ ball 0 ρ →
          c.toFun (ψ b) = φ ⟨b, hb⟩ := by
  obtain ⟨ρ, hρ, ψ, hψd, hψm, hψ0, hψ⟩ := hlift C h.2.2 0 c.zero_mem (by rw [hc0, h.2.1])
  have hsub : ball (0 : Fin (3 * g + n - 3) → ℂ) (min ρ 1) ⊆ ball 0 ρ :=
    ball_subset_ball (min_le_left _ _)
  have hsub1 : ball (0 : Fin (3 * g + n - 3) → ℂ) (min ρ 1) ⊆ ball 0 1 :=
    ball_subset_ball (min_le_right _ _)
  refine ⟨min ρ 1, ⟨lt_min hρ one_pos, min_le_right _ _⟩, ψ, hψd.mono hsub, hψm.mono_left hsub,
    fun v hv w hw hvw => ?_, hψ0, fun b hb hb' => by rw [hψ b hb (hsub hb'), h.2.1]⟩
  exact congrArg Subtype.val (h.1.injective (a₁ := ⟨v, hsub1 hv⟩) (a₂ := ⟨w, hsub1 hw⟩) (by
    rw [h.2.1, h.2.1, ← hψ v _ (hsub hv), ← hψ w _ (hsub hw), hvw]))

/-- **The group of a centred chart acts trivially** when a local universal family has the same
centre. -/
theorem IsLocalFamily.act_eq (h : IsLocalFamily (3 * g + n - 3) φ C)
    {c : OrbifoldChart (3 * g + n - 3) (StableNodalCurve.Moduli g n)}
    (hc0 : c.toFun 0 = φ (ballCentre _)) (hlift : LiftsFamilies c) (γ : c.G)
    (v : Fin (3 * g + n - 3) → ℂ) : c.act γ v = v := by
  obtain ⟨ρ, hρ, ψ, hψd, hψm, hψi, hψ0, hψ⟩ := IsLocalFamily.exists_injective_lift h hc0 hlift
  set W := ψ '' ball 0 ρ
  have hW : IsOpen W :=
    Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl isOpen_ball hψd.continuousOn hψi
  have h0W : (0 : Fin (3 * g + n - 3) → ℂ) ∈ W := ⟨0, mem_ball_self hρ.1, hψ0⟩
  have hV : ∀ᶠ w in 𝓝 (0 : Fin (3 * g + n - 3) → ℂ), c.act γ w = w := by
    filter_upwards [hW.mem_nhds h0W, ((c.act γ).continuous.tendsto' 0 0 (map_zero _)).eventually
      (hW.mem_nhds h0W)] with w ⟨a, ha, haw⟩ ⟨b, hb, hbw⟩
    have he : c.toFun w = c.toFun (c.act γ w) :=
      (c.eq_iff w (haw ▸ hψm ha) _ (hbw ▸ hψm hb)).2 ⟨γ, rfl⟩
    have h1 := ball_subset_ball (x := (0 : Fin (3 * g + n - 3) → ℂ)) hρ.2
    rw [← haw, hψ a (h1 ha) ha, haw, ← hbw, hψ b (h1 hb) hb] at he
    obtain rfl : a = b := congrArg Subtype.val (h.1.injective he)
    exact hbw.symm.trans haw
  have hlim : Tendsto (fun t : ℂ => t • v) (𝓝[≠] 0) (𝓝 0) :=
    ((continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul ℂ v)).mono_left
      nhdsWithin_le_nhds
  obtain ⟨t, ht, ht0⟩ := ((hlim.eventually hV).and self_mem_nhdsWithin).exists
  rw [map_smul] at ht
  exact smul_right_injective _ (show t ≠ 0 from ht0) ht

/-- **The automorphisms act trivially on the parameters**: their number is the same at all points
of a local universal family. -/
theorem IsLocalFamily.automorphismCount_eq (h : IsLocalFamily (3 * g + n - 3) φ C)
    (b b' : BallBase (3 * g + n - 3)) :
    (C b).automorphismCount = (C b').automorphismCount := by
  have hloc : IsLocallyConstant fun b => (C b).automorphismCount := by
    refine IsLocallyConstant.iff_eventually_eq _ |>.2 fun b₀ => ?_
    obtain ⟨r, hr, hsub⟩ := exists_ball_subset_unitBall b₀
    have hS0 : ballShift hr hsub (ballCentre _) = b₀ := ballShift_centre b₀ hr hsub
    have h' := IsLocalFamily.restrict h hr hsub
    obtain ⟨c, hc0, hcard, -, hlift, -⟩ := exists_orbifoldChart (stable_range (C b₀)) (C b₀)
    have hc0' : c.toFun 0 = (φ ∘ ballShift hr hsub) (ballCentre _) := by
      rw [hc0, comp_apply, hS0, h.2.1]
    obtain ⟨ρ, hρ, ψ, -, hψm, -, hψ0, hψ⟩ :=
      IsLocalFamily.exists_injective_lift h' hc0' hlift
    have hall : ∀ v, c.stabilizerCard v = Nat.card c.G := fun v =>
      Nat.card_congr (Equiv.subtypeUnivEquiv fun γ => IsLocalFamily.act_eq h' hc0' hlift γ v)
    have hnear : ∀ u : BallBase (3 * g + n - 3), (u : Fin (3 * g + n - 3) → ℂ) ∈ ball 0 ρ →
        (C (ballShift hr hsub u)).automorphismCount = Nat.card c.G := fun u hu => by
      rw [automorphismCount_eq_card (h.2.2.1 _), ← hall (ψ u)]
      refine hcard _ (hψm hu) _ ?_
      rw [hψ u u.2 hu, comp_apply, h.2.1]
    rw [← hS0, ← (isOpenEmbedding_ballShift hr hsub).map_nhds_eq, eventually_map]
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      (ball_mem_nhds ((ballCentre (3 * g + n - 3) : BallBase _) : Fin (3 * g + n - 3) → ℂ) hρ.1)]
      with u hu
    rw [hnear u hu, hnear (ballCentre _) (mem_ball_self hρ.1)]
  have : PreconnectedSpace (BallBase (3 * g + n - 3)) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_ball _ _).isPreconnected
  exact hloc.apply_eq_of_preconnectedSpace b b'

/-- **Universal property.**  Near a point at which its curve occurs in a local universal family,
every holomorphic family is classified by exactly one map of the parameters, which is
holomorphic. -/
theorem IsLocalFamily.exists_analyticAt (h : IsLocalFamily (3 * g + n - 3) φ C) {m : ℕ}
    {B : BallBase m → StableNodalCurve g n} (hB : IsBallFamily m B) {b₀ : BallBase m}
    {b : BallBase (3 * g + n - 3)}
    (hb : StableNodalCurve.Moduli.mk (B b₀) = StableNodalCurve.Moduli.mk (C b)) :
    ∃ F : (Fin m → ℂ) → Fin (3 * g + n - 3) → ℂ, AnalyticAt ℂ F b₀ ∧
      ∀ᶠ v in 𝓝 b₀, ∀ w, StableNodalCurve.Moduli.mk (B v) = StableNodalCurve.Moduli.mk (C w) ↔
        F v = w := by
  obtain ⟨r, hr, hrsub⟩ := exists_ball_subset_unitBall b₀
  obtain ⟨s, hs, hssub⟩ := exists_ball_subset_unitBall b
  have hB0 : ballShift hr hrsub (ballCentre _) = b₀ := ballShift_centre b₀ hr hrsub
  have hC0 : ballShift hs hssub (ballCentre _) = b := ballShift_centre b hs hssub
  have h' := IsLocalFamily.restrict h hs hssub
  obtain ⟨c, hc0, hlift, hlift', -⟩ := exists_orbifoldChart_lift (C b)
  have hc0' : c.toFun 0 = (φ ∘ ballShift hs hssub) (ballCentre _) := by
    rw [hc0, comp_apply, hC0, h.2.1]
  obtain ⟨ρ, hρ, ψ, hψd, hψm, hψi, hψ0, hψ⟩ :=
    IsLocalFamily.exists_injective_lift h' hc0' hlift
  obtain ⟨ρ', hρ', χ, hχd, hχm, hχ0, hχ⟩ :=
    hlift' m (B ∘ ballShift hr hrsub) (IsBallFamily.restrict hB hr hrsub)
      (by rw [comp_apply, hB0, hb])
  obtain ⟨θ, hθd, hW, hθ⟩ := exists_differentiableOn_inverse isOpen_ball hψd hψi
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  set D : (Fin m → ℂ) → Fin m → ℂ := fun v => (r : ℂ)⁻¹ • (v - b₀) with hD
  have hD0 : D b₀ = 0 := by simp [hD]
  have hDd : Differentiable ℂ D := by fun_prop
  have h0W : χ (D b₀) ∈ ψ '' ball 0 ρ := ⟨0, mem_ball_self hρ.1, by rw [hψ0, hD0, hχ0]⟩
  have hχa : AnalyticAt ℂ χ (D b₀) :=
    analyticOnNhd_of_differentiableOn isOpen_ball hχd _ (by rw [hD0]; exact mem_ball_self hρ')
  have hDa : AnalyticAt ℂ D b₀ :=
    analyticOnNhd_of_differentiableOn isOpen_univ hDd.differentiableOn _ trivial
  refine ⟨fun v => b + (s : ℂ) • θ (χ (D v)), ?_, ?_⟩
  · have hθa := ((analyticOnNhd_of_differentiableOn hW hθd _ h0W).comp hχa).comp hDa
    exact analyticAt_const.add (hθa.fun_const_smul (c := (s : ℂ)))
  have h1 : ∀ᶠ v in 𝓝 (b₀ : Fin m → ℂ), D v ∈ ball 0 (min ρ' 1) ∧ χ (D v) ∈ ψ '' ball 0 ρ :=
    ((hDd.continuous.tendsto' _ _ hD0).eventually (ball_mem_nhds _ (lt_min hρ' one_pos))).and
      ((hχa.continuousAt.comp hDa.continuousAt).eventually (hW.mem_nhds h0W))
  filter_upwards [continuous_subtype_val.continuousAt.eventually h1] with v ⟨hv, z, hz, hzv⟩ w
  have hv1 := ball_subset_ball (min_le_right ρ' 1) hv
  have hz1 := ball_subset_ball hρ.2 hz
  have e1 : ballShift hr hrsub ⟨D v, hv1⟩ = v := Subtype.ext (by simp [ballShift, hD, hr0])
  have e2 : StableNodalCurve.Moduli.mk (B v) = φ (ballShift hs hssub ⟨z, hz1⟩) := by
    have h2 := hχ ⟨D v, hv1⟩ (ball_subset_ball (min_le_left ρ' 1) hv)
    rw [comp_apply, e1] at h2
    rw [← h2, ← hzv, hψ z hz1 hz, comp_apply]
  rw [e2, ← h.2.1, h.1.injective.eq_iff, Subtype.ext_iff, ← hzv, hθ z hz]
  rfl

/-- A family whose classifying map factors through a local universal family does so by a
holomorphic map. -/
theorem IsLocalFamily.differentiableOn_of_classifies (h : IsLocalFamily (3 * g + n - 3) φ C)
    {B : BallBase (3 * g + n - 3) → StableNodalCurve g n}
    (hB : IsBallFamily (3 * g + n - 3) B)
    {F : (Fin (3 * g + n - 3) → ℂ) → Fin (3 * g + n - 3) → ℂ}
    (hF : ∀ b : BallBase (3 * g + n - 3), ∃ hb : F b ∈ ball 0 1,
      StableNodalCurve.Moduli.mk (B b) = φ ⟨F b, hb⟩) :
    DifferentiableOn ℂ F (ball 0 1) := by
  intro v hv
  have hBF : ∀ b, StableNodalCurve.Moduli.mk (B b) =
      StableNodalCurve.Moduli.mk (C ⟨F b, (hF b).1⟩) := fun b => (hF b).2.trans (h.2.1 _)
  obtain ⟨G, hG, hBG⟩ := IsLocalFamily.exists_analyticAt h hB (hBF ⟨v, hv⟩)
  have hFG : ∀ᶠ x in 𝓝 v, F x = G x := by
    rw [← isOpen_ball.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨v, hv⟩, eventually_map]
    exact hBG.mono fun b hb => ((hb _).1 (hBF b)).symm
  exact (hG.differentiableAt.congr_of_eventuallyEq hFG).differentiableWithinAt

/-- **Changes of parameters between local universal families preserve the orientation**: their
derivatives are bijective and, as real maps, have positive determinant. -/
theorem IsLocalFamily.det_fderiv_pos (h : IsLocalFamily (3 * g + n - 3) φ C)
    {φ' : BallBase (3 * g + n - 3) → StableNodalCurve.Moduli g n}
    {C' : BallBase (3 * g + n - 3) → StableNodalCurve g n}
    (h' : IsLocalFamily (3 * g + n - 3) φ' C')
    {F : (Fin (3 * g + n - 3) → ℂ) → Fin (3 * g + n - 3) → ℂ}
    (hF : ∀ b : BallBase (3 * g + n - 3), ∃ hb : F b ∈ ball 0 1, φ' b = φ ⟨F b, hb⟩)
    (b : BallBase (3 * g + n - 3)) :
    0 < LinearMap.det ((fderiv ℂ F b).toLinearMap.restrictScalars ℝ) := by
  have hd := IsLocalFamily.differentiableOn_of_classifies h h'.2.2 (F := F) fun b =>
    ⟨(hF b).1, (h'.2.1 b).symm.trans (hF b).2⟩
  have hinj : InjOn F (ball 0 1) := fun x hx y hy hxy => by
    refine congrArg Subtype.val (h'.1.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) ?_)
    rw [(hF ⟨x, hx⟩).2, (hF ⟨y, hy⟩).2]
    exact congrArg φ (Subtype.ext hxy)
  have hbij := bijective_fderiv_of_injOn rfl isOpen_ball hd hinj b.2
  rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply]
  exact Complex.normSq_pos.2
    (LinearEquiv.ofBijective (fderiv ℂ F b).toLinearMap hbij).isUnit_det'.ne_zero

/-- A holomorphic family of dimension `3g - 3 + n` is a local universal family as soon as no two of
its curves are isomorphic. -/
theorem isLocalFamily_iff_injective (hC : IsBallFamily (3 * g + n - 3) C) :
    IsLocalFamily (3 * g + n - 3) (fun b => StableNodalCurve.Moduli.mk (C b)) C ↔
      Injective fun b => StableNodalCurve.Moduli.mk (C b) := by
  refine ⟨fun h => h.1.injective, fun h => ⟨.of_continuous_injective_isOpenMap
    (continuous_mk_of_isBallFamily hC) h (isOpenMap_iff_nhds_le.2 fun b N hN => ?_),
    fun _ => rfl, hC⟩⟩
  obtain ⟨r, hr, hsub⟩ := exists_ball_subset_unitBall b
  have hS := isOpenEmbedding_ballShift hr hsub
  have hS0 : ballShift hr hsub (ballCentre _) = b := ballShift_centre b hr hsub
  obtain ⟨c, hc0, -, hlift, -⟩ := exists_orbifoldChart_lift (C b)
  obtain ⟨ρ, hρ, ψ, hψd, hψm, hψ0, hψ⟩ := hlift _ (C ∘ ballShift hr hsub)
    (IsBallFamily.restrict hC hr hsub) (by rw [comp_apply, hS0])
  have hN' : ∀ᶠ v in 𝓝 (0 : Fin (3 * g + n - 3) → ℂ), v ∈ ball 0 ρ ∧ ∃ hv : v ∈ ball 0 1,
      StableNodalCurve.Moduli.mk (C (ballShift hr hsub ⟨v, hv⟩)) ∈ N := by
    refine (isOpen_ball.eventually_mem (mem_ball_self hρ)).and ?_
    rw [← isOpen_ball.isOpenEmbedding_subtypeVal.map_nhds_eq (ballCentre _), eventually_map]
    exact ((hS.continuous.tendsto' _ _ hS0).eventually hN).mono fun u hu => ⟨u.2, hu⟩
  obtain ⟨δ, hδ, hδN⟩ := Metric.eventually_nhds_iff_ball.1 hN'
  have hinj : InjOn ψ (ball 0 δ) := fun v hv w hw hvw => by
    obtain ⟨hv, hv1, -⟩ := hδN v hv
    obtain ⟨hw, hw1, -⟩ := hδN w hw
    have := hψ ⟨v, hv1⟩ hv
    rw [hvw, hψ ⟨w, hw1⟩ hw] at this
    exact congrArg Subtype.val (hS.injective (h this)).symm
  have hopen := (exists_differentiableOn_inverse isOpen_ball
    (hψd.mono fun v hv => (hδN v hv).1) hinj).choose_spec.2.1
  refine mem_of_superset ((c.isOpen_image _ ?_ hopen).mem_nhds
    ⟨0, ⟨0, mem_ball_self hδ, hψ0⟩, hc0⟩) ?_
  · rintro _ ⟨v, hv, rfl⟩
    exact hψm (hδN v hv).1
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    obtain ⟨hv, hv1, hvN⟩ := hδN v hv
    rwa [hψ ⟨v, hv1⟩ hv]

/-- **Local universal families are the families with the universal property**: every holomorphic
family, over a ball of any dimension, is near each point at which its curve occurs in `C` classified
by exactly one map to the parameters of `C`, and this map is holomorphic. -/
theorem isLocalFamily_iff {d : ℕ} {φ : BallBase d → StableNodalCurve.Moduli g n}
    {C : BallBase d → StableNodalCurve g n} :
    IsLocalFamily d φ C ↔ (∀ b, φ b = StableNodalCurve.Moduli.mk (C b)) ∧ IsBallFamily d C ∧
      ∀ (m : ℕ) (B : BallBase m → StableNodalCurve g n), IsBallFamily m B → ∀ b₀ b,
        StableNodalCurve.Moduli.mk (B b₀) = φ b →
          ∃ F : (Fin m → ℂ) → Fin d → ℂ, AnalyticAt ℂ F b₀ ∧
            ∀ᶠ v in 𝓝 b₀, ∀ w, StableNodalCurve.Moduli.mk (B v) = φ w ↔ F v = w := by
  refine ⟨fun h => ⟨h.2.1, h.2.2, fun m B hB b₀ b hb => ?_⟩, fun ⟨hφ, hC, h⟩ => ⟨?_, hφ, hC⟩⟩
  · obtain rfl := IsLocalFamily.dim_eq h
    obtain ⟨F, hF, hBF⟩ := IsLocalFamily.exists_analyticAt h hB (hb.trans (h.2.1 b))
    exact ⟨F, hF, by simpa only [h.2.1] using hBF⟩
  have hinj : Injective φ := fun b b' hb => by
    obtain ⟨F, -, hF⟩ := h _ C hC b b (hφ b).symm
    exact Subtype.ext (((hF.self_of_nhds b).1 (hφ b).symm).symm.trans
      ((hF.self_of_nhds b').1 ((hφ b).symm.trans hb)))
  refine .of_continuous_injective_isOpenMap ?_ hinj (isOpenMap_iff_nhds_le.2 fun b N hN => ?_)
  · rw [funext hφ]
    exact continuous_mk_of_isBallFamily hC
  obtain ⟨c, hc0, -, -, hK⟩ := exists_orbifoldChart_lift (C b)
  obtain ⟨ε, hε, K, hK, hKc⟩ := hK (hC.1 b)
  have hKb : StableNodalCurve.Moduli.mk (K (ballCentre _)) = φ b := by
    rw [hKc, smul_zero, hc0, hφ]
  obtain ⟨F, hF, hKF⟩ := h _ K hK (ballCentre _) b hKb
  have hF0 : F 0 = b := (hKF.self_of_nhds b).1 hKb
  have hN' : ∀ᶠ x in 𝓝 (F 0), ∃ hx : x ∈ ball 0 1, φ ⟨x, hx⟩ ∈ N := by
    rw [hF0, ← isOpen_ball.isOpenEmbedding_subtypeVal.map_nhds_eq b, eventually_map]
    exact (show ∀ᶠ u in 𝓝 b, φ u ∈ N from hN).mono fun u hu => ⟨u.2, hu⟩
  have hε0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.ne'
  have hcN : ∀ᶠ v in 𝓝 (0 : Fin (3 * g + n - 3) → ℂ), c.toFun ((ε : ℂ) • v) ∈ N := by
    have := hKF.and (continuous_subtype_val.continuousAt.eventually
      (hF.continuousAt.eventually hN'))
    rw [← isOpen_ball.isOpenEmbedding_subtypeVal.map_nhds_eq (ballCentre _), eventually_map]
    filter_upwards [this] with v ⟨hv, hx, hxN⟩
    rwa [← hKc, (hv ⟨_, hx⟩).2 rfl]
  obtain ⟨δ, hδ, hδN⟩ := Metric.eventually_nhds_iff_ball.1
    ((c.isOpen_source.eventually_mem c.zero_mem).and
      (((continuous_const_smul (ε : ℂ)⁻¹).tendsto' _ _ (smul_zero _)).eventually hcN))
  refine mem_of_superset ((c.isOpen_image _ (fun v hv => (hδN v hv).1) isOpen_ball).mem_nhds
    ⟨0, mem_ball_self hδ, hc0.trans (hφ b).symm⟩) ?_
  rintro _ ⟨v, hv, rfl⟩
  simpa only [smul_inv_smul₀ hε0] using (hδN v hv).2

/-- **Centres of local universal families are dense**, also near the curves with nodes. -/
theorem exists_isLocalFamily_mem {O : Set (StableNodalCurve.Moduli g n)} (hO : IsOpen O)
    (hne : O.Nonempty) : ∃ φ C, IsLocalFamily (g := g) (n := n) (3 * g + n - 3) φ C ∧
      φ (ballCentre _) ∈ O :=
  exists_isLocalFamily
    (fun C => (exists_orbifoldChart (stable_range C) C).imp fun _ hc => ⟨hc.1, hc.2.2.1⟩) hO hne

end FurtherTheory
