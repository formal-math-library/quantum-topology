/-
Capped tori and discs lifted to a covering.
-/
import Canon.Lemmas.DiscEmbedding.Dual.SheetLift
import Canon.Lemmas.SimplyConnectedFour.Proofs.Whitney.CliffordSpheres

/-!
# Capped tori and discs lifted to a covering

Let a group act freely on a manifold `E` over a local diffeomorphism `P : E → N`.  A capped torus
in general position with a disc in `N` lifts to `E`, and the translates of the lifts are a system
in general position there.

## Main results

* `FurtherProofs.CyclicFour.isCliffordSystem_lift`: the lifted system.
-/

open Set Function Filter Topology Metric SimplyConnectedFour
open HandleCalculus.Wall (squash norm_squash_lt)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.CyclicFour

/-- A continuous lift of a local diffeomorphism is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_lift {E₁ E₂ H₁ H₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₁] [TopologicalSpace H₂]
    {I : ModelWithCorners ℝ E₁ H₁} {J : ModelWithCorners ℝ E₂ H₂} {Y N E : Type*}
    [TopologicalSpace Y] [ChartedSpace H₁ Y] [TopologicalSpace N] [ChartedSpace H₂ N]
    [TopologicalSpace E] [ChartedSpace H₂ E] {P : E → N} (hP : IsLocalDiffeomorph J J ∞ P)
    {f : Y → N} {fl : Y → E} {y : Y} (hf : IsLocalDiffeomorphAt I J ∞ f y)
    (hc : ContinuousAt fl y) (h : ∀ᶠ z in 𝓝 y, P (fl z) = f z) :
    IsLocalDiffeomorphAt I J ∞ fl y := by
  have hy : P (fl y) = f y := h.self_of_nhds
  have h1 : IsLocalDiffeomorphAt I J ∞ ((hP (fl y)).localInverse ∘ f) y :=
    IsLocalDiffeomorphAt.comp _ _ hf (by rw [← hy]; exact (hP (fl y)).localInverse_isLocalDiffeomorphAt)
  refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq h1 ?_
  filter_upwards [hc.eventually (hP (fl y)).localInverse_eventuallyEq_left, h] with z hz hz'
  rw [comp_apply, ← hz']
  exact hz

variable {N E G : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 4) N]
  [IsManifold (𝓡∂ 4) ∞ N] [TopologicalSpace E] [ChartedSpace (EuclideanHalfSpace 4) E]
  [IsManifold (𝓡∂ 4) ∞ E] [Group G] [MulAction G E] [ContinuousConstSMul G E] {P : E → N}
  {f : EuclideanSpace ℝ (Fin 2) → N} {Γ : ℂ × ℂ → N} {fl : EuclideanSpace ℝ (Fin 2) → E}
  {Γl : ℂ × ℂ → E} {V : Set (ℂ × ℂ)}

/-- **The lifted system.** -/
theorem isCliffordSystem_lift (hP : IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ P)
    (hinv : ∀ (x : G) e, P (x • e) = P e) (hfree : ∀ (x y : G) (e : E), x • e = y • e → x = y)
    (h : IsCliffordSystem (fun _ : Unit => f) fun _ => Γ) (hfl : Continuous fl)
    (hpf : ∀ a, P (fl a) = f a) (hV : IsOpen V) (hTV : cappedTorus ⊆ V) (hΓl : ContinuousOn Γl V)
    (hpΓ : ∀ w ∈ V, P (Γl w) = Γ w) :
    IsCliffordSystem (fun (x : G) a => x • fl a) fun (x : G) w => x • Γl w := by
  have hΓx : ∀ (x : G), ∀ w ∈ V, P (x • Γl w) = Γ w := fun x w hw => (hinv x _).trans (hpΓ w hw)
  have hfx : ∀ (x : G) a, P (x • fl a) = f a := fun x a => (hinv x _).trans (hpf a)
  have hΓc : ∀ (x : G), ∀ w ∈ V, ContinuousAt (fun w => x • Γl w) w := fun x w hw =>
    (hΓl.continuousAt (hV.mem_nhds hw)).const_smul x
  have hcap : ∀ z : ℂ, ((-1 : ℂ), squash 1 z) ∈ cappedTorus := fun z =>
    Or.inr ⟨rfl, mem_closedBall_zero_iff.2 (norm_squash_lt one_pos z).le⟩
  have hloc : ∀ (x : G), ∀ w ∈ cappedTorus,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (fun w => x • Γl w) w := fun x w hw =>
    isLocalDiffeomorphAt_lift hP (h.isLocalDiffeomorphAt () w hw) (hΓc x w (hTV hw))
      (eventually_of_mem (hV.mem_nhds (hTV hw)) (hΓx x))
  have hPc : ContMDiff (𝓡∂ 4) (𝓡∂ 4) 1 P := hP.contMDiff.of_le (by simp)
  have hPb : ∀ e, Bijective (mfderiv (𝓡∂ 4) (𝓡∂ 4) P e) := fun e =>
    IsLocalDiffeomorph.bijective_mfderiv hP e
  have hPcap : ∀ x : G, P ∘ capMap (fun w => x • Γl w) = capMap Γ := fun x =>
    funext fun z => hΓx x _ (hTV (hcap z))
  have hPeast : ∀ x : G, P ∘ eastMap (fun w => x • Γl w) = eastMap Γ := fun x =>
    funext fun z => hΓx x _ (hTV (Or.inl (eastBranch_zero_mem z)))
  have hPf : ∀ x : G, (P ∘ fun a => x • fl a) = f := fun x => funext (hfx x)
  have hcapd : ∀ (x : G) z, MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡∂ 4) (capMap fun w => x • Γl w) z :=
    fun x z => MDifferentiableAt.comp z (g := fun w => x • Γl w)
      (f := fun z : ℂ => ((-1 : ℂ), squash 1 z))
      ((hloc x _ (hcap z)).contMDiffAt.mdifferentiableAt (by simp))
      ((contMDiff_const.prodMk_space
        (HandleCalculus.Wall.isLocalDiffeomorph_squash one_pos).contMDiff z).mdifferentiableAt
          (by simp))
  have heastd : ∀ (x : G) z, MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡∂ 4) (eastMap fun w => x • Γl w) z :=
    fun x z => MDifferentiableAt.comp z (g := fun w => x • Γl w) (f := fun z => eastBranch z 0)
      ((hloc x _ (Or.inl (eastBranch_zero_mem z))).contMDiffAt.mdifferentiableAt (by simp))
      ((contDiff_eastBranch.comp
        (contDiff_id.prodMk contDiff_const)).differentiable (by simp) z).mdifferentiableAt
  have hflc : ∀ (x : G), ContMDiff (𝓡 2) (𝓡∂ 4) 1 fun a => x • fl a := fun x a => by
    have h1 : ContMDiffAt (𝓡 2) (𝓡∂ 4) 1 ((hP (x • fl a)).localInverse ∘ f) a :=
      ContMDiffAt.comp a (by
        rw [← hfx x a]
        exact (hP (x • fl a)).localInverse_contMDiffAt.of_le (by simp)) (h.smooth_disc () a)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [(hfl.const_smul x).continuousAt.eventually
      (hP (x • fl a)).localInverse_eventuallyEq_left] with b hb
    rw [comp_apply, ← hfx x b]
    exact hb.symm
  have hfld : ∀ (x : G) a, MDifferentiableAt (𝓡 2) (𝓡∂ 4) (fun a => x • fl a) a := fun x a =>
    (hflc x a).mdifferentiableAt one_ne_zero
  refine
    { isLocalDiffeomorphAt := hloc
      meeting := fun x y w hw w' hw' he => ?_
      transverse := fun x y z z' hne he => ?_
      not_triple := fun x a b c hab hac hbc h1 h2 => ?_
      smooth_disc := hflc
      disc_meeting := fun x y a w hw he => ?_
      transverse_cap := fun x y a z he => ?_
      transverse_east := fun x y a he => ?_ }
  · have he' := congrArg P he
    rw [hΓx x w (hTV hw), hΓx y w' (hTV hw')] at he'
    rcases h.meeting () () w hw w' hw' he' with ⟨-, rfl⟩ | hc
    · exact Or.inl ⟨hfree x y _ he, rfl⟩
    · exact Or.inr hc
  · refine (DiscEmbedding.surjective_sumDeriv_lift_iff hPc hPb he (hcapd x z) (hcapd y z')).1 ?_
    rw [hPcap, hPcap]
    refine h.transverse () () z z' (fun _ hz => ?_)
      ((congrFun (hPcap x) z).symm.trans ((congrArg P he).trans (congrFun (hPcap y) z')))
    subst hz
    exact hne (hfree x y _ he) rfl
  · exact h.not_triple () a b c hab hac hbc
      ((congrFun (hPcap x) a).symm.trans ((congrArg P h1).trans (congrFun (hPcap x) c)))
      ((congrFun (hPcap x) b).symm.trans ((congrArg P h2).trans (congrFun (hPcap x) c)))
  · exact h.disc_meeting () () a w hw
      ((hfx y a).symm.trans ((congrArg P he).trans (hΓx x w (hTV hw))))
  · refine (DiscEmbedding.surjective_sumDeriv_lift_iff (fl := fun a => y • fl a)
      (gl := capMap fun w => x • Γl w) hPc hPb he (hfld y a) (hcapd x z)).1 ?_
    rw [hPcap, hPf]
    exact h.transverse_cap () () a z
      ((hfx y a).symm.trans ((congrArg P he).trans (congrFun (hPcap x) z)))
  · refine (DiscEmbedding.surjective_sumDeriv_lift_iff (fl := fun a => y • fl a)
      (gl := eastMap fun w => x • Γl w) hPc hPb he (hfld y a) (heastd x 0)).1 ?_
    rw [hPeast, hPf]
    exact h.transverse_east () () a
      ((hfx y a).symm.trans ((congrArg P he).trans (congrFun (hPeast x) 0)))

end FurtherProofs.CyclicFour
