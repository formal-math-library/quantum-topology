/-
Injective points of the discs that move in the planes.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.ChartEquation
import Canon.Lemmas.FloerAnalysis.TR.InjectivePoints
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.Confined
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.Discs

/-!
# Discs that move in the planes

A plane that moves along a disc passes its origin on the right edge, and the other planes stay in a
bounded region.  So the disc meets the region of the shears, and has injective points there where it
has a velocity in the planes.

## Main results

* `SymplecticKhovanov.isOpen_planeShears`: the region of the shears is open.
* `SymplecticKhovanov.IsResolved.norm_le`: the bounds for the planes.
* `SymplecticKhovanov.IsResolved.exists_isOpen_injective`: the injective points.
-/

open Set Metric HeegaardFloer EmbeddedKahler FloerAnalysis SeidelSmith
open scoped Manifold ContDiff Topology

noncomputable section

namespace SymplecticKhovanov

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

/-- A holomorphic function on the disc that is not constant has no critical points somewhere in
every open subset. -/
theorem exists_deriv_ne_zero {f : ℂ → ℂ} (hc : ContinuousOn f (closedBall 0 1))
    (hd : DifferentiableOn ℂ f (ball 0 1)) (hf : ¬∃ c, ∀ z ∈ closedBall (0 : ℂ) 1, f z = c)
    {U : Set ℂ} (hU : IsOpen U) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hzU : z ∈ U) :
    ∃ w ∈ ball (0 : ℂ) 1 ∩ U, deriv f w ≠ 0 := by
  by_contra! h
  have hb := (convex_ball (0 : ℂ) 1).isPreconnected
  have h1 : EqOn (deriv f) 0 (ball 0 1) :=
    ((hd.deriv isOpen_ball).analyticOnNhd
      isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero hb hz
        (Filter.eventually_of_mem ((isOpen_ball.inter hU).mem_nhds ⟨hz, hzU⟩) h)
  have h2 : EqOn f (fun _ => f z) (ball 0 1) := fun w hw =>
    isOpen_ball.is_const_of_deriv_eq_zero hb hd h1 hw hz
  exact hf ⟨f z, fun w hw => h2.of_subset_closure hc continuousOn_const ball_subset_closedBall
    (closure_ball (0 : ℂ) one_ne_zero).ge hw⟩

variable {d N : ℕ} {M : Type*} [TopologicalSpace M] {E : Type*} [NormedAddCommGroup E] {ι : M → E}
  {R : ℝ}

/-- The region of the shears is open. -/
theorem isOpen_planeShears (hι : Continuous ι) : IsOpen (planeShears N ι R) := by
  have h (k : Fin N) : Continuous fun p : M × (Fin N → ℂ) => ‖p.2 k‖ := by fun_prop
  have h1 : IsOpen {p : M × (Fin N → ℂ) | ∃ k, ‖p.2 k‖ < 1 / 2} := by
    simp only [ofPred_exists]
    exact isOpen_iUnion fun k => isOpen_lt (h k) continuous_const
  have h2 : IsOpen {p : M × (Fin N → ℂ) | ∀ k, ‖p.2 k‖ < 6} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun k => isOpen_lt (h k) continuous_const
  exact (isOpen_lt (hι.comp continuous_fst).norm continuous_const).inter (h1.inter h2)

variable [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M]
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {O : Set (M × (Fin N → ℂ))}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + N) → ℂ) (M × (Fin N → ℂ))}
  {u : C(closedBall (0 : ℂ) 1, M × (Fin N → ℂ))}

/-- Where the part of a disc in some plane is not critical, the disc has a velocity in this
plane. -/
theorem snd_flatDeriv_apply_ne_zero (hA : IsSheared (fun _ => J) O A)
    (hu : IsHolomorphicDisk 𝓘(ℝ, Fin (d + N) → ℂ) A u) {q : ℝ × ℝ} (hq : q ∈ openStrip) {k : Fin N}
    (hk : deriv (fun z => (diskExtension u z).2 k)
      (stripMap (Complex.equivRealProdCLM.symm q)) ≠ 0) :
    ((joinEquiv d N).symm (GLUB.flatDeriv (stripForm u) q (0, 1))).2 k ≠ 0 := fun h => by
  have hre : (Complex.equivRealProdCLM.symm q).re ∈ Ioo (0 : ℝ) 1 :=
    (StripDisc.re_equivRealProdCLM_symm q).symm ▸ hq.1
  have hE := exp_pi_I_mul_add_I_ne_zero hre.1.le hre.2.le
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin (d + N) → ℂ) (stripForm u) q :=
    ((StripDisc.contMDiffOn_stripForm hu.1).contMDiffAt
      (isOpen_openStrip.mem_nhds hq)).mdifferentiableAt (by simp)
  have h1 : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin N → ℂ) (fun p => (stripForm u p).2) q
      ((0, 1) : ℝ × ℝ) : Fin N → ℂ) k = 0 :=
    (congrFun (congrArg Prod.snd (mfderiv_joined hmd ((0, 1) : ℝ × ℝ))) k).symm.trans h
  have h2 := ((hasMFDerivAt_joinSnd (stripForm u q)).mdifferentiableAt.comp q
    hmd).hasMFDerivAt.hasFDerivAt.comp_hasDerivAt q.2
      ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))
  have h3 : HasDerivAt (fun t => (stripForm u (q.1, t)).2 k) 0 q.2 :=
    (hasDerivAt_pi.1 h2 k).congr_deriv h1
  have h4 : HasDerivAt (fun t : ℝ => Complex.equivRealProdCLM.symm (q.1, t)) Complex.I q.2 := by
    simp only [Complex.equivRealProdCLM_symm_apply]
    exact ((Complex.ofRealCLM.hasDerivAt.mul_const Complex.I).const_add _).congr_deriv (by simp)
  have h5 := ((differentiableOn_pi.1 (hA.differentiableOn_snd hu) k).differentiableAt
    (isOpen_ball.mem_nhds (StripDisc.stripMap_mem_ball hre))).hasDerivAt
  have h6 := ((h5.comp _ (hasDerivAt_stripMap hE)).scomp
    (h := fun t => Complex.equivRealProdCLM.symm (q.1, t)) q.2 h4).unique
      (h3.congr_of_eventuallyEq (.of_forall fun t =>
        congrArg (fun p => p.2 k) (StripDisc.stripForm_eq u (q.1, t)).symm))
  exact div_ne_zero (mul_ne_zero Complex.two_pi_I_ne_zero (Complex.exp_ne_zero _))
    (pow_ne_zero 2 hE) ((mul_eq_zero.1 ((smul_eq_zero.1 h6).resolve_left
      Complex.I_ne_zero)).resolve_left hk)

namespace IsResolved

variable {L₀ : Set M} {L : (Fin N → Bool) → Set M} {V : Set (M × (Fin N → ℂ))}
  {x y : M × (Fin N → ℂ)} (hV : IsResolved (d := d) L V)

include hV

/-- The planes of a disc stay in a bounded region. -/
theorem norm_le (hA : IsSheared (fun _ => J) O A)
    (hu : IsDiscBetween (L₀ ×ˢ antidiagonal N) (shiftPlanes 1 '' V) A x y u) (k : Fin N)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : ‖(diskExtension u z).2 k‖ ≤ 5 := by
  have hs := fun z (hz : z ∈ sphere (0 : ℂ) 1) => hV.edges hu.isWhitneyDisk k hz
  have hI : -Complex.I ∈ sphere (0 : ℂ) 1 := by simp
  refine norm_le_of_cross (f := fun z => (diskExtension u z).2 k)
    ((continuous_apply k).comp_continuousOn
      (continuous_snd.comp_continuousOn StripDisc.continuousOn_diskExtension)) le_rfl
    (fun z hz _ => (differentiableOn_pi.1 (hA.differentiableOn_snd hu.isHolomorphicDisk)
      k).differentiableAt (isOpen_ball.mem_nhds hz)) (fun z hz => ?_)
    ⟨-Complex.I, sphere_subset_closedBall hI, ?_⟩ hz
  · exact (le_total 0 z.re).imp (hs z hz).1 fun h => ⟨1, by simp, (hs z hz).2 h⟩
  · exact (norm_le_of_mem_cross ((hs _ hI).1 (by simp)) ((hs _ hI).2 (by simp))).trans (by norm_num)

/-- A disc that moves in a plane meets the region of the shears near the origin of this plane. -/
theorem exists_mem_planeShears (hι : Continuous ι) (hA : IsSheared (fun _ => J) O A)
    (hL₀ : ∀ m ∈ L₀, ‖ι m‖ < R)
    (hu : IsDiscBetween (L₀ ×ˢ antidiagonal N) (shiftPlanes 1 '' V) A x y u) {k : Fin N}
    (hk : ∃ z, (u z).2 k ≠ x.2 k) :
    ∃ z ∈ ball (0 : ℂ) 1, diskExtension u z ∈ planeShears N ι R ∩ {p | ‖p.2 k‖ < 1 / 2} := by
  obtain ⟨z, hz, hz0, h0⟩ := hV.exists_eq_zero hA hu hk
  have hz' := sphere_subset_closedBall hz
  have hlt : ‖(diskExtension u z).2 k‖ < 1 / 2 := by
    rw [h0]
    norm_num
  have h1 : diskExtension u z ∈ planeShears N ι R := by
    refine ⟨hL₀ _ ?_, ⟨k, hlt⟩, fun l => (hV.norm_le hA hu l hz').trans_lt (by norm_num)⟩
    rw [StripDisc.diskExtension_apply hz']
    exact (hu.isWhitneyDisk.2.2.1 ⟨z, hz'⟩ (mem_sphere_zero_iff_norm.1 hz) hz0).1
  have h2 : z ∈ closure (ball (0 : ℂ) 1) := by rwa [closure_ball _ one_ne_zero]
  have h3 := (StripDisc.continuousOn_diskExtension (u := u) z hz').mono ball_subset_closedBall
  exact (mem_closure_iff_nhdsWithin_neBot.1 h2).nonempty_of_mem
    (Filter.inter_mem self_mem_nhdsWithin (h3 (((isOpen_planeShears hι).inter
      (isOpen_lt (by fun_prop) continuous_const)).mem_nhds ⟨h1, hlt⟩)))

/-- **Discs that move in the planes** have an open set of injective points over the region of the
shears where they move in some plane near its origin. -/
theorem exists_isOpen_injective [InnerProductSpace ℂ E] (hι : IsKahlerEmbedding (d := d) ι)
    (hA : IsSheared (fun _ => J) (planeShears N ι R) A) (hL₀ : ∀ m ∈ L₀, ‖ι m‖ < R)
    (hu : IsDiscBetween (L₀ ×ˢ antidiagonal N) (shiftPlanes 1 '' V) A x y u)
    (hne : ∃ z, (u z).2 ≠ x.2) :
    ∃ (k : Fin N) (U : Set (ℝ × ℝ)), IsOpen U ∧ U.Nonempty ∧ U ⊆ openStrip ∧ ∀ z ∈ U,
      (stripForm u z ≠ x ∧ stripForm u z ≠ y ∧
        ∀ t, stripForm u (z.1, t) = stripForm u z → t = z.2) ∧
      (stripForm u z ∈ planeShears N ι R ∧ ‖(stripForm u z).2 k‖ < 1 / 2) ∧
        ((joinEquiv d N).symm (GLUB.flatDeriv (stripForm u) z (0, 1))).2 k ≠ 0 := by
  have hιc : Continuous ι := hι.1.isEmbedding.continuous
  have : T2Space M := hι.1.isEmbedding.t2Space
  obtain ⟨k, hk⟩ : ∃ k, ∃ z, (u z).2 k ≠ x.2 k :=
    let ⟨z, hz⟩ := hne; let ⟨k, hk⟩ := Function.ne_iff.1 hz; ⟨k, z, hk⟩
  obtain ⟨z, hz, hz'⟩ := hV.exists_mem_planeShears hιc hA hL₀ hu hk
  let O : Set (M × (Fin N → ℂ)) := planeShears N ι R ∩ {p | ‖p.2 k‖ < 1 / 2}
  -- the part of the disc in the plane that moves
  let f (z : ℂ) : ℂ := (diskExtension u z).2 k
  have hc : ContinuousOn (diskExtension u) (closedBall 0 1) := StripDisc.continuousOn_diskExtension
  have hd : DifferentiableOn ℂ f (ball 0 1) :=
    differentiableOn_pi.1 (hA.differentiableOn_snd hu.isHolomorphicDisk) k
  have hnc : ¬∃ c, ∀ z ∈ closedBall (0 : ℂ) 1, f z = c := fun ⟨c, h⟩ => by
    obtain ⟨z, hz⟩ := hk
    have h1 := h z z.2
    have h2 := h (-Complex.I) (by simp)
    simp only [f, (diskExtension_ends hu.isWhitneyDisk).1, StripDisc.diskExtension_apply z.2]
      at h1 h2
    exact hz (h1.trans h2.symm)
  have hO : IsOpen (ball (0 : ℂ) 1 ∩ diskExtension u ⁻¹' O) :=
    (hc.mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball
      ((isOpen_planeShears hιc).inter (isOpen_lt (by fun_prop) continuous_const))
  obtain ⟨w, ⟨-, hw⟩, hf⟩ := exists_deriv_ne_zero ((continuous_apply k).comp_continuousOn
    (continuous_snd.comp_continuousOn hc)) hd hnc hO hz ⟨hz, hz'⟩
  -- the points over the region of the shears where it is not critical
  let W : Set (ℝ × ℝ) := openStrip ∩ (fun q => stripMap (Complex.equivRealProdCLM.symm q)) ⁻¹'
    ((ball (0 : ℂ) 1 ∩ diskExtension u ⁻¹' O) ∩ deriv f ⁻¹' {0}ᶜ)
  have hW : IsOpen W := by
    refine ContinuousOn.isOpen_inter_preimage (fun q hq => ?_) isOpen_openStrip
      (((hd.deriv isOpen_ball).continuousOn.mono inter_subset_left).isOpen_inter_preimage hO
        isOpen_compl_singleton)
    have hre : (Complex.equivRealProdCLM.symm q).re ∈ Ioo (0 : ℝ) 1 :=
      (StripDisc.re_equivRealProdCLM_symm q).symm ▸ hq.1
    exact ((StripDisc.contDiffAt_stripMap (n := 1)
      (exp_pi_I_mul_add_I_ne_zero hre.1.le hre.2.le)).continuousAt.comp
        Complex.equivRealProdCLM.symm.continuous.continuousAt).continuousWithinAt
  have hWn : W.Nonempty := by
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw.1
    refine ⟨Complex.equivRealProdCLM (stripInv w),
      ⟨⟨re_stripInv_pos hw1, re_stripInv_lt_one hw1⟩, trivial⟩, ?_⟩
    rw [mem_preimage, ContinuousLinearEquiv.symm_apply_apply, stripMap_stripInv hw1]
    exact ⟨hw, hf⟩
  obtain ⟨U, hUW, hU, hUn, hUi⟩ := (IsOpenStripSolution.of_isHolomorphicDisk
    hA.isAlmostComplexPath hu.isWhitneyDisk hu.isHolomorphicDisk).exists_isOpen_injective
      (IsOpenStripSolution.exists_ne_of_nonconstant
        (let ⟨z, hz⟩ := hne; ⟨z, fun h => hz (h ▸ rfl)⟩)) hW inter_subset_left hWn
  refine ⟨k, U, hU, hUn, hUW.trans inter_subset_left, fun q hq => ⟨(hUi q hq).2, ?_,
    snd_flatDeriv_apply_ne_zero hA hu.isHolomorphicDisk (hUW hq).1 (hUW hq).2.2⟩⟩
  rw [StripDisc.stripForm_eq]
  exact (hUW hq).2.1.2

end IsResolved

end SymplecticKhovanov
