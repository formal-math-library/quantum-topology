import Canon.FloerAnalysis.Moves
import Canon.Lemmas.FloerAnalysis.BP.DiscCarry
import Canon.Lemmas.FloerAnalysis.SurfaceJacobian
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.RadialSqueeze
import Mathlib.Analysis.Complex.OperatorNorm

/-!
# Small discs in a surface

Finitely many points of a surface have disjoint closed discs about them. The surface without these
discs is diffeomorphic to the surface without the points.

## Main results

* `Published2.CappedDisc.exists_discs`: the discs.
* `Published2.CappedDisc.exists_blowUps`: the diffeomorphism.
-/

open Set Topology Metric Function Filter
open FloerAnalysis FloerAnalysis.BP
open scoped Manifold ContDiff

noncomputable section

namespace Published2.CappedDisc

/-- A map that fixes the circles `γ` keeps circles whose images are these. -/
theorem range_comp_eq {S T : Type*} {n d : ℕ} {α : Fin n → Circle → S} {γ : Fin d → Circle → T}
    {e : S → T} {F : T → T} (hF : EqOn F id (⋃ i, range (γ i)))
    (h : (range fun i => range (e ∘ α i)) = range (range ∘ γ)) :
    (range fun i => range ((F ∘ e) ∘ α i)) = range (range ∘ γ) := by
  refine (congrArg range (funext fun i => congrArg range (funext fun u => ?_))).trans h
  obtain ⟨j, hj⟩ := h.subset (mem_range_self i)
  exact hF (mem_iUnion.2 ⟨j, hj.superset (mem_range_self u)⟩)

/-- The plane is squeezed into the open disc of radius `b` by a diffeomorphism that preserves the
orientation and fixes the disc of radius `r`. -/
theorem exists_squeeze {r b : ℝ} (hr : 0 < r) (hrb : r < b) : ∃ ψ σ : ℂ → ℂ, ContDiff ℝ ∞ ψ ∧
    (∀ w, ‖ψ w‖ < b) ∧ LeftInverse σ ψ ∧ (∀ z, ‖z‖ < b → ψ (σ z) = z) ∧
      (∀ w, ‖w‖ ≤ r → ψ w = w) ∧ ∀ w, 0 < (fderiv ℝ ψ w).det := by
  obtain ⟨ψ, σ, hψ, hσ, hb, hσψ, hψσ, hid, -⟩ := Manifold.exists_radialSqueeze (E := ℂ) hr.le hrb
  refine ⟨ψ, σ, hψ, hb, hσψ, hψσ, hid, fun w => ?_⟩
  have hc : Continuous fun w => (fderiv ℝ ψ w).det :=
    ContinuousLinearMap.continuous_det.comp (hψ.continuous_fderiv (by simp))
  have hne : ∀ w, (fderiv ℝ ψ w).det ≠ 0 := fun w h0 => by
    have h1 := ((hσ.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hb w)))).differentiableAt
      (by simp)).hasFDerivAt.comp w ((hψ.differentiable (by simp)) w).hasFDerivAt
    have h2 := h1.unique ((hasFDerivAt_id w).congr_of_eventuallyEq
      (Eventually.of_forall fun w => hσψ w))
    have h3 := congrArg ContinuousLinearMap.det h2
    rw [det_comp, h0, mul_zero] at h3
    exact zero_ne_one (h3.trans LinearMap.det_id)
  have h0 : 0 < (fderiv ℝ ψ 0).det := by
    have h1 : ψ =ᶠ[𝓝 0] id := by
      filter_upwards [closedBall_mem_nhds (0 : ℂ) hr] with w hw
      exact hid w (mem_closedBall_zero_iff.1 hw)
    rw [h1.fderiv_eq, fderiv_id]
    exact one_pos.trans_eq LinearMap.det_id.symm
  by_contra hw
  obtain ⟨v, hv⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨w, not_lt.1 hw⟩ ⟨0, h0.le⟩
  exact hne v hv

/-- **The origin blown up to a disc.** The plane without `0` is carried onto the outside of the
closed unit disc by a diffeomorphism that preserves the orientation and fixes the points at distance
at least `R` from `0`. -/
theorem exists_planePush {R : ℝ} (hR : 1 < R) : ∃ f : ℂ → ℂ, ContDiffOn ℝ ∞ f {0}ᶜ ∧
    InjOn f {0}ᶜ ∧ f '' {0}ᶜ = (closedBall 0 1)ᶜ ∧ (∀ z, R ≤ ‖z‖ → f z = z) ∧
      ∀ z ≠ 0, 0 < (fderiv ℝ f z).det := by
  have hR0 : 0 < R := one_pos.trans hR
  obtain ⟨ψ, σ, hψ, hb, hσψ, hψσ, hid, hdet⟩ :=
    exists_squeeze (inv_pos.2 hR0) (inv_lt_one_of_one_lt₀ hR)
  have h0 : ψ 0 = 0 := hid 0 (by simpa using hR0.le)
  have hψ0 : ∀ w ≠ 0, ψ w ≠ 0 := fun w hw h => hw (hσψ.injective (h.trans h0.symm))
  have hinv : ∀ z : ℂ, z ≠ 0 → ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt Inv.inv L z ∧ 0 < L.det := fun z hz =>
    ⟨_, (hasDerivAt_inv hz).hasFDerivAt.restrictScalars ℝ, det_restrictScalars_pos _ (by
      simpa using hz)⟩
  refine ⟨fun z => (ψ z⁻¹)⁻¹, fun z hz => ?_, fun z hz z' hz' h =>
    inv_injective (hσψ.injective (inv_injective h)), ?_, fun z hz => ?_, fun z hz => ?_⟩
  · exact ((contDiffAt_inv ℝ (hψ0 _ (inv_ne_zero hz))).comp z
      (hψ.contDiffAt.comp z (contDiffAt_inv ℝ hz))).contDiffWithinAt
  · ext y
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [norm_inv]
      exact (one_lt_inv₀ (norm_pos_iff.2 (hψ0 _ (inv_ne_zero hz)))).2 (hb _)
    · intro hy
      have hy0 : y ≠ 0 := norm_pos_iff.1 (one_pos.trans hy)
      have hy1 : ‖y⁻¹‖ < 1 := by
        rw [norm_inv]
        exact inv_lt_one_of_one_lt₀ hy
      refine ⟨(σ y⁻¹)⁻¹, inv_ne_zero fun h => inv_ne_zero hy0 ?_, ?_⟩
      · rw [← hψσ _ hy1, h, h0]
      · simp only [inv_inv, hψσ _ hy1]
  · have h1 : ‖z⁻¹‖ ≤ R⁻¹ := by
      rw [norm_inv]
      exact inv_anti₀ hR0 hz
    simp only [hid _ h1, inv_inv]
  · obtain ⟨L, hL, hLd⟩ := hinv z hz
    obtain ⟨L', hL', hLd'⟩ := hinv _ (hψ0 _ (inv_ne_zero hz))
    have h1 := hL'.comp z (((hψ.differentiable (by simp)) z⁻¹).hasFDerivAt.comp z hL)
    rw [HasFDerivAt.fderiv (f := fun z => (ψ z⁻¹)⁻¹) h1, det_comp, det_comp]
    exact mul_pos hLd' (mul_pos (hdet _) hLd)

variable {T : Type*} [TopologicalSpace T] [ChartedSpace ℂ T]

/-- An embedded piece of a surface is moved by a diffeomorphism between open sets. -/
theorem comp_openPartialHomeomorph {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {e : S → T}
    (he : IsOpenEmbedding e) (hs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e)
    (ho : IsOrientationPreservingOn e univ) {F : OpenPartialHomeomorph T T}
    (hF : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F F.source) (hFo : IsOrientationPreservingOn F F.source)
    (hr : range e = F.source) : IsOpenEmbedding (F ∘ e) ∧ ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (F ∘ e) ∧
      IsOrientationPreservingOn (F ∘ e) univ ∧ range (F ∘ e) = F.target := by
  have hm : ∀ x, e x ∈ F.source := fun x => hr.subset (mem_range_self x)
  have hc := hF.comp_contMDiff hs hm
  refine ⟨.of_continuous_injective_isOpenMap hc.continuous
    (fun x y h => he.injective (F.injOn (hm x) (hm y) h)) fun U hU => ?_, hc, fun x _ =>
    det_mfderiv_comp_pos (hs.mdifferentiableAt (by simp))
      ((hF.contMDiffAt (F.open_source.mem_nhds (hm x))).mdifferentiableAt (by simp))
      (ho x trivial) (hFo _ (hm x)), ?_⟩
  · rw [image_comp]
    exact F.isOpen_image_of_subset_source (he.isOpenMap U hU) (image_subset_iff.2 fun x _ => hm x)
  · rw [range_comp, hr, F.image_source_eq_target]

/-- The real Jacobian determinant of a map of the plane into a surface. -/
private def jac (c : ℂ → T) (z : ℂ) : ℝ := (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c z : ℂ →L[ℝ] ℂ).det

/-- Complex conjugation changes the sign of the Jacobian determinant. -/
private theorem jac_comp_conj {c : ℂ → T} (hc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c) (z : ℂ) :
    jac (c ∘ Complex.conjCLE) z = -jac c (Complex.conjCLE z) := by
  have h := det_mfderiv_comp (hc.mdifferentiable (by simp) (Complex.conjCLE z))
    (Complex.conjCLE.differentiableAt (x := z)).mdifferentiableAt
  have h' : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Complex.conjCLE z : ℂ →L[ℝ] ℂ).det = -1 := by
    rw [mfderiv_eq_fderiv, Complex.conjCLE.fderiv]
    exact Complex.det_conjAe
  exact h.trans ((congrArg _ h').trans (mul_neg_one _))

variable [RiemannSurface T]

/-- A smooth embedding of the plane in a surface preserves the orientation, perhaps after a
reflection, which keeps the round discs about `0`. -/
theorem exists_isDisc {c : ℂ → T} (hc : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c) :
    ∃ c' : ℂ → T, IsDisc c' univ ∧ c' 0 = c 0 ∧
      ∀ r, c' '' closedBall 0 r = c '' closedBall 0 r := by
  have hi : ∀ z, jac c z ≠ 0 := fun z h0 => by
    have h : Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c z : ℂ →L[ℝ] ℂ) :=
      hc.isImmersion.injective_mfderiv (by simp) z
    exact (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne' (LinearMap.ker_eq_bot.2 h)
  have hsm : ∀ {c : ℂ → T}, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c → IsOpen {z | 0 < jac c z} := fun hc =>
    isOpen_iff_mem_nhds.2 fun z hz => eventually_det_mfderiv_pos (Eventually.of_forall hc) hz
  have hcc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (c ∘ Complex.conjCLE) :=
    hc.contMDiff.comp Complex.conjCLE.contDiff.contMDiff
  have hN : IsOpen {z | jac c z < 0} := by
    have h := (hsm hcc).preimage Complex.conjCLE.continuous
    have he : Complex.conjCLE ⁻¹' {z | 0 < jac (c ∘ Complex.conjCLE) z} = {z | jac c z < 0} := by
      ext z
      rw [mem_preimage, mem_ofPred_eq, mem_ofPred_eq, jac_comp_conj hc.contMDiff, neg_pos]
      simp
    rwa [he] at h
  rcases isPreconnected_univ.subset_or_subset (hsm hc.contMDiff) hN
    (disjoint_left.2 fun z (h : 0 < jac c z) (h' : jac c z < 0) => lt_asymm h h')
    (fun z _ => (hi z).lt_or_gt.symm) with h | h
  · exact ⟨c, ⟨isOpen_univ, hc.contMDiff.contMDiffOn, hc.isEmbedding.injective.injOn,
      fun z hz => h hz⟩, rfl, fun _ => rfl⟩
  · refine ⟨c ∘ Complex.conjCLE, ⟨isOpen_univ, hcc.contMDiffOn,
      (hc.isEmbedding.injective.comp Complex.conjCLE.injective).injOn, fun z _ => ?_⟩, by simp,
      fun r => ?_⟩
    · exact (neg_pos.2 (h (mem_univ _))).trans_eq (jac_comp_conj hc.contMDiff z).symm
    · rw [image_comp]
      congr 1
      exact (Complex.conjLIE.image_closedBall 0 r).trans (by simp)

/-- A disc on the whole plane is a smooth embedding. -/
theorem isSmoothEmbedding_of_isDisc {c : ℂ → T} (hc : IsDisc c univ) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c := by
  have h := contMDiffOn_univ.1 hc.contMDiffOn
  exact ⟨Manifold.isImmersion_of_injective_mfderiv (by simp) h fun z =>
      (bijective_of_det_ne_zero (hc.det_pos z (mem_univ z)).ne').injective,
    (IsOpenEmbedding.of_continuous_injective_isOpenMap h.continuous (injOn_univ.1 hc.injOn)
      fun U hU => hc.isOpen_image hU (subset_univ _)).isEmbedding⟩

/-- About every point of a surface there is a disc on the whole plane in a given neighbourhood. -/
theorem exists_isDisc_univ (p : T) {W : Set T} (hW : W ∈ 𝓝 p) :
    ∃ c : ℂ → T, IsDisc c univ ∧ c 0 = p ∧ range c ⊆ W := by
  obtain ⟨φ, O, hφ, hO, rfl, hφW⟩ := exists_disc_within p hW
  obtain ⟨ψ, σ, hψ, hb, hσ, -, hid, hdet⟩ := exists_squeeze one_pos one_lt_two
  have hψO : ∀ w, ψ w ∈ closedBall 0 2 := fun w => mem_closedBall_zero_iff.2 (hb w).le
  refine ⟨φ ∘ ψ, ⟨isOpen_univ, hφ.contMDiffOn.comp hψ.contMDiff.contMDiffOn fun w _ => hO (hψO w),
    fun w _ w' _ h => hσ.injective (hφ.injOn (hO (hψO w)) (hO (hψO w')) h), fun w _ => ?_⟩,
    congrArg φ (hid 0 (by simp)), ?_⟩
  · exact det_mfderiv_comp_pos (hψ.contMDiff.mdifferentiableAt (by simp))
      (hφ.mdifferentiableAt (hO (hψO w))) (by rw [mfderiv_eq_fderiv]; exact hdet w)
      (hφ.det_pos _ (hO (hψO w)))
  · rintro _ ⟨w, rfl⟩
    exact hφW (mem_image_of_mem φ (hψO w))

/-- **Small discs exist.** About finitely many points off a closed set there are disjoint discs off
this set. -/
theorem exists_discs {k : ℕ} {w : Fin k → T} (hw : Injective w) {C : Set T} (hC : IsClosed C)
    (hwC : ∀ m, w m ∉ C) : ∃ c : Fin k → ℂ → T,
      (∀ m, IsDisc (c m) univ ∧ c m 0 = w m ∧ Disjoint (range (c m)) C) ∧
        Pairwise fun m m' => Disjoint (range (c m)) (range (c m')) := by
  obtain ⟨U, hU, hd⟩ := (finite_range w).t2_separation
  choose c hc hc0 hcU using fun m => exists_isDisc_univ (w m)
    (((hU (w m)).2.inter hC.isOpen_compl).mem_nhds ⟨(hU (w m)).1, hwC m⟩)
  exact ⟨c, fun m => ⟨hc m, hc0 m, disjoint_left.2 fun x hx => (hcU m hx).2⟩, fun m m' h =>
    (hd (mem_range_self m) (mem_range_self m') (hw.ne h)).mono ((hcU m).trans inter_subset_left)
      ((hcU m').trans inter_subset_left)⟩

/-- **A point of a surface blown up to a closed disc.** The surface without the centre of a disc is
carried onto the outside of the closed unit disc by a diffeomorphism that preserves the orientation
and fixes a given closed set off the disc. -/
theorem exists_blowUp {c : ℂ → T} (hc : IsDisc c univ) {C : Set T} (hC : IsClosed C)
    (hcC : Disjoint (c '' closedBall 0 1) C) : ∃ F : T → T,
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F {c 0}ᶜ ∧ InjOn F {c 0}ᶜ ∧
      IsOrientationPreservingOn F {c 0}ᶜ ∧ F '' {c 0}ᶜ = (c '' closedBall 0 1)ᶜ ∧ EqOn F id C := by
  have hcc : Continuous c := continuousOn_univ.1 hc.contMDiffOn.continuousOn
  have hci : Injective c := injOn_univ.1 hc.injOn
  have : Nonempty T := ⟨c 0⟩
  obtain ⟨ε, hε, hsub⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open
    (hC.preimage hcc).isOpen_compl (fun x hx hxC =>
      disjoint_left.1 hcC (mem_image_of_mem c hx) hxC)
  rw [cthickening_closedBall hε.le zero_le_one] at hsub
  obtain ⟨f, hf, hfi, hfr, hid, hdet⟩ := exists_planePush (lt_add_of_pos_left 1 hε)
  have hD : IsClosed (c '' closedBall 0 (ε + 1)) := ((isCompact_closedBall _ _).image hcc).isClosed
  set F := Manifold.implantOn c univ f
  have hF : ∀ z, F (c z) = c (f z) := fun z => Manifold.implantOn_apply hc.injOn f (mem_univ z)
  have hF' : ∀ x ∉ c '' closedBall 0 (ε + 1), F x = x := fun x hx =>
    Manifold.implantOn_of_notMem_image hc.injOn (fun z hz => hid z (by
      rw [mem_closedBall_zero_iff, not_le] at hz
      exact hz.le)) hx
  have hcase : ∀ x ∈ ({c 0} : Set T)ᶜ, (∃ z ≠ 0, c z = x) ∨ x ∈ (c '' closedBall 0 (ε + 1))ᶜ :=
    fun x hx => by
      by_contra! h
      obtain ⟨z, -, rfl⟩ := not_not.1 h.2
      exact h.1 z (fun hz => hx (congrArg c hz)) rfl
  have hloc : ∀ z ∈ univ, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c z := fun z hz =>
    hc.isLocalDiffeomorphAt hz
  have hnear : ∀ x ∈ (c '' closedBall 0 (ε + 1))ᶜ, F =ᶠ[𝓝 x] id := fun x hx => by
    filter_upwards [hD.isOpen_compl.mem_nhds hx] with y hy using hF' y hy
  have hsm : ∀ x ∈ ({c 0} : Set T)ᶜ, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F x := fun x hx => by
    rcases hcase x hx with ⟨z, hz, rfl⟩ | hx
    · refine ContMDiffAt.congr_of_eventuallyEq ?_
        (Manifold.implantOn_eventuallyEq isOpen_univ hloc f (mem_image_of_mem c (mem_univ z)))
      have h1 := (Manifold.isLocalDiffeomorphAt_invFunOn isOpen_univ hc.injOn (mem_univ z)
        (hloc z (mem_univ z))).contMDiffAt
      have hz' : invFunOn c univ (c z) = z := hc.injOn.leftInvOn_invFunOn (mem_univ z)
      have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f (invFunOn c univ (c z)) := by
        rw [hz']
        exact (hf.contDiffAt (isOpen_compl_singleton.mem_nhds hz)).contMDiffAt
      have h3 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c (f (invFunOn c univ (c z))) :=
        hc.contMDiffOn.contMDiffAt univ_mem
      exact h3.comp (c z) (h2.comp (c z) h1)
    · exact contMDiffAt_id.congr_of_eventuallyEq (hnear x hx)
  have hmem : ∀ x ∉ range c, F x = x := fun x hx => hF' x fun ⟨z, _, hz⟩ => hx ⟨z, hz⟩
  refine ⟨F, fun x hx => (hsm x hx).contMDiffWithinAt, fun x hx y hy h => ?_, fun x hx => ?_, ?_,
    fun x hx => hF' x fun ⟨z, hz, hzx⟩ => hsub hz ?_⟩
  · by_cases hxc : x ∈ range c
    · obtain ⟨z, rfl⟩ := hxc
      have hyc : y ∈ range c := by
        by_contra hyc
        rw [hmem y hyc, hF] at h
        exact hyc ⟨_, h⟩
      obtain ⟨z', rfl⟩ := hyc
      rw [hF, hF] at h
      exact congrArg c (hfi (fun e => hx (congrArg c e)) (fun e => hy (congrArg c e)) (hci h))
    · have hyc : y ∉ range c := by
        rintro ⟨z, rfl⟩
        rw [hmem x hxc, hF] at h
        exact hxc ⟨_, h.symm⟩
      rwa [hmem x hxc, hmem y hyc] at h
  · rcases hcase x hx with ⟨z, hz, rfl⟩ | hx'
    · exact det_mfderiv_pos_of_comp_disc hc hc (mem_univ z) (mem_univ _)
        ((hsm _ hx).mdifferentiableAt (by simp))
        ((hf.contDiffAt (isOpen_compl_singleton.mem_nhds hz)).differentiableAt (by simp))
        (hdet z hz) (Eventually.of_forall hF)
    · rw [(hnear x hx').mfderiv_eq, mfderiv_id]
      exact one_pos.trans_eq (LinearMap.det_id (A := ℝ) (M := ℂ)).symm
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hxc : x ∈ range c
      · obtain ⟨z, rfl⟩ := hxc
        rw [hF, mem_compl_iff, hci.mem_set_image]
        exact hfr.subset (mem_image_of_mem f fun e => hx (congrArg c e))
      · rw [hmem x hxc]
        exact fun ⟨z, _, hz⟩ => hxc ⟨z, hz⟩
    · intro hy
      by_cases hyc : y ∈ range c
      · obtain ⟨v, rfl⟩ := hyc
        obtain ⟨z, hz, rfl⟩ := hfr.superset fun hv => hy (mem_image_of_mem c hv)
        exact ⟨c z, fun e => hz (hci e), hF z⟩
      · exact ⟨y, fun e => hyc ⟨0, e.symm⟩, hmem y hyc⟩
  · rw [mem_preimage, hzx]
    exact hx

/-- **Points of a surface blown up to closed discs.** The surface without the centres of finitely
many discs, whose closed unit discs are disjoint, is carried onto the outside of the closed unit
discs by a diffeomorphism that preserves the orientation and fixes a given closed set off these
discs. -/
theorem exists_blowUps [Nonempty T] {k : ℕ} {c : Fin k → ℂ → T} (hc : ∀ m, IsDisc (c m) univ)
    (hd : Pairwise fun m m' => Disjoint (c m '' closedBall 0 1) (c m' '' closedBall 0 1))
    {C : Set T} (hC : IsClosed C) (hcC : ∀ m, Disjoint (c m '' closedBall 0 1) C) :
    ∃ F : OpenPartialHomeomorph T T, F.source = (range fun m => c m 0)ᶜ ∧
      F.target = (⋃ m, c m '' closedBall 0 1)ᶜ ∧ ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F F.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F.symm F.target ∧ IsOrientationPreservingOn F F.source ∧
      IsOrientationPreservingOn F.symm F.target ∧ EqOn F id C := by
  classical
  set D : Fin k → Set T := fun m => c m '' closedBall 0 1
  have hDc : ∀ m, IsClosed (D m) := fun m => ((isCompact_closedBall _ _).image
    (continuousOn_univ.1 (hc m).contMDiffOn.continuousOn)).isClosed
  have h0 : ∀ m, c m 0 ∈ D m := fun m => ⟨0, mem_closedBall_self zero_le_one, rfl⟩
  suffices H : ∀ s : Finset (Fin k), ∃ F : T → T,
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F ((fun m => c m 0) '' s)ᶜ ∧
      InjOn F ((fun m => c m 0) '' s)ᶜ ∧ IsOrientationPreservingOn F ((fun m => c m 0) '' s)ᶜ ∧
      F '' ((fun m => c m 0) '' s)ᶜ = (⋃ m ∈ s, D m)ᶜ ∧ EqOn F id C ∧ ∀ m ∉ s, EqOn F id (D m) by
    obtain ⟨F, h1, h2, h3, h4, h5, -⟩ := H Finset.univ
    rw [Finset.coe_univ, image_univ] at h1 h2 h3 h4
    obtain ⟨e, hes, rfl, hsm, hor⟩ := exists_openPartialHomeomorph_of_det_pos
      (finite_range fun m => c m 0).isClosed.isOpen_compl h1 h2 h3
    rw [← hes] at h1 h3
    refine ⟨e, hes, ?_, h1, hsm, h3, hor, h5⟩
    rw [← e.image_source_eq_target, hes, h4]
    simp [D]
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨id, contMDiffOn_id, injOn_id _, fun x _ => ?_, by simp, fun x _ => rfl,
      fun m _ x _ => rfl⟩
    rw [mfderiv_id]
    exact one_pos.trans_eq (LinearMap.det_id (A := ℝ) (M := ℂ)).symm
  | insert a s ha ih =>
    obtain ⟨F, h1, h2, h3, h4, h5, h6⟩ := ih
    set C' : Set T := C ∪ ⋃ m : {m // m ≠ a}, D m
    have hDC : ∀ m ≠ a, D m ⊆ C' := fun m hm =>
      (subset_iUnion (fun m : {m // m ≠ a} => D m) ⟨m, hm⟩).trans subset_union_right
    obtain ⟨G, g1, g2, g3, g4, g5⟩ := exists_blowUp (hc a) (C := C')
      (hC.union (isClosed_iUnion_of_finite fun m => hDc m))
      (disjoint_union_right.2 ⟨hcC a, disjoint_iUnion_right.2 fun m => hd m.2.symm⟩)
    set U : Set T := ((fun m => c m 0) '' s)ᶜ
    have hU : IsOpen U := (s.finite_toSet.image _).isClosed.isOpen_compl
    have hA : ((fun m => c m 0) '' ↑(insert a s))ᶜ = U \ {c a 0} := by
      rw [Finset.coe_insert, image_insert_eq, insert_eq, compl_union, inter_comm, sdiff_eq]
    have hne : ∀ m ∈ s, c a 0 ∉ D m := fun m hm h =>
      disjoint_left.1 (hd fun e : m = a => ha (e ▸ hm)) h (h0 a)
    have haU : {c a 0} ⊆ U := by
      rintro _ rfl ⟨m, hm, h⟩
      exact hne m hm (h.subst (h0 m))
    have hE : ⋃ m ∈ s, D m ⊆ C' := iUnion₂_subset fun m hm => hDC m fun e => ha (e ▸ hm)
    have hF : F '' (U \ {c a 0}) = {c a 0}ᶜ \ ⋃ m ∈ s, D m := by
      rw [h2.image_sdiff_subset haU, h4, image_singleton, h6 a ha (h0 a), sdiff_eq, sdiff_eq,
        inter_comm, id]
    have hm : MapsTo F (U \ {c a 0}) {c a 0}ᶜ :=
      mapsTo_iff_image_subset.2 (hF.trans_subset sdiff_subset)
    rw [hA]
    refine ⟨G ∘ F, g1.comp (h1.mono sdiff_subset) hm, g2.comp (h2.mono sdiff_subset) hm,
      fun x hx => ?_, ?_, fun x hx => ?_, fun m hm x hx => ?_⟩
    · exact det_mfderiv_comp_pos ((h1.contMDiffAt (hU.mem_nhds hx.1)).mdifferentiableAt (by simp))
        ((g1.contMDiffAt (isOpen_compl_singleton.mem_nhds (hm hx))).mdifferentiableAt (by simp))
        (h3 x hx.1) (g3 _ (hm hx))
    · rw [image_comp, hF, g2.image_sdiff_subset (iUnion₂_subset fun m hm x hx e =>
        hne m hm (e.subst hx)), g4, (g5.mono hE).image_eq, image_id, Finset.set_biUnion_insert,
        compl_union, sdiff_eq]
    · exact (congrArg G (h5 hx)).trans (g5 (Or.inl hx))
    · rw [Finset.mem_insert, not_or] at hm
      exact (congrArg G (h6 m hm.2 hx)).trans (g5 (hDC m hm.1 hx))

/-- A pointed diagram without small discs about its basepoints. -/
theorem exists_piece (P : PointedDiagram) : ∃ (V : TopologicalSpace.Opens P.Surface)
    (α β : Fin P.d → Circle → V) (c : Fin P.k → ℂ → P.Surface),
    (∀ i u, (α i u : P.Surface) = P.lower i u) ∧ (∀ i u, (β i u : P.Surface) = P.upper i u) ∧
      (∀ m, Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (c m) ∧ c m 0 = P.w m) ∧
      (Pairwise fun m m' => Disjoint (c m '' closedBall 0 1) (c m' '' closedBall 0 1)) ∧
      (V : Set P.Surface) = (⋃ m, c m '' closedBall 0 1)ᶜ := by
  have hC : IsClosed ((⋃ i, range (P.lower i)) ∪ ⋃ j, range (P.upper j)) :=
    (isClosed_iUnion_of_finite fun i =>
      (isCompact_range (P.lower_isSmoothEmbedding i).contMDiff.continuous).isClosed).union
      (isClosed_iUnion_of_finite fun j =>
        (isCompact_range (P.upper_isSmoothEmbedding j).contMDiff.continuous).isClosed)
  obtain ⟨c, hc, hd⟩ := exists_discs P.w_injective hC P.w_notMem
  have hs := fun m => isSmoothEmbedding_of_isDisc (hc m).1
  have hV : IsOpen (⋃ m, c m '' closedBall 0 1)ᶜ := (isClosed_iUnion_of_finite fun m =>
    ((isCompact_closedBall _ _).image (hs m).contMDiff.continuous).isClosed).isOpen_compl
  have hCV : ∀ x ∈ (⋃ i, range (P.lower i)) ∪ ⋃ j, range (P.upper j),
      x ∈ (⋃ m, c m '' closedBall 0 1)ᶜ := fun x hx h => by
    obtain ⟨m, hm⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (hc m).2.2 (image_subset_range _ _ hm) hx
  exact ⟨⟨_, hV⟩, fun i u => ⟨P.lower i u, hCV _ (Or.inl (mem_iUnion.2 ⟨i, u, rfl⟩))⟩,
    fun i u => ⟨P.upper i u, hCV _ (Or.inr (mem_iUnion.2 ⟨i, u, rfl⟩))⟩, c, fun _ _ => rfl,
    fun _ _ => rfl, fun m => ⟨hs m, (hc m).2.1⟩, fun m m' h =>
      (hd h).mono (image_subset_range _ _) (image_subset_range _ _), rfl⟩

end Published2.CappedDisc
