/-
Moves of ribbon annuli in the shell.
-/
import Canon.Lemmas.Knot.SphereStraighten
import Canon.Lemmas.Knot.StereoIsotopy
import Canon.Lemmas.Lasagna.DiffeoIsotopy.Rotation
import Canon.Lemmas.Lasagna.RibbonAnnulus.Concordance
import Canon.Lemmas.Lasagna.Twist.Base.Transport
import Canon.Lemmas.Lasagna.Twist.ShellTransport
import Canon.Lemmas.Manifold.OrientationPreserves
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Moves of annuli in the shell

The tools that bring a ribbon annulus into the shell of a cobordism: a direction off the annulus,
the norm preserving diffeomorphism that turns it to the pole and moves the two links by
compactly supported families of space, images of collars and of the Morse condition under maps
that act radially, and the passage of surjectivity to carried diagrams.

## Main results

* `Lasagna.exists_direction_notMem`: a direction off an annulus.
* `Lasagna.exists_shellExtension_of_ends`: the two ends moved independently.
* `Lasagna.smul_mem_image_iff_of_radial`: images of collars.
* `Lasagna.morse_comp_of_norm_sq`: the squared radius after a change of the radius.
* `Lasagna.Theory.exists_evaluate_eq_of_isCarriedTo`: carried diagrams are onto together.
-/

open scoped Manifold ContDiff Topology DirectSum
open Set Filter Metric Function Module

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The sphere. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- **A direction off a surface.**  A smoothly parametrised piece of surface misses the ray over
some point of the sphere other than the one opposite to the pole. -/
theorem exists_direction_notMem {Γ : ℂ → E4} {A : Set ℂ} (hΓ : ∀ w ∈ A, ContDiffAt ℝ ∞ Γ w) :
    ∃ q : S3, (q : E4) ≠ -(Pole.pole : E4) ∧ ∀ w ∈ A, ∀ t : ℝ, t • Γ w ≠ (q : E4) := by
  let F : ℝ × ℂ → E4 := fun x => x.1 • Γ x.2
  have hdim : dimH (F '' (univ ×ˢ A)) < finrank ℝ E4 := by
    refine lt_of_le_of_lt ((dimH_image_le_of_locally_lipschitzOn fun x hx => ?_).trans
      (dimH_mono (subset_univ _))) ?_
    · obtain ⟨C, t, ht, hC⟩ := ((contDiffAt_fst.smul ((hΓ x.2 hx.2).comp x contDiffAt_snd)).of_le
        (show (1 : WithTop ℕ∞) ≤ ∞ by norm_num)).exists_lipschitzOnWith
      exact ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, hC⟩
    · rw [Real.dimH_univ_eq_finrank (ℝ × ℂ)]
      simp [Complex.finrank_real_complex]
      norm_num
  obtain ⟨x, hxU, hx⟩ : ∃ x : E4, 0 < x 3 ∧ x ∉ F '' (univ ×ˢ A) := by
    obtain ⟨x, hx, hx'⟩ := (dense_compl_of_dimH_lt_finrank hdim).exists_mem_open
      (isOpen_lt continuous_const (EuclideanSpace.proj (3 : Fin 4)).continuous)
      ⟨EuclideanSpace.single 3 1,
        show (0 : ℝ) < (EuclideanSpace.single 3 1 : E4) 3 by simp⟩
    exact ⟨x, hx', hx⟩
  have hne : x ≠ 0 := fun h => by simp [h] at hxU
  refine ⟨⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) hne)⟩,
    fun h => ?_, fun w hw t h => hx ⟨(‖x‖ * t, w), ⟨mem_univ _, hw⟩, ?_⟩⟩
  · have h3 := congrArg (fun v : E4 => v 3) h
    simp only [PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul] at h3
    have hp : (Pole.pole : E4) 3 = 1 := by simp [Pole.pole]
    rw [hp] at h3
    nlinarith [inv_pos.2 (norm_pos_iff.2 hne)]
  · show (‖x‖ * t) • Γ w = x
    rw [← smul_smul, h, smul_inv_smul₀ (norm_ne_zero_iff.2 hne)]

/-- **The ends moved independently.**  An isotopy of the sphere followed on the sphere of radius
`r` by one compactly supported family of space and on the unit sphere by another extends to a
norm preserving diffeomorphism, radial near both spheres, which turns only the point that the
isotopy takes to the pole to the pole. -/
theorem exists_shellExtension_of_ends {g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hg : Manifold.IsSmoothlyIsotopicRefl g)
    {Θ Θ' : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hΘ : Manifold.IsSupportedFamily univ Θ) (hΘ' : Manifold.IsSupportedFamily univ Θ') {r : ℝ}
    (hr : 0 < r) :
    ∃ (Φ : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4) (Ξ Ξ' : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3),
      Manifold.IsSmoothlyIsotopicRefl Ξ ∧ Manifold.IsSmoothlyIsotopicRefl Ξ' ∧
      (∀ x, Ξ (Knot.stereoInv x) = Knot.stereoInv (Θ 1 x)) ∧
      (∀ x, Ξ' (Knot.stereoInv x) = Knot.stereoInv (Θ' 1 x)) ∧
      (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) Φ ∧
      (∀ x, ‖Φ x‖ = ‖x‖) ∧
      ∀ (p : S3) (ρ : ℝ), r ≤ ρ →
        (ρ ≤ 1 / 4 → Φ (ρ • (p : E4)) = ρ • (Ξ (g p) : E4)) ∧
        (1 / 2 ≤ ρ → Φ (ρ • (p : E4)) = ρ • (Ξ' (g p) : E4)) ∧
        ∃ p' : S3, Φ (ρ • (p : E4)) = ρ • (p' : E4) ∧
          (p' = Knot.spherePole → g p = Knot.spherePole) := by
  have : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨Θi, hΘi, hinv⟩ := hΘ.exists_inverse
  obtain ⟨Ψ, hΨ, h0, hp, hΨΘ⟩ := hΘ.exists_sphereFamily
  obtain ⟨Ψ', hΨ', h0', hp', hΨΘ'⟩ := hΘ'.exists_sphereFamily
  obtain ⟨Ω, hΩ, hΩ0, hΩp, hΩΘ⟩ := (hΘ'.comp hΘi).exists_sphereFamily
  have hiΞ : Manifold.IsSmoothlyIsotopicRefl (Ψ 1) := .of_family (Ψ := Ψ) hΨ h0 fun _ => rfl
  have hiΞ' : Manifold.IsSmoothlyIsotopicRefl (Ψ' 1) :=
    .of_family (Ψ := Ψ') hΨ' h0' fun _ => rfl
  have hΩ1 : ∀ y, Ω 1 (Ψ 1 y) = Ψ' 1 y := fun y => by
    rcases Knot.eq_spherePole_or_exists_stereoInv y with rfl | ⟨x, rfl⟩
    · rw [hp, hΩp, hp']
    · rw [hΨΘ, hΩΘ, hΨΘ', (hinv 1 x).1]
  obtain ⟨Φ₀, hΦ₀o, hn₀, hΦ₀⟩ := exists_shellExtension_of_pos (hg.trans hiΞ) hr
  set v : S3 := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨Φ₁, hΦ₁o, hΦ₁⟩ := exists_radialDiffeomorph v hΩ hΩ0
  have hval : ∀ (p : S3) (ρ : ℝ), r ≤ ρ → ∃ s : ℝ, (ρ ≤ 1 / 4 → s = 0) ∧ (1 / 2 ≤ ρ → s = 1) ∧
      Φ₀.trans Φ₁ (ρ • (p : E4)) = ρ • (Ω s (Ψ 1 (g p)) : E4) := fun p ρ hρ => by
    have hρ0 : 0 < ρ := hr.trans_le hρ
    have h := hΦ₁ (ρ • (Ψ 1 (g p) : E4))
    change Φ₁ (ρ • (Ψ 1 (g p) : E4)) = ‖ρ • (Ψ 1 (g p) : E4)‖ • (Ω _ _ : E4) at h
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one,
      Real.norm_of_nonneg hρ0.le, Manifold.SphereCone.radial_smul v hρ0] at h
    have e := congrArg (fun y => Φ₁ y) (hΦ₀ p ρ hρ)
    refine ⟨_, fun h' => ?_, fun h' => ?_, e.trans h⟩
    · exact Real.smoothTransition.zero_of_nonpos (by linarith)
    · exact Real.smoothTransition.one_of_one_le (by linarith)
  refine ⟨Φ₀.trans Φ₁, Ψ 1, Ψ' 1, hiΞ, hiΞ', hΨΘ 1, hΨΘ' 1,
    hΦ₁o.comp hΦ₀o (Φ₁.mdifferentiable (by simp)) (Φ₀.mdifferentiable (by simp)), fun x => ?_,
    fun p ρ hρ => ?_⟩
  · show ‖Φ₁ (Φ₀ x)‖ = ‖x‖
    have h := hΦ₁ (Φ₀ x)
    change Φ₁ (Φ₀ x) = ‖Φ₀ x‖ • (Ω _ _ : E4) at h
    rw [h, norm_smul, norm_norm, norm_eq_of_mem_sphere, mul_one, hn₀]
  · obtain ⟨s, hs0, hs1, hs⟩ := hval p ρ hρ
    refine ⟨fun h => ?_, fun h => ?_, ⟨_, hs, fun h => ?_⟩⟩
    · rw [hs, hs0 h, hΩ0]
    · rw [hs, hs1 h, hΩ1]
    · exact (Ψ 1).injective (((Ω _).injective (h.trans (hΩp _).symm)).trans (hp 1).symm)

/-- **Images of collars.**  Under a map that acts on the rays by an increasing function of the
radius and on the directions in a collar by a fixed map, collars go to collars. -/
theorem smul_mem_image_iff_of_radial {C : Set E4} {f : E4 → E4} {κ : ℝ → ℝ} {r t₁ t₂ : ℝ}
    (hr : 0 < r) (hC : ∀ x ∈ C, ‖x‖ ∈ Icc r 1) (hκc : ContinuousOn κ (Icc r 1))
    (hκ : StrictMonoOn κ (Icc r 1)) (hκ0 : 0 < κ r)
    (hf : ∀ t ∈ Icc r 1, ∀ p : S3, ∃ p' : S3, f (t • (p : E4)) = κ t • (p' : E4))
    (h₁ : r ≤ t₁) (h₁₂ : t₁ ≤ t₂) (h₂ : t₂ ≤ 1) {g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hg : ∀ t ∈ Icc t₁ t₂, ∀ p : S3, f (t • (p : E4)) = κ t • (g p : E4)) {K K' : SphereLink}
    (hK : K.IsMappedTo g K')
    (hcol : ∀ p : S3, ∀ t ∈ Icc t₁ t₂, t • (p : E4) ∈ C ↔ p ∈ K.carrier) (p : S3) {ρ : ℝ}
    (hρ : ρ ∈ Icc (κ t₁) (κ t₂)) : ρ • (p : E4) ∈ f '' C ↔ p ∈ K'.carrier := by
  obtain ⟨t, ht, rfl⟩ :=
    intermediate_value_Icc h₁₂ (hκc.mono (Icc_subset_Icc h₁ h₂)) hρ
  have htI : t ∈ Icc r 1 := ⟨h₁.trans ht.1, ht.2.trans h₂⟩
  have hpos : ∀ s ∈ Icc r 1, 0 < κ s := fun s hs =>
    hκ0.trans_le (hκ.monotoneOn (left_mem_Icc.2 (hs.1.trans hs.2)) hs hs.1)
  rw [OrientedFramedLink.carrier_eq_image hK]
  constructor
  · rintro ⟨x, hx, e⟩
    have hn := hC x hx
    have hx0 : x ≠ 0 := norm_ne_zero_iff.1 (hr.trans_le hn.1).ne'
    let q : S3 := ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) hx0)⟩
    have hxq : x = ‖x‖ • (q : E4) := (smul_inv_smul₀ (norm_ne_zero_iff.2 hx0) x).symm
    obtain ⟨p', hp'⟩ := hf ‖x‖ hn q
    rw [hxq, hp'] at e
    have hk : κ ‖x‖ = κ t := by
      have h := congrArg norm e
      rwa [norm_smul, norm_smul, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one, mul_one,
        Real.norm_of_nonneg (hpos _ hn).le, Real.norm_of_nonneg (hpos _ htI).le] at h
    have hnt : ‖x‖ = t := hκ.injOn hn htI hk
    rw [← hp', hnt, hg t ht] at e
    refine ⟨q, (hcol q t ht).1 ?_, Subtype.ext (smul_right_injective E4 (hpos t htI).ne' e)⟩
    rwa [← hnt, ← hxq]
  · rintro ⟨q, hq, rfl⟩
    exact ⟨_, (hcol q t ht).2 hq, hg t ht q⟩

/-- **The squared radius after a change of the radius.**  A map of four-space which changes the
radius by an increasing function keeps immersions and the condition that the squared radius on
them is Morse without minima. -/
theorem morse_comp_of_norm_sq {f : E4 → E4} (hf : ContDiff ℝ ∞ f) {Γ : ℂ → E4} {w : ℂ}
    {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ) (h0 : Γ w ≠ 0) (hfi : Injective (fderiv ℝ f (Γ w)))
    (hn : ∀ᶠ x in 𝓝 (Γ w), ‖f x‖ ^ 2 = κ ‖x‖ ^ 2) (hpos : 0 < κ ‖Γ w‖)
    (hd : 0 < deriv κ ‖Γ w‖) (hΓ : ContDiffAt ℝ ∞ Γ w) (hi : Injective (fderiv ℝ Γ w))
    (hM : fderiv ℝ (fun z => ‖Γ z‖ ^ 2) w = 0 →
      Injective (fderiv ℝ (fderiv ℝ fun z => ‖Γ z‖ ^ 2) w) ∧
        ∃ v, fderiv ℝ (fderiv ℝ fun z => ‖Γ z‖ ^ 2) w v v < 0) :
    ContDiffAt ℝ ∞ (f ∘ Γ) w ∧ Injective (fderiv ℝ (f ∘ Γ) w) ∧
      (fderiv ℝ (fun z => ‖(f ∘ Γ) z‖ ^ 2) w = 0 →
        Injective (fderiv ℝ (fderiv ℝ fun z => ‖(f ∘ Γ) z‖ ^ 2) w) ∧
          ∃ v, fderiv ℝ (fderiv ℝ fun z => ‖(f ∘ Γ) z‖ ^ 2) w v v < 0) := by
  refine ⟨hf.contDiffAt.comp w hΓ, ?_, fun hcrit => ?_⟩
  · rw [fderiv_comp w (hf.differentiable (by simp) _) (hΓ.differentiableAt (by simp))]
    exact hfi.comp hi
  set G : ℂ → ℝ := fun z => ‖Γ z‖ ^ 2
  have hG : ContDiffAt ℝ ∞ G w := hΓ.norm_sq ℝ
  set φ : ℝ → ℝ := fun s => κ (Real.sqrt s) ^ 2
  have hsq : Real.sqrt (G w) = ‖Γ w‖ := Real.sqrt_sq (norm_nonneg _)
  have hG0 : G w ≠ 0 := (pow_pos (norm_pos_iff.2 h0) 2).ne'
  have hφ : ContDiffAt ℝ ∞ φ (G w) :=
    (hκ.contDiffAt.comp _ (Real.contDiffAt_sqrt hG0)).pow 2
  have hc : 0 < deriv φ (G w) := by
    have hk : HasDerivAt κ (deriv κ ‖Γ w‖) (Real.sqrt (G w)) := by
      rw [hsq]
      exact (hκ.differentiable (by simp) _).hasDerivAt
    have h' : HasDerivAt φ _ (G w) := (hk.comp (G w) (Real.hasDerivAt_sqrt hG0)).fun_pow 2
    rw [h'.deriv]
    simp only [comp_apply, hsq]
    have := norm_pos_iff.2 h0
    positivity
  have hev : (fun z => ‖(f ∘ Γ) z‖ ^ 2) =ᶠ[𝓝 w] φ ∘ G := by
    filter_upwards [hΓ.continuousAt.eventually hn] with z hz
    show ‖f (Γ z)‖ ^ 2 = κ (Real.sqrt (‖Γ z‖ ^ 2)) ^ 2
    rw [Real.sqrt_sq (norm_nonneg _), hz]
  have hD : fderiv ℝ (φ ∘ G) =ᶠ[𝓝 w] fun z => deriv φ (G z) • fderiv ℝ G z := by
    filter_upwards [(hG.of_le (m := 1) (by norm_cast)).eventually (by simp),
      hG.continuousAt.eventually ((hφ.of_le (m := 1) (by norm_cast)).eventually (by simp))]
      with z hz hz'
    exact ((hz'.differentiableAt (by simp)).hasDerivAt.comp_hasFDerivAt z
      (hz.differentiableAt (by simp)).hasFDerivAt).fderiv
  have hG1 : fderiv ℝ G w = 0 := by
    have h := (hev.fderiv_eq.trans hD.self_of_nhds).symm.trans hcrit
    exact (smul_eq_zero.1 h).resolve_left hc.ne'
  have hD2 : fderiv ℝ (fderiv ℝ fun z => ‖(f ∘ Γ) z‖ ^ 2) w =
      deriv φ (G w) • fderiv ℝ (fderiv ℝ G) w := by
    rw [(hev.fderiv.trans hD).fderiv_eq]
    have hd1 : DifferentiableAt ℝ (fun z => deriv φ (G z)) w := by
      have h := ((hφ.fderiv_right (m := 1) (by norm_cast)).clm_apply
        (contDiffAt_const (c := (1 : ℝ)))).differentiableAt (by simp)
      simpa only [fderiv_apply_one_eq_deriv] using! h.comp w (hG.differentiableAt (by simp))
    have hd2 := ((hG.fderiv_right (m := 1) (by norm_cast)).differentiableAt
      (by simp)).hasFDerivAt
    rw [(hd1.hasFDerivAt.fun_smul hd2).fderiv]
    ext u v
    simp [hG1]
  obtain ⟨hinj, v, hv⟩ := hM hG1
  rw [hD2]
  refine ⟨fun a b h => hinj ?_, v, ?_⟩
  · exact smul_right_injective _ hc.ne' h
  · show deriv φ (G w) * _ < 0
    exact mul_neg_of_pos_of_neg hc hv

/-- **Carried diagrams are onto together.** -/
theorem Theory.exists_evaluate_eq_of_isCarriedTo {R : Type} [CommRing R] {N : ℕ}
    (A : Theory.{0} R N) {K K' M M' : SphereLink} {E : Diagram (fun _ : Unit => K) M}
    {E' : Diagram (fun _ : Unit => K') M'} {Φ : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4}
    {g g₀ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hc : IsCarriedTo Φ (Equiv.refl Unit) (fun _ => g) E.ball (fun _ : Unit => K) E.surface
      E'.ball (fun _ : Unit => K') E'.surface)
    (hΦ : (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) Φ)
    (hball : Φ '' closedBall 0 1 = closedBall 0 1) (hsph : ∀ p : S3, Φ p = g₀ p)
    (hg₀ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g₀)
    (hM : M.IsMappedTo g₀ M')
    (h : ∀ (p : ℤ × ℤ) (u : A.space M' p), ∃ v : A.space K' p,
      DirectSum.of (fun q => A.space M' q) (E'.surface.degree N fun _ => p)
        (A.evaluate E' (fun _ => p) fun _ => v) = DirectSum.of (fun q => A.space M' q) p u)
    (p : ℤ × ℤ) (u : A.space M p) :
    ∃ v : A.space K p, DirectSum.of (fun q => A.space M q) (E.surface.degree N fun _ => p)
      (A.evaluate E (fun _ => p) fun _ => v) = DirectSum.of (fun q => A.space M q) p u := by
  classical
  let T := fun q => A.transport g₀ hg₀ M M' hM q
  obtain ⟨v, hv⟩ := h p (T p u)
  refine ⟨(A.transport g (hc.2.2.2.2.2.1 ()) K K' (hc.2.2.2.2.2.2 ()) p).symm v, ?_⟩
  have key := A.evaluate_natural' E E' Φ (Equiv.refl Unit) (fun _ => g) g₀ hc hΦ hball hsph hg₀ hM
    (fun _ => p) (fun _ => p)
    (fun _ => (A.transport g (hc.2.2.2.2.2.1 ()) K K' (hc.2.2.2.2.2.2 ()) p).symm v)
    (fun _ => v) fun _ => congrArg _ (LinearEquiv.apply_symm_apply _ _).symm
  rw [koszulSign_of_subsingleton, Units.val_one, one_smul, hv] at key
  have h' := congrArg (DirectSum.lmap fun q => ((T q).symm : A.space M' q →ₗ[R] A.space M q)) key
  simp only [← DirectSum.lof_eq_of R, DirectSum.lmap_lof, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, T] at h' ⊢
  exact h'.symm

end Lasagna

end
