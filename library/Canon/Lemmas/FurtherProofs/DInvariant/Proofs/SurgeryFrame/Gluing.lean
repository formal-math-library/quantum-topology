import Canon.Lemmas.FloerAnalysis.MOV.Proofs.CutJoined
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.SurgeryFrame.Pushforward
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.SurgeryFrame.SolidTorus
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.SurgeryFrame.Sphere
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.SurgeryFrame.Swap
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.SurgeryFrame.Turning

/-!
# Coframes of surgeries

The coframe of the three-sphere, turned by a function on the complement of a link, gives a coframe
of the exterior of the link in the result of a surgery.  It extends over the new solid tori, since
its loops along the boundaries of the meridian discs lift to spinors.

## Main results

* `FurtherProofs.DInvariant.SurgeryFrame.exists_coframe_of_isSurgeryGluing`: the coframe.
-/

open Set Filter Function Metric

open scoped Manifold Topology ContDiff Real

noncomputable section

namespace FurtherProofs.DInvariant.SurgeryFrame

open FurtherProofs.DInvariant

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {L : Canon.Link} {o : Canon.ManifoldOrientation (𝓡 3) M}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : Canon.SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}

/-- The tubes of a surgery, in the coordinates of space. -/
theorem isTube_coords (h : L.IsOpenTubeFamily τ) (i : Fin L.numComponents) :
    IsTube fun q => coords (τ i q) where
  contDiff := coords.contDiff.comp ((h.smooth i).of_le (by simp))
  periodic t z := congrArg coords (h.periodic i t z)
  injective_fderiv p := by
    have h1 := ((coords : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ).hasFDerivAt.comp p
      ((h.smooth i).differentiable (by simp) p).hasFDerivAt).fderiv
    have h2 : fderiv ℝ (fun q => coords (τ i q)) p =
      (coords : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ).comp (fderiv ℝ (τ i) p) := h1
    rw [h2]
    exact coords.injective.comp (h.deriv_bijective i p).1
  eq_imp p q hpq := (h.eq_imp i i p q (coords.injective hpq)).2

/-- The points of a tube off the core are off the link. -/
theorem stereo_tube_notMem (h : L.IsOpenTubeFamily τ) (i : Fin L.numComponents) (t : ℝ) {z : ℂ}
    (hz : z ≠ 0) : stereo (coords (τ i (t, z))) ∉ L.sphereImage := by
  rintro ⟨x, hx, hxt⟩
  obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hx
  rw [stereo, coords.symm_apply_apply, ← h.core] at hxt
  exact hz (h.eq_imp j i _ _ (Canon.toSphereThree_injective hxt)).2.1.symm

/-- The derivatives of a new solid torus at two parameters of a point agree. -/
theorem mfderiv_solid_eq (h : L.IsSurgeryGluing o τ ψ σ) {i : Fin L.numComponents} {p q : ℝ × ℂ}
    (hpq : σ i p = σ i q) (v : ℝ × ℂ) :
    (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p v : EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) q v := by
  have hd := fun p => ((h.solid_localDiffeomorph i p).contMDiffAt).mdifferentiableAt (by simp)
  obtain ⟨-, hz, k, hk⟩ := h.solid_eq_imp hpq
  have hσ : ∀ x y : ℝ × ℂ, y = (x.1 + k, x.2) → σ i x = σ i y := fun x y hxy => by
    rw [hxy]
    simpa using ((show Periodic (fun t => σ i (t, x.2)) 1 from
      fun t => h.solid_periodic i t x.2).int_mul k x.1).symm
  have hl : ∀ x : ℝ × ℂ, HasDerivAt (fun s : ℝ => x + s • v) v 0 := fun x => by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h1 := mfderiv_eq_of_comp_eq (f := σ i) (g := σ i) (t := 0) (hd _) (hd _) (hl p) (hl q)
    (Eventually.of_forall fun s => hσ _ _ (Prod.ext
      (by simp only [Prod.fst_add, hk]; ring) (by simp [hz])))
  rwa [zero_smul, add_zero, add_zero] at h1

/-- A coframe of the sphere gives one of the exterior of a link in the result of a surgery. -/
theorem exists_exterior_coframe (h : L.IsSurgeryGluing o τ ψ σ)
    {E : Canon.SphereThree → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ}
    (hE : Continuous fun u : TangentBundle (𝓡 3) Canon.SphereThree => E u.proj u.2) :
    ∃ A : M → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ,
      (∀ p ∉ L.sphereImage, ∀ v : EuclideanSpace ℝ (Fin 3),
        A (ψ p) (mfderiv (𝓡 3) (𝓡 3) ψ p v) = E p v) ∧
      ∀ u : TangentBundle (𝓡 3) M, u.proj ∈ ψ '' L.sphereImageᶜ →
        ContinuousAt (fun u : TangentBundle (𝓡 3) M => A u.proj u.2) u := by
  have : IsManifold (𝓡 3) 1 M := .of_le (n := ∞) (by simp)
  exact exists_pushforward (O := L.sphereImageᶜ) (n := ∞)
    (fun p hp => h.exterior_localDiffeomorph p hp)
    (by simp) L.isClosed_sphereImage.isOpen_compl (fun u _ => hE.continuousAt)
    fun p hp q hq hpq v w hvw => by
      obtain rfl := h.exterior_injective hp hq hpq
      rw [((h.exterior_localDiffeomorph p hp).mfderivToContinuousLinearEquiv
        (by simp)).injective hvw]

/-- Periodic coframes of solid tori give coframes of a result of a surgery. -/
theorem exists_solid_coframe (h : L.IsSurgeryGluing o τ ψ σ) (i : Fin L.numComponents)
    {C : ℝ × ℂ → (ℝ × ℂ) →L[ℝ] ℝ × ℂ} (hC : Continuous C) (hper : ∀ t z, C (t + 1, z) = C (t, z)) :
    ∃ A : M → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ,
      (∀ p v, A (σ i p) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p v) = C p v) ∧
      ∀ u : TangentBundle (𝓡 3) M, u.proj ∈ range (σ i) →
        ContinuousAt (fun u : TangentBundle (𝓡 3) M => A u.proj u.2) u := by
  have : IsManifold (𝓡 3) 1 M := .of_le (n := ∞) (by simp)
  have hC' : ∀ u : TangentBundle 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ),
      ContinuousAt (fun u : TangentBundle 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) => C u.proj u.2) u := by
    have h1 : Continuous fun u : TangentBundle 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) => C u.proj u.2 :=
      (hC.fst'.clm_apply continuous_snd).comp
        (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℂ)).continuous
    exact fun u => h1.continuousAt
  have hcomp : ∀ p q, σ i p = σ i q → ∀ v w : ℝ × ℂ,
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p v : EuclideanSpace ℝ (Fin 3)) =
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) q w → C p v = C q w := by
    intro p q hpq v w hvw
    obtain ⟨-, hz, k, hk⟩ := h.solid_eq_imp hpq
    have hCq : C q = C p := by
      rw [show q = (p.1 + k, p.2) from Prod.ext hk hz]
      simpa using (show Periodic (fun t => C (t, p.2)) 1 from fun t => hper t p.2).int_mul k p.1
    rw [((h.solid_localDiffeomorph i q).mfderivToContinuousLinearEquiv (by simp)).injective
      ((mfderiv_solid_eq h hpq v).symm.trans hvw), hCq]
  obtain ⟨A, hA, hAc⟩ := exists_pushforward (O := univ) (n := ∞) (f := σ i) (B := C)
    (fun p _ => h.solid_localDiffeomorph i p) (by simp) isOpen_univ (fun u _ => hC' u)
    fun p _ q _ => hcomp p q
  exact ⟨A, fun p v => hA p trivial v, fun u hu => hAc u (by rwa [image_univ])⟩

/-- Polar coordinates of the plane. -/
theorem exists_eq_mul_exp (z : ℂ) : ∃ u : ℝ, z = ‖z‖ * Complex.exp (2 * π * u * Complex.I) := by
  refine ⟨Complex.arg z / (2 * π), ?_⟩
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
  congr 2
  have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  field_simp

/-- **Coframes of surgeries.**  The result of a surgery on a link in the three-sphere has a
continuous coframe. -/
theorem exists_coframe_of_isSurgeryGluing [T2Space M] (h : L.IsSurgeryGluing o τ ψ σ) :
    ∃ A : M → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ, (∀ x, Injective (A x)) ∧
      Continuous fun u : TangentBundle (𝓡 3) M => A u.proj u.2 := by
  have : IsManifold (𝓡 3) 1 M := .of_le (n := ∞) (by simp)
  obtain ⟨Q, hQ, hQc, hQ0⟩ := exists_coframe_stereo
  have hTc : Continuous fun x : ℝ × ℂ => (Q (stereo x)).comp
      (show ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) stereo x) :=
    continuousOn_univ.1 (continuousOn_comp_mfderiv isOpen_univ
      (contMDiff_stereo.of_le (by simp)).contMDiffOn fun u _ => hQc.continuousAt)
  obtain ⟨r, hr, g, hg, hg1, hg0, hs⟩ := exists_turning (fun i => isTube_coords h.tubes i)
    (fun i j p q hpq => (h.tubes.eq_imp i j p q (coords.injective hpq)).1) hTc
    (fun x => (hQ _).comp (injective_mfderiv_stereo x)) hQ0
  obtain ⟨G, hG, hGg, hG1⟩ := exists_sphere_function hg hg1
  have hGp : Continuous fun u : TangentBundle (𝓡 3) Canon.SphereThree => G u.proj :=
    hG.comp (FiberBundle.continuous_proj _ _)
  obtain ⟨A₀, hA₀, hA₀c⟩ := exists_exterior_coframe h (E := fun p => (turn (G p)).comp (Q p))
    ((hGp.norm.mul hQc.fst).prodMk (hGp.mul hQc.snd))
  -- the coframe of the exterior has no zeros off the thin tubes
  have hinj₀ : ∀ p ∉ L.sphereImage, (∀ i t (z : ℂ), ‖z‖ < r → stereo (coords (τ i (t, z))) ≠ p) →
      Injective (A₀ (ψ p)) := by
    intro p hp hpt
    have hGp : G p ≠ 0 := by
      by_cases hx : p ∈ range stereo
      · obtain ⟨x, rfl⟩ := hx
        rw [hGg]
        exact hg0 x fun i t z hz hx => hpt i t z hz (congrArg stereo hx)
      · rw [hG1 p hx]
        exact one_ne_zero
    refine Injective.of_comp_right (g := fun v : EuclideanSpace ℝ (Fin 3) =>
      (mfderiv (𝓡 3) (𝓡 3) ψ p v : EuclideanSpace ℝ (Fin 3))) ?_
      ((h.exterior_localDiffeomorph p hp).mfderivToContinuousLinearEquiv (by simp)).surjective
    intro v w hvw
    exact (injective_turn hGp).comp (hQ p) ((hA₀ p hp v).symm.trans (hvw.trans (hA₀ p hp w)))
  have hglue : ∀ i (t u ρ : ℝ), 0 < ρ → σ i (t, ρ * Complex.exp (2 * π * u * Complex.I)) =
      ψ (stereo (coords (τ i (u, ρ * Complex.exp (2 * π * t * Complex.I))))) := by
    intro i t u ρ hρ
    have := h.gluing i t u ρ hρ
    simpa only [Canon.unitPoint, Circle.coe_exp, stereo, coords.symm_apply_apply,
      Complex.ofReal_mul, Complex.ofReal_ofNat] using this
  have hpolar : ∀ i t (z : ℂ), z ≠ 0 → ∃ u : ℝ, ∃ w : ℂ, ‖w‖ = ‖z‖ ∧
      σ i (t, z) = ψ (stereo (coords (τ i (u, w)))) := by
    intro i t z hz
    obtain ⟨u, hu⟩ := exists_eq_mul_exp z
    refine ⟨u, ‖z‖ * Complex.exp (2 * π * t * Complex.I), ?_, ?_⟩
    · rw [norm_mul, Complex.norm_real, norm_norm, Complex.norm_exp]
      simp
    · rw [← hglue i t u _ (norm_pos_iff.2 hz), ← hu]
  set B : Fin L.numComponents → ℝ × ℂ → (ℝ × ℂ) →L[ℝ] ℝ × ℂ := fun i q => (A₀ (σ i q)).comp
    (show ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) q) with hBdef
  have hO : IsOpen {q : ℝ × ℂ | q.2 ≠ 0} := isOpen_compl_singleton.preimage continuous_snd
  have hBc : ∀ i, ContinuousOn (B i) {q | r ≤ ‖q.2‖} := fun i =>
    (continuousOn_comp_mfderiv (f := σ i) (A := A₀) hO
      (fun q _ => ((h.solid_localDiffeomorph i q).contMDiffAt.of_le (by simp)).contMDiffWithinAt)
      (fun u hu => hA₀c u (by
        obtain ⟨q, hq, hqu⟩ := hu
        obtain ⟨u', w, hw, hwq⟩ := hpolar i q.1 q.2 hq
        exact ⟨_, stereo_tube_notMem h.tubes i u' (norm_ne_zero_iff.1 (hw ▸ norm_ne_zero_iff.2 hq)),
          hwq.symm.trans hqu⟩))).mono fun q hq => norm_pos_iff.1 (hr.trans_le hq)
  have hBper : ∀ i t z, r ≤ ‖z‖ → B i (t + 1, z) = B i (t, z) := fun i t z _ =>
    ContinuousLinearMap.ext fun v => by
      have h1 := h.solid_periodic i t z
      have h2 := mfderiv_solid_eq h h1 v
      show A₀ (σ i (t + 1, z)) _ = A₀ (σ i (t, z)) _
      rw [h1]
      exact congrArg _ h2
  have hBinj : ∀ i (q : ℝ × ℂ), r ≤ ‖q.2‖ → Injective (B i q) := by
    intro i q hq
    obtain ⟨u, w, hw, hwq⟩ := hpolar i q.1 q.2 (norm_pos_iff.1 (hr.trans_le hq))
    refine Injective.comp (g := A₀ (σ i q)) ?_
      ((h.solid_localDiffeomorph i q).mfderivToContinuousLinearEquiv (by simp)).injective
    rw [show σ i q = _ from hwq]
    refine hinj₀ _ (stereo_tube_notMem h.tubes i u (norm_pos_iff.1 (hr.trans_le (hw ▸ hq)))) ?_
    intro j t z hz hjz
    have h1 := (h.tubes.eq_imp _ _ _ _ (coords.injective (stereo_injective hjz))).2.1
    exact (hq.trans (hw.symm.trans (congrArg norm h1).symm).le).not_gt hz
  -- the derivative of the composite of the gluing with the tubes
  have hφ : ∀ i (q : ℝ × ℂ), q.2 ≠ 0 →
      MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (fun q => ψ (stereo (coords (τ i q)))) q ∧
      ∀ w : ℝ × ℂ, A₀ (ψ (stereo (coords (τ i q))))
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (fun q => ψ (stereo (coords (τ i q)))) q w) =
        turn (g (coords (τ i q))) (Q (stereo (coords (τ i q)))
          (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) stereo (coords (τ i q))
            (fderiv ℝ (fun q => coords (τ i q)) q w))) := by
    intro i q hq
    have hp := stereo_tube_notMem h.tubes i q.1 hq
    have h1 : HasMFDerivAt (𝓡 3) (𝓡 3) ψ (stereo (coords (τ i q))) _ :=
      ((h.exterior_localDiffeomorph _ hp).contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) stereo (coords (τ i q)) _ :=
      (contMDiff_stereo.mdifferentiable (by simp) _).hasMFDerivAt
    have h3 : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (fun q => coords (τ i q)) q _ :=
      ((isTube_coords h.tubes i).contDiff.differentiable one_ne_zero q).hasFDerivAt.hasMFDerivAt
    have h4 := h1.comp q (h2.comp q h3)
    refine ⟨h4.mdifferentiableAt, fun w => ?_⟩
    have h5 : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (fun q => ψ (stereo (coords (τ i q)))) q = _ := h4.mfderiv
    rw [h5]
    refine (hA₀ _ hp _).trans ?_
    rw [← hGg]
    rfl
  have hC : ∀ i, ∃ C : ℝ × ℂ → (ℝ × ℂ) →L[ℝ] ℝ × ℂ, Continuous C ∧
      (∀ t z, C (t + 1, z) = C (t, z)) ∧ (∀ p, Injective (C p)) ∧
      ∀ p : ℝ × ℂ, r ≤ ‖p.2‖ → C p = B i p := by
    intro i
    obtain ⟨s, hsc, hs1, hs'⟩ := hs i
    refine exists_solidTorus_extension hr (hBc i) (hBper i) (hBinj i) (t₀ := 1 / 4) hsc hs1 ?_
    intro u hu
    have hI : Complex.exp (2 * π * ((1 / 4 : ℝ) : ℂ) * Complex.I) = Complex.I := by
      rw [show (2 * π * ((1 / 4 : ℝ) : ℂ) * Complex.I) = (π : ℂ) / 2 * Complex.I by push_cast; ring]
      exact Complex.exp_pi_div_two_mul_I
    have hI0 : (r : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') Complex.I_ne_zero
    have h1 := mfderiv_of_swap (I' := 𝓡 3) (σ := σ i) (φ := fun q => ψ (stereo (coords (τ i q))))
      (t := 1 / 4) (u := u) hr (hglue i)
      ((h.solid_localDiffeomorph i _).contMDiffAt.mdifferentiableAt (by simp))
      (hφ i _ (by rw [hI]; exact hI0)).1
    have h2 := hglue i (1 / 4) u r hr
    rw [hI] at h1 h2
    have h3 : ∀ v w : ℝ × ℂ, (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i)
        (1 / 4, r * Complex.exp (2 * π * u * Complex.I)) v : EuclideanSpace ℝ (Fin 3)) =
          mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (fun q => ψ (stereo (coords (τ i q)))) (u, r * Complex.I) w →
        B i (1 / 4, r * Complex.exp (2 * π * u * Complex.I)) v =
          turn (g (coords (τ i (u, r * Complex.I)))) (Q (stereo (coords (τ i (u, r * Complex.I))))
          (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) stereo (coords (τ i (u, r * Complex.I)))
            (fderiv ℝ (fun q => coords (τ i q)) (u, r * Complex.I) w))) := by
      intro v w hvw
      refine Eq.trans ?_ ((hφ i _ hI0).2 w)
      show A₀ (σ i _) _ = _
      rw [h2]
      exact congrArg _ hvw
    rw [h3 _ _ h1.1, h3 _ _ h1.2]
    have h4 : (2 * π * r * Complex.I * Complex.I : ℂ) = ((-(2 * π * r) : ℝ) : ℂ) := by
      push_cast
      linear_combination 2 * π * r * Complex.I_sq
    rw [h4]
    exact hs' u hu
  choose C hCc hCper hCinj hCB using hC
  choose A₁ hA₁ hA₁c using fun i => exists_solid_coframe h i (hCc i) (hCper i)
  classical
  set A : M → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ := fun x =>
    if hx : ∃ i, x ∈ range (σ i) then A₁ hx.choose x else A₀ x with hAdef
  have hsolid : ∀ i, ∀ x ∈ range (σ i), A x = A₁ i x := by
    intro i x hx
    have hx' : ∃ i, x ∈ range (σ i) := ⟨i, hx⟩
    have h1 : hx'.choose = i := by
      obtain ⟨p, hp⟩ := hx'.choose_spec
      obtain ⟨q, hq⟩ := hx
      exact (h.solid_eq_imp (hp.trans hq.symm)).1
    simp only [hAdef, dif_pos hx', h1]
  have hsurj : ∀ i q, Surjective fun v : ℝ × ℂ =>
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) q v : EuclideanSpace ℝ (Fin 3)) := fun i q =>
    ((h.solid_localDiffeomorph i q).mfderivToContinuousLinearEquiv (by simp)).surjective
  refine ⟨A, fun x => ?_, continuous_iff_continuousAt.2 fun u => ?_⟩
  · by_cases hx : ∃ i, x ∈ range (σ i)
    · obtain ⟨i, q, rfl⟩ := hx
      rw [hsolid i _ ⟨q, rfl⟩]
      refine Injective.of_comp_right (fun v w hvw => hCinj i q ?_) (hsurj i q)
      exact (hA₁ i q v).symm.trans (hvw.trans (hA₁ i q w))
    · rw [show A x = A₀ x from dif_neg hx]
      obtain ⟨p, hp, rfl⟩ | ⟨i, t, hi⟩ := h.cover x
      · refine hinj₀ p hp fun i t z _ hz => hx ⟨i, ?_⟩
        have hz0 : z ≠ 0 := by
          rintro rfl
          exact hp ⟨_, mem_iUnion.2 ⟨i, t, rfl⟩, by
            rw [← hz, stereo, coords.symm_apply_apply, h.tubes.core]⟩
        obtain ⟨u, hu⟩ := exists_eq_mul_exp z
        exact ⟨(u, ‖z‖ * Complex.exp (2 * π * t * Complex.I)), by
          rw [hglue i u t _ (norm_pos_iff.2 hz0), ← hu, hz]⟩
      · exact absurd ⟨i, _, hi⟩ hx
  · have hopen : ∀ i, IsOpen (range (σ i)) := fun i =>
      IsLocalDiffeomorph.isOpenMap (h.solid_localDiffeomorph i) |>.isOpen_range
    by_cases hx : ∃ i, u.proj ∈ range (σ i)
    · obtain ⟨i, hi⟩ := hx
      refine (hA₁c i u hi).congr ?_
      filter_upwards [((hopen i).preimage (FiberBundle.continuous_proj _ _)).mem_nhds hi] with v hv
      rw [hsolid i _ hv]
    · have hK : IsClosed (⋃ i, σ i '' (Icc 0 1 ×ˢ closedBall 0 r)) :=
        isClosed_iUnion_of_finite fun i => ((isCompact_Icc.prod (isCompact_closedBall _ _)).image
          (IsLocalDiffeomorph.contMDiff (h.solid_localDiffeomorph i)).continuous).isClosed
      have hu : u.proj ∈ ψ '' L.sphereImageᶜ := (h.cover u.proj).resolve_right
        fun ⟨i, t, hi⟩ => hx ⟨i, _, hi⟩
      refine (hA₀c u hu).congr ?_
      filter_upwards [(hK.isOpen_compl.preimage (FiberBundle.continuous_proj _ _)).mem_nhds
        (show u.proj ∉ _ from fun hu => hx (by
          obtain ⟨i, q, -, hq⟩ := mem_iUnion.1 hu
          exact ⟨i, q, hq⟩))] with v hv
      by_cases hv' : ∃ i, v.proj ∈ range (σ i)
      · obtain ⟨i, q, hq⟩ := hv'
        have hrq : r ≤ ‖q.2‖ := by
          by_contra hlt
          refine hv (mem_iUnion.2 ⟨i, (Int.fract q.1, q.2), ⟨⟨Int.fract_nonneg _,
            (Int.fract_lt_one _).le⟩, mem_closedBall_zero_iff.2 (not_le.1 hlt).le⟩, ?_⟩)
          rw [← hq, Int.fract]
          simpa using (show Periodic (fun t => σ i (t, q.2)) 1 from
            fun t => h.solid_periodic i t q.2).sub_int_mul_eq ⌊q.1⌋ (x := q.1)
        rw [hsolid i _ ⟨q, hq⟩, ← hq]
        obtain ⟨w, hw⟩ := hsurj i q v.2
        rw [← hw]
        exact (DFunLike.congr_fun (hCB i q hrq) w).symm.trans (hA₁ i q w).symm
      · rw [show A v.proj = A₀ v.proj from dif_neg hv']

end FurtherProofs.DInvariant.SurgeryFrame
