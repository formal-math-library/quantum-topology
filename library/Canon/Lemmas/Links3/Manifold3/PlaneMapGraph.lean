/-
Folds of maps of 3-manifolds to the plane whose first component is regular.
-/
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.Analysis.MorseLemma
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Published3.Manifold3.PlaneMapForm
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

open Filter Set
open scoped Manifold ContDiff Topology

namespace Published3.PlaneMap

/-- **Hadamard's lemma with a parameter**: the increment of a smooth function of the plane in the
second variable is the second coordinate times a smooth function. -/
theorem exists_increment_eq_mul {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ ∞ H) :
    ∃ K : ℝ × ℝ → ℝ, ContDiff ℝ ∞ K ∧ ∀ s q, H (s, q) = H (s, 0) + q * K (s, q) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ H) := hH.fderiv_right (by simp)
  refine ⟨fun p : ℝ × ℝ => ∫ t in (0 : ℝ)..1, fderiv ℝ H (p.1, t * p.2) (0, 1),
    contDiff_intervalIntegral_of_contDiff (ψ := fun (p : ℝ × ℝ) t => fderiv ℝ H
      (p.1, t * p.2) (0, 1)) ?_,
    fun s q => ?_⟩
  · refine (h1.comp ?_).clm_apply contDiff_const
    exact (contDiff_fst.comp contDiff_fst).prodMk
      (contDiff_snd.mul (contDiff_snd.comp contDiff_fst))
  · have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => H (s, t * q))
        (q * fderiv ℝ H (s, t * q) (0, 1)) t := fun t _ => by
      have h2 : HasDerivAt (fun t : ℝ => (s, t * q)) (0, q) t := by
        simpa using (hasDerivAt_const t s).prodMk ((hasDerivAt_id t).mul_const q)
      have h3 := (hH.differentiable (by simp) (s, t * q)).hasFDerivAt.comp_hasDerivAt t h2
      have h4 : fderiv ℝ H (s, t * q) (0, q) = q * fderiv ℝ H (s, t * q) (0, 1) := by
        have h5 : ((0, q) : ℝ × ℝ) = q • (0, 1) := by simp
        rw [h5, map_smul, smul_eq_mul]
      rwa [h4] at h3
    have hc : Continuous fun t : ℝ => q * fderiv ℝ H (s, t * q) (0, 1) :=
      continuous_const.mul ((h1.continuous.comp (by fun_prop)).clm_apply continuous_const)
    have h6 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1)
    rw [intervalIntegral.integral_const_mul, one_mul, zero_mul] at h6
    show _ = _ + q * ∫ t in (0 : ℝ)..1, fderiv ℝ H (s, t * q) (0, 1)
    linarith

/-- A local diffeomorphism of the plane with `∂₁Φ₁ ≠ 0`: its second component is a function of the
first component, up to a multiple of the second coordinate. -/
theorem exists_eq_add_mul {Φ : ℝ × ℝ → ℝ × ℝ}
    (hΦ : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ Φ 0)
    (h1 : fderiv ℝ (fun p => (Φ p).1) 0 (1, 0) ≠ 0) :
    ∃ (ψ : ℝ → ℝ) (K : ℝ × ℝ → ℝ), ContDiff ℝ ∞ ψ ∧ ContDiff ℝ ∞ K ∧ K ((Φ 0).1, 0) ≠ 0 ∧
      ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), (Φ p).2 = ψ (Φ p).1 + p.2 * K ((Φ p).1, p.2) := by
  have hs : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), ContDiffAt ℝ ∞ Φ p := by
    obtain ⟨Ψ, h0, he⟩ := hΦ
    filter_upwards [Ψ.open_source.mem_nhds h0] with p hp
    exact contMDiffAt_iff_contDiffAt.1 ((Ψ.contMDiffOn.contMDiffAt
      (Ψ.open_source.mem_nhds hp)).congr_of_eventuallyEq
        (he.eventuallyEq_of_mem (Ψ.open_source.mem_nhds hp)))
  have hd : HasFDerivAt Φ (fderiv ℝ Φ 0) 0 :=
    (hs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have hd1 : HasFDerivAt (fun p => (Φ p).1) ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (fderiv ℝ Φ 0)) 0 :=
    hd.fst
  have hd2 : HasFDerivAt (fun p => (Φ p).2) ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (fderiv ℝ Φ 0)) 0 :=
    hd.snd
  have hinj : Function.Injective (fderiv ℝ Φ 0) := by
    have h := (hΦ.mfderivToContinuousLinearEquiv (by simp)).injective
    rw [← mfderiv_eq_fderiv]
    exact h
  -- the first component and the second coordinate as coordinates of the plane
  let A : ℝ × ℝ → ℝ × ℝ := fun p => ((Φ p).1, p.2)
  have hA : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ A 0 := by
    refine Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
      (hs.mono fun p hp => hp.fst.prodMk contDiffAt_snd) (hd1.prodMk hasFDerivAt_snd) ?_
    have hi : Function.Injective (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ Φ 0)).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ)).toLinearMap := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have hv2 : v.2 = 0 := congrArg Prod.snd hv
      have hv1 : ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ Φ 0)) v = 0 := congrArg Prod.fst hv
      have hv3 : v = v.1 • (1, 0) := Prod.ext (by simp) (by simp [hv2])
      rw [hv3, map_smul, ← hd1.fderiv, smul_eq_mul] at hv1
      exact Prod.ext ((mul_eq_zero.1 hv1).resolve_right h1) hv2
    exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩
  have hB0 : hA.localInverse (A 0) = 0 := hA.localInverse_left_inv hA.localInverse_mem_target
  have hH : ∀ᶠ s in 𝓝 (A 0), ContDiffAt ℝ ∞ (fun s => (Φ (hA.localInverse s)).2) s := by
    have h2 : ContinuousAt hA.localInverse (A 0) := hA.localInverse_contMDiffAt.continuousAt
    have h3 : Tendsto hA.localInverse (𝓝 (A 0)) (𝓝 0) := by
      have h := h2.tendsto
      rwa [hB0] at h
    filter_upwards [h3.eventually hs,
      hA.localInverse_open_source.mem_nhds hA.localInverse_mem_source] with s hs1 hs2
    exact (hs1.comp s (contMDiffAt_iff_contDiffAt.1 (hA.localInverse_contMDiffOn.contMDiffAt
      (hA.localInverse_open_source.mem_nhds hs2)))).snd
  obtain ⟨H, hHs, hHe⟩ := MorseLemma.exists_contDiff_eventuallyEq hH
  obtain ⟨K, hK, hHK⟩ := exists_increment_eq_mul hHs
  have key : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), (Φ p).2 = H ((Φ p).1, 0) + p.2 * K ((Φ p).1, p.2) := by
    have h2 : Tendsto A (𝓝 0) (𝓝 (A 0)) := hA.contMDiffAt.continuousAt
    filter_upwards [h2.eventually hHe, hA.localInverse_eventuallyEq_left] with p hp1 hp2
    rw [← hHK]
    refine Eq.trans ?_ hp1.symm
    rw [show hA.localInverse (A p) = p from hp2]
  refine ⟨fun s => H (s, 0), K, hHs.comp (contDiff_id.prodMk contDiff_const), hK, fun h0 => ?_, key⟩
  have h2 : HasFDerivAt (fun s : ℝ => H (s, 0)) (fderiv ℝ (fun s : ℝ => H (s, 0))
    (Φ 0).1) (Φ 0).1 :=
    ((hHs.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) _).hasFDerivAt
  have h3 : HasFDerivAt (fun p : ℝ × ℝ => K ((Φ p).1, p.2))
      (fderiv ℝ (fun p : ℝ × ℝ => K ((Φ p).1, p.2)) 0) 0 := by
    have h := hd1.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := 0))
    exact ((hK.differentiable (by simp) _).hasFDerivAt.comp 0 h).differentiableAt.hasFDerivAt
  have h4 := (h2.comp 0 hd1).add (hasFDerivAt_snd.mul h3)
  have h5 := (hd2.congr_of_eventuallyEq (key.mono fun p hp => hp.symm)).unique h4
  -- a vector on which the differential of the first component vanishes
  set v : ℝ × ℝ := (-fderiv ℝ (fun p => (Φ p).1) 0 (0, 1), fderiv ℝ (fun p => (Φ p).1) 0 (1, 0))
    with hv
  have h6 : fderiv ℝ (fun p => (Φ p).1) 0 v = 0 := by
    have h : v = v.1 • (1, 0) + v.2 • (0, 1) := by simp
    rw [h, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hv]
    ring
  have h7 : (fderiv ℝ Φ 0 v).1 = 0 := by
    rw [hd1.fderiv] at h6
    exact h6
  have h8 : (fderiv ℝ Φ 0 v).2 = 0 := by
    have h := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) h5
    simpa [h7, h0] using h
  exact h1 (congrArg Prod.snd ((injective_iff_map_eq_zero (fderiv ℝ Φ 0)).1 hinj v
    (Prod.ext h7 h8)))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {F : M → ℝ × ℝ} {x : M}

/-- A change of the parametrization: if `F ∘ κ` is `R ∘ S` near `a` for a local diffeomorphism `S`,
then `F` is `R` near `S a` in another parametrization. -/
theorem exists_parametrization {κ : ℝ × ℝ × ℝ → M} {S : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {a : ℝ × ℝ × ℝ}
    (hκ : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ κ a)
    (hS : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ S a) {R : ℝ × ℝ × ℝ → ℝ × ℝ}
    (h : ∀ᶠ p in 𝓝 a, F (κ p) = R (S p)) :
    ∃ κ' : ℝ × ℝ × ℝ → M, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ κ' (S a) ∧
      κ' (S a) = κ a ∧ ∀ᶠ p in 𝓝 (S a), F (κ' p) = R p := by
  have h0 : hS.localInverse (S a) = a := hS.localInverse_left_inv hS.localInverse_mem_target
  have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ κ (hS.localInverse (S a)) := by rwa [h0]
  refine ⟨κ ∘ hS.localInverse, IsLocalDiffeomorphAt.comp
    (hf := hS.localInverse_isLocalDiffeomorphAt) (hg := h1), congrArg κ h0, ?_⟩
  have h2 : Tendsto hS.localInverse (𝓝 (S a)) (𝓝 a) := by
    have h := hS.localInverse_contMDiffAt.continuousAt.tendsto
    rwa [h0] at h
  filter_upwards [h2.eventually h, hS.localInverse_eventuallyEq_right] with p hp1 hp2
  exact hp1.trans (congrArg R hp2)

/-- A map of the form `(u, v, w) ↦ (u, Q (v, w))` whose first component is regular: the first
component is a coordinate, and the second one is a function of it, up to a multiple of the form. -/
theorem HasForm.exists_graph {Q : ℝ × ℝ → ℝ} (h : HasForm F x fun p => (p.1, Q p.2))
    (hQ : ContDiff ℝ ∞ Q) (hQ0 : Q 0 = 0) (hQ1 : fderiv ℝ Q 0 = 0)
    (hF : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (F y).1) x ≠ 0) :
    ∃ (κ : ℝ × ℝ × ℝ → M) (ψ : ℝ → ℝ) (K : ℝ × ℝ → ℝ),
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ κ ((F x).1, 0) ∧ κ ((F x).1, 0) = x ∧
      ContDiff ℝ ∞ ψ ∧ ContDiff ℝ ∞ K ∧ K ((F x).1, 0) ≠ 0 ∧
      ∀ᶠ p in 𝓝 ((F x).1, (0 : ℝ × ℝ)), F (κ p) = (p.1, ψ p.1 + Q p.2 * K (p.1, Q p.2)) := by
  obtain ⟨κ, η, hκ, rfl, hη, hη0, he⟩ := h
  have hηs : ContDiffAt ℝ ∞ η 0 := contMDiffAt_iff_contDiffAt.1 hη.contMDiffAt
  set D : ℝ × ℝ →L[ℝ] ℝ := fderiv ℝ (fun p => (η p).1) 0 with hD
  have hηd : HasFDerivAt (fun p => (η p).1) D 0 := (hηs.fst.differentiableAt (by simp)).hasFDerivAt
  -- the first component in the coordinates
  let G : ℝ × ℝ × ℝ → ℝ × ℝ := fun p => (p.1, Q p.2)
  have hG0 : G 0 = 0 := Prod.ext rfl hQ0
  have hGs : ContDiff ℝ ∞ G := contDiff_fst.prodMk (hQ.comp contDiff_snd)
  have hG : HasFDerivAt G ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    (0 : ℝ × ℝ × ℝ →L[ℝ] ℝ)) 0 := by
    have h1 : HasFDerivAt Q (0 : ℝ × ℝ →L[ℝ] ℝ) 0 := by
      rw [← hQ1]
      exact (hQ.differentiable (by simp) 0).hasFDerivAt
    have h2 := h1.comp (0 : ℝ × ℝ × ℝ) (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ))
    rw [ContinuousLinearMap.zero_comp] at h2
    exact hasFDerivAt_fst.prodMk h2
  have hφ : HasFDerivAt (fun p => (η (G p)).1)
      (D.comp ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod (0 : ℝ × ℝ × ℝ →L[ℝ] ℝ))) 0 := by
    have h1 : HasFDerivAt (fun p => (η p).1) D (G 0) := by rwa [hG0]
    exact h1.comp (0 : ℝ × ℝ × ℝ) hG
  have hη1 : D (1, 0) ≠ 0 := by
    intro h0
    refine hF ?_
    have h1 : D.comp ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod (0 : ℝ × ℝ × ℝ →L[ℝ] ℝ)) = 0 := by
      ext
      · show D (1, 0) = 0
        exact h0
      · show D (0, 0) = 0
        exact map_zero D
      · show D (0, 0) = 0
        exact map_zero D
    rw [h1] at hφ
    have h2 : (fun y => (F y).1) =ᶠ[𝓝 (κ 0)] (fun p => (η (G p)).1) ∘ hκ.localInverse := by
      have h3 : Tendsto hκ.localInverse (𝓝 (κ 0)) (𝓝 0) := by
        have h := hκ.localInverse_contMDiffAt.continuousAt.tendsto
        rwa [hκ.localInverse_left_inv hκ.localInverse_mem_target] at h
      filter_upwards [h3.eventually he, hκ.localInverse_eventuallyEq_right] with y hy1 hy2
      have hy3 : κ (hκ.localInverse y) = y := hy2
      rw [hy3] at hy1
      exact congrArg Prod.fst hy1
    rw [h2.mfderiv_eq]
    have h4 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) (fun p => (η (G p)).1)
        (hκ.localInverse (κ 0)) (0 : ℝ × ℝ × ℝ →L[ℝ] ℝ) := by
      rw [hκ.localInverse_left_inv hκ.localInverse_mem_target]
      exact hφ.hasMFDerivAt
    have h5 := h4.comp (κ 0) (hκ.localInverse_mdifferentiableAt (by simp)).hasMFDerivAt
    rw [h5.mfderiv]
    exact ContinuousLinearMap.zero_comp _
  obtain ⟨ψ, K, hψ, hK, hK0, hηK⟩ := exists_eq_add_mul hη hη1
  let L : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => ((η (G p)).1, p.2)
  have hL0 : L 0 = ((F (κ 0)).1, 0) := by
    show ((η (G 0)).1, (0 : ℝ × ℝ)) = _
    rw [hG0, hη0]
  have hηe : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), ContDiffAt ℝ ∞ η p := by
    obtain ⟨Ψ, h0, he⟩ := hη
    filter_upwards [Ψ.open_source.mem_nhds h0] with p hp
    exact contMDiffAt_iff_contDiffAt.1 ((Ψ.contMDiffOn.contMDiffAt
      (Ψ.open_source.mem_nhds hp)).congr_of_eventuallyEq
        (he.eventuallyEq_of_mem (Ψ.open_source.mem_nhds hp)))
  have hGt : Tendsto G (𝓝 0) (𝓝 0) := by
    have h := hGs.continuous.tendsto 0
    rwa [hG0] at h
  have hL : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ L 0 := by
    refine Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
      ((hGt.eventually hηe).mono fun p hp => (hp.comp p hGs.contDiffAt).fst.prodMk contDiffAt_snd)
      (hφ.prodMk hasFDerivAt_snd) ?_
    have hi : Function.Injective ((D.comp ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        (0 : ℝ × ℝ × ℝ →L[ℝ] ℝ))).prod
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).toLinearMap := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have hv2 : v.2 = 0 := congrArg Prod.snd hv
      have hv1 : D (v.1, 0) = 0 := congrArg Prod.fst hv
      have hv3 : ((v.1, 0) : ℝ × ℝ) = v.1 • (1, 0) := by simp
      rw [hv3, map_smul, smul_eq_mul] at hv1
      exact Prod.ext ((mul_eq_zero.1 hv1).resolve_right hη1) hv2
    exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩
  have key : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ × ℝ), F (κ p) =
      (fun q : ℝ × ℝ × ℝ => (q.1, ψ q.1 + Q q.2 * K (q.1, Q q.2))) (L p) := by
    filter_upwards [he, hGt.eventually hηK] with p hp1 hp2
    exact hp1.trans (Prod.ext rfl hp2)
  obtain ⟨κ', h1, h2, h3⟩ := exists_parametrization (F := F)
    (R := fun q : ℝ × ℝ × ℝ => (q.1, ψ q.1 + Q q.2 * K (q.1, Q q.2))) hκ hL key
  rw [hL0] at h1 h2 h3
  exact ⟨κ', ψ, K, h1, h2, hψ, hK, by rwa [hη0] at hK0, h3⟩

/-- A map that is `(s, v, w) ↦ (s, ψ s + c * Q (v, w))` in a parametrization, with `c ≠ 0`, has the
form `(u, v, w) ↦ (u, Q (v, w))`. -/
theorem hasForm_of_graph {Q : ℝ × ℝ → ℝ} (hQ0 : Q 0 = 0) {κ : ℝ × ℝ × ℝ → M} {s₀ c : ℝ} {ψ : ℝ → ℝ}
    (hκ : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ κ (s₀, 0)) (hc : c ≠ 0)
    (hψ : ContDiff ℝ ∞ ψ)
    (h : ∀ᶠ p in 𝓝 (s₀, (0 : ℝ × ℝ)), F (κ p) = (p.1, ψ p.1 + c * Q p.2)) :
    HasForm F (κ (s₀, 0)) fun p => (p.1, Q p.2) := by
  let S : (ℝ × ℝ × ℝ) ≃ₘ⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ ℝ × ℝ × ℝ :=
    { toFun := fun p => (p.1 - s₀, p.2)
      invFun := fun p => (p.1 + s₀, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      contMDiff_toFun := ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd).contMDiff
      contMDiff_invFun := ((contDiff_fst.add contDiff_const).prodMk contDiff_snd).contMDiff }
  let η : (ℝ × ℝ) ≃ₘ⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ ℝ × ℝ :=
    { toFun := fun p => (p.1 + s₀, ψ (p.1 + s₀) + c * p.2)
      invFun := fun p => (p.1 - s₀, (p.2 - ψ p.1) / c)
      left_inv := fun p => by
        refine Prod.ext (by simp) ?_
        simp [hc]
      right_inv := fun p => by
        refine Prod.ext (by simp) ?_
        simp
        field_simp
        ring
      contMDiff_toFun := by
        have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.1 + s₀ := contDiff_fst.add contDiff_const
        exact (h1.prodMk ((hψ.comp h1).add (contDiff_const.mul contDiff_snd))).contMDiff
      contMDiff_invFun := ((contDiff_fst.sub contDiff_const).prodMk
        ((contDiff_snd.sub (hψ.comp contDiff_fst)).div_const c)).contMDiff }
  have hS0 : S (s₀, 0) = 0 := Prod.ext (sub_self s₀) rfl
  have h0 : F (κ (s₀, 0)) = (s₀, ψ s₀) := by
    rw [h.self_of_nhds, hQ0, mul_zero, add_zero]
  obtain ⟨κ', h1, h2, h3⟩ := exists_parametrization (F := F) (S := S)
    (R := fun p => η (p.1, Q p.2)) hκ (S.isLocalDiffeomorph _) (h.mono fun p hp => by
      rw [hp]
      show _ = ((p.1 - s₀) + s₀, ψ ((p.1 - s₀) + s₀) + c * Q p.2)
      rw [sub_add_cancel])
  rw [hS0] at h1 h2 h3
  refine ⟨κ', η, h1, h2, η.isLocalDiffeomorph 0, ?_, h3⟩
  rw [h0]
  show (0 + s₀, ψ (0 + s₀) + c * 0) = _
  simp

/-- The last two coordinates are multiplied by functions that do not vanish at the point. -/
theorem isLocalDiffeomorphAt_scale {s₀ : ℝ} {a b : ℝ × ℝ × ℝ → ℝ}
    (ha : ∀ᶠ p in 𝓝 (s₀, (0 : ℝ × ℝ)), ContDiffAt ℝ ∞ a p)
    (hb : ∀ᶠ p in 𝓝 (s₀, (0 : ℝ × ℝ)), ContDiffAt ℝ ∞ b p) (ha0 : a (s₀, 0) ≠ 0)
    (hb0 : b (s₀, 0) ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1 * a p, p.2.2 * b p)) (s₀, 0) := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (s₀, 0) :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  have h2 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (s₀, 0) :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  have h3 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.1 * a p) (a (s₀, 0) •
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) (s₀, 0) := by
    simpa using h1.fun_mul (ha.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have h4 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.2 * b p) (b (s₀, 0) •
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) (s₀, 0) := by
    simpa using h2.fun_mul (hb.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  refine Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective ?_
    ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ)).prodMk (h3.prodMk h4)) ⟨?_, fun v => ?_⟩
  · filter_upwards [ha, hb] with p hp1 hp2
    exact contDiffAt_fst.prodMk (((contDiff_fst.comp contDiff_snd).contDiffAt.mul hp1).prodMk
      ((contDiff_snd.comp contDiff_snd).contDiffAt.mul hp2))
  · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have e1 : v.1 = 0 := congrArg Prod.fst hv
    have e2 : a (s₀, 0) * v.2.1 = 0 := congrArg (fun q => q.2.1) hv
    have e3 : b (s₀, 0) * v.2.2 = 0 := congrArg (fun q => q.2.2) hv
    exact Prod.ext e1 (Prod.ext ((mul_eq_zero.1 e2).resolve_left ha0)
      ((mul_eq_zero.1 e3).resolve_left hb0))
  · exact ⟨(v.1, v.2.1 / a (s₀, 0), v.2.2 / b (s₀, 0)), Prod.ext rfl
      (Prod.ext (mul_div_cancel₀ _ ha0) (mul_div_cancel₀ _ hb0))⟩

/-- **An indefinite fold whose first component is regular**: with the first component as a
coordinate the map is `(s, v, w) ↦ (s, ψ s + r v w)`, for any given factor `r ≠ 0`. -/
theorem hasForm_mul_iff_exists_graph {r : ℝ} (hr : r ≠ 0)
    (hF : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (F y).1) x ≠ 0) :
    HasForm F x (fun p => (p.1, p.2.1 * p.2.2)) ↔ ∃ (κ : ℝ × ℝ × ℝ → M) (ψ : ℝ → ℝ),
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ κ ((F x).1, 0) ∧ κ ((F x).1, 0) = x ∧
      ContDiff ℝ ∞ ψ ∧
      ∀ᶠ p in 𝓝 ((F x).1, (0 : ℝ × ℝ)), F (κ p) = (p.1, ψ p.1 + r * (p.2.1 * p.2.2)) := by
  constructor
  · intro h
    have hQ : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.1 * p.2 := contDiff_fst.mul contDiff_snd
    have hQ1 : HasFDerivAt (fun p : ℝ × ℝ => p.1 * p.2) (0 : ℝ × ℝ →L[ℝ] ℝ) 0 := by
      simpa using HasFDerivAt.fun_mul (𝕜 := ℝ) (x := (0 : ℝ × ℝ))
        (hasFDerivAt_fst (E := ℝ) (F := ℝ)) (hasFDerivAt_snd (E := ℝ) (F := ℝ))
    obtain ⟨κ, ψ, K, hκ, hκ0, hψ, hK, hK0, he⟩ :=
      HasForm.exists_graph (Q := fun p => p.1 * p.2) h hQ (by simp) hQ1.fderiv hF
    set s₀ := (F x).1
    have hk : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => K (p.1, p.2.1 * p.2.2) / r :=
      (hK.comp (contDiff_fst.prodMk (hQ.comp contDiff_snd))).div_const r
    have hS := isLocalDiffeomorphAt_scale (s₀ := s₀) (Eventually.of_forall fun p => hk.contDiffAt)
      (Eventually.of_forall fun p => contDiffAt_const (c := (1 : ℝ)))
      (div_ne_zero (by simpa using hK0) hr) one_ne_zero
    obtain ⟨κ', h1, h2, h3⟩ := exists_parametrization (F := F)
      (R := fun p => (p.1, ψ p.1 + r * (p.2.1 * p.2.2))) hκ hS (he.mono fun p hp => by
        rw [hp]
        refine Prod.ext rfl ?_
        simp only
        field_simp)
    have h0 : ((s₀, (0 : ℝ × ℝ).1 * (K (s₀, (0 : ℝ × ℝ).1 * (0 : ℝ × ℝ).2) / r),
      (0 : ℝ × ℝ).2 * 1) : ℝ × ℝ × ℝ) = (s₀, 0) := by simp
    simp only [h0] at h1 h2 h3
    exact ⟨κ', ψ, h1, h2.trans hκ0, hψ, h3⟩
  · rintro ⟨κ, ψ, hκ, hκ0, hψ, he⟩
    rw [← hκ0]
    exact hasForm_of_graph (Q := fun p => p.1 * p.2) (by simp) hκ hr hψ he

/-- **A definite fold whose first component is regular**: with the first component as a coordinate
the map is `(s, v, w) ↦ (s, ψ s + r (v² + w²))`, for some factor `r ≠ 0`. -/
theorem hasForm_sq_add_sq_iff_exists_graph
    (hF : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (F y).1) x ≠ 0) :
    HasForm F x (fun p => (p.1, p.2.1 ^ 2 + p.2.2 ^ 2)) ↔ ∃ r : ℝ, r ≠ 0 ∧
      ∃ (κ : ℝ × ℝ × ℝ → M) (ψ : ℝ → ℝ),
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ κ ((F x).1, 0) ∧ κ ((F x).1, 0) = x ∧
      ContDiff ℝ ∞ ψ ∧
      ∀ᶠ p in 𝓝 ((F x).1, (0 : ℝ × ℝ)), F (κ p) = (p.1, ψ p.1 + r * (p.2.1 ^ 2 + p.2.2 ^ 2)) := by
  constructor
  · intro h
    have hQ : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2 :=
      (contDiff_fst.pow 2).add (contDiff_snd.pow 2)
    have hQ1 : HasFDerivAt (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) (0 : ℝ × ℝ →L[ℝ] ℝ) 0 := by
      have h1 : HasFDerivAt (fun p : ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) 0 :=
        hasFDerivAt_fst
      have h2 : HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) 0 :=
        hasFDerivAt_snd
      simpa [sq] using (h1.fun_mul h1).fun_add (h2.fun_mul h2)
    obtain ⟨κ, ψ, K, hκ, hκ0, hψ, hK, hK0, he⟩ :=
      HasForm.exists_graph (Q := fun p => p.1 ^ 2 + p.2 ^ 2) h hQ (by simp) hQ1.fderiv hF
    set s₀ := (F x).1
    set r := K (s₀, 0) with hr
    have hk : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => K (p.1, p.2.1 ^ 2 + p.2.2 ^ 2) / r :=
      (hK.comp (contDiff_fst.prodMk (hQ.comp contDiff_snd))).div_const r
    have hk0 : K (s₀, (0 : ℝ × ℝ).1 ^ 2 + (0 : ℝ × ℝ).2 ^ 2) / r = 1 := by
      have h : ((s₀, (0 : ℝ × ℝ).1 ^ 2 + (0 : ℝ × ℝ).2 ^ 2) : ℝ × ℝ) = (s₀, 0) := by simp
      rw [h, ← hr]
      exact div_self hK0
    have hpos : ∀ᶠ p in 𝓝 (s₀, (0 : ℝ × ℝ)), 0 < K (p.1, p.2.1 ^ 2 + p.2.2 ^ 2) / r := by
      refine hk.continuous.continuousAt.eventually_const_lt ?_
      exact lt_of_lt_of_eq one_pos hk0.symm
    have hks : ∀ᶠ p in 𝓝 (s₀, (0 : ℝ × ℝ)),
        ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ => √(K (p.1, p.2.1 ^ 2 + p.2.2 ^ 2) / r)) p :=
      hpos.mono fun p hp => hk.contDiffAt.sqrt hp.ne'
    have hk1 : √(K (s₀, (0 : ℝ × ℝ).1 ^ 2 + (0 : ℝ × ℝ).2 ^ 2) / r) = 1 := by
      rw [hk0, Real.sqrt_one]
    have hk2 : √(K (s₀, (0 : ℝ × ℝ).1 ^ 2 + (0 : ℝ × ℝ).2 ^ 2) / r) ≠ 0 := by
      rw [hk1]
      exact one_ne_zero
    have hS := isLocalDiffeomorphAt_scale (s₀ := s₀) hks hks hk2 hk2
    obtain ⟨κ', h1, h2, h3⟩ := exists_parametrization (F := F)
      (R := fun p => (p.1, ψ p.1 + r * (p.2.1 ^ 2 + p.2.2 ^ 2))) hκ hS (by
        filter_upwards [he, hpos] with p hp hp1
        rw [hp]
        refine Prod.ext rfl ?_
        simp only [mul_pow, Real.sq_sqrt hp1.le]
        field_simp)
    have h0 : ((s₀, (0 : ℝ × ℝ).1 * √(K (s₀, (0 : ℝ × ℝ).1 ^ 2 + (0 : ℝ × ℝ).2 ^ 2) / r),
      (0 : ℝ × ℝ).2 * √(K (s₀, (0 : ℝ × ℝ).1 ^ 2 + (0 : ℝ × ℝ).2 ^ 2) / r)) : ℝ × ℝ × ℝ) =
        (s₀, 0) := by simp
    simp only [h0] at h1 h2 h3
    exact ⟨r, hK0, κ', ψ, h1, h2.trans hκ0, hψ, h3⟩
  · rintro ⟨r, hr, κ, ψ, hκ, hκ0, hψ, he⟩
    rw [← hκ0]
    exact hasForm_of_graph (Q := fun p => p.1 ^ 2 + p.2 ^ 2) (by simp) hκ hr hψ he

end Published3.PlaneMap
