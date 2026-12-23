/-
Two tubes of normal directions about a handle.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.TubeFamily
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Two tubes of normal directions about a handle

Two tubes about a surface in a four-manifold, given by two tubes about a disc over which the surface
lies, give the same parities to the circles of a handle, as the normal directions of the disc differ
by a family of linear maps over the disc.

## Main results

* `HandleCalculus.Gompf.exists_tubeParity_eq_of_normal`: the parities in the two tubes.
-/

open Set Function Filter Topology Module Metric
open HandleCalculus.Wall (ClosedFour squash squash_zero squash_eq_zero_iff injective_squash
  isLocalDiffeomorph_squash hasFDerivAt_squash_zero)
open Manifold.SpunDomain (Plane)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

/-- The differential of a function which vanishes along the first factor. -/
theorem mfderiv_prodMk_zero {E H X V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {u : X × V → W} {x : X} {v : V}
    (hu : MDifferentiableAt (I.prod 𝓘(ℝ, V)) 𝓘(ℝ, W) u (x, v)) (h0 : ∀ᶠ y in 𝓝 x, u (y, v) = 0)
    (a : E) : mfderiv (I.prod 𝓘(ℝ, V)) 𝓘(ℝ, W) u (x, v) ((a, 0) : E × V) = 0 := by
  have h1 : HasMFDerivAt I (I.prod 𝓘(ℝ, V)) (fun y => (y, v)) x
      (ContinuousLinearMap.inl ℝ E V) := (hasMFDerivAt_id x).prodMk (hasMFDerivAt_const v x)
  have h2 := (hu.hasMFDerivAt.comp x h1).mfderiv
  have h3 : mfderiv I 𝓘(ℝ, W) (u ∘ fun y => (y, v)) x = 0 :=
    (show (u ∘ fun y => (y, v)) =ᶠ[𝓝 x] fun _ => 0 from h0).mfderiv_eq.trans mfderiv_const
  exact congrArg (fun L : E →L[ℝ] W => L a) (h2.symm.trans h3)

/-- The reflection of the plane has negative determinant. -/
theorem det_flipY_neg : LinearMap.det (flipY.toLinearEquiv : Plane →ₗ[ℝ] Plane) < 0 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, flipY_apply]

/-- A bijective linear map of the plane, up to a positive one and the reflection. -/
theorem exists_det_pos_comp {L : Plane →L[ℝ] Plane} (hL : Injective L) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ : Plane ≃ₗᵢ[ℝ] Plane, (ρ = LinearIsometryEquiv.refl ℝ Plane ∨ ρ = flipY) ∧
      ∃ P : Plane →L[ℝ] Plane, 0 < P.det ∧ ∀ w, P (L w) = δ • ρ w := by
  let e : Plane ≃L[ℝ] Plane :=
    (LinearEquiv.ofInjectiveEndo (L : Plane →ₗ[ℝ] Plane) hL).toContinuousLinearEquiv
  let P : Plane →L[ℝ] Plane := δ • (e.symm : Plane →L[ℝ] Plane)
  have hP : ∀ w, P (L w) = δ • w := fun w => congrArg (δ • ·) (e.symm_apply_apply w)
  have hP0 : P.det ≠ 0 := fun h => by
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1
      (LinearMap.bot_lt_ker_of_det_eq_zero (f := (P : Plane →ₗ[ℝ] Plane)) h).ne'
    have h1 : δ • e.symm v = 0 := hv
    exact hv0 (e.symm.map_eq_zero_iff.1 ((smul_eq_zero.1 h1).resolve_left hδ.ne'))
  rcases hP0.lt_or_gt with h | h
  · refine ⟨flipY, .inr rfl, (flipY.toContinuousLinearEquiv : Plane →L[ℝ] Plane).comp P, ?_,
      fun w => ?_⟩
    · exact (mul_pos_of_neg_of_neg det_flipY_neg h).trans_eq (LinearMap.det_comp _ _).symm
    · show flipY (P (L w)) = _
      rw [hP, map_smul]
  · exact ⟨_, .inl rfl, P, h, hP⟩

variable {M : ClosedFour} {S : Type} [TopologicalSpace S] [ChartedSpace Plane S]
  [IsManifold (𝓡 2) ∞ S]

/-- **The parities in two tubes.**  Let the handle `e` be given in the coordinates `g` of the tube
`t` about a surface, and let the normal coordinate of `g` be the function `h` of the normal
directions of the handle and of a point `x` of a disc.  Then the tubes about the two circles have
the parities of those in the tube `t`, possibly with reflected normal directions. -/
theorem exists_tubeParity_eq_of_normal {e : HandleModel → M.carrier} {t : S × Plane → M.carrier}
    {g : HandleModel → S × Plane} {x : HandleModel → Plane} {h : CellModel 2 2 → Plane} {B δ : ℝ}
    (he : ∀ p ∈ wedge, IsLocalDiffeomorphAt (((𝓡 1).prod (𝓡 1)).prod (𝓡 2)) (𝓡∂ 4) ∞ e (p, 0))
    (hp : ∀ p ∈ wedge, handleOrientation.PreservesAt M.orientation e (p, 0))
    (hi : InjOn (fun p => e (p, 0)) wedge)
    (ht : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ t)
    (hg : ∀ p ∈ wedge, IsLocalDiffeomorphAt (((𝓡 1).prod (𝓡 1)).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ∞
      g (p, 0))
    (hge : ∀ p ∈ wedge, ∀ᶠ q in 𝓝 ((p, 0) : HandleModel), t (g q) = e q)
    (hx : ∀ p ∈ wedge, ContMDiffAt (((𝓡 1).prod (𝓡 1)).prod (𝓡 2)) (𝓡 2) 1 x (p, 0))
    (hxB : ∀ p ∈ wedge, ‖x (p, 0)‖ ≤ B)
    (hh : ∀ y, ‖y‖ ≤ B → ContMDiffAt ((𝓡 2).prod (𝓡 2)) (𝓡 2) 1 h (y, 0) ∧
      (∀ᶠ z in 𝓝 y, h (z, 0) = 0) ∧ ∀ w : Plane,
        mfderiv ((𝓡 2).prod (𝓡 2)) (𝓡 2) h (y, 0) ((0, w) : Plane × Plane) = 0 → w = 0)
    (hδ : 0 < δ)
    (hgx : ∀ p ∈ wedge, ∀ᶠ q in 𝓝 ((p, 0) : HandleModel), squash δ (g q).2 = h (x q, q.2)) :
    (∀ p ∈ wedge, IsLocalDiffeomorphAt ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞ (fun p => (g (p, 0)).1) p) ∧
      ∃ ρ : Plane ≃ₗᵢ[ℝ] Plane, (ρ = LinearIsometryEquiv.refl ℝ Plane ∨ ρ = flipY) ∧
        (∀ p ∈ wedge, handleOrientation.PreservesAt M.orientation
          (fun q => t ((g (q.1, 0)).1, ρ q.2)) (p, 0)) ∧
        tubeParity (firstTube e) = tubeParity (firstTube fun q => t ((g (q.1, 0)).1, ρ q.2)) ∧
        tubeParity (secondTube e) = tubeParity (secondTube fun q => t ((g (q.1, 0)).1, ρ q.2)) := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hxB (1, 1) (Or.inl rfl))
  have hB0 : ‖(0 : Plane)‖ ≤ B := by rwa [norm_zero]
  -- the differential of the surface coordinate
  have hg0 : ∀ p ∈ wedge, ∀ᶠ p' in 𝓝 p, (g (p', 0)).2 = 0 := fun p hpw => by
    have h1 : Tendsto (fun p' : Circle × Circle => ((p', 0) : HandleModel)) (𝓝 p) (𝓝 (p, 0)) :=
      (Continuous.prodMk_left 0).continuousAt
    filter_upwards [h1.eventually (hgx p hpw), (((hx p hpw).continuousAt.tendsto.comp h1).eventually
      (hh _ (hxB p hpw)).2.1)] with p' h2 h3
    exact (squash_eq_zero_iff hδ).1 (h2.trans h3)
  let G : Circle × Circle → (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × Plane →L[ℝ]
      Plane × Plane := fun p =>
    mfderiv (((𝓡 1).prod (𝓡 1)).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) g (p, 0)
  have hG : ∀ p ∈ wedge, ∀ τ, (G p (τ, 0)).1 = 0 → τ = 0 := fun p hpw τ hτ => by
    have h1 : HasMFDerivAt (((𝓡 1).prod (𝓡 1)).prod (𝓡 2)) (𝓡 2) (fun q => (g q).2) (p, 0)
        ((ContinuousLinearMap.snd ℝ Plane Plane).comp (G p)) :=
      (hasMFDerivAt_snd _).comp ((p, 0) : HandleModel)
        ((hg p hpw).mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 := mfderiv_prodMk_zero h1.mdifferentiableAt (hg0 p hpw) τ
    rw [h1.mfderiv] at h2
    exact congrArg Prod.fst (((hg p hpw).mfderivToContinuousLinearEquiv (by simp)).map_eq_zero_iff.1
      (Prod.ext hτ h2))
  have hgd : ∀ p ∈ wedge,
      IsLocalDiffeomorphAt ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞ (fun p => (g (p, 0)).1) p := fun p hpw => by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint ?_ ?_
    · obtain ⟨Φ, hΦ, hT⟩ := id (hg p hpw)
      filter_upwards [(Continuous.prodMk_left (0 : Plane)).continuousAt
        (Φ.open_source.mem_nhds hΦ)] with p' hp'
      exact contMDiffAt_fst.comp p' (ContMDiffAt.comp p' (g := g)
        (f := fun p => ((p, 0) : HandleModel)) (IsLocalDiffeomorphAt.contMDiffAt ⟨Φ, hp', hT⟩)
          (contMDiffAt_id.prodMk contMDiffAt_const))
    · have h1 : HasMFDerivAt ((𝓡 1).prod (𝓡 1)) (𝓡 2) (fun p => (g (p, 0)).1) p
          ((ContinuousLinearMap.fst ℝ Plane Plane).comp ((G p).comp
            (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
              Plane))) :=
        (hasMFDerivAt_fst _).comp p (((hg p hpw).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
          (f := fun p => ((p, 0) : HandleModel)) ((hasMFDerivAt_id p).prodMk
            (hasMFDerivAt_const _ _)))
      let A : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] Plane :=
        ((ContinuousLinearMap.fst ℝ Plane Plane).comp ((G p).comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
            Plane))).toLinearMap
      have hA : Injective A := (injective_iff_map_eq_zero A).2 (hG p hpw)
      rw [h1.mfderiv]
      exact ⟨hA, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A) (by simp)).1 hA⟩
  -- the path of linear maps
  let L : Plane →L[ℝ] Plane := (show Plane × Plane →L[ℝ] Plane from
    mfderiv ((𝓡 2).prod (𝓡 2)) (𝓡 2) h (0, 0)).comp (ContinuousLinearMap.inr ℝ Plane Plane)
  have hL : Injective L := (injective_iff_map_eq_zero L).2 fun w hw => (hh 0 hB0).2.2 w hw
  obtain ⟨ρ, hρ, P, hP, hPL⟩ := exists_det_pos_comp hL hδ
  obtain ⟨γ, hγ, hγ0, hγ1, hγi⟩ := FurtherTheory.FloerNaturality.exists_path_of_det_pos hP
  let σ : Plane → Plane := invFun (squash δ)
  have hσ0 : ∀ v, σ (squash δ v) = v := leftInverse_invFun (injective_squash hδ)
  have hσ : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ σ 0 := by
    have h1 := Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (ψ := σ)
      (isLocalDiffeomorph_squash (E := Plane) hδ 0)
      ((Diffeomorph.refl (𝓡 2) Plane ∞).isLocalDiffeomorph 0) (.of_forall hσ0)
    rwa [squash_zero] at h1
  -- the part of second order
  let r : Plane → Plane := fun v => squash δ (ρ v) - P (h (0, v))
  have h00 : h (0, 0) = 0 := (hh 0 hB0).2.1.self_of_nhds
  have hr0 : r 0 = 0 := by simp [r, squash_zero, h00]
  have hh1 : ContMDiffAt (𝓡 2) (𝓡 2) 1 (fun v : Plane => h (0, v)) 0 :=
    (hh 0 hB0).1.comp (0 : Plane) (f := fun v : Plane => ((0, v) : CellModel 2 2))
      (contMDiffAt_const.prodMk contMDiffAt_id)
  have hr : ContMDiffAt (𝓡 2) (𝓡 2) 1 r 0 := by
    refine ContMDiffAt.sub ?_ ?_
    · refine ContMDiffAt.comp_of_eq (g := squash δ) (f := ρ) (y := 0)
        ((isLocalDiffeomorph_squash hδ 0).contMDiffAt.of_le (by simp)) ?_ (map_zero ρ)
      exact ρ.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffAt
    · exact P.contDiff.contMDiff.contMDiffAt.comp (0 : Plane) hh1
  have hh2 : HasMFDerivAt (𝓡 2) (𝓡 2) (fun v : Plane => h (0, v)) 0 L :=
    ((hh 0 hB0).1.mdifferentiableAt one_ne_zero).hasMFDerivAt.comp (0 : Plane)
      (f := fun v : Plane => ((0, v) : CellModel 2 2))
      ((hasMFDerivAt_const _ _).prodMk (hasMFDerivAt_id _))
  have hrd : HasFDerivAt r (0 : Plane →L[ℝ] Plane) 0 := by
    have h1 : HasFDerivAt (squash δ : Plane → Plane) (δ • ContinuousLinearMap.id ℝ Plane)
        (ρ 0) := by
      rw [map_zero]
      exact hasFDerivAt_squash_zero δ
    refine ((h1.comp (0 : Plane) ρ.toContinuousLinearEquiv.hasFDerivAt).sub
      (P.hasFDerivAt.comp (0 : Plane) hh2.hasFDerivAt)).congr_fderiv
        (ContinuousLinearMap.ext fun w => ?_)
    exact sub_eq_zero.2 (hPL w).symm
  -- the family
  let c : ℝ × HandleModel → Plane := fun y =>
    γ y.1 (h ((1 - y.1) • x y.2, y.2.2)) + y.1 • r y.2.2
  let K : ℝ × HandleModel → M.carrier := fun y => t ((g (y.2.1, (1 - y.1) • y.2.2)).1, σ (c y))
  have hy : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ wedge, ‖(1 - s) • x (p, 0)‖ ≤ B := fun s hs p hpw => by
    rw [norm_smul, Real.norm_of_nonneg (by linarith [hs.2])]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hs.1])).trans (hxB p hpw)
  have hc0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ wedge, c (s, (p, 0)) = 0 := fun s hs p hpw => by
    simp [c, hr0, (hh _ (hy s hs p hpw)).2.1.self_of_nhds]
  have hcs : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ wedge,
      ContMDiffAt (𝓘(ℝ, ℝ).prod (((𝓡 1).prod (𝓡 1)).prod (𝓡 2))) (𝓡 2) 1 c (s, (p, 0)) := by
    intro s hs p hpw
    have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod (((𝓡 1).prod (𝓡 1)).prod (𝓡 2))) (𝓡 2) 1
        (fun y : ℝ × HandleModel => y.2.2) (s, (p, 0)) :=
      contMDiffAt_snd.comp (s, ((p, 0) : HandleModel)) contMDiffAt_snd
    have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (((𝓡 1).prod (𝓡 1)).prod (𝓡 2))) (𝓡 2) 1
        (fun y : ℝ × HandleModel => h ((1 - y.1) • x y.2, y.2.2)) (s, (p, 0)) := by
      refine ContMDiffAt.comp (s, ((p, 0) : HandleModel)) (g := h)
        (f := fun y : ℝ × HandleModel => ((1 - y.1) • x y.2, y.2.2)) (hh _ (hy s hs p hpw)).1 ?_
      exact ((contMDiffAt_const.sub contMDiffAt_fst).smul
        ((hx p hpw).comp (s, ((p, 0) : HandleModel)) contMDiffAt_snd)).prodMk h2
    refine ContMDiffAt.add ?_ (contMDiffAt_fst.smul (ContMDiffAt.comp (s, ((p, 0) : HandleModel))
      (g := r) (f := fun y : ℝ × HandleModel => y.2.2) hr h2))
    exact ((hγ.contMDiff.of_le (by simp)).contMDiffAt.comp (s, ((p, 0) : HandleModel))
      contMDiffAt_fst).clm_apply h1
  have hcd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ wedge, ∀ v : (EuclideanSpace ℝ (Fin 1) ×
      EuclideanSpace ℝ (Fin 1)) × Plane, mfderiv (((𝓡 1).prod (𝓡 1)).prod (𝓡 2)) (𝓡 2)
        (fun q => c (s, q)) (p, 0) v = γ s (mfderiv ((𝓡 2).prod (𝓡 2)) (𝓡 2) h
          ((1 - s) • x (p, 0), 0) ((0, v.2) : Plane × Plane)) := by
    intro s hs p hpw v
    let H : Plane × Plane →L[ℝ] Plane :=
      mfderiv ((𝓡 2).prod (𝓡 2)) (𝓡 2) h ((1 - s) • x (p, 0), 0)
    have h1 : ∀ a w, H (a, w) = H (0, w) := fun a w => by
      have h2 : H (a, 0) = 0 := mfderiv_prodMk_zero
        ((hh _ (hy s hs p hpw)).1.mdifferentiableAt one_ne_zero) (hh _ (hy s hs p hpw)).2.1 a
      rw [show ((a, w) : Plane × Plane) = (a, 0) + (0, w) by simp, map_add, h2, zero_add]
    have h2 : HasMFDerivAt (((𝓡 1).prod (𝓡 1)).prod (𝓡 2)) (𝓡 2)
        (fun q : HandleModel => q.2) (p, 0) (ContinuousLinearMap.snd ℝ _ Plane) :=
      hasMFDerivAt_snd _
    have h3 := ((hh _ (hy s hs p hpw)).1.mdifferentiableAt one_ne_zero).hasMFDerivAt.comp
      ((p, 0) : HandleModel) (f := fun q : HandleModel => (((1 - s) • x q, q.2) : CellModel 2 2))
      ((((hx p hpw).mdifferentiableAt one_ne_zero).hasMFDerivAt.const_smul (1 - s)).prodMk h2)
    have h4 := (((γ s).hasMFDerivAt.comp ((p, 0) : HandleModel) h3).add
      ((hrd.hasMFDerivAt.comp ((p, 0) : HandleModel) h2).const_smul s))
    refine (congrArg (fun A : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × Plane →L[ℝ]
      Plane => A v) h4.mfderiv).trans ?_
    refine (congrArg₂ (· + ·) (congrArg (γ s) (h1 _ v.2)) (smul_zero s)).trans (add_zero _)
  have hKs : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ wedge,
      ContMDiffAt (𝓘(ℝ, ℝ).prod (((𝓡 1).prod (𝓡 1)).prod (𝓡 2))) (𝓡∂ 4) 1 K (s, (p, 0)) := by
    intro s hs p hpw
    have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (((𝓡 1).prod (𝓡 1)).prod (𝓡 2)))
        (((𝓡 1).prod (𝓡 1)).prod (𝓡 2)) 1
        (fun y : ℝ × HandleModel => ((y.2.1, (1 - y.1) • y.2.2) : HandleModel)) (s, (p, 0)) :=
      (contMDiffAt_fst.comp (s, ((p, 0) : HandleModel)) contMDiffAt_snd).prodMk
        ((contMDiffAt_const.sub contMDiffAt_fst).smul
          (contMDiffAt_snd.comp (s, ((p, 0) : HandleModel)) contMDiffAt_snd))
    have h2 := ContMDiffAt.comp_of_eq (g := g) (((hg p hpw).contMDiffAt).of_le (by simp)) h1
      (by simp)
    have h3 := ContMDiffAt.comp_of_eq (g := σ) (hσ.contMDiffAt.of_le (by simp)) (hcs s hs p hpw)
      (hc0 s hs p hpw)
    exact ContMDiffAt.comp (s, ((p, 0) : HandleModel)) (g := t)
      (((ht _).contMDiffAt).of_le (by simp))
      ((contMDiffAt_fst.comp (s, ((p, 0) : HandleModel)) h2).prodMk h3)
  have hKb : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ wedge,
      Bijective (mfderiv (((𝓡 1).prod (𝓡 1)).prod (𝓡 2)) (𝓡∂ 4) (fun q => K (s, q)) (p, 0)) := by
    intro s hs p hpw
    have h1 : HasMFDerivAt (((𝓡 1).prod (𝓡 1)).prod (𝓡 2)) (((𝓡 1).prod (𝓡 1)).prod (𝓡 2))
        (fun q : HandleModel => ((q.1, (1 - s) • q.2) : HandleModel)) (p, 0)
        ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
          Plane).prod ((1 - s) • ContinuousLinearMap.snd ℝ _ Plane)) :=
      (hasMFDerivAt_fst _).prodMk ((hasMFDerivAt_snd _).const_smul (1 - s))
    have h2 : HasMFDerivAt (((𝓡 1).prod (𝓡 1)).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) g
        (p, (1 - s) • (0 : Plane)) (G p) := by
      rw [smul_zero]
      exact ((hg p hpw).mdifferentiableAt (by simp)).hasMFDerivAt
    have h3 := (hasMFDerivAt_fst _).comp ((p, 0) : HandleModel) (h2.comp ((p, 0) : HandleModel) h1)
    have h4 : MDifferentiableAt (((𝓡 1).prod (𝓡 1)).prod (𝓡 2)) (𝓡 2) (fun q => c (s, q)) (p, 0) :=
      ((hcs s hs p hpw).comp ((p, 0) : HandleModel) (g := c) (f := fun q => (s, q))
        (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt one_ne_zero
    have h5 : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ σ (c (s, (p, 0))) := (hc0 s hs p hpw).symm ▸ hσ
    have h6 := ((ht _).mdifferentiableAt (by simp)).hasMFDerivAt.comp ((p, 0) : HandleModel)
      (h3.prodMk ((h5.mdifferentiableAt (by simp)).hasMFDerivAt.comp ((p, 0) : HandleModel)
        h4.hasMFDerivAt))
    have h7 : ∀ v : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × Plane,
        mfderiv (((𝓡 1).prod (𝓡 1)).prod (𝓡 2)) (𝓡∂ 4) (fun q => K (s, q)) (p, 0) v = 0 →
          v = 0 := by
      intro v hv
      have h8 := (congrArg (fun A : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × Plane
        →L[ℝ] EuclideanSpace ℝ (Fin 4) => A v) h6.mfderiv).symm.trans hv
      have h9 : (((G p (v.1, (1 - s) • v.2)).1, mfderiv (𝓡 2) (𝓡 2) σ (c (s, (p, 0)))
          (mfderiv (((𝓡 1).prod (𝓡 1)).prod (𝓡 2)) (𝓡 2) (fun q => c (s, q)) (p, 0) v)) :
            Plane × Plane) = 0 :=
        ((ht _).mfderivToContinuousLinearEquiv (by simp)).map_eq_zero_iff.1 h8
      have h10 : v.2 = 0 := (hh _ (hy s hs p hpw)).2.2 _ (hγi s (((hcd s hs p hpw v).symm.trans
        ((h5.mfderivToContinuousLinearEquiv (by simp)).map_eq_zero_iff.1
          (congrArg Prod.snd h9))).trans (map_zero (γ s)).symm))
      obtain ⟨τ, w⟩ := v
      obtain rfl : w = 0 := h10
      have h11 : (G p (τ, 0)).1 = 0 := by simpa using congrArg Prod.fst h9
      rw [hG p hpw τ h11]
      rfl
    let A : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × Plane →ₗ[ℝ]
        EuclideanSpace ℝ (Fin 4) := (show _ →L[ℝ] EuclideanSpace ℝ (Fin 4) from
      mfderiv (((𝓡 1).prod (𝓡 1)).prod (𝓡 2)) (𝓡∂ 4) (fun q => K (s, q)) (p, 0)).toLinearMap
    have hA : Injective A := (injective_iff_map_eq_zero A).2 h7
    exact ⟨hA, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A) (by simp)).1 hA⟩
  have hK0 : ∀ p ∈ wedge, (fun q => K (0, q)) =ᶠ[𝓝 (p, 0)] e := fun p hpw => by
    filter_upwards [hge p hpw, hgx p hpw] with q h1 h2
    simp only [K, c, hγ0, sub_zero, one_smul, zero_smul, add_zero, ContinuousLinearMap.id_apply]
    rw [← h2, hσ0]
    exact h1
  have hK1 : (fun q => K (1, q)) = fun q => t ((g (q.1, 0)).1, ρ q.2) := funext fun q => by
    simp only [K, c, r, hγ1, sub_self, one_smul, zero_smul, add_sub_cancel, hσ0]
  have he' : ∀ p ∈ wedge, IsLocalDiffeomorphAt (((𝓡 1).prod (𝓡 1)).prod (𝓡 2)) (𝓡∂ 4) ∞
      (fun q : HandleModel => t ((g (q.1, 0)).1, ρ q.2)) (p, 0) := fun p hpw =>
    IsLocalDiffeomorphAt.comp (g := t) (f := Prod.map (fun p => (g (p, 0)).1) ρ) _ _
      ((hgd p hpw).prodMap (ρ.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph 0)) (ht _)
  have he0 : ∀ p ∈ wedge, t ((g (p, 0)).1, ρ 0) = e (p, 0) := fun p hpw => by
    have h1 : ((g (p, 0)).1, ρ 0) = g (p, 0) :=
      Prod.ext rfl ((map_zero ρ).trans (hg0 p hpw).self_of_nhds.symm)
    exact (congrArg t h1).trans (hge p hpw).self_of_nhds
  refine ⟨hgd, ρ, hρ, fun p hpw => ?_, tubeParity_eq_of_handleFamily he he' hp hi
    (fun p hpw q hqw h => hi hpw hqw ?_) hKs hKb hK0 fun p _ => hK1.eventuallyEq⟩
  · rw [← hK1]
    exact preservesAt_of_family (fun s hs => hKs s hs p hpw) (fun s hs => hKb s hs p hpw)
      ((hp p hpw).congr_of_eventuallyEq (hK0 p hpw).symm) (by simp)
  · exact (he0 p hpw).symm.trans (h.trans (he0 q hqw))

end HandleCalculus.Gompf
