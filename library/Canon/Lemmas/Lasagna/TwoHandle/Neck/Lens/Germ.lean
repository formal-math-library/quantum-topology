/-
A small sphere on a cocore read in the coordinates of a born sphere.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Neck.Born.Coordinates
import Canon.Lemmas.Lasagna.TwoHandle.Neck.Lens.Resize
import Canon.Lemmas.Manifold.PlaneGermExtension

/-!
# The chart of a small sphere made standard

A sphere centred on a cocore at the middle point of an arc is shrunk and turned, by an isotopy
which keeps the cocores and leaves the body alone, until its chart is the affine one of the
coordinates of the arc.  The signs of these are those of the differential across the cocore and
along it, so no orientation of the handle is needed.

## Main results

* `Lasagna.HandleChart.IsLensSphere.exists_standardChart`: the sphere in standard coordinates.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter

noncomputable section

namespace Lasagna

namespace BornSphere

/-- Multiplication of the real part by `a` and of the imaginary part by `b`. -/
private def diagMap (a b : ℝ) : ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => ⟨a * z.re, b * z.im⟩
      map_add' := fun z w => Complex.ext (by simp [mul_add]) (by simp [mul_add])
      map_smul' := fun t z => Complex.ext (by simp [mul_left_comm]) (by simp [mul_left_comm]) }

private theorem det_diagMap (a b : ℝ) : (diagMap a b).det = a * b := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, diagMap, Complex.basisOneI]

private theorem det_comp (A B : ℂ →L[ℝ] ℂ) : (A.comp B).det = A.det * B.det := by
  simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]

/-- Signs which make both blocks positive. -/
private theorem exists_signs {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ e e' : ℝ, e ^ 2 = 1 ∧ e' ^ 2 = 1 ∧ 0 < e * a ∧ 0 < e * e' * b := by
  rcases ha.lt_or_gt with ha | ha <;> rcases hb.lt_or_gt with hb | hb
  · exact ⟨-1, 1, by norm_num, by norm_num, by linarith, by linarith⟩
  · exact ⟨-1, -1, by norm_num, by norm_num, by linarith, by linarith⟩
  · exact ⟨1, -1, by norm_num, by norm_num, by linarith, by linarith⟩
  · exact ⟨1, 1, by norm_num, by norm_num, by linarith, by linarith⟩

end BornSphere

open BornSphere FoldModel

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}
  {ι : Type} [Finite ι] {Ls : ι → SphereLink}

namespace HandleChart

variable {H : HandleChart o g η T} {i : Fin m} {q : Space → W} {c : Space} {ρ R : ℝ}
  {F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun j : Option ι => j.elim roundUnknot Ls}
  {F₀ : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls}
  {k : (Fin m → ℕ) × (Fin m → ℕ)} {δ η' : ℝ}

/-- **A small sphere in standard coordinates.** -/
theorem IsLensSphere.exists_standardChart (h : H.IsLensSphere i q c ρ R F)
    (hF : H.IsTransverse (fun j => (F.ball j).image) F.surface.frames)
    (hb : IsBody q c R F₀ F) (hbox : IsArcBox k i δ η') {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hmid : ((0 : ℂ), ((1 / 2 : ℝ) : ℂ)) ∈ U) (hUsub : U ⊆ ball 0 2 ×ˢ arcBox δ η')
    (hqc : q c = H i (bornTube k i ((0 : ℂ), ((1 / 2 : ℝ) : ℂ)))) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    ∃ (e e' ρ' R' : ℝ)
      (F' : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W)
        fun j : Option ι => j.elim roundUnknot Ls),
      e ^ 2 = 1 ∧ e' ^ 2 = 1 ∧ ρ' < ρ₀ ∧ bornAffine e e' c '' ball c R' ⊆ U ∧
      H.IsLensSphere i (H i ∘ bornTube k i ∘ bornAffine e e' c) c ρ' R' F' ∧
      IsBody (H i ∘ bornTube k i ∘ bornAffine e e' c) c R' F₀ F' ∧ H.TransverseIsotopic F F' := by
  set p₀ : ℂ × ℂ := ((0 : ℂ), ((1 / 2 : ℝ) : ℂ)) with hp₀
  set dom : Set (ℂ × ℂ) := ball 0 2 ×ˢ arcBox δ η'
  have hdom : IsOpen dom := isOpen_ball.prod (isOpen_arcBox _ _)
  have hR0 : 0 < R := by linarith [h.pos, h.two_mul_lt]
  -- the chart of the arc
  set φ : ℂ × ℂ → W := H i ∘ bornTube k i with hφ
  have hmaps : MapsTo (bornTube k i) dom handleDomain := fun y hy =>
    ⟨hy.1, mem_ball_zero_iff.2 (hbox.norm_lt hy.2)⟩
  have hTd : ∀ y ∈ dom, Bijective (fderiv ℝ (bornTube k i) y) := fun y hy => by
    have hd : HasFDerivAt (bornTube k i) ((ContinuousLinearMap.fst ℝ ℂ ℂ).prod
        ((fderiv ℝ (arcTube k i) y.2).comp (ContinuousLinearMap.snd ℝ ℂ ℂ))) y :=
      hasFDerivAt_fst.prodMk
        (((contDiff_arcTube k i).differentiable (by simp) y.2).hasFDerivAt.comp y hasFDerivAt_snd)
    rw [hd.fderiv]
    exact Function.Bijective.prodMap bijective_id (hbox.bijective_fderiv hy.2)
  have hφd : ∀ y ∈ dom, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ φ y := fun y hy => by
    refine IsLocalDiffeomorphAt.comp (hg := H.isLocalDiffeomorphAt' i _ (hmaps hy))
      (hf := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint
        (Eventually.of_forall fun z => (contDiff_bornTube k i).contMDiff.contMDiffAt)
        (by rw [mfderiv_eq_fderiv]; exact hTd y hy))
  have hφinj : InjOn φ dom := fun y hy z hz e => by
    obtain ⟨-, e'⟩ := H.injective' i i _ (hmaps hy) _ (hmaps hz) e
    exact Prod.ext (congrArg Prod.fst e' :) (hbox.injOn hy.2 hz.2 (congrArg Prod.snd e'))
  have hφcoc : ∀ y ∈ dom, ∀ l, (∃ z : ℂ, ‖z‖ < 1 ∧ φ y = H l (0, z)) ↔ l = i ∧ y.1 = 0 := by
    intro y hy l
    refine ⟨fun ⟨z, hz, e⟩ => ?_, fun ⟨hl, hy0⟩ => ?_⟩
    · obtain ⟨rfl, e'⟩ := H.injective' i l _ (hmaps hy) (0, z)
        ⟨by simp, mem_ball_zero_iff.2 hz⟩ e
      exact ⟨rfl, congrArg Prod.fst e'⟩
    · subst hl
      exact ⟨arcTube k l y.2, hbox.norm_lt hy.2, by rw [← hy0]; rfl⟩
  -- the chart of the sphere read in these coordinates
  have hqo := h.isOpen_image
  set U₀ : Set (ℂ × ℂ) := U ∩ φ ⁻¹' (q '' ball c R) with hU₀
  have hφc : ContinuousOn φ dom := fun y hy =>
    (hφd y hy).contMDiffAt.continuousAt.continuousWithinAt
  have hU₀o : IsOpen U₀ := (hφc.mono hUsub).isOpen_inter_preimage hU hqo
  have hU₀d : U₀ ⊆ dom := inter_subset_left.trans hUsub
  have hcm : c ∈ ball c R := mem_ball_self hR0
  have hp₀U : p₀ ∈ U₀ := ⟨hmid, ⟨c, hcm, hqc⟩⟩
  set inv := invFunOn q (ball c R) with hinvdef
  set Ψ : ℂ × ℂ → Space := fun v => inv (φ (p₀ + v)) with hΨ
  set V : Set (ℂ × ℂ) := (p₀ + ·) ⁻¹' U₀
  have hVo : IsOpen V := hU₀o.preimage (continuous_const_add p₀)
  have h0V : (0 : ℂ × ℂ) ∈ V := by simpa [V] using hp₀U
  have hΨq : ∀ v ∈ V, Ψ v ∈ ball c R ∧ q (Ψ v) = φ (p₀ + v) := fun v hv =>
    ⟨invFunOn_mem hv.2, invFunOn_eq hv.2⟩
  have hΨld : ∀ v ∈ V, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡 4) ∞ (fun y => inv (φ y)) (p₀ + v) :=
    fun v hv => IsLocalDiffeomorphAt.comp
      (hg := (hΨq v hv).2 ▸ Manifold.isLocalDiffeomorphAt_invFunOn isOpen_ball h.injOn (hΨq v hv).1
        (h.isLocalDiffeomorphAt (hΨq v hv).1))
      (hf := hφd _ (hU₀d hv))
  have hΨs : ContDiffOn ℝ ∞ Ψ V := fun v hv =>
    ((contMDiffAt_iff_contDiffAt.1 (hΨld v hv).contMDiffAt).comp v
      (contDiffAt_const.add contDiffAt_id)).contDiffWithinAt
  have hΨ0 : Ψ 0 = c := by
    simp only [Ψ, add_zero, inv]
    rw [show φ p₀ = q c from hqc.symm]
    exact h.injOn.leftInvOn_invFunOn hcm
  have hplane : ∀ v ∈ V, v.1 = 0 → Ψ v 0 = c 0 ∧ Ψ v 1 = c 1 := fun v hv hv0 => by
    obtain ⟨hm, e⟩ := hΨq v hv
    exact ((h.cocore_iff _ hm i).1 (e ▸ (hφcoc _ (hU₀d hv) i).2 ⟨rfl, by simp [p₀, hv0]⟩)).2
  -- the blocks of the differential
  let G : ℝ → ℝ → ℂ × ℂ → ℂ × ℂ := fun e e' v => bornAffine e e' c (Ψ v) - p₀
  have hGs : ∀ e e', ContDiffOn ℝ ∞ (G e e') V := fun e e' =>
    (contDiff_bornAffine.comp_contDiffOn hΨs).sub contDiffOn_const
  have hG0 : ∀ e e', G e e' 0 = 0 := fun e e' => by simp [G, hΨ0, bornAffine_self, p₀]
  have hGplane : ∀ e e', ∀ v ∈ V, v.1 = 0 → (G e e' v).1 = 0 := fun e e' v hv hv0 => by
    obtain ⟨h0, h1⟩ := hplane v hv hv0
    simp [G, bornAffine, p₀, h0, h1, Complex.ext_iff]
  set DΨ := fderiv ℝ Ψ 0
  have hΨd : HasFDerivAt Ψ DΨ 0 :=
    ((hΨs.contDiffAt (hVo.mem_nhds h0V)).differentiableAt (by simp)).hasFDerivAt
  have hGd : ∀ e e' v, fderiv ℝ (G e e') 0 v =
      (⟨e * DΨ v 0, DΨ v 1⟩, ⟨e * DΨ v 2, e' * DΨ v 3⟩) := fun e e' v => by
    have hd := ((contDiff_bornAffine (e := e) (e' := e') (c := c)).differentiable (by simp)
      (Ψ 0)).hasFDerivAt.comp (0 : ℂ × ℂ) hΨd
    rw [show G e e' = fun v => bornAffine e e' c (Ψ v) - p₀ from rfl, fderiv_sub_const]
    exact (congrArg (fun D : ℂ × ℂ →L[ℝ] ℂ × ℂ => D v) hd.fderiv).trans
      (fderiv_bornAffine_apply _)
  set D := fderiv ℝ (G 1 1) 0 with hDdef
  have hDΨb : Bijective DΨ := by
    have h1 := hΨld 0 h0V
    have h2 : Bijective (fderiv ℝ (fun y => inv (φ y)) (p₀ + 0)) := by
      have := (h1.mfderivToContinuousLinearEquiv (by simp)).bijective
      rwa [← ContinuousLinearEquiv.coe_coe,
        IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe, mfderiv_eq_fderiv] at this
    have h3 : DΨ = fderiv ℝ (fun y => inv (φ y)) (p₀ + 0) :=
      fderiv_comp_add_left (f := fun y => inv (φ y)) p₀
    rw [h3]
    exact h2
  have hDinj : Injective D := (injective_iff_map_eq_zero _).2 fun v hv => by
    rw [hDdef, hGd] at hv
    simp [Complex.ext_iff] at hv
    exact (injective_iff_map_eq_zero _).1 hDΨb.1 v
      (by ext j; fin_cases j <;> simp [hv.1.1, hv.1.2, hv.2.1, hv.2.2])
  have hDv : ∀ z : ℂ, (D (0, z)).1 = 0 := fun z => by
    have hl : HasDerivAt (fun s : ℝ => ((0 : ℂ), s • z)) ((0 : ℂ), z) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℂ)).prodMk
        (((hasDerivAt_id (0 : ℝ)).smul_const z).congr_deriv (one_smul ℝ z))
    have hd : HasFDerivAt (G 1 1) D 0 :=
      (((hGs 1 1).contDiffAt (hVo.mem_nhds h0V)).differentiableAt (by simp)).hasFDerivAt
    have h1 := hasFDerivAt_fst.comp_hasDerivAt (𝕜 := ℝ) (0 : ℝ)
      (hd.comp_hasDerivAt_of_eq (0 : ℝ) hl (Prod.ext (by simp) (by simp)))
    refine h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq ?_)
    filter_upwards [hl.continuousAt.preimage_mem_nhds
      (show V ∈ 𝓝 ((0 : ℂ), (0 : ℝ) • z) by rw [zero_smul]; exact hVo.mem_nhds h0V)] with s hs
      using hGplane 1 1 _ hs rfl
  have hDbij : Bijective D :=
    ⟨hDinj, LinearMap.surjective_of_injective (f := D.toLinearMap) hDinj⟩
  set A := (ContinuousLinearMap.fst ℝ ℂ ℂ).comp (D.comp (ContinuousLinearMap.inl ℝ ℂ ℂ))
  set B := (ContinuousLinearMap.snd ℝ ℂ ℂ).comp (D.comp (ContinuousLinearMap.inr ℝ ℂ ℂ))
  have hA : A.det ≠ 0 := by
    have hs : Surjective A := fun w => by
      obtain ⟨y, hy⟩ := hDbij.2 (w, 0)
      refine ⟨y.1, ?_⟩
      have e : D y = D (y.1, 0) + D (0, y.2) := by rw [← map_add]; simp
      show (D (y.1, 0)).1 = w
      have := congrArg Prod.fst (e.symm.trans hy)
      simpa [hDv] using this
    exact fun h0 => LinearMap.det_eq_zero_iff_ker_ne_bot.1 h0
      (LinearMap.ker_eq_bot.2 (LinearMap.injective_iff_surjective.2 hs))
  have hB : B.det ≠ 0 := by
    have hi : Injective B := fun z z' hzz => by
      have : D (0, z) = D (0, z') := Prod.ext (by rw [hDv, hDv]) hzz
      exact congrArg Prod.snd (hDinj this)
    exact fun h0 => LinearMap.det_eq_zero_iff_ker_ne_bot.1 h0 (LinearMap.ker_eq_bot.2 hi)
  obtain ⟨e, e', he, he', hea, heb⟩ := exists_signs hA hB
  have he0 : e ≠ 0 := fun e0 => by simp [e0] at he
  have he'0 : e' ≠ 0 := fun e0 => by simp [e0] at he'
  have hblocks : (ContinuousLinearMap.fst ℝ ℂ ℂ).comp
      ((fderiv ℝ (G e e') 0).comp (ContinuousLinearMap.inl ℝ ℂ ℂ)) = (diagMap e 1).comp A ∧
      (ContinuousLinearMap.snd ℝ ℂ ℂ).comp
      ((fderiv ℝ (G e e') 0).comp (ContinuousLinearMap.inr ℝ ℂ ℂ)) = (diagMap e e').comp B :=
    ⟨ContinuousLinearMap.ext fun z => Complex.ext (by simp [A, hDdef, hGd, diagMap])
      (by simp [A, hDdef, hGd, diagMap]),
     ContinuousLinearMap.ext fun z => Complex.ext (by simp [B, hDdef, hGd, diagMap])
      (by simp [B, hDdef, hGd, diagMap])⟩
  obtain ⟨Θ, hΘ, hkeep, hΘG⟩ := Manifold.exists_supportedFamily_planeGerm hVo h0V hVo h0V
    (hGs e e') (hG0 e e') (hGplane e e')
    (by rw [hblocks.1, det_comp, det_diagMap, mul_one]; exact hea)
    (by rw [hblocks.2, det_comp, det_diagMap]; exact heb)
  -- the isotopy
  set dom₀ : Set (ℂ × ℂ) := (p₀ + ·) ⁻¹' dom
  set φ₀ : ℂ × ℂ → W := fun v => φ (p₀ + v)
  have hdom₀ : IsOpen dom₀ := hdom.preimage (continuous_const_add p₀)
  have hVd : V ⊆ dom₀ := fun v hv => hU₀d hv
  have hφ₀d : ∀ v ∈ dom₀, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ φ₀ v := fun v hv =>
    IsLocalDiffeomorphAt.comp (hg := hφd _ hv)
      (hf := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint
        (Eventually.of_forall fun _ => (contDiff_const.add contDiff_id).contMDiff.contMDiffAt)
        (by
          rw [mfderiv_eq_fderiv, ((hasFDerivAt_id v).const_add p₀).fderiv]
          exact bijective_id))
  have hφ₀inj : InjOn φ₀ dom₀ := fun v hv w hw e => add_left_cancel (hφinj hv hw e)
  obtain ⟨ψ, hψ, hψ0, hψb, ⟨C, hC, hCV, -, hout⟩, happ, -⟩ :=
    exists_isotopy_implant hdom₀ hφ₀d hφ₀inj hVd hΘ
  have hfix : ∀ u, ∀ x, x ∉ q '' ball c R → ψ u =ᶠ[𝓝 x] _root_.id := fun u x hx => by
    have hcl : IsClosed (φ₀ '' C) := (hC.image_of_continuousOn fun z hz =>
      (hφ₀d z (hVd (hCV hz))).contMDiffAt.continuousAt.continuousWithinAt).isClosed
    filter_upwards [hcl.isOpen_compl.mem_nhds fun ⟨v, hv, e⟩ => hx (e ▸ (hCV hv).2)] with y hy
    exact hout u y hy
  have hk : ∀ u, H.KeepsCocores (ψ u) := fun u => by
    refine H.keepsCocores_of_chart (q := φ₀) (U := dom₀) (θ := Θ u) ?_ (happ u) fun v hv l => ?_
    · exact fun x hx => hout u x fun ⟨v, hv, e⟩ => hx ⟨v, hVd (hCV hv), e⟩
    · show (∃ z : ℂ, ‖z‖ < 1 ∧ φ (p₀ + Θ u v) = H l (0, z)) ↔
        ∃ z : ℂ, ‖z‖ < 1 ∧ φ (p₀ + v) = H l (0, z)
      rw [hφcoc _ ((hΘ.mono hVd).mapsTo u hv), hφcoc _ hv]
      simp [p₀, hkeep u v]
  -- near the centre it makes the chart standard
  have haff : ∀ v ∈ V, G e e' v = Θ 1 v → ψ 1 (q (Ψ v)) = φ (bornAffine e e' c (Ψ v)) :=
    fun v hv ev => by
      rw [(hΨq v hv).2, show φ (p₀ + v) = φ₀ v from rfl, happ 1 v (hVd hv)]
      show φ (p₀ + Θ 1 v) = _
      rw [← ev]
      simp [G]
  obtain ⟨N, hN, hNo, h0N⟩ :=
    _root_.eventually_nhds_iff.1 ((hΘG.and (hVo.mem_nhds h0V : ∀ᶠ v in 𝓝 0, v ∈ V)))
  set P : Set W := φ₀ '' N
  have hNd : N ⊆ dom₀ := fun v hv => hVd (hN v hv).2
  have hP : IsOpen P :=
    Manifold.isOpen_image_of_isLocalDiffeomorphAt hNo fun v hv => hφ₀d v (hNd hv)
  have hnear : ∀ᶠ x in 𝓝 c, x ∈ ball c R ∧ q x ∈ P ∧ bornAffine e e' c x ∈ U := by
    have h1 : ∀ᶠ x in 𝓝 c, x ∈ ball c R := isOpen_ball.mem_nhds hcm
    have h2 : ∀ᶠ x in 𝓝 c, q x ∈ P :=
      (h.isLocalDiffeomorphAt hcm).contMDiffAt.continuousAt.preimage_mem_nhds
        (hP.mem_nhds ⟨0, h0N, (congrArg φ (add_zero p₀)).trans hqc.symm⟩)
    exact h1.and (h2.and ((contDiff_bornAffine.continuous.tendsto c).eventually
      (hU.mem_nhds (by rw [bornAffine_self]; exact hmid))))
  obtain ⟨R₁, hR₁, hball⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  set R' := min R₁ R
  have hR'R : R' ≤ R := min_le_right _ _
  have hR'0 : 0 < R' := lt_min hR₁ hR0
  set ρ' := min (ρ₀ / 2) (R' / 4)
  have hρ' : 0 < ρ' := lt_min (by linarith) (by linarith)
  have h2ρ : 2 * ρ' < R' := by linarith [min_le_right (ρ₀ / 2) (R' / 4)]
  obtain ⟨F₁, h₁, hb₁, hi₁, hiso₁⟩ := h.exists_resized hF hb hρ' (h2ρ.trans_le hR'R)
    (O := ball c R') isOpen_ball fun x hx _ _ => mem_ball_iff_norm.2 (hx.trans_lt (by linarith))
  have h₁' : H.IsLensSphere i q c ρ' R' F₁ :=
    h₁.mono hR'R h2ρ (hi₁.trans (image_mono inter_subset_left))
  have hb₁' : IsBody q c R' F₀ F₁ := hb₁.mono h₁.toIsDottedSphere hR'R h2ρ
  have hF₀ : F₀.IsIsotopyTo ψ F₀ :=
    F₀.isIsotopyTo_self hψ hψ0 hψb fun x hx => hfix 1 x fun ⟨y, hy, e⟩ => by
      subst e
      rcases hx with hx | ⟨j, hx⟩
      · exact (hb.notMem h.toIsDottedSphere hy).1 hx
      · exact (hb.notMem h.toIsDottedSphere hy).2 j hx
  obtain ⟨F', h', hb', hiso', -⟩ :=
    h₁'.exists_pushed hiso₁.isTransverse.2 hb₁' hψ hψ0 hψb hk hF₀
  have heq : EqOn (φ ∘ bornAffine e e' c) (ψ 1 ∘ q) (ball c R') := fun x hx => by
    obtain ⟨hxR, ⟨v, hv, ev⟩, -⟩ := hball x (ball_subset_ball (min_le_left _ _) hx)
    obtain ⟨hG', hvV⟩ := hN v hv
    obtain ⟨hm, eq'⟩ := hΨq v hvV
    have hx' : Ψ v = x := h.injOn hm hxR (eq'.trans ev)
    have := haff v hvV hG'.symm
    rw [hx'] at this
    exact this.symm
  refine ⟨e, e', ρ', R', F', he, he', (min_le_left _ _).trans_lt (by linarith), ?_,
    h'.congr heq, ⟨hb'.eqOn_ball, ?_, ?_, ?_⟩, hiso₁.trans hiso'⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (hball x (ball_subset_ball (min_le_left _ _) hx)).2.2
  · rw [show (H i ∘ bornTube k i ∘ bornAffine e e' c) '' ball c R' = _ from heq.image_eq]
    exact hb'.carrier_eq
  · rw [show (H i ∘ bornTube k i ∘ bornAffine e e' c) '' ball c R' = _ from heq.image_eq]
    exact hb'.frames_eq
  · rw [show (H i ∘ bornTube k i ∘ bornAffine e e' c) '' ball c R' = _ from heq.image_eq]
    exact hb'.normal_eq

end HandleChart

end Lasagna

end
