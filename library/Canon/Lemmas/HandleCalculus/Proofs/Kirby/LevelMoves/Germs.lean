/-
Tubes read in space with equal framing numbers.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.LevelMoves.Family
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeUnique

/-!
# Tubes over one link in space

Tubes of a three-manifold whose framed cores are read in a chart as one link of space with two
fields are joined, up to conjugation of their discs, as soon as the fields have equal framing
numbers in space.

## Main results

* `HandleCalculus.exists_isGermJoined_of_framingNumber_eq`
-/

noncomputable section

open Set Filter Function Real
open scoped Manifold ContDiff Topology
open Canon.Link (frameDet frameMap frameTube)
open Canon (IsFraming SpatialFramedLink normalVector)

namespace HandleCalculus

open Cerf

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The determinant is homogeneous in its last vector. -/
private theorem frameDet_smul (a b c : E3) (x : ℝ) :
    frameDet a b (x • c) = x * frameDet a b c := by
  simpa using Canon.Link.frameDet_add_smul a b c c x 0

/-- Positive multiples of framings are framings. -/
private theorem isFraming_smul {γ v : ℝ → E3} (h : IsFraming γ v) {c : ℝ} (hc : 0 < c) :
    IsFraming γ fun t => c • v t :=
  ⟨h.smooth.const_smul c, fun t => congrArg (c • ·) (h.periodic t), fun t a e =>
    h.ne_smul_deriv t (c⁻¹ * a) (by rw [mul_smul, ← e, inv_smul_smul₀ hc.ne'])⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  {χ : E3 → Y} {U : Set E3} {L : Canon.Link} {τ₀ : Fin 0 → ℝ × ℂ → Y}

/-- The derivative of a tube in space on its core. -/
private theorem fderiv_core {τ : ℝ × ℂ → E3} (hτ : ContDiff ℝ ∞ τ) {γ : ℝ → E3}
    (hc : ∀ t, τ (t, 0) = γ t) (t : ℝ) :
    fderiv ℝ τ (t, 0) =
      frameMap (deriv γ t) (fderiv ℝ τ (t, 0) (0, 1)) (fderiv ℝ τ (t, 0) (0, Complex.I)) := by
  have h : HasDerivAt γ (fderiv ℝ τ (t, 0) (1, 0)) t :=
    ((hτ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℂ)))).congr_of_eventuallyEq
      (.of_forall fun s => (hc s).symm)
  rw [h.deriv]
  exact Canon.Link.eq_frameMap _

/-- The velocity of a loop of period one is periodic. -/
private theorem periodic_deriv (i : Fin L.numComponents) : Periodic (deriv (L.curve i)) 1 :=
  fun t => by rw [← deriv_comp_add_const, funext (L.periodic i)]

/-- The normal vector of two smooth fields is smooth. -/
private theorem contDiff_normalVector {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {a b : P → E3} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ fun q => normalVector (a q) (b q) := by
  have hT := contDiff_euclidean.1 ha
  have hv := contDiff_euclidean.1 hb
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j <;> simp [normalVector, cross_apply]
  · exact ((hT 1).mul (hv 2)).sub ((hT 2).mul (hv 1))
  · exact ((hT 2).mul (hv 0)).sub ((hT 0).mul (hv 2))
  · exact ((hT 0).mul (hv 1)).sub ((hT 1).mul (hv 0))

/-- A family of affine maps over the link joins its ends. -/
private theorem isGermJoined_frame_family (hU : IsOpen U)
    (hχ : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ χ x) (hinj : InjOn χ U)
    (hLU : ∀ i t, L.curve i t ∈ U) {V W : ℝ → Fin L.numComponents → ℝ → E3}
    (hV : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => V q.1 i q.2)
    (hW : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => W q.1 i q.2)
    (hVp : ∀ u i, Periodic (V u i) 1) (hWp : ∀ u i, Periodic (W u i) 1)
    (hdet : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t,
      frameDet (deriv (L.curve i) t) (V u i t) (W u i t) ≠ 0) :
    IsGermJoined τ₀ (pushTube χ fun i => frameTube (L.curve i) (V 0 i) (W 0 i))
      (pushTube χ fun i => frameTube (L.curve i) (V 1 i) (W 1 i)) := by
  refine isGermJoined_pushTube_of_family hU hχ hinj
    (Γ := fun u i => frameTube (L.curve i) (V u i) (W u i)) (fun i => ?_)
    (fun u i t w => by simp [frameTube, L.periodic i t, hVp u i t, hWp u i t])
    (fun u _ i t => by simpa [frameTube] using hLU i t) (fun u hu i t => ?_)
    fun u _ i l s t e => L.eq_imp i l s t (by simpa [frameTube] using e)
  · have h := contDiff_snd.comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℂ) (n := ∞))
    have ht : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => (q.1, q.2.1) := by fun_prop
    exact (((L.smooth i).comp (contDiff_snd.comp ht)).add
      ((Complex.reCLM.contDiff.comp h).smul ((hV i).comp ht))).add
      ((Complex.imCLM.contDiff.comp h).smul ((hW i).comp ht))
  · have hVu : ContDiff ℝ ∞ (V u i) := (hV i).comp (contDiff_prodMk_right u)
    have hWu : ContDiff ℝ ∞ (W u i) := (hW i).comp (contDiff_prodMk_right u)
    rw [(Canon.Link.hasFDerivAt_frameTube (L.smooth i) hVu hWu t).fderiv]
    exact (Canon.Link.injective_frameMap_iff _ _ _).2 (hdet u hu i t)

/-- A tube in space is joined to the affine map with its first field and a normal second field. -/
private theorem isGermJoined_normal (hU : IsOpen U)
    (hχ : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ χ x) (hinj : InjOn χ U)
    (hLU : ∀ i t, L.curve i t ∈ U) {τ : Fin L.numComponents → ℝ × ℂ → E3}
    (hτ : ∀ i, ContDiff ℝ ∞ (τ i)) (hper : ∀ i t w, τ i (t + 1, w) = τ i (t, w))
    (hcore : ∀ i t, τ i (t, 0) = L.curve i t)
    (hd : ∀ i t, Injective (fderiv ℝ (τ i) (t, 0))) :
    IsGermJoined τ₀ (pushTube χ τ) (pushTube χ fun i => frameTube (L.curve i)
      (fun t => fderiv ℝ (τ i) (t, 0) (0, 1))
      fun t => frameDet (deriv (L.curve i) t) (fderiv ℝ (τ i) (t, 0) (0, 1))
          (fderiv ℝ (τ i) (t, 0) (0, Complex.I)) •
        normalVector (deriv (L.curve i) t) (fderiv ℝ (τ i) (t, 0) (0, 1))) := by
  set X : ℂ → Fin L.numComponents → ℝ → E3 := fun z i t => fderiv ℝ (τ i) (t, 0) (0, z)
  set d : Fin L.numComponents → ℝ → ℝ := fun i t =>
    frameDet (deriv (L.curve i) t) (X 1 i t) (X Complex.I i t)
  set n : Fin L.numComponents → ℝ → E3 := fun i t => normalVector (deriv (L.curve i) t) (X 1 i t)
  have hX : ∀ z i, ContDiff ℝ ∞ (X z i) := fun z i =>
    (((hτ i).fderiv_right (by simp)).comp (contDiff_id.prodMk contDiff_const)).clm_apply
      contDiff_const
  have hXp : ∀ z i t, X z i (t + 1) = X z i t := fun z i t => by
    simp only [X, Canon.Link.fderiv_periodic_fst (hper i)]
  have hγ : ∀ i, ContDiff ℝ ∞ (deriv (L.curve i)) := fun i =>
    (contDiff_infty_iff_deriv.1 (L.smooth i)).2
  have hds : ∀ i, ContDiff ℝ ∞ (d i) := fun i => by
    have h1 := contDiff_euclidean.1 (hγ i)
    have h2 := contDiff_euclidean.1 (hX 1 i)
    have h3 := contDiff_euclidean.1 (hX Complex.I i)
    simp only [d, frameDet, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val]
    fun_prop
  have hne : ∀ i t, d i t ≠ 0 := fun i t => (Canon.Link.injective_frameMap_iff _ _ _).1
    (fderiv_core (hτ i) (hcore i) t ▸ hd i t)
  have hpos : ∀ i t, 0 < frameDet (deriv (L.curve i) t) (X 1 i t) (n i t) := fun i t => by
    refine Canon.Link.frameDet_normalVector_pos (L.deriv_ne_zero i t) fun c e => ?_
    have h := hd i t (a₁ := (c, (0 : ℂ))) (a₂ := (0, 1)) (by
      rw [fderiv_core (hτ i) (hcore i) t]
      simpa [Canon.Link.frameMap_apply] using e.symm)
    simp at h
  have hW : ∀ i, ContDiff ℝ ∞ fun t => d i t • n i t := fun i =>
    (hds i).smul (contDiff_normalVector (hγ i) (hX 1 i))
  have hft := fun i => Canon.Link.contDiff_frameTube (L.smooth i) (hX 1 i) (hW i)
  have h := isGermJoined_pushTube_of_family hU hχ hinj (τ₀ := τ₀)
    (Γ := fun u i p => (1 - u) • τ i p +
      u • frameTube (L.curve i) (X 1 i) (fun t => d i t • n i t) p)
    (fun i => ((contDiff_const.sub contDiff_fst).smul ((hτ i).comp contDiff_snd)).add
      (contDiff_fst.smul ((hft i).comp contDiff_snd)))
    (fun u i t w => by
      simp [frameTube, hper, L.periodic i t, hXp, d, n, periodic_deriv i t])
    (fun u _ i t => by simpa [frameTube, hcore, ← add_smul] using hLU i t)
    (fun u hu i t => ?_)
    fun u _ i l s t e => L.eq_imp i l s t (by simpa [frameTube, hcore, ← add_smul] using e)
  · simpa [X, d, n] using h
  · have hD : HasFDerivAt (fun p => (1 - u) • τ i p +
        u • frameTube (L.curve i) (X 1 i) (fun t => d i t • n i t) p)
        (frameMap (deriv (L.curve i) t) (X 1 i t)
          ((1 - u) • X Complex.I i t + u • d i t • n i t)) (t, 0) := by
      refine ((((hτ i).differentiable (by simp) _).hasFDerivAt.const_smul (1 - u)).add
        ((Canon.Link.hasFDerivAt_frameTube (L.smooth i) (hX 1 i) (hW i) t).const_smul
          u)).congr_fderiv ?_
      rw [fderiv_core (hτ i) (hcore i) t]
      refine ContinuousLinearMap.ext fun p => ?_
      simp only [add_apply, smul_apply, Canon.Link.frameMap_apply]
      module
    rw [hD.fderiv]
    refine (Canon.Link.injective_frameMap_iff _ _ _).2 ?_
    rw [Canon.Link.frameDet_add_smul, frameDet_smul]
    have : d i t * ((1 - u) + u * frameDet (deriv (L.curve i) t) (X 1 i t) (n i t)) ≠ 0 := by
      refine mul_ne_zero (hne i t) (ne_of_gt ?_)
      rcases hu.1.eq_or_lt with rfl | h0
      · simp
      · have := mul_pos h0 (hpos i t)
        linarith [hu.2]
    intro e
    exact this (by linear_combination e)

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] in
/-- The field read in space of shrunk tubes. -/
private theorem fderiv_pushTube (hχ : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ χ x)
    {m : ℕ} {S : Fin m → ℝ × ℂ → Y} (hS : IsTubes S) {τ : Fin m → ℝ × ℂ → E3}
    (hτ : ∀ i, ContDiff ℝ ∞ (τ i)) {δ : ℝ} (he : pushTube χ τ = shrink δ S) {i : Fin m}
    {t : ℝ} {x v : E3} (hx : x ∈ U) (hc : τ i (t, 0) = x)
    (hv : (mfderiv (𝓡 3) (𝓡 3) χ x v : E3) =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (S i) (2 * π * t, 0) ((0 : ℝ), (1 : ℂ))) :
    fderiv ℝ (τ i) (t, 0) (0, 1) = δ • v := by
  subst hc
  set A : ℝ × ℂ →L[ℝ] ℝ × ℂ := ((2 * π) • ContinuousLinearMap.fst ℝ ℝ ℂ).prod
    (δ • ContinuousLinearMap.snd ℝ ℝ ℂ)
  have hev : (χ ∘ τ i) =ᶠ[𝓝 (t, (0 : ℂ))] (S i ∘ A) := by
    have hball : ∀ᶠ p in 𝓝 (t, (0 : ℂ)), ‖p.2‖ ≤ 1 :=
      continuous_snd.norm.continuousAt.eventually (Iic_mem_nhds (by simp))
    filter_upwards [hball] with p hp
    have h := congrFun (congrFun he i) (2 * π * p.1, p.2)
    simp only [pushTube, mul_div_cancel_left₀ _ two_pi_pos.ne'] at h
    show χ (τ i p) = S i (A p)
    rw [show τ i p = τ i (p.1, p.2) from rfl, h, shrink_apply_of_norm_le _ _ _ _ hp]
    rfl
  have hA0 : A (t, 0) = (2 * π * t, 0) := by simp [A]
  have hl : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (χ ∘ τ i) (t, 0)
      ((mfderiv (𝓡 3) (𝓡 3) χ (τ i (t, 0))).comp (fderiv ℝ (τ i) (t, 0))) := by
    refine ((hχ _ hx).mdifferentiableAt (by simp)).hasMFDerivAt.comp (t, 0) ?_
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact ((hτ i).differentiable (by simp) _).hasFDerivAt.hasMFDerivAt
  have hr : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (S i ∘ A) (t, 0)
      ((mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (S i) (A (t, 0))).comp A) := by
    refine ((hS.contMDiff i).mdifferentiableAt (by simp)).hasMFDerivAt.comp (t, 0) ?_
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact A.hasFDerivAt.hasMFDerivAt
  have e := DFunLike.congr_fun
    ((hl.congr_of_eventuallyEq hev.symm).mfderiv.symm.trans hr.mfderiv) ((0 : ℝ), (1 : ℂ))
  refine ((hχ _ hx).mfderivToContinuousLinearEquiv (by simp)).injective ?_
  have k : (mfderiv (𝓡 3) (𝓡 3) χ (τ i (t, 0)) (δ • v : E3) : E3) =
      δ • (mfderiv (𝓡 3) (𝓡 3) χ (τ i (t, 0)) v : E3) :=
    ContinuousLinearMap.map_smul _ δ v
  refine e.trans (Eq.trans ?_ k.symm)
  rw [hv, hA0]
  show (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (S i) (2 * π * t, 0)) (A (0, 1)) = _
  rw [show A (0, 1) = δ • ((0 : ℝ), (1 : ℂ)) by simp [A, Prod.smul_mk]]
  exact ContinuousLinearMap.map_smul _ _ _

/-- **Tubes over one link with fields of equal framing numbers** are joined up to conjugation of
their discs. -/
theorem exists_isGermJoined_of_framingNumber_eq (hU : IsOpen U)
    (hχ : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ χ x) (hinj : InjOn χ U)
    (hLU : ∀ i t, L.curve i t ∈ U) {V V' : Fin L.numComponents → ℝ → E3}
    (hV : ∀ i, IsFraming (L.curve i) (V i)) (hV' : ∀ i, IsFraming (L.curve i) (V' i))
    (hnum : ∀ i, (⟨L, V, hV⟩ : SpatialFramedLink).framingNumber i =
      (⟨L, V', hV'⟩ : SpatialFramedLink).framingNumber i)
    {S S' : Fin L.numComponents → ℝ × ℂ → Y} (hS : IsTubes S) (hS' : IsTubes S')
    (hc : ∀ i t, S i (2 * π * t, 0) = χ (L.curve i t))
    (hc' : ∀ i t, S' i (2 * π * t, 0) = χ (L.curve i t))
    (hb : ∀ i t, (mfderiv (𝓡 3) (𝓡 3) χ (L.curve i t) (V i t) : E3) =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (S i) (2 * π * t, 0) ((0 : ℝ), (1 : ℂ)))
    (hb' : ∀ i t, (mfderiv (𝓡 3) (𝓡 3) χ (L.curve i t) (V' i t) : E3) =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (S' i) (2 * π * t, 0) ((0 : ℝ), (1 : ℂ))) :
    ∃ σ : Fin L.numComponents → ℂ → ℂ, (∀ i, σ i = id ∨ σ i = starRingEnd ℂ) ∧
      IsGermJoined τ₀ S fun i p => S' i (p.1, σ i p.2) := by
  have himg : ∀ {T : Fin L.numComponents → ℝ × ℂ → Y},
      (∀ i t, T i (2 * π * t, 0) = χ (L.curve i t)) → ∀ i s, T i (s, 0) ∈ χ '' U := fun hT i s =>
    ⟨_, hLU i (s / (2 * π)), by rw [← hT, mul_div_cancel₀ _ two_pi_pos.ne']⟩
  obtain ⟨δ, hδ, τ, hτ, hτp, hτU, hτd, hτe, hτj⟩ :=
    exists_pushTube_eq_shrink hU hχ hinj (τ₀ := τ₀) hS (himg hc)
  obtain ⟨δ', hδ', τ', hτ', hτp', hτU', hτd', hτe', hτj'⟩ :=
    exists_pushTube_eq_shrink hU hχ hinj (τ₀ := τ₀) hS' (himg hc')
  have hcore : ∀ {T : Fin L.numComponents → ℝ × ℂ → Y}
      {θ : Fin L.numComponents → ℝ × ℂ → E3} {r : ℝ}, (∀ i p, θ i p ∈ U) →
      pushTube χ θ = shrink r T → (∀ i t, T i (2 * π * t, 0) = χ (L.curve i t)) →
      ∀ i t, θ i (t, 0) = L.curve i t := fun hθU he hT i t => by
    have h := congrFun (congrFun he i) (2 * π * t, 0)
    simp only [pushTube, mul_div_cancel_left₀ _ two_pi_pos.ne', Cerf.shrink, squeezeMix,
      smul_zero] at h
    exact hinj (hθU i _) (hLU i t) (h.trans (hT i t))
  have h0 := hcore hτU hτe hc
  have h0' := hcore hτU' hτe' hc'
  have hX : ∀ i t, fderiv ℝ (τ i) (t, 0) (0, 1) = δ • V i t := fun i t =>
    fderiv_pushTube hχ hS hτ hτe (hLU i t) (h0 i t) (hb i t)
  have hX' : ∀ i t, fderiv ℝ (τ' i) (t, 0) (0, 1) = δ' • V' i t := fun i t =>
    fderiv_pushTube hχ hS' hτ' hτe' (hLU i t) (h0' i t) (hb' i t)
  set D : (Fin L.numComponents → ℝ × ℂ → E3) → Fin L.numComponents → ℝ → ℝ := fun θ i t =>
    frameDet (deriv (L.curve i) t) (fderiv ℝ (θ i) (t, 0) (0, 1))
      (fderiv ℝ (θ i) (t, 0) (0, Complex.I))
  let b : Fin L.numComponents → Bool := fun i => decide (D τ i 0 * D τ' i 0 < 0)
  let c : Fin L.numComponents → ℂ →L[ℝ] ℂ := fun i =>
    if b i then Complex.conjCLE.toContinuousLinearMap else .id ℝ ℂ
  let s : Fin L.numComponents → ℝ := fun i => if b i then -1 else 1
  have hcb : ∀ i, (⇑(c i) = id ∨ ⇑(c i) = starRingEnd ℂ) ∧ Injective (c i) ∧ c i 1 = 1 ∧
      c i Complex.I = s i • Complex.I ∧ ∀ r w, squeezeMix 0 r (c i w) = c i (squeezeMix 0 r w) :=
    fun i => by
    cases hbi : b i
    · simp [c, s, hbi, Injective]
    · refine ⟨.inr (by ext z; simp [c, hbi]), ?_, ?_, ?_, fun r w => ?_⟩
      · intro a₁ a₂ h
        exact (starRingEnd ℂ).injective (by simpa [c, hbi] using h)
      all_goals simp [c, s, hbi, squeezeMix, Complex.conj_ofReal]
  set θ : Fin L.numComponents → ℝ × ℂ → E3 := fun i p => τ' i (p.1, c i p.2) with hθ
  let C : Fin L.numComponents → ℝ × ℂ →L[ℝ] ℝ × ℂ := fun i =>
    (ContinuousLinearMap.id ℝ ℝ).prodMap (c i)
  have hθs : ∀ i, ContDiff ℝ ∞ (θ i) := fun i => (hτ' i).comp (C i).contDiff
  have hθf : ∀ i t, fderiv ℝ (θ i) (t, 0) = (fderiv ℝ (τ' i) (t, 0)).comp (C i) := fun i t => by
    refine HasFDerivAt.fderiv (HasFDerivAt.comp ((t, 0) : ℝ × ℂ) ?_ (C i).hasFDerivAt)
    simpa [C] using ((hτ' i).differentiable (by simp) (t, (0 : ℂ))).hasFDerivAt
  have hθd : ∀ i t, Injective (fderiv ℝ (θ i) (t, 0)) := fun i t => by
    rw [hθf, ContinuousLinearMap.coe_comp]
    exact (hτd' i _).comp (Injective.prodMap injective_id (hcb i).2.1)
  have hθX : ∀ i t, fderiv ℝ (θ i) (t, 0) (0, 1) = δ' • V' i t := fun i t => by
    rw [hθf]
    simp [C, (hcb i).2.2.1, hX' i t]
  have hθD : ∀ i t, D θ i t = s i * D τ' i t := fun i t => by
    have h1 : fderiv ℝ (θ i) (t, 0) (0, Complex.I) =
        s i • fderiv ℝ (τ' i) (t, 0) (0, Complex.I) := by
      rw [hθf, ← map_smul]
      simp [C, (hcb i).2.2.2.1]
    show frameDet _ _ _ = _
    rw [h1, frameDet_smul, hθX, ← hX']
  have hDne : ∀ {η : Fin L.numComponents → ℝ × ℂ → E3}, (∀ i, ContDiff ℝ ∞ (η i)) →
      (∀ i t, η i (t, 0) = L.curve i t) → (∀ i t, Injective (fderiv ℝ (η i) (t, 0))) →
      ∀ i, (∀ t, D η i t ≠ 0) ∧ ContDiff ℝ ∞ (D η i) ∧
        ∀ z, ContDiff ℝ ∞ fun t => fderiv ℝ (η i) (t, 0) (0, z) :=
    fun {η} hη hηc hηd i => by
      have hz : ∀ z, ContDiff ℝ ∞ fun t => fderiv ℝ (η i) (t, 0) (0, z) := fun z =>
        (((hη i).fderiv_right (by simp)).comp (contDiff_id.prodMk contDiff_const)).clm_apply
          contDiff_const
      refine ⟨fun t => (Canon.Link.injective_frameMap_iff _ _ _).1
        (fderiv_core (hη i) (hηc i) t ▸ hηd i t), ?_, hz⟩
      have h1 := contDiff_euclidean.1 (contDiff_infty_iff_deriv.1 (L.smooth i)).2
      have h2 := contDiff_euclidean.1 (hz 1)
      have h3 := contDiff_euclidean.1 (hz Complex.I)
      simp only [D, frameDet, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val]
      fun_prop
  have hθc : ∀ i t, θ i (t, 0) = L.curve i t := fun i t => by
    simpa [θ] using h0' i t
  have hsign : ∀ i t, 0 < D τ i t * D θ i t := fun i t => by
    obtain ⟨hn, hs, -⟩ := hDne hτ h0 (fun i t => hτd i _) i
    obtain ⟨hn', hs', -⟩ := hDne hθs hθc hθd i
    have hcont := hs.continuous.mul hs'.continuous
    have hz : 0 < D τ i 0 * D θ i 0 := by
      have hne := mul_ne_zero (hn 0) ((hDne hτ' h0' (fun i t => hτd' i _) i).1 0)
      rw [hθD]
      by_cases hb : D τ i 0 * D τ' i 0 < 0
      · simp only [s, b, hb, decide_true, if_true]; linarith
      · simp only [s, b, hb, decide_false, Bool.false_eq_true, if_false, one_mul]
        exact lt_of_le_of_ne (not_lt.1 hb) hne.symm
    by_contra hneg
    obtain ⟨r, hr⟩ := intermediate_value_univ t 0 hcont ⟨not_lt.1 hneg, hz.le⟩
    exact mul_ne_zero (hn r) (hn' r) hr
  choose F hFs hFf hF0 hF1 using fun i =>
    SpatialFramedLink.areFramingsHomotopic_of_framingNumber_eq hV hV' i (hnum i)
  set σu : ℝ → ℝ := smoothTransition
  set κ : ℝ → ℝ := fun u => (1 - σu u) * δ + σu u * δ'
  have hκ : ∀ u, 0 < κ u := fun u => by
    have h1 := smoothTransition.nonneg u
    have h2 := smoothTransition.le_one u
    rcases h1.eq_or_lt with h | h
    · simp only [κ, σu, ← h]; linarith
    · have := mul_pos h hδ'
      have := mul_nonneg (sub_nonneg.2 h2) hδ.le
      simp only [κ, σu]; linarith
  have hfr : ∀ u i, IsFraming (L.curve i) fun t => κ u • F i u t := fun u i =>
    isFraming_smul (hFf i u) (hκ u)
  have hB := isGermJoined_frame_family hU hχ hinj hLU (τ₀ := τ₀)
    (V := fun u i t => κ u • F i u t)
    (W := fun u i t => ((1 - σu u) * D τ i t + σu u * D θ i t) •
      normalVector (deriv (L.curve i) t) (κ u • F i u t))
    (fun i => ?_) (fun i => ?_) (fun u i => (hfr u i).periodic) (fun u i t => ?_)
    (fun u _ i t => ?_)
  · have hA := isGermJoined_normal hU hχ hinj hLU (τ₀ := τ₀) hτ hτp h0 fun i t => hτd i _
    have hA' := isGermJoined_normal hU hχ hinj hLU (τ₀ := τ₀) hθs
      (fun i t w => hτp' i t _) hθc hθd
    refine ⟨fun i => c i, fun i => (hcb i).1, ?_⟩
    have hflip : pushTube χ θ = shrink δ' fun i p => S' i (p.1, c i p.2) := by
      funext i p
      show pushTube χ τ' i (p.1, c i p.2) = _
      rw [hτe']
      simp only [Cerf.shrink, (hcb i).2.2.2.2]
    have hS'' : IsTubes fun i (p : ℝ × ℂ) => S' i (p.1, c i p.2) :=
      isTubes_comp (Ψ := fun i p => (p.1, c i p.2)) hS'.contMDiff hS'.periodic (S := univ)
        (fun i r w _ => hS'.mfderiv_bijective i (r, w))
        (fun i l r t w _ w' _ => hS'.injective i l r t w w')
        (fun i => (C i).contDiff) (fun i t w => by simp)
        (fun i => Injective.prodMap injective_id (hcb i).2.1)
        (fun i => bijective_fderiv_normal (c i).contDiff
          fun w => by rw [(c i).fderiv]; exact (hcb i).2.1)
        fun _ _ => mem_univ _
    refine hτj.trans (hA.trans (IsGermJoined.trans ?_ (hA'.symm.trans ?_)))
    · simpa [κ, σu, hF0, hF1, hX, hθX, D] using hB
    · rw [hflip]
      exact (isGermJoined_shrink hS'' hδ').symm
  · exact (((contDiff_const.sub (smoothTransition.contDiff.comp contDiff_fst)).mul
      contDiff_const).add ((smoothTransition.contDiff.comp contDiff_fst).mul
        contDiff_const)).smul (hFs i)
  · obtain ⟨-, hs, -⟩ := hDne hτ h0 (fun i t => hτd i _) i
    obtain ⟨-, hs', -⟩ := hDne hθs hθc hθd i
    exact (((contDiff_const.sub (smoothTransition.contDiff.comp contDiff_fst)).mul
      (hs.comp contDiff_snd)).add ((smoothTransition.contDiff.comp contDiff_fst).mul
        (hs'.comp contDiff_snd))).smul (contDiff_normalVector
      ((contDiff_infty_iff_deriv.1 (L.smooth i)).2.comp contDiff_snd)
      ((((contDiff_const.sub (smoothTransition.contDiff.comp contDiff_fst)).mul
        contDiff_const).add ((smoothTransition.contDiff.comp contDiff_fst).mul
          contDiff_const)).smul (hFs i)))
  · simp only [D, periodic_deriv i t, (hFf i u).periodic t,
      Canon.Link.fderiv_periodic_fst (hτp i),
      Canon.Link.fderiv_periodic_fst (f := θ i) (fun t w => hτp' i t _)]
  · have hn := Canon.Link.frameDet_normalVector_pos (L.deriv_ne_zero i t)
      ((hfr u i).ne_smul_deriv t)
    rw [frameDet_smul]
    refine mul_ne_zero (fun h => ?_) hn.ne'
    have h1 := smoothTransition.nonneg u
    have h2 := smoothTransition.le_one u
    have e : (1 - σu u) * (D τ i t * D τ i t) + σu u * (D τ i t * D θ i t) = 0 := by
      linear_combination D τ i t * h
    obtain ⟨hn0, -, -⟩ := hDne hτ h0 (fun i t => hτd i _) i
    rcases h1.eq_or_lt with h' | h'
    · simp only [σu, ← h'] at e
      exact hn0 t (by simpa using e)
    · have := mul_pos h' (hsign i t)
      have := mul_nonneg (sub_nonneg.2 h2) (mul_self_nonneg (D τ i t))
      simp only [σu] at e
      linarith

end HandleCalculus

end
