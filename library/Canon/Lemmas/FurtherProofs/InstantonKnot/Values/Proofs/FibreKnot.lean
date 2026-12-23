/-
A knot in a fibre of a surface times the circle, which crosses a torus once.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Proofs.BandTorus
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Proofs.CompressedSurface
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Proofs.CrossedBands
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Proofs.OrientedTube

/-!
# Knots in fibres

In a closed surface of genus at least two times the circle, a knot in a fibre crosses the torus over
some curve once.  Surgery along the framing of the fibre makes the fibre simpler.

## Main results

* `InstantonKnot.exists_fibreKnot`: the knot.
-/

open scoped Manifold ContDiff
open Set Function Metric Topology Knot Clasper Surface InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot

open Canon (IsAnnularBand)
open PropertyP

/-- Orientations are carried along a composition in two steps. -/
private theorem orientation_map_trans {ι V₁ V₂ V₃ : Type} [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂] [AddCommGroup V₃] [Module ℝ V₃] (a : V₁ ≃ₗ[ℝ] V₂)
    (b : V₂ ≃ₗ[ℝ] V₃) (x : Orientation ℝ V₁ ι) :
    Orientation.map ι (a.trans b) x = Orientation.map ι b (Orientation.map ι a x) := by
  induction x using Module.Ray.ind with
  | _ v hv => first | rfl | (simp only [Orientation.map_apply]; rfl)

private theorem finrank_real_prod_complex : Module.finrank ℝ (ℝ × ℂ) = 3 := by
  simp [Module.finrank_prod, Complex.finrank_real_complex]

set_option backward.isDefEq.respectTransparency false in
/-- A local diffeomorphism from a connected space preserves or reverses orientation. -/
private theorem map_mfderiv_or {N ι : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [Fintype ι] [DecidableEq ι]
    (hι : Fintype.card ι = 3) (O : N → Orientation ℝ (EuclideanSpace ℝ (Fin 3)) ι)
    (hO : ∀ y₀, ∀ᶠ y in 𝓝 y₀, ∃ A : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3),
      (∀ v, A v = tangentCoordChange (𝓡 3) y y₀ y v) ∧ Orientation.map ι A (O y) = O y₀)
    {f : ℝ × ℂ → N} (hf : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ f) (σ : Orientation ℝ (ℝ × ℂ) ι)
    (L : ℝ × ℂ → ((ℝ × ℂ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3)))
    (hL : ∀ p v, L p v = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f p v) :
    (∀ p, Orientation.map ι (L p) σ = O (f p)) ∨ ∀ p, Orientation.map ι (L p) σ = -O (f p) := by
  have hloc : IsLocallyConstant fun p => Orientation.map ι (L p) σ = O (f p) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun p₀ => ?_
    obtain ⟨C, hC, hCe⟩ : ∃ C : ℝ × ℂ → ((ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
        ContinuousAt C p₀ ∧ ∀ᶠ p in 𝓝 p₀, ∀ v,
          C p v = tangentCoordChange (𝓡 3) (f p) (f p₀) (f p) (L p v) := by
      refine ⟨inTangentCoordinates 𝓘(ℝ, ℝ × ℂ) (𝓡 3) id f (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f) p₀,
        ((hf p₀).mfderiv_const (m := 0)
          (by first | simp | exact_mod_cast le_top)).continuousAt, ?_⟩
      filter_upwards [(hf.continuous.tendsto p₀).eventually
        ((chartAt (EuclideanSpace ℝ (Fin 3)) (f p₀)).open_source.mem_nhds
          (mem_chart_source _ (f p₀)))] with p hp v
      have h := inTangentCoordinates_eq (I := 𝓘(ℝ, ℝ × ℂ)) (I' := 𝓡 3) id f
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f) (x₀ := p₀) (x := p) (by simp) hp
      rw [tangentBundleCore_coordChange_model_space] at h
      rw [hL]
      exact DFunLike.congr_fun h v
    have hC0 : ∀ v, C p₀ v = L p₀ v := fun v => (hCe.self_of_nhds v).trans
      (tangentCoordChange_self (I := 𝓡 3) (mem_extChartAt_source (I := 𝓡 3) (f p₀)))
    obtain ⟨S, hS⟩ : ∃ S : EuclideanSpace ℝ (Fin 3) →L[ℝ] (ℝ × ℂ), ∀ v, S v = (L p₀).symm v :=
      ⟨LinearMap.toContinuousLinearMap (L p₀).symm.toLinearMap, fun _ => rfl⟩
    have hdet : ContinuousAt (fun p => (S.comp (C p)).det) p₀ :=
      ContinuousAt.comp (f := fun p => S.comp (C p))
        (g := fun A : (ℝ × ℂ) →L[ℝ] (ℝ × ℂ) => A.det)
        ContinuousLinearMap.continuous_det.continuousAt (continuousAt_const.clm_comp hC)
    have hone : 0 < (S.comp (C p₀)).det := by
      have h : S.comp (C p₀) = ContinuousLinearMap.id ℝ (ℝ × ℂ) :=
        ContinuousLinearMap.ext fun v => by
          change S (C p₀ v) = v
          rw [hS, hC0, LinearEquiv.symm_apply_apply]
      rw [h]
      change 0 < LinearMap.det (LinearMap.id : (ℝ × ℂ) →ₗ[ℝ] (ℝ × ℂ))
      rw [LinearMap.det_id]
      exact one_pos
    filter_upwards [hCe, hdet.eventually_mem (isOpen_Ioi.mem_nhds hone),
      (hf.continuous.tendsto p₀).eventually (hO (f p₀))] with p h1 h2 h3
    obtain ⟨A, hA, hAO⟩ := h3
    have hG : Orientation.map ι (((L p).trans A).trans (L p₀).symm) σ = σ := by
      refine (Orientation.map_eq_iff_det_pos σ _ (hι.trans finrank_real_prod_complex.symm)).2 ?_
      have h : (((L p).trans A).trans (L p₀).symm).toLinearMap = (S.comp (C p)).toLinearMap :=
        LinearMap.ext fun v => by
          change (L p₀).symm (A (L p v)) = S (C p v)
          rw [hS, h1, hA]
      rw [h]
      exact h2
    rw [orientation_map_trans, orientation_map_trans] at hG
    have hB : Orientation.map ι A (Orientation.map ι (L p) σ) = Orientation.map ι (L p₀) σ :=
      (Equiv.symm_apply_eq (Orientation.map ι (L p₀))).1 hG
    refine propext ?_
    rw [← hB, ← hAO]
    exact (Orientation.map ι A).injective.eq_iff.symm
  by_cases h0 : Orientation.map ι (L 0) σ = O (f 0)
  · exact Or.inl fun p => (hloc.apply_eq_of_preconnectedSpace 0 p).mp h0
  · refine Or.inr fun p => (Orientation.eq_or_eq_neg _ _ ?_).resolve_left fun h =>
      h0 ((hloc.apply_eq_of_preconnectedSpace p 0).mp h)
    rw [hι, finrank_euclideanSpace_fin]

set_option backward.isDefEq.respectTransparency false in
/-- A local diffeomorphism or its mirror image carries one orientation to another. -/
private theorem exists_map_eq_or {N ι : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [Fintype ι] [DecidableEq ι]
    (hι : Fintype.card ι = 3) (O : N → Orientation ℝ (EuclideanSpace ℝ (Fin 3)) ι)
    (hO : ∀ y₀, ∀ᶠ y in 𝓝 y₀, ∃ A : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3),
      (∀ v, A v = tangentCoordChange (𝓡 3) y y₀ y v) ∧ Orientation.map ι A (O y) = O y₀)
    {f f' : ℝ × ℂ → N} (hf : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ f)
    (hd : ∀ p, Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f p))
    (hff : ∀ (t : ℝ) (w : ℂ), f' (t, w) = f (t, (starRingEnd ℂ) w))
    (σ : Orientation ℝ (ℝ × ℂ) ι) :
    (∀ p, ∃ A : (ℝ × ℂ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3),
      (∀ v, A v = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f p v) ∧ Orientation.map ι A σ = O (f p)) ∨
    ∀ p, ∃ A : (ℝ × ℂ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3),
      (∀ v, A v = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f' p v) ∧ Orientation.map ι A σ = O (f' p) := by
  have hfin : Module.finrank ℝ (ℝ × ℂ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [finrank_real_prod_complex, finrank_euclideanSpace_fin]
  have hex : ∀ p, ∃ A : (ℝ × ℂ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3),
      ∀ v, A v = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f p v := fun p => by
    obtain ⟨D, hD⟩ : ∃ D : (ℝ × ℂ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3),
        ∀ v, D v = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f p v :=
      ⟨(mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f p).toLinearMap, fun _ => rfl⟩
    have hi : Injective D := fun v v' h => hd p ((hD v).symm.trans (h.trans (hD v')))
    exact ⟨LinearEquiv.ofBijective D
      ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1 hi⟩, hD⟩
  choose L hL using hex
  rcases map_mfderiv_or hι O hO hf σ L hL with h | h
  · exact Or.inl fun p => ⟨L p, hL p, h p⟩
  refine Or.inr fun p => ?_
  let c : (ℝ × ℂ) ≃ₗ[ℝ] (ℝ × ℂ) :=
    LinearEquiv.prodCongr (LinearEquiv.refl ℝ ℝ) Complex.conjAe.toLinearEquiv
  have hdet : LinearMap.det (LinearMap.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
      Complex.conjAe.toLinearMap) = -1 := by
    rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul, Complex.det_conjAe]
  have hc : Orientation.map ι c σ = -σ := by
    refine (Orientation.map_eq_neg_iff_det_neg σ c
      (hι.trans finrank_real_prod_complex.symm)).2 ?_
    have h1 : c.toLinearMap = LinearMap.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
      Complex.conjAe.toLinearMap := LinearMap.ext fun _ => rfl
    rw [h1, hdet]
    norm_num
  obtain ⟨M, hM⟩ : ∃ M : (ℝ × ℂ) →L[ℝ] (ℝ × ℂ), ∀ q, M q = c q :=
    ⟨LinearMap.toContinuousLinearMap c.toLinearMap, fun _ => rfl⟩
  have hf' : f' = f ∘ ⇑M := funext fun ⟨t, w⟩ => by
    rw [Function.comp_apply, hM]
    exact hff t w
  have hm : MDifferentiable 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f := hf.mdifferentiable (by simp)
  refine ⟨c.trans (L (M p)), fun v => ?_, ?_⟩
  · rw [hf', (HasMFDerivAt.comp p (hm (M p)).hasMFDerivAt M.hasMFDerivAt).mfderiv]
    change L (M p) (c v) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f (M p) (M v)
    rw [hM v]
    exact hL _ _
  · rw [orientation_map_trans, hc, Orientation.map_neg, h, hf', Function.comp_apply]
    exact neg_neg (O (f (M p)))

set_option backward.isDefEq.respectTransparency false in
/-- A tube or its mirror image preserves orientation. -/
private theorem preservesOrientation_or {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
    (o : Manifold.Orientation (𝓡 3) N) {K K' : Link (𝓡 3) N 1} (T : Tube K) (T' : Tube K')
    (h : ∀ (t : ℝ) (w : ℂ), T' 0 (t, w) = T 0 (t, (starRingEnd ℂ) w)) :
    T.PreservesOrientation o ∨ T'.PreservesOrientation o := by
  have hs : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T 0) := by
    obtain ⟨f⟩ := T
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact ‹∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (f i)› 0
  have hd : ∀ p, Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) p) := by
    obtain ⟨f⟩ := T
    intro p
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact ‹∀ i p, Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (f i) p)› 0 p
  have hfin : Module.finrank ℝ (ℝ × ℂ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [finrank_real_prod_complex, finrank_euclideanSpace_fin]
  have hor := exists_map_eq_or (ι := Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))))
    (by rw [Fintype.card_fin, finrank_euclideanSpace_fin]) (fun y => o.toFun y)
    (fun y => o.locally_const y) hs hd h
    (Orientation.reindex ℝ (ℝ × ℂ) (finCongr hfin) Manifold3.stdOrientationRealComplex)
  unfold Tube.PreservesOrientation Manifold.Orientation.Preserves
  refine hor.imp (fun h1 i => ?_) (fun h1 i => ?_)
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    intro p
    obtain ⟨A, hA, hAO⟩ := h1 p
    refine ⟨A, hA, ?_⟩
    exact hAO
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    intro p
    obtain ⟨A, hA, hAO⟩ := h1 p
    refine ⟨A, hA, ?_⟩
    exact hAO

/-- A tube around the core of a band in a fibre, which preserves orientation. -/
private theorem exists_tube_over_band {N S : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
    [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    [T2Space S] (o : Manifold.Orientation (𝓡 3) N)
    (Ψ : (S × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ N) {e : ℝ × ℝ → S}
    (he : IsAnnularBand (𝓡 2) e) :
    ∃ (σ : ℝ) (K : Link (𝓡 3) N 1) (T : Tube K), σ ≠ 0 ∧ T.PreservesOrientation o ∧
      ∀ (t : ℝ) (w : ℂ), T 0 (t, w) = Ψ (e ((2 * Real.pi)⁻¹ * t, w.re),
        Circle.exp (Real.pi + Real.arctan (σ * w.im))) := by
  let κ : ℝ → ℝ × ℂ → N := fun σ p => Ψ (e ((2 * Real.pi)⁻¹ * p.1, p.2.re),
    Circle.exp (Real.pi + Real.arctan (σ * p.2.im)))
  have hs : ∀ σ, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (κ σ) := fun σ => by
    obtain ⟨h1, h2, h3⟩ := he
    refine Ψ.contMDiff.comp (ContMDiff.prodMk ?_ ?_)
    · exact ContMDiff.comp h1 ((contDiff_const.mul contDiff_fst).prodMk
        (Complex.reCLM.contDiff.comp contDiff_snd)).contMDiff
    · exact contMDiff_circleExp.comp (contDiff_const.add (Real.contDiff_arctan.comp
        (contDiff_const.mul (Complex.imCLM.contDiff.comp contDiff_snd)))).contMDiff
  have hp : ∀ σ t w, κ σ (t + 2 * Real.pi, w) = κ σ (t, w) := fun σ t w => by
    obtain ⟨h1, h2, h3⟩ := he
    have h : (2 * Real.pi)⁻¹ * (t + 2 * Real.pi) = (2 * Real.pi)⁻¹ * t + 1 := by
      rw [mul_add, inv_mul_cancel₀ Real.two_pi_pos.ne']
    simp only [κ, h, h2]
  have hΨκ : ∀ σ q, Ψ.symm (κ σ q) = (e ((2 * Real.pi)⁻¹ * q.1, q.2.re),
      Circle.exp (Real.pi + Real.arctan (σ * q.2.im))) := fun σ q => Ψ.symm_apply_apply _
  have hre : ∀ x : ℝ, (Circle.exp (Real.pi + Real.arctan x) : ℂ).re =
      -Real.cos (Real.arctan x) := fun x => by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, add_comm, Real.cos_add_pi]
  have him : ∀ x : ℝ, (Circle.exp (Real.pi + Real.arctan x) : ℂ).im =
      -Real.sin (Real.arctan x) := fun x => by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, add_comm, Real.sin_add_pi]
  have hquot : ∀ x : ℝ, (Circle.exp (Real.pi + Real.arctan x) : ℂ).im /
      (Circle.exp (Real.pi + Real.arctan x) : ℂ).re = x := fun x => by
    rw [hre, him, neg_div_neg_eq, ← Real.tan_eq_sin_div_cos, Real.tan_arctan]
  have hi : ∀ σ : ℝ, σ ≠ 0 → ∀ (s t : ℝ) (w w' : ℂ), κ σ (s, w) = κ σ (t, w') →
      w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := fun σ hσ s t w w' h => by
    obtain ⟨_, _, h3, _⟩ := he
    have h4 : (e ((2 * Real.pi)⁻¹ * s, w.re), Circle.exp (Real.pi + Real.arctan (σ * w.im))) =
        (e ((2 * Real.pi)⁻¹ * t, w'.re), Circle.exp (Real.pi + Real.arctan (σ * w'.im))) :=
      Ψ.injective h
    obtain ⟨h5, h6⟩ := Prod.mk.inj h4
    obtain ⟨h7, m, h8⟩ := h3 _ _ h5
    have h9 : (2 * Real.pi)⁻¹ * t = (2 * Real.pi)⁻¹ * s + m := h8
    have h10 : σ * w.im = σ * w'.im := by
      have h11 := hquot (σ * w.im)
      rw [h6, hquot] at h11
      exact h11.symm
    refine ⟨Complex.ext h7 (mul_left_cancel₀ hσ h10), -m, ?_⟩
    have ha : 2 * Real.pi * ((2 * Real.pi)⁻¹ * s) = s :=
      mul_inv_cancel_left₀ Real.two_pi_pos.ne' s
    have hb : 2 * Real.pi * ((2 * Real.pi)⁻¹ * t) = t :=
      mul_inv_cancel_left₀ Real.two_pi_pos.ne' t
    push_cast
    linear_combination hb - ha - 2 * Real.pi * h9
  have hm : ∀ σ, MDifferentiable 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (κ σ) := fun σ =>
    (hs σ).mdifferentiable (by simp)
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => (z : ℂ)) := by
    haveI : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
    exact contMDiff_coe_sphere
  have hd : ∀ σ : ℝ, σ ≠ 0 → ∀ p, Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (κ σ) p) :=
    fun σ hσ p (v v' : ℝ × ℂ) h => by
    obtain ⟨he1, _, _, he4⟩ := he
    obtain ⟨L, hL⟩ : ∃ L : ℝ × ℂ →L[ℝ] ℝ × ℝ, ∀ q, L q = ((2 * Real.pi)⁻¹ * q.1, q.2.re) :=
      ⟨((2 * Real.pi)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)), fun _ => rfl⟩
    obtain ⟨M, hM⟩ : ∃ M : ℝ × ℂ →L[ℝ] ℝ, ∀ q, M q = σ * q.2.im :=
      ⟨σ • Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ), fun _ => rfl⟩
    have hem : MDifferentiable 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e := he1.mdifferentiable (by simp)
    obtain ⟨g, hg, hgκ⟩ : ∃ g : N → S, MDifferentiable (𝓡 3) (𝓡 2) g ∧ g ∘ κ σ = e ∘ ⇑L :=
      ⟨fun y => (Ψ.symm y).1, (contMDiff_fst.comp Ψ.symm.contMDiff).mdifferentiable (by simp),
        funext fun q => by simp only [Function.comp_apply, hΨκ, hL]⟩
    have ha : MDifferentiable (𝓡 3) 𝓘(ℝ, ℂ) (fun y => ((Ψ.symm y).2 : ℂ)) :=
      (hcoe.comp (contMDiff_snd.comp Ψ.symm.contMDiff)).mdifferentiable (by simp)
    have hr : ((Ψ.symm (κ σ p)).2 : ℂ).re ≠ 0 := by
      simp only [hΨκ, hre]
      exact neg_ne_zero.2 (Real.cos_arctan_pos _).ne'
    have hb : ContDiffAt ℝ 1 (fun z : ℂ => z.im / z.re) ((Ψ.symm (κ σ p)).2 : ℂ) :=
      ContDiffAt.div Complex.imCLM.contDiff.contDiffAt Complex.reCLM.contDiff.contDiffAt hr
    have hb' : DifferentiableAt ℝ (fun z : ℂ => z.im / z.re) ((Ψ.symm (κ σ p)).2 : ℂ) :=
      hb.differentiableAt (by simp)
    obtain ⟨g', hg', hgκ'⟩ : ∃ g' : N → ℝ, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g' (κ σ p) ∧
        g' ∘ κ σ = ⇑M :=
      ⟨(fun z : ℂ => z.im / z.re) ∘ fun y => ((Ψ.symm y).2 : ℂ),
        MDifferentiableAt.comp _ hb'.mdifferentiableAt (ha _),
        funext fun q => by simp only [Function.comp_apply, hΨκ, hquot, hM]⟩
    have h5 : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 2) (e ∘ ⇑L) p v =
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 2) (e ∘ ⇑L) p v' := by
      rw [← hgκ, mfderiv_comp p (hg (κ σ p)) (hm σ p)]
      exact congrArg (mfderiv (𝓡 3) (𝓡 2) g (κ σ p)) h
    rw [(HasMFDerivAt.comp p (hem (L p)).hasMFDerivAt L.hasMFDerivAt).mfderiv] at h5
    have h6 : L v = L v' := (he4 (L p)).1 h5
    have h7 : mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ) (⇑M) p v =
        mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ) (⇑M) p v' := by
      rw [← hgκ', mfderiv_comp p hg' (hm σ p)]
      exact congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g' (κ σ p)) h
    rw [M.hasMFDerivAt.mfderiv] at h7
    have h8 : M v = M v' := h7
    simp only [hL, Prod.mk.injEq] at h6
    rw [hM, hM] at h8
    have h9 : v = v' := Prod.ext (mul_left_cancel₀ (inv_ne_zero Real.two_pi_pos.ne') h6.1)
      (Complex.ext h6.2 (mul_left_cancel₀ hσ h8))
    exact h9
  have hs' : ∀ σ, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (κ σ) := fun σ =>
    (hs σ).comp (contMDiff_fst.prodMk_space contMDiff_snd)
  have hd' : ∀ σ : ℝ, σ ≠ 0 → ∀ p,
      Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (κ σ) p) := fun σ hσ p => by
    have h := hd σ hσ p
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
    exact h
  have hK : ∀ σ : ℝ, σ ≠ 0 → ∃ K : Link (𝓡 3) N 1, ∀ t, K 0 t = κ σ (t, 0) := fun σ hσ => by
    refine ⟨{
      toFun := fun _ t => κ σ (t, 0)
      contMDiff' := fun _ => (hs σ).comp (ContinuousLinearMap.inl ℝ ℝ ℂ).contDiff.contMDiff
      periodic' := fun _ t => hp σ t 0
      mfderiv_ne_zero' := fun _ t h0 => ?_
      injective' := fun i j s t h => ⟨Subsingleton.elim i j, (hi σ hσ s t 0 0 h).2⟩ },
      fun _ => rfl⟩
    have h := (HasMFDerivAt.comp t (hm σ (ContinuousLinearMap.inl ℝ ℝ ℂ t)).hasMFDerivAt
      (ContinuousLinearMap.inl ℝ ℝ ℂ).hasMFDerivAt).mfderiv
    have h3 : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (κ σ) (t, 0) ((1 : ℝ), (0 : ℂ)) = 0 :=
      DFunLike.congr_fun (h.symm.trans h0) (1 : ℝ)
    have h5 : ((1 : ℝ), (0 : ℂ)) = 0 := hd σ hσ (t, 0) (h3.trans (map_zero _).symm)
    exact one_ne_zero (α := ℝ) (congrArg Prod.fst h5)
  have hT : ∀ σ : ℝ, σ ≠ 0 → ∀ K : Link (𝓡 3) N 1, (∀ t, K 0 t = κ σ (t, 0)) →
      ∃ T : Tube K, ∀ p, T 0 p = κ σ p := fun σ hσ K hK => by
    fconstructor
    · fconstructor
      · exact fun _ => κ σ
      all_goals try first
        | exact fun _ => hs' σ
        | exact fun _ t w => hp σ t w
        | exact fun _ => hd' σ hσ
        | exact fun i j s t w w' h => ⟨Subsingleton.elim i j, hi σ hσ s t w w' h⟩
        | exact fun i t => by
            obtain rfl : i = 0 := Subsingleton.elim _ _
            exact (hK t).symm
    · exact fun _ => rfl
  obtain ⟨K, hK₁⟩ := hK 1 one_ne_zero
  obtain ⟨K', hK₂⟩ := hK (-1) (by norm_num)
  obtain ⟨T, hT₁⟩ := hT 1 one_ne_zero K hK₁
  obtain ⟨T', hT₂⟩ := hT (-1) (by norm_num) K' hK₂
  rcases preservesOrientation_or o T T' (fun t w => by rw [hT₁, hT₂]; simp [κ]) with h | h
  · exact ⟨1, K, T, one_ne_zero, h, fun t w => hT₁ (t, w)⟩
  · exact ⟨-1, K', T', by norm_num, h, fun t w => hT₂ (t, w)⟩

/-- **A knot in a surface times the circle** along which the surface can be cut, with a torus over
a curve that crosses it once. -/
theorem exists_fibreKnot {N S : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
    [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    [T2Space S] [CompactSpace S] (o : Manifold.Orientation (𝓡 3) N)
    (oS : Manifold.Orientation (𝓡 2) S) (Ψ : (S × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ N) {w : Set N}
    {E : N → ℂ} {g : ℕ} (hg : 2 ≤ g) (hS : IsOfType S g 0 0) (hE : IsCircleMap E)
    (hΨ : ∀ p, E (Ψ p) = p.2) (hw : IsTransverseCurve (𝓡 3) E w) :
    ∃ (K : Link (𝓡 3) N 1) (T : Tube K), T.PreservesOrientation o ∧
      Disjoint w (solidTorus (T 0)) ∧ (∀ p, (E (T 0 p)).re ≤ 0) ∧
      (∃ (τ : N → ℂ) (k : ℤ), IsCircleMap τ ∧ (∀ s z z', τ (Ψ (s, z)) = τ (Ψ (s, z'))) ∧
        (∀ y, τ y = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) τ y ≠ 0) ∧ IsOfType {y | τ y = 1} 1 0 0 ∧ Odd k ∧
          HasDegree τ (fun t => K 0 (2 * Real.pi * t)) k) ∧
      ∀ {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P]
        [IsManifold (𝓡 3) ∞ P] {oP : Manifold.Orientation (𝓡 3) P} {f : N → P} {ν : ℝ × ℂ → P},
        IsFramedSurgery o (fun _ : Unit => T 0) oP f (fun _ => ν) → ∃ (η : P → ℂ) (z : Circle),
          IsCircleMap η ∧ (∀ p ∉ T 0 '' (univ ×ˢ closedBall 0 (1 / 2)), η (f p) = z * E p) ∧
          HasDegree η (fun t => ν (2 * Real.pi * t, 0)) 0 ∧
          (∀ y, η y = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) η y ≠ 0) ∧ IsOfType {y | η y = 1} (g - 1) 0 0 := by
  obtain ⟨e, e', k, he, he', hk, hx⟩ := exists_bands_crossing_once oS hS hg
  obtain ⟨σ, K₀, T₀, hσ, hT₀, hTΨ⟩ := exists_tube_over_band o Ψ he
  obtain ⟨a, r, K, T, hr, hT, hTT, hdisj⟩ := exists_tube_disjoint hT₀ hw
  let e₁ : ℝ × ℝ → S := fun p => e (p.1, a.re + r * p.2)
  have he₁ : IsAnnularBand (𝓡 2) e₁ := he.comp_height (φ := fun x => a.re + r * x)
    (contDiff_const.add (contDiff_const.mul contDiff_id))
    (fun x y h => mul_left_cancel₀ hr.ne' (add_left_cancel h)) fun s => by simp [hr.ne']
  have h0 : ∀ t, e₁ (t, 0) = e (t, a.re) := fun t => by simp [e₁]
  let v : ℝ → ℝ := fun y => σ * (a.im + r * y)
  let u : ℝ → ℝ := fun y => Real.arctan (v y) - Real.arctan (v 0)
  let z₀ : Circle := Circle.exp (Real.pi + Real.arctan (v 0))
  have hz : ∀ y, z₀ * Circle.exp (u y) = Circle.exp (Real.pi + Real.arctan (v y)) := fun y => by
    rw [← Circle.exp_add]
    congr 1
    simp only [u]
    ring
  have hκ : ∀ (t : ℝ) (w : ℂ),
      T 0 (t, w) = Ψ (e₁ ((2 * Real.pi)⁻¹ * t, w.re), z₀ * Circle.exp (u w.im)) := fun t w => by
    rw [hTT, hTΨ, hz]
    simp [e₁, v]
  have hv : ∀ y, HasDerivAt v (σ * (r * 1)) y := fun y =>
    (((hasDerivAt_id y).const_mul r).const_add a.im).const_mul σ
  have hu : ContDiff ℝ ∞ u := (Real.contDiff_arctan.comp
    (contDiff_const.mul (contDiff_const.add (contDiff_const.mul contDiff_id)))).sub contDiff_const
  have hu0 : ∀ x, Complex.exp (u x * Complex.I) = 1 ↔ x = 0 := fun x => by
    refine ⟨fun h => ?_, fun h => by simp [h, u]⟩
    have h1 := Real.neg_pi_div_two_lt_arctan (v x)
    have h2 := Real.neg_pi_div_two_lt_arctan (v 0)
    have h3 := Real.arctan_lt_pi_div_two (v x)
    have h4 := Real.arctan_lt_pi_div_two (v 0)
    have h5 : u x = 0 := (Real.cos_eq_one_iff_of_lt_of_lt (by simp only [u]; linarith)
      (by simp only [u]; linarith)).1 (by rw [← Complex.exp_ofReal_mul_I_re, h, Complex.one_re])
    simpa [v, hσ, hr.ne'] using Real.arctan_injective (sub_eq_zero.1 h5)
  have hu' : deriv u 0 ≠ 0 := by
    rw [((hv 0).arctan.sub_const _).deriv]
    have h1 : 0 < 1 + v 0 ^ 2 := by positivity
    have := hr.ne'
    positivity
  refine ⟨K, T, hT, hdisj, fun ⟨t, w⟩ => ?_, ?_, fun {P} _ _ _ {oP f ν} h => ?_⟩
  · rw [hκ, hz, hΨ, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, add_comm, Real.cos_add_pi,
      neg_nonpos]
    exact (Real.cos_arctan_pos _).le
  · obtain ⟨τ, h1, h2, h3, h4⟩ := exists_bandTorus Ψ he'
    obtain ⟨φ, h5, h6, h7⟩ := (hx a.re).2
    refine ⟨τ, k, h1, fun s z z' => by rw [h2, h2], h3, h4, hk, fun t => φ t + 1 / 2, by fun_prop,
      fun t => ?_, fun t => ?_⟩
    · simp only [h6]
      ring
    · have h8 : K 0 (2 * Real.pi * t) = Ψ (e (t, a.re), z₀ * Circle.exp (u 0)) := by
        rw [← T.core, hκ, inv_mul_cancel_left₀ Real.two_pi_pos.ne']
        simp only [Complex.zero_re, Complex.zero_im, h0]
      have h9 : (IsAnnularBand.dualMap e' (e (t, a.re)) : ℂ) = _ := h7 t
      beta_reduce
      rw [h8, h2, h9, ← neg_one_mul, ← Complex.exp_pi_mul_I, ← Complex.exp_add]
      push_cast
      ring_nf
  · have h1 : IsConnected (range fun t : ℝ => e₁ (t, 0))ᶜ := by simpa only [h0] using (hx a.re).1
    obtain ⟨η, h2⟩ := exists_compressedSurface h hE (fun s z => hΨ (s, z)) hS he₁ h1 hu hu0 hu' hκ
    exact ⟨η, z₀⁻¹, h2⟩

end FurtherProofs.InstantonKnot
