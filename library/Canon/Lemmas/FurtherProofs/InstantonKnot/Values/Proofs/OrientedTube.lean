/-
Embedded solid tori in a 3-manifold are tubes of knots.
-/
import Canon.Lemmas.Knot.CoreGeneralPosition
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.GeneralPosition

/-!
# Solid tori and tubes

An embedded solid torus is a tube of its core, which may be taken to preserve orientation.  Some
thin solid torus parallel to it misses a given closed curve.

## Main results

* `InstantonKnot.exists_tube_of_isLocalDiffeomorph`: the tube of a solid torus.
* `InstantonKnot.exists_tube_preservesOrientation`: the tube with an orientation.
* `InstantonKnot.exists_tube_disjoint`: a thin tube off a curve.
-/

open scoped Manifold ContDiff
open Set Function Metric Topology Knot InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N]

/-- **An embedded solid torus is a tube of its core.** -/
theorem exists_tube_of_isLocalDiffeomorph {κ : ℝ × ℂ → N}
    (hκ' : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ κ)
    (hper : ∀ t w, κ (t + 2 * Real.pi, w) = κ (t, w))
    (hinj : ∀ s t w w', κ (s, w) = κ (t, w') → w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    ∃ (K : Link (𝓡 3) N 1) (T : Tube K), ∀ p, T 0 p = κ p := by
  have hκ : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ κ := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hκ'
  have h1 : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞ fun t : ℝ => (t, (0 : ℂ)) :=
    contMDiff_id.prodMk contMDiff_const
  have h2 : ∀ p, Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) κ p) := fun p =>
    ((hκ p).mfderivToContinuousLinearEquiv (by simp)).injective
  let K : Link (𝓡 3) N 1 :=
    { toFun := fun _ t => κ (t, 0)
      contMDiff' := fun _ => hκ.contMDiff.comp h1
      periodic' := fun _ t => hper t 0
      mfderiv_ne_zero' := fun _ t h0 => by
        rw [show (fun t : ℝ => κ (t, 0)) = κ ∘ fun t => (t, 0) from rfl, mfderiv_comp t
          (hκ.contMDiff.mdifferentiableAt (by simp)) (h1.mdifferentiableAt (by simp)),
          mfderiv_prod_left] at h0
        have h3 := h2 (t, 0) ((DFunLike.congr_fun h0 (1 : ℝ)).trans (map_zero _).symm)
        exact one_ne_zero (congrArg Prod.fst h3)
      injective' := fun _ _ s t h => ⟨Subsingleton.elim _ _, (hinj s t 0 0 h).2⟩ }
  exact ⟨K, ⟨fun _ => κ, fun _ => hκ.contMDiff, fun _ => hper, fun _ => h2, fun _ _ s t w w' h =>
    ⟨Subsingleton.elim _ _, hinj s t w w' h⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

/-- **An embedded solid torus is an oriented tube of its core**, if need be with its discs turned
over. -/
theorem exists_tube_preservesOrientation (o : Manifold.Orientation (𝓡 3) N) {κ : ℝ × ℂ → N}
    (hκ : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ κ)
    (hper : ∀ t w, κ (t + 2 * Real.pi, w) = κ (t, w))
    (hinj : ∀ s t w w', κ (s, w) = κ (t, w') → w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    ∃ (σ : ℝ) (K : Link (𝓡 3) N 1) (T : Tube K), σ ≠ 0 ∧ T.PreservesOrientation o ∧
      ∀ t w, T 0 (t, w) = κ (t, ⟨w.re, σ * w.im⟩) := by
  have hb := ((hκ 0).mfderivToContinuousLinearEquiv (by simp)).bijective
  rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
    Manifold3.stdOrientationRealComplex) o hb with h | h
  · obtain ⟨K, T, hT⟩ := exists_tube_of_isLocalDiffeomorph hκ hper hinj
    refine ⟨1, K, T, one_ne_zero, (T.preservesOrientation_iff_forall_exists o).2 fun i => ⟨0, ?_⟩,
      fun t w => by simp [hT]⟩
    rw [Subsingleton.elim i 0, show T 0 = κ from funext hT]
    exact h
  · let A : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr Complex.conjCLE
    have hA : ∀ t w, A (t, w) = (t, ⟨w.re, -1 * w.im⟩) := fun t w =>
      Prod.ext rfl (Complex.ext rfl (neg_one_mul _).symm)
    obtain ⟨K, T, hT⟩ := exists_tube_of_isLocalDiffeomorph (κ := κ ∘ A) (fun p =>
      (A.toDiffeomorph.isLocalDiffeomorph p).comp _ _ (hκ _)) (fun t w => hper t _)
      fun s t w w' h => ⟨Complex.conjCLE.injective (hinj _ _ _ _ h).1, (hinj _ _ _ _ h).2⟩
    refine ⟨-1, K, T, by norm_num, (T.preservesOrientation_iff_forall_exists o).2 fun i =>
      ⟨0, ?_⟩, fun t w => by rw [hT, comp_apply, hA]⟩
    rw [Subsingleton.elim i 0, show T 0 = κ ∘ A from funext hT]
    have h1 : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex).PreservesAt (-(Manifold.Orientation.ofModel
          𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)) A 0 := by
      refine (Manifold.exists_linearEquiv_mfderiv_map_eq_iff _ 0 _ _).2 (Or.inr ⟨?_, rfl⟩)
      rw [A.fderiv]
      have h2 : ((A : ℝ × ℂ →L[ℝ] ℝ × ℂ) : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ) =
          LinearMap.prodMap LinearMap.id Complex.conjAe.toLinearMap := by
        ext p <;> simp [A]
      rw [h2, LinearMap.det_prodMap, LinearMap.det_id, Complex.det_conjAe]
      norm_num
    have h2 := Manifold.Orientation.preservesAt_neg_neg_iff.2 h
    rw [Manifold.Orientation.neg_neg] at h2
    exact Manifold.Orientation.PreservesAt.comp (x := 0) ((map_zero A).symm ▸ h2) h1
      (hκ.contMDiff.mdifferentiableAt (by simp)) A.differentiableAt.mdifferentiableAt

/-- **A thin solid torus off a curve**, parallel to a given one. -/
theorem exists_tube_disjoint {o : Manifold.Orientation (𝓡 3) N} {K : Link (𝓡 3) N 1} {T : Tube K}
    (hT : T.PreservesOrientation o) {θ : N → ℂ} {w : Set N} (hw : IsTransverseCurve (𝓡 3) θ w) :
    ∃ (a : ℂ) (r : ℝ) (K' : Link (𝓡 3) N 1) (T' : Tube K'), 0 < r ∧ T'.PreservesOrientation o ∧
      (∀ t v, T' 0 (t, v) = T 0 (t, a + r • v)) ∧ Disjoint w (solidTorus (T' 0)) := by
  obtain ⟨n, c, -, -, hcurve, -⟩ := hw
  have hS : ∀ k, IsClosed {w | ∃ t, T 0 (t, w) ∈ range (c k)} := fun k => by
    have h1 : IsClosed {p : Icc (0 : ℝ) (2 * Real.pi) × ℂ | T 0 (p.1, p.2) ∈ range (c k)} :=
      (isCompact_range (c k).contMDiff.continuous).isClosed.preimage ((T.continuous 0).comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    convert isClosedMap_snd_of_compactSpace _ h1
    ext w
    constructor
    · rintro ⟨t, ht⟩
      obtain ⟨u, hu, htu⟩ := Periodic.exists_mem_Ico₀ (f := fun t => T 0 (t, w))
        (fun t => T.periodic 0 t w) Real.two_pi_pos t
      exact ⟨(⟨u, Ico_subset_Icc_self hu⟩, w), (show T 0 (u, w) ∈ _ from htu ▸ ht), rfl⟩
    · rintro ⟨⟨t, w⟩, ht, rfl⟩
      exact ⟨t, ht⟩
  obtain ⟨a, ha⟩ := (dense_iInter_of_isOpen (fun k => (hS k).isOpen_compl) fun k =>
    dense_compl_disc (I := 𝓡 1) (by simp) T 0 (c k).contMDiff).nonempty
  obtain ⟨r, hr, hrS⟩ := Metric.isOpen_iff.1 (isOpen_iInter_of_finite fun k => (hS k).isOpen_compl)
    a ha
  have hr0 : (0 : ℝ) < r / 2 := half_pos hr
  let A : (ℝ × ℂ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℂ), 𝓘(ℝ, ℝ × ℂ)⟯ (ℝ × ℂ) :=
    { toFun := fun p => (p.1, a + (r / 2) • p.2)
      invFun := fun p => (p.1, (r / 2)⁻¹ • (p.2 - a))
      left_inv := fun p => by simp only [add_sub_cancel_left, inv_smul_smul₀ hr0.ne']
      right_inv := fun p => by simp only [smul_inv_smul₀ hr0.ne', add_sub_cancel]
      contMDiff_toFun := (contDiff_fst.prodMk
        (contDiff_const.add (contDiff_snd.const_smul _))).contMDiff
      contMDiff_invFun := (contDiff_fst.prodMk
        ((contDiff_snd.sub contDiff_const).const_smul _)).contMDiff }
  have h1 : ∀ t w, (T 0 ∘ A) (t + 2 * Real.pi, w) = (T 0 ∘ A) (t, w) := fun t w =>
    T.periodic 0 t _
  have h2 : ∀ s t w w', (T 0 ∘ A) (s, w) = (T 0 ∘ A) (t, w') →
      w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := fun s t w w' h => by
    obtain ⟨-, h3, h4⟩ := T.injective h
    exact ⟨smul_right_injective ℂ hr0.ne' (add_left_cancel h3), h4⟩
  obtain ⟨K', T', hT'⟩ := exists_tube_of_isLocalDiffeomorph (κ := T 0 ∘ A) (fun p =>
    (A.isLocalDiffeomorph p).comp _ _ (T.isLocalDiffeomorphAt_self 0 _)) h1 h2
  have hAo : ∀ p, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex) A p := fun p => by
    have hd : HasFDerivAt A ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        ((r / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℂ)) p :=
      HasFDerivAt.prodMk (f₁ := fun p : ℝ × ℂ => p.1) hasFDerivAt_fst
        (((hasFDerivAt_snd (p := p)).const_smul (r / 2)).const_add a)
    refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
    rw [hd.fderiv]
    have h3 : (((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        ((r / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℂ) : ℝ × ℂ →L[ℝ] ℝ × ℂ) :
          ℝ × ℂ →ₗ[ℝ] ℝ × ℂ) = LinearMap.prodMap LinearMap.id ((r / 2 : ℝ) • LinearMap.id) := by
      ext p <;> simp
    rw [ContinuousLinearMap.det, h3, LinearMap.det_prodMap, LinearMap.det_id, LinearMap.det_smul,
      LinearMap.det_id, Complex.finrank_real_complex]
    positivity
  refine ⟨a, r / 2, K', T', hr0, fun i p => ?_, fun t v => hT' _, ?_⟩
  · rw [Subsingleton.elim i 0, show T' 0 = T 0 ∘ A from funext hT']
    exact (hT 0 _).comp (hAo p) ((T.isLocalDiffeomorphAt_self 0 _).mdifferentiableAt (by simp))
      (A.contMDiff.mdifferentiableAt (by simp))
  · rw [hcurve, disjoint_iUnion_left]
    rintro k
    refine Set.disjoint_left.2 ?_
    rintro _ hx ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    rw [hT'] at hx
    refine mem_iInter.1 (hrS (?_ : a + (r / 2) • w ∈ ball a r)) k ⟨t, hx⟩
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr0.le]
    nlinarith [mem_closedBall_zero_iff.1 hw]

end FurtherProofs.InstantonKnot
