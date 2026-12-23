/-
A surface which crosses the unit sphere of space in one circle is made flat outside the ball.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.FlatBall.RadialFamily
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.FlatBall.SphereCircle
import Canon.Lemmas.Manifold.LevelFamily

/-!
# Surfaces which cross the unit sphere in one circle

A smooth function of space with regular zeros on the unit sphere, which form one circle there, has
just outside the unit ball the sign of the third coordinate, after a diffeomorphism which keeps the
norm.

## Main results

* `FloerNaturality.FlatBall.exists_diffeomorph_sign`.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Metric Module Function Filter Topology

noncomputable section

namespace FloerNaturality.FlatBall

/-- Euclidean space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of space. -/
private abbrev S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- The zeros of a function on the unit sphere which are regular on it are regular on the spheres
of slightly larger radius. -/
theorem exists_forall_regular {κ : EuclideanSpace ℝ (Fin 3) → ℝ} (hκ : ContDiff ℝ ∞ κ)
    (hreg : ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ = 1 → κ x = 0 →
      ∃ v, ⟪x, v⟫ = 0 ∧ fderiv ℝ κ x v ≠ 0) :
    ∃ δ > 0, ∀ x : EuclideanSpace ℝ (Fin 3), 1 ≤ ‖x‖ → ‖x‖ ≤ 1 + δ → κ x = 0 →
      ∃ v, ⟪x, v⟫ = 0 ∧ fderiv ℝ κ x v ≠ 0 := by
  set B : Set E3 := {x | κ x = 0} ∩
    ⋂ v : E3, {x | fderiv ℝ κ x (‖x‖ ^ 2 • v - ⟪x, v⟫ • x) = 0}
  have hfd : Continuous (fderiv ℝ κ) := hκ.continuous_fderiv (by simp)
  have hB : IsClosed B := (isClosed_eq hκ.continuous continuous_const).inter
    (isClosed_iInter fun v => isClosed_eq (hfd.clm_apply (by fun_prop)) continuous_const)
  have hdisj : Disjoint (sphere (0 : E3) 1) B := by
    rw [disjoint_left]
    rintro x hx ⟨hx0, hxv⟩
    rw [mem_sphere_zero_iff_norm] at hx
    obtain ⟨v, hv, hv0⟩ := hreg x hx hx0
    refine hv0 ?_
    simpa [hx, hv] using mem_iInter.1 hxv v
  obtain ⟨δ, hδ, hδB⟩ := (isCompact_sphere (0 : E3) 1).exists_cthickening_subset_open
    hB.isOpen_compl (subset_compl_iff_disjoint_right.2 hdisj)
  refine ⟨δ, hδ, fun x h1 h2 hx0 => ?_⟩
  have hx : x ∉ B := hδB (mem_cthickening_of_dist_le x (‖x‖⁻¹ • x) δ _ (by
    have : ‖x‖ ≠ 0 := by linarith
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ this]) (by
    have hx : 0 < ‖x‖ := by linarith
    rw [dist_eq_norm, show x - ‖x‖⁻¹ • x = (1 - ‖x‖⁻¹) • x by rw [sub_smul, one_smul], norm_smul,
      Real.norm_of_nonneg (sub_nonneg.2 (inv_le_one_of_one_le₀ h1)), sub_mul,
      inv_mul_cancel₀ hx.ne']
    linarith))
  have h3 : ¬ ∀ v, fderiv ℝ κ x (‖x‖ ^ 2 • v - ⟪x, v⟫ • x) = 0 := fun h =>
    hx ⟨hx0, mem_iInter.2 h⟩
  push Not at h3
  obtain ⟨v, hv⟩ := h3
  refine ⟨_, ?_, hv⟩
  rw [inner_sub_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
  ring

/-- **A surface which crosses the unit sphere in one circle is made flat outside the ball** by a
diffeomorphism which keeps the norm. -/
theorem exists_diffeomorph_sign {κ : EuclideanSpace ℝ (Fin 3) → ℝ} (hκ : ContDiff ℝ ∞ κ)
    (hreg : ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ = 1 → κ x = 0 →
      ∃ v, ⟪x, v⟫ = 0 ∧ fderiv ℝ κ x v ≠ 0)
    {γ : Circle → EuclideanSpace ℝ (Fin 3)} (hγ : Continuous γ) (hinj : Injective γ)
    (hγκ : ∀ x, ‖x‖ = 1 ∧ κ x = 0 ↔ x ∈ range γ) :
    ∃ (A : EuclideanSpace ℝ (Fin 3) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin 3)) (δ : ℝ), 0 < δ ∧
      (∀ y, ‖A y‖ = ‖y‖) ∧
      ∀ y, 1 ≤ ‖y‖ → ‖y‖ ≤ 1 + δ → SignType.sign (κ (A y)) = SignType.sign (y 2) := by
  obtain ⟨δ, hδ, hδreg⟩ := exists_forall_regular hκ hreg
  -- the function on the spheres
  set H : ℝ → S2 → ℝ := fun t x => κ ((1 + δ * t) • (x : E3)) with hH
  have hcoe : ContMDiff (𝓡 2) 𝓘(ℝ, E3) ∞ ((↑) : S2 → E3) := contMDiff_coe_sphere
  have hHs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ (uncurry H) := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × E3) ∞ fun p : ℝ × S2 => (p.1, (p.2 : E3)) :=
      contMDiff_fst.prodMk_space (hcoe.comp contMDiff_snd)
    have h2 : ContDiff ℝ ∞ fun p : ℝ × E3 => κ ((1 + δ * p.1) • p.2) := by fun_prop
    exact h2.contMDiff.comp h1
  have hHreg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, H t x = 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (H t) x ≠ 0 := by
    intro t ht x hx h0
    have hr : 0 < 1 + δ * t := by have := mul_nonneg hδ.le ht.1; linarith
    have hn : ‖(1 + δ * t) • (x : E3)‖ = 1 + δ * t := by
      rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hr.le]
    obtain ⟨v, hv, hv0⟩ := hδreg ((1 + δ * t) • (x : E3))
      (by rw [hn]; have := mul_nonneg hδ.le ht.1; linarith)
      (by rw [hn]; have := mul_le_mul_of_nonneg_left ht.2 hδ.le; linarith) hx
    obtain ⟨u, hu⟩ : v ∈ (mvfderiv (𝓡 2) ((↑) : S2 → E3) x).range := by
      rw [range_mvfderiv_subtypeVal (n := 2) x, Submodule.mem_orthogonal_singleton_iff_inner_right]
      rw [inner_smul_left] at hv
      exact (mul_eq_zero.1 hv).resolve_left (by simpa using hr.ne')
    have hlin : HasFDerivAt (fun y : E3 => (1 + δ * t) • y)
        ((1 + δ * t) • ContinuousLinearMap.id ℝ E3) (x : E3) :=
      ((1 + δ * t) • ContinuousLinearMap.id ℝ E3).hasFDerivAt
    have hK : HasFDerivAt (fun y : E3 => κ ((1 + δ * t) • y))
        ((fderiv ℝ κ ((1 + δ * t) • (x : E3))).comp
          ((1 + δ * t) • ContinuousLinearMap.id ℝ E3)) (x : E3) :=
      ((hκ.differentiable (by simp) _).hasFDerivAt).comp _ hlin
    have h1 : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (H t) x = (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ)
        (fun y : E3 => κ ((1 + δ * t) • y)) (x : E3)).comp
          (mfderiv (𝓡 2) 𝓘(ℝ, E3) ((↑) : S2 → E3) x) :=
      mfderiv_comp x hK.differentiableAt.mdifferentiableAt (hcoe.mdifferentiableAt (by simp))
    have h2 := DFunLike.congr_fun (h1.symm.trans h0) u
    rw [mfderiv_eq_fderiv, hK.fderiv] at h2
    have h3 : (1 + δ * t) * fderiv ℝ κ ((1 + δ * t) • (x : E3)) v = 0 := by
      rw [← smul_eq_mul, ← map_smul, ← hu]
      exact h2
    exact hv0 ((mul_eq_zero.1 h3).resolve_left hr.ne')
  obtain ⟨ψ, hψ, hψ0, -, hψH⟩ := Manifold.exists_diffeomorph_family_keeping_levels hHs
    (isClosed_singleton (x := (0 : ℝ))) (fun t _ x _ => BoundarylessManifold.isInteriorPoint' x)
    fun t ht x hx => hHreg t ht x hx
  have hsign : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, SignType.sign (H t (ψ t x)) = SignType.sign (H 0 x) := by
    intro t ht x
    obtain ⟨h1, h2, h3⟩ := hψH t ht 0 rfl x
    rcases lt_trichotomy (H 0 x) 0 with h | h | h
    · rw [sign_neg h, sign_neg (not_le.1 fun h' => h.not_ge (h3.1 h'))]
    · rw [h, h1.2 h]
    · rw [sign_pos h, sign_pos (not_le.1 fun h' => h.not_ge (h2.1 h'))]
  -- the circle on the unit sphere
  have hH0 : ∀ x : S2, H 0 x = κ x := fun x => by simp [H]
  have hγ1 : ∀ ζ, γ ζ ∈ sphere (0 : E3) 1 := fun ζ =>
    mem_sphere_zero_iff_norm.2 ((hγκ _).2 (mem_range_self ζ)).1
  obtain ⟨φ, hφ, hφs⟩ := exists_isotopy_sign (f := H 0)
    (hHs.comp (contMDiff_const.prodMk contMDiff_id)) (hHreg 0 (left_mem_Icc.2 zero_le_one))
    (γ := fun ζ => ⟨γ ζ, hγ1 ζ⟩) (hγ.subtype_mk _)
    (fun a b h => hinj (congrArg Subtype.val h)) fun x => by
      rw [hH0]
      have := hγκ (x : E3)
      rw [norm_eq_of_mem_sphere] at this
      simp only [true_and] at this
      rw [this]
      exact ⟨fun ⟨ζ, h⟩ => ⟨ζ, Subtype.ext h⟩, fun ⟨ζ, h⟩ => ⟨ζ, congrArg Subtype.val h⟩⟩
  obtain ⟨Ψ, hΨ, hΨ0, hΨ1⟩ := hφ.exists_family
  -- both families follow the radius
  set T : ℝ → ℝ := fun r => Real.smoothTransition (4 * r - 3) * ((r - 1) / δ)
  have hT : ContDiff ℝ ∞ T :=
    ((Real.smoothTransition.contDiff (n := ⊤)).comp (by fun_prop)).mul (by fun_prop)
  have hσ : ContDiff ℝ ∞ fun r : ℝ => Real.smoothTransition (4 * r - 1) :=
    (Real.smoothTransition.contDiff (n := ⊤)).comp (by fun_prop)
  obtain ⟨Φ, hΦ⟩ := exists_radial_diffeomorph
    (θ := fun r => (Ψ (Real.smoothTransition (4 * r - 1))).trans (ψ (T r))) (r₀ := 1 / 4)
    (hψ.comp ((hT.contMDiff.comp contMDiff_fst).prodMk
      (hΨ.comp ((hσ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)))) (by norm_num)
    (fun r hr x => by
      have h1 : Real.smoothTransition (4 * r - 1) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      have h2 : T r = 0 := by
        simp only [T]
        rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
      rw [h1, h2, Diffeomorph.coe_trans, comp_apply, hΨ0, hψ0]) pole
  have hΦn : ∀ y, ‖Φ y‖ = ‖y‖ := fun y => by
    rcases eq_or_ne y 0 with rfl | hy
    · have := hΦ 0 le_rfl pole
      rw [zero_smul, zero_smul] at this
      rw [this]
    · conv_lhs => rw [← Manifold.SphereCone.norm_smul_radial pole hy, hΦ _ (norm_nonneg y)]
      rw [norm_smul, norm_norm, norm_eq_of_mem_sphere, mul_one]
  have hΦs : ∀ y, 1 ≤ ‖y‖ → ‖y‖ ≤ 1 + δ → SignType.sign (κ (Φ y)) =
      SignType.sign (H 0 (φ (Manifold.SphereCone.radial pole y))) := fun y h1 h2 => by
    have hy : y ≠ 0 := norm_pos_iff.1 (by linarith)
    have h3 : Real.smoothTransition (4 * ‖y‖ - 1) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    have h4 : T ‖y‖ = (‖y‖ - 1) / δ := by
      simp only [T]
      rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul]
    have ht : T ‖y‖ ∈ Icc (0 : ℝ) 1 := by
      rw [h4]
      exact ⟨div_nonneg (by linarith) hδ.le, (div_le_one hδ).2 (by linarith)⟩
    rw [← hsign _ ht]
    conv_lhs => rw [← Manifold.SphereCone.norm_smul_radial pole hy, hΦ _ (norm_nonneg y)]
    show SignType.sign (κ (‖y‖ • (ψ (T ‖y‖) (Ψ (Real.smoothTransition (4 * ‖y‖ - 1)) _) : E3))) =
      SignType.sign (κ ((1 + δ * T ‖y‖) • (ψ (T ‖y‖) (φ _) : E3)))
    rw [h3, hΨ1, show 1 + δ * T ‖y‖ = ‖y‖ by rw [h4]; field_simp; ring]
  have hrad : ∀ y : E3, 1 ≤ ‖y‖ → SignType.sign ((Manifold.SphereCone.radial pole y : E3) 2) =
      SignType.sign (y 2) := fun y h1 => by
    have hy : 0 < ‖y‖ := by linarith
    rw [Manifold.SphereCone.coe_radial _ (norm_pos_iff.1 hy)]
    show SignType.sign (‖y‖⁻¹ * y 2) = _
    rw [sign_mul, sign_pos (inv_pos.2 hy), one_mul]
  rcases hφs with h | h
  · exact ⟨Φ, δ, hδ, hΦn, fun y h1 h2 => by rw [hΦs y h1 h2, h, hrad y h1]⟩
  · refine ⟨(ContinuousLinearEquiv.neg ℝ (M := E3)).toDiffeomorph.trans Φ, δ, hδ, fun y => ?_,
      fun y h1 h2 => ?_⟩
    · show ‖Φ (-y)‖ = ‖y‖
      rw [hΦn, norm_neg]
    · show SignType.sign (κ (Φ (-y))) = _
      rw [← norm_neg] at h1 h2
      rw [hΦs _ h1 h2, h, hrad _ h1]
      show -SignType.sign (-(y 2)) = _
      rw [Left.sign_neg, neg_neg]

end FloerNaturality.FlatBall

end
