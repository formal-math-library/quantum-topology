/-
An inversion of the three-sphere which is radially affine near a round sphere.
-/
import Canon.Bridge.Proofs.KneserMilnor.Bound
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Moves
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Systems.BallMoves
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Systems.Round
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Reflection

/-!
# Inversions of the three-sphere

In a copy of space in the three-sphere, about any point as the point at infinity, a diffeomorphism
exchanges the two sides of the sphere of radius one half and is `r ↦ 1 - r` along the rays near
it; another one reflects the copy of space.

## Main results

* `HandleCalculus.Calculus.exists_inversion`
-/

open Set Metric Filter Function Topology Module
open scoped Manifold ContDiff RealInnerProductSpace
open Canon (SphereThree)

noncomputable section

namespace HandleCalculus.Calculus

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of space. -/
private abbrev S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- A copy of space in the three-sphere about a point, its mirror, and the exact inversion in the
sphere of radius one half. -/
private theorem exists_mirrors (p : SphereThree) :
    ∃ S : E3 → SphereThree, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ S ∧ Injective S ∧ range S = {p}ᶜ ∧
      ∃ R ρ : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree,
        (∀ u : E3, u ≠ 0 → R (S u) = S ((4 * ‖u‖ ^ 2)⁻¹ • u)) ∧ R p = S 0 ∧ R (S 0) = p ∧
        ∀ u, ρ (S u) = S (flipSpace u) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  set U : (ℝ ∙ (p : EuclideanSpace ℝ (Fin 4)))ᗮ ≃ₗᵢ[ℝ] E3 :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton 3 (ne_zero_of_mem_unit_sphere p)).repr
  set e := stereographic' 3 p
  have he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ SphereThree :=
    IsManifold.subset_maximalAtlas ⟨p, rfl⟩
  have ht : e.target = univ := stereographic'_target p
  let Θ : PartialDiffeomorph (𝓡 3) (𝓡 3) E3 SphereThree ∞ :=
    { toPartialEquiv := e.toPartialEquiv.symm
      open_source := e.open_target
      open_target := e.open_source
      contMDiffOn_toFun := contMDiffOn_symm_of_mem_maximalAtlas he
      contMDiffOn_invFun := contMDiffOn_of_mem_maximalAtlas he }
  let four : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3 :=
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (4 : ℝ) four_ne_zero)).toDiffeomorph
  have hfour : ∀ u, four u = (4 : ℝ) • u := fun u => rfl
  have hsymm : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e.symm := fun u =>
    ⟨Θ, by show u ∈ e.target; rw [ht]; trivial, fun _ _ => rfl⟩
  set w : E3 → EuclideanSpace ℝ (Fin 4) := fun u => (U.symm ((4 : ℝ) • u) : EuclideanSpace ℝ (Fin 4))
  set S : E3 → SphereThree := fun u => e.symm ((4 : ℝ) • u)
  have hS : ∀ u, (S u : EuclideanSpace ℝ (Fin 4)) = (‖w u‖ ^ 2 + 4)⁻¹ • (4 : ℝ) • w u +
      (‖w u‖ ^ 2 + 4)⁻¹ • (‖w u‖ ^ 2 - 4) • (p : EuclideanSpace ℝ (Fin 4)) := fun u =>
    stereographic'_symm_apply p _
  have hw : ∀ u, ‖w u‖ = 4 * ‖u‖ := fun u => by
    show ‖U.symm ((4 : ℝ) • u)‖ = _
    rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have horth : ∀ u, ⟪(p : EuclideanSpace ℝ (Fin 4)), w u⟫ = 0 := fun u =>
    Submodule.mem_orthogonal_singleton_iff_inner_right.1 (U.symm _).2
  have hsl : ∀ (a : ℝ) u, w (a • u) = a • w u := fun a u => by
    simp only [w, smul_comm (4 : ℝ) a, map_smul, Submodule.coe_smul]
  have hiso : ∀ A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4),
      (∀ x, A (A x) = x) → ∃ R : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree,
        ∀ x, (R x : EuclideanSpace ℝ (Fin 4)) = A x := fun A hA => by
    refine ⟨⟨(Canon.sphereIsometryMap (n := 3) A).toEquiv, Canon.contMDiff_sphereIsometryMap A, ?_⟩,
      fun x => rfl⟩
    have h : ⇑(Canon.sphereIsometryMap (n := 3) A).toEquiv.symm =
        Canon.sphereIsometryMap (n := 3) A := funext fun x => Subtype.ext (by
      show A.symm x.1 = A x.1
      rw [A.symm_apply_eq, hA])
    rw [h]
    exact Canon.contMDiff_sphereIsometryMap A
  obtain ⟨R, hR⟩ := hiso _ (ℝ ∙ (p : EuclideanSpace ℝ (Fin 4)))ᗮ.reflection_reflection
  set e₂ : E3 := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  set z : EuclideanSpace ℝ (Fin 4) := (U.symm e₂ : EuclideanSpace ℝ (Fin 4))
  obtain ⟨ρ, hρ⟩ := hiso _ (ℝ ∙ z)ᗮ.reflection_reflection
  have hRp : ∀ u, (ℝ ∙ (p : EuclideanSpace ℝ (Fin 4)))ᗮ.reflection (w u) = w u := fun u =>
    Submodule.reflection_mem_subspace_eq_self (U.symm _).2
  have hRp' : (ℝ ∙ (p : EuclideanSpace ℝ (Fin 4)))ᗮ.reflection (p : EuclideanSpace ℝ (Fin 4)) =
      -(p : EuclideanSpace ℝ (Fin 4)) :=
    Submodule.reflection_orthogonalComplement_singleton_eq_neg _
  have hzp : (ℝ ∙ z)ᗮ.reflection (p : EuclideanSpace ℝ (Fin 4)) = p := by
    refine Submodule.reflection_mem_subspace_eq_self
      (Submodule.mem_orthogonal_singleton_iff_inner_left.2 ?_)
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (U.symm e₂).2
  have hzw : ∀ u, (ℝ ∙ z)ᗮ.reflection (w u) = w (flipSpace u) := fun u => by
    have hz1 : ‖z‖ = 1 := by
      show ‖U.symm e₂‖ = 1
      simp [e₂]
    have hi : ⟪z, w u⟫ = ⟪e₂, (4 : ℝ) • u⟫ := U.symm.inner_map_map _ _
    have he₂ : ‖(EuclideanSpace.single (2 : Fin 3) (1 : ℝ))‖ = 1 := by simp
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, hi]
    simp only [w, flipSpace, e₂]
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
    simp only [z, e₂, hz1, he₂, two_smul, map_add, Submodule.coe_add, map_sub, map_smul, map_neg, inner_smul_right, Submodule.coe_sub,
      Submodule.coe_smul, Submodule.coe_neg, RCLike.ofReal_real_eq_id, id_eq]
    module
  have hp0 : R p = S 0 := Subtype.ext (by
    rw [hR, hRp', hS]
    simp [w, ← smul_assoc])
  refine ⟨S, fun u => IsLocalDiffeomorphAt.comp _ _ (four.isLocalDiffeomorph u) (hsymm _),
    fun a b hab => smul_right_injective E3 (four_ne_zero : (4 : ℝ) ≠ 0)
      (e.symm.injOn (by simp [ht]) (by simp [ht]) hab),
    ?_, R, ρ, fun u hu => ?_, hp0, ?_, fun u => ?_⟩
  · show range (e.symm ∘ four) = _
    rw [range_comp, (show Surjective four from four.surjective).range_eq, ← ht]
    exact e.symm.image_source_eq_target.trans (stereographic'_source p)
  · have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
    refine Subtype.ext ?_
    rw [hR, hS, hS, map_add, map_smul, map_smul, map_smul, map_smul, hRp, hRp', hsl, norm_smul,
      hw, norm_inv, Real.norm_of_nonneg (by positivity)]
    match_scalars <;> field_simp <;> ring
  · refine Subtype.ext ?_
    rw [hR, ← hp0, hR, Submodule.reflection_reflection]
  · refine Subtype.ext ?_
    rw [hρ, hS, hS, map_add, map_smul, map_smul, map_smul, map_smul, hzp, hzw]
    have : ‖w (flipSpace u)‖ = ‖w u‖ := by rw [hw, hw, LinearIsometryEquiv.norm_map]
    rw [this]

/-- The correction of the height makes the inversion affine along the rays. -/
private theorem exists_straightening {S : E3 → SphereThree}
    (hS : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ S) (hSi : Injective S) :
    ∃ (K : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree) (η : ℝ),
      Canon.IsIsotopicToIdIn (𝓡 3) (S '' {0}ᶜ) K ∧ 0 < η ∧
      (∀ v : S2, K (S ((1 / 2 : ℝ) • (v : E3))) = S ((1 / 2 : ℝ) • (v : E3))) ∧
      ∀ (v : S2) (r : ℝ), |r - 1 / 2| < η →
        K (S ((1 / (4 * r)) • (v : E3))) = S ((1 - r) • (v : E3)) := by
  set d : S2 × ℝ → SphereThree := fun q => S ((Real.exp q.2 / 2) • (q.1 : E3))
  have hd : IsSphereChart d := by
    have hP : IsSphereChart fun q : S2 × ℝ => Real.exp q.2 • (q.1 : E3) :=
      ⟨KneserMilnor.isLocalDiffeomorph_radial, fun q q' h => by
        have hn : q.2 = q'.2 := by
          have := congrArg norm h
          simpa [norm_smul] using this
        exact Prod.ext (Subtype.ext (smul_right_injective E3 (Real.exp_pos q.2).ne'
          (h.trans (by rw [hn])))) hn⟩
    have hlog : d = S ∘ (fun q : S2 × ℝ => Real.exp q.2 • (q.1 : E3)) ∘
        lineReparam 1 (-Real.log 2) one_ne_zero := by
      funext q
      simp only [d, comp_apply, lineReparam_apply, one_mul, ← sub_eq_add_neg, Real.exp_sub,
        Real.exp_log (two_pos : (0 : ℝ) < 2)]
    rw [hlog]
    exact (hP.comp_reparam _).comp hSi.injOn (subset_univ _) fun x _ => hS x
  have hd0 : range d ⊆ S '' {0}ᶜ := by
    rintro _ ⟨q, rfl⟩
    exact mem_image_of_mem S (smul_ne_zero (by positivity) (ne_zero_of_mem_unit_sphere q.1))
  let τ : ℝ → ℝ := fun s => Real.log (2 - Real.exp (-s))
  let O : Set ℝ := Ioi (-(1 / 4))
  have hτpos : ∀ s ∈ O, 0 < 2 - Real.exp (-s) := fun s hs => by
    have h1 : Real.exp (-s) < Real.exp (1 / 4) :=
      Real.exp_lt_exp.2 (neg_lt.1 (mem_Ioi.1 hs))
    have h2 : Real.exp (1 / 4 : ℝ) * Real.exp (-(1 / 4)) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith [Real.add_one_le_exp (-(1 / 4) : ℝ), Real.exp_pos (1 / 4 : ℝ)]
  let G : ℝ × (S2 × ℝ) → S2 × ℝ := fun q => (q.2.1, (1 - q.1) * q.2.2 + q.1 * τ q.2.2)
  have hτd : ∀ s ∈ O, HasDerivAt τ (Real.exp (-s) / (2 - Real.exp (-s))) s := fun s hs => by
    have h1 : HasDerivAt (fun x => 2 - Real.exp (-x)) (Real.exp (-s)) s := by
      simpa using ((hasDerivAt_neg s).exp).const_sub 2
    exact h1.log (hτpos s hs).ne'
  have hG1 : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ s ∈ O, HasDerivAt (fun x => (1 - σ) * x + σ * τ x)
      ((1 - σ) + σ * (Real.exp (-s) / (2 - Real.exp (-s)))) s ∧
      0 < (1 - σ) + σ * (Real.exp (-s) / (2 - Real.exp (-s))) := fun σ hσ s hs => by
    refine ⟨by simpa using ((hasDerivAt_id s).const_mul (1 - σ)).fun_add ((hτd s hs).const_mul σ),
      ?_⟩
    have := div_pos (Real.exp_pos (-s)) (hτpos s hs)
    rcases hσ.1.eq_or_lt with h | h
    · simp [← h]
    · nlinarith [hσ.2, mul_pos h this]
  have hGs : ∀ σ ∈ Icc (0 : ℝ) 1, StrictMonoOn (fun x => (1 - σ) * x + σ * τ x) O :=
    fun σ hσ => strictMonoOn_of_deriv_pos (convex_Ioi _)
      (fun x hx => (hG1 σ hσ x hx).1.continuousAt.continuousWithinAt) fun x hx => by
        rw [interior_Ioi] at hx
        rw [(hG1 σ hσ x hx).1.deriv]
        exact (hG1 σ hσ x hx).2
  have hGsm : ContMDiffOn (𝓘(ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ G
      (Icc (0 : ℝ) 1 ×ˢ (univ ×ˢ O)) := by
    have hs : ContMDiff (𝓘(ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ) ∞
        (fun q : ℝ × (S2 × ℝ) => q.1) := contMDiff_fst
    have ht : ContMDiff (𝓘(ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ) ∞
        (fun q : ℝ × (S2 × ℝ) => q.2.2) := contMDiff_snd.comp contMDiff_snd
    have hτs : ContDiffOn ℝ ∞ τ O := (contDiffOn_const.sub
      (Real.contDiff_exp.comp contDiff_neg).contDiffOn).log fun x hx => (hτpos x hx).ne'
    exact (contMDiff_fst.comp contMDiff_snd).contMDiffOn.prodMk
      ((((contMDiff_const.sub hs).mul ht).contMDiffOn).add
        (hs.contMDiffOn.mul (hτs.contMDiffOn.comp ht.contMDiffOn fun q hq => hq.2.2)))
  obtain ⟨K, hK, hKe⟩ := hd.exists_isIsotopicToIdIn_family (isOpen_univ.prod isOpen_Ioi) hGsm
    (isCompact_univ.prod (isCompact_Icc (a := -(1 / 8 : ℝ)) (b := 1 / 8)))
    (prod_mono subset_rfl fun x hx => mem_Ioi.2 (lt_of_lt_of_le (by norm_num) hx.1))
    (fun σ hσ x hx y hy h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      exact Prod.ext h1 ((hGs σ hσ).injOn (mem_Ioi.2 (lt_of_lt_of_le (by norm_num) hx.2.1))
        (mem_Ioi.2 (lt_of_lt_of_le (by norm_num) hy.2.1)) h2))
    (fun σ hσ x hx => by
      obtain ⟨h1, h2⟩ := hG1 σ hσ x.2 (mem_Ioi.2 (lt_of_lt_of_le (by norm_num) hx.2.1))
      have hf := h1.hasFDerivAt.hasMFDerivAt
      have hm : HasMFDerivAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
          (fun y : S2 × ℝ => G (σ, y)) x _ :=
        (hasMFDerivAt_id (I := 𝓡 2) x.1).prodMap (p := x) hf
      refine ⟨hm.mdifferentiableAt, ?_⟩
      rw [hm.mfderiv]
      rintro ⟨a, b⟩ ⟨a', b'⟩ hab
      obtain ⟨ha, hb⟩ := Prod.mk.inj hab
      rw [mfderiv_id] at ha
      rw [h1.hasFDerivAt.hasMFDerivAt.mfderiv] at hb
      exact Prod.ext ha (mul_right_cancel₀ h2.ne' (show b * _ = b' * _ from hb)))
  obtain ⟨Kd, rfl⟩ := hK.exists_diffeomorph
  have hev : ∀ᶠ r in 𝓝 (1 / 2 : ℝ), r ∈ Ioo 0 1 ∧ -Real.log (2 * r) ∈ Ioo (-(1 / 8 : ℝ)) (1 / 8) := by
    refine Eventually.and (Ioo_mem_nhds (by norm_num) (by norm_num)) ?_
    have hcont : ContinuousAt (fun r : ℝ => -Real.log (2 * r)) (1 / 2) :=
      (ContinuousAt.log (by fun_prop) (by norm_num)).neg
    exact hcont.eventually_mem (Ioo_mem_nhds (by norm_num) (by norm_num))
  obtain ⟨η, hη, hηr⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨Kd, η, hK.mono hd0, hη, fun v => ?_, fun v r hr => ?_⟩
  · have h := hKe (v, 0) ⟨mem_univ v, by norm_num, by norm_num⟩
    norm_num [d, G, τ] at h
    exact h
  obtain ⟨⟨hr0, hr1⟩, hl⟩ := hηr (by rwa [Real.dist_eq])
  have h := hKe (v, -Real.log (2 * r)) ⟨mem_univ v, hl.1.le, hl.2.le⟩
  have h2r : 0 < 2 * r := by linarith
  simp only [d, G, τ, sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add,
    Real.exp_log h2r, Real.exp_neg] at h
  rw [inv_inv, Real.exp_log (by linarith : (0 : ℝ) < 2 - 2 * r)] at h
  rw [show 1 / (4 * r) = (2 * r)⁻¹ / 2 by field_simp; norm_num,
    show 1 - r = (2 - 2 * r) / 2 by ring]
  exact h

/-- **Inversion.** About any point, a copy of space with a mirror, and an inversion of the sphere
of radius one half which is affine along the rays near it. -/
theorem exists_inversion (p : SphereThree) :
    ∃ S : E3 → SphereThree, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ S ∧ Injective S ∧ range S = {p}ᶜ ∧
      ∃ (Ψ ρ : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree) (η : ℝ), 0 < η ∧
        (∀ (v : S2) (r : ℝ), |r - 1 / 2| < η →
          Ψ (S (r • (v : E3))) = S ((1 - r) • (v : E3))) ∧
        Ψ '' (S '' closedBall 0 (1 / 2)) = (S '' ball 0 (1 / 2))ᶜ ∧
        ∀ u, ρ (S u) = S (flipSpace u) := by
  obtain ⟨S, hS, hSi, hSr, R, ρ, hRS, hRp, hR0, hρ⟩ := exists_mirrors p
  obtain ⟨K, η, hK, hη, hKfix, hKe⟩ := exists_straightening hS hSi
  refine ⟨S, hS, hSi, hSr, R.trans K, ρ, min η (1 / 4), lt_min hη (by norm_num), fun v r hr => ?_,
    ?_, hρ⟩
  · have hr' : 0 < r := by linarith [abs_lt.1 (hr.trans_le (min_le_right _ _))]
    have hn : ‖r • (v : E3)‖ = r := by
      rw [norm_smul, mem_sphere_zero_iff_norm.1 v.2, mul_one, Real.norm_of_nonneg hr'.le]
    show K (R (S _)) = _
    rw [hRS _ (smul_ne_zero hr'.ne' (ne_zero_of_mem_unit_sphere v)), hn, smul_smul,
      ← hKe v r (hr.trans_le (min_le_left _ _))]
    congr 3
    field_simp
  have hR : R '' (S '' closedBall 0 (1 / 2)) = (S '' ball 0 (1 / 2))ᶜ := by
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩ ⟨w, hw, hwe⟩
      rcases eq_or_ne u 0 with rfl | hu0
      · rw [hR0] at hwe
        exact hSr.subset (mem_range_self w) hwe
      · rw [hRS u hu0] at hwe
        rw [hSi hwe, mem_ball_zero_iff, norm_smul, norm_inv,
          Real.norm_of_nonneg (by positivity)] at hw
        have h1 := mem_closedBall_zero_iff.1 hu
        have h2 : 0 < ‖u‖ := norm_pos_iff.2 hu0
        rw [inv_mul_lt_iff₀ (by positivity)] at hw
        nlinarith
    · by_cases hyp : y = p
      · exact ⟨S 0, mem_image_of_mem _ (mem_closedBall_self (by norm_num)), hR0.trans hyp.symm⟩
      obtain ⟨w, rfl⟩ : y ∈ range S := hSr ▸ hyp
      have hw : 1 / 2 ≤ ‖w‖ := by
        by_contra h
        exact hy (mem_image_of_mem S (mem_ball_zero_iff.2 (not_le.1 h)))
      have hw0 : w ≠ 0 := fun h => by norm_num [h] at hw
      refine ⟨S ((4 * ‖w‖ ^ 2)⁻¹ • w), mem_image_of_mem _ ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity),
          inv_mul_le_iff₀ (by positivity)]
        nlinarith
      · have hn : (4 * ‖w‖ ^ 2)⁻¹ • w ≠ 0 := smul_ne_zero (by positivity) hw0
        rw [hRS _ hn]
        congr 1
        rw [norm_smul, norm_inv, Real.norm_of_nonneg (by positivity), smul_smul]
        have : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw0
        match_scalars
        field_simp
  rw [Diffeomorph.coe_trans, image_comp, hR, image_compl_eq (f := K) K.bijective]
  congr 1
  have hcl : K '' (S '' sphere 0 (1 / 2)) = S '' sphere 0 (1 / 2) := by
    refine (image_congr fun y hy => ?_).trans (image_id _)
    obtain ⟨u, hu, rfl⟩ := hy
    rw [id, show u = (1 / 2 : ℝ) • (((2 : ℝ) • u : E3)) by module]
    exact hKfix ⟨(2 : ℝ) • u, by
      rw [mem_sphere_zero_iff_norm, norm_smul, mem_sphere_zero_iff_norm.1 hu]; norm_num⟩
  have hio : IsOpenEmbedding S :=
    .of_continuous_injective_isOpenMap hS.contMDiff.continuous hSi hS.isLocalHomeomorph.isOpenMap
  have hout : IsPreconnected (S '' closedBall 0 (1 / 2))ᶜ := by
    have : PreconnectedSpace SphereThree := Subtype.preconnectedSpace
      (isPreconnected_sphere (by rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 1)
    rw [compl_eq_univ_sdiff]
    exact KneserMilnor.isPreconnected_diff_image_closedBall hio isPreconnected_univ
      (by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num) (subset_univ _)
  have hsides : AreSides (S '' sphere 0 (1 / 2)) (S '' ball 0 (1 / 2))
      (S '' closedBall 0 (1 / 2))ᶜ := areSides_of_ball hio _
  have h0 : K (S 0) = S 0 := hK.apply_of_notMem fun ⟨u, hu, hue⟩ => hu (hSi hue)
  have hp : K p = p := hK.apply_of_notMem fun ⟨u, _, hue⟩ => hSr.subset (mem_range_self u) hue
  have hpB : p ∈ (S '' closedBall 0 (1 / 2))ᶜ := fun ⟨u, _, hue⟩ =>
    hSr.subset (mem_range_self u) hue
  have himg : AreSides (S '' sphere 0 (1 / 2)) (K '' (S '' ball 0 (1 / 2)))
      (K '' (S '' closedBall 0 (1 / 2))ᶜ) := hcl ▸ hsides.image K.toHomeomorph
  exact (himg.eq_of_isPreconnected hsides
    ((convex_ball _ _).isPreconnected.image _ hio.continuous.continuousOn) hout
    ⟨S 0, S 0, mem_image_of_mem _ (mem_ball_self (by norm_num)), h0⟩ ⟨p, hpB, hp⟩ hpB).1

end HandleCalculus.Calculus

end
