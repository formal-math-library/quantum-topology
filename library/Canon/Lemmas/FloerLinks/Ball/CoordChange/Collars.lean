/-
Changes of coordinates made trivial near the inner sphere and at a point of the outer one.
-/
import Canon.Lemmas.FloerLinks.Ball.CoordChange.SpherePush
import Canon.Lemmas.FloerLinks.Ball.CoordChange.SphereRestriction
import Canon.Lemmas.FloerLinks.Ball.SphereGerm
import Canon.Lemmas.FloerLinks.BallCoordinates.SphereInverse

/-!
# Collars of a map of the shell

A map of the shell, after the cone over a diffeomorphism of the sphere, is joined to one that is
the identity near the inner sphere and near a given point of the outer sphere: germs along either
sphere are made cones by isotopies supported near it, and the outer cone is pushed level by level.

## Main results

* `FloerLinks.Ball.exists_shellJoined_collars`: that map.
-/

open Set Function Metric Filter Module Manifold
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace FloerLinks.Ball

/-- Euclidean four-space. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of four-space. -/
private abbrev S₃ : Type := sphere (0 : E₄) 1

attribute [local instance] fact_finrank_four

section Germs

variable {r : ℝ} {Θ Θ' : ℝ → E₄ → E₄}
  (hΘ : IsSupportedFamily {x | r < ‖x‖ ∧ ‖x‖ < 2} Θ)
  (hΘ' : IsSupportedFamily {x | r < ‖x‖ ∧ ‖x‖ < 2} Θ')
  (hinv : ∀ t x, Θ' t (Θ t x) = x ∧ Θ t (Θ' t x) = x)
  (hfix : ∀ t, ∀ x ∈ sphere (0 : E₄) 1, Θ t x = x) (hball : ∀ t x, ‖Θ t x‖ ≤ 1 ↔ ‖x‖ ≤ 1)

include hΘ in
/-- A family supported off the origin fixes it and moves no other point there. -/
theorem supported_ne_zero (hr : 0 ≤ r) (t : ℝ) {x : E₄} (hx : x ≠ 0) : Θ t x ≠ 0 := fun h => by
  have h0 : (0 : E₄) ∉ {y : E₄ | r < ‖y‖ ∧ ‖y‖ < 2} := fun h' => by
    have := h'.1
    rw [norm_zero] at this
    linarith
  exact hx ((hΘ.bijective t).1 (h.trans (hΘ.eq_of_notMem t h0).symm))

include hinv hfix hball in
/-- The inverse of a family that fixes the sphere and keeps the ball does so too. -/
theorem supported_inverse_sphere :
    (∀ t, ∀ x ∈ sphere (0 : E₄) 1, Θ' t x = x) ∧ ∀ t x, ‖Θ' t x‖ ≤ 1 ↔ ‖x‖ ≤ 1 :=
  ⟨fun t x hx => by conv_lhs => rw [← hfix t x hx, (hinv t x).1],
    fun t x => by rw [← hball t (Θ' t x), (hinv t x).2]⟩

include hΘ hfix in
/-- Only the sphere goes to the sphere. -/
theorem supported_norm_eq_one (t : ℝ) (x : E₄) : ‖Θ t x‖ = 1 ↔ ‖x‖ = 1 := by
  refine ⟨fun h => ?_, fun h => by rw [hfix t x (mem_sphere_zero_iff_norm.2 h), h]⟩
  have e := (hΘ.bijective t).1 (hfix t (Θ t x) (mem_sphere_zero_iff_norm.2 h))
  rwa [e] at h

include hΘ hΘ' hinv hfix hball in
/-- A germ isotopy at the outer sphere is a family of maps of the shell. -/
theorem isShellFamily_supported (hr : 1 / 2 ≤ r) : IsShellFamily Θ := by
  have hlow : ∀ t x, r < ‖Θ t x‖ ↔ r < ‖x‖ := fun t x => by
    by_cases hx : r < ‖x‖ ∧ ‖x‖ < 2
    · exact iff_of_true ((hΘ.mem_iff t x).2 hx).1 hx.1
    · rw [hΘ.eq_of_notMem t hx]
  have hhalf : ∀ t x, (1 / 2 ≤ ‖Θ t x‖ ↔ 1 / 2 ≤ ‖x‖) ∧
      (‖Θ t x‖ = 1 / 2 ↔ ‖x‖ = 1 / 2) := fun t x => by
    by_cases hx : r < ‖x‖
    · have h := (hlow t x).2 hx
      exact ⟨iff_of_true (hr.trans h.le) (hr.trans hx.le),
        iff_of_false (hr.trans_lt h).ne' (hr.trans_lt hx).ne'⟩
    · rw [hΘ.eq_of_notMem t fun h => hx h.1]
      exact ⟨Iff.rfl, Iff.rfl⟩
  refine isShellFamily_of_inverse hΘ.1.contDiffOn hΘ'.1.contDiffOn (fun x _ => hΘ.2.1 x)
    (fun t x => supported_ne_zero hΘ (by linarith) t)
    (fun t x => supported_ne_zero hΘ' (by linarith) t) (fun t x _ => (hinv t x).1)
    (fun t x _ => (hinv t x).2) (fun t x _ => ?_)
    (fun t x _ => supported_norm_eq_one hΘ hfix t x) (fun t x _ => (hhalf t x).2)
  exact and_congr (hhalf t x).1 (hball t x)

include hΘ hΘ' hinv hfix hball in
/-- A germ isotopy at the unit sphere, scaled by one half, is a family of maps of the shell. -/
theorem isShellFamily_supported_half (hr : 0 ≤ r) :
    IsShellFamily fun t x => (1 / 2 : ℝ) • Θ t ((2 : ℝ) • x) := by
  have hs : ∀ {T : ℝ → E₄ → E₄}, ContDiff ℝ ∞ (uncurry T) →
      ContDiffOn ℝ ∞ (uncurry fun t x => (1 / 2 : ℝ) • T t ((2 : ℝ) • x)) (univ ×ˢ {0}ᶜ) :=
    fun h => ((h.comp (contDiff_fst.prodMk (contDiff_snd.const_smul (2 : ℝ)))).const_smul
      (1 / 2 : ℝ)).contDiffOn
  have hne : ∀ {T : ℝ → E₄ → E₄}, IsSupportedFamily {x | r < ‖x‖ ∧ ‖x‖ < 2} T →
      ∀ t x, x ≠ 0 → (1 / 2 : ℝ) • T t ((2 : ℝ) • x) ≠ 0 := fun h t x hx =>
    smul_ne_zero (by norm_num) (supported_ne_zero h hr t (smul_ne_zero two_ne_zero hx))
  have hn : ∀ t (x : E₄), ‖(1 / 2 : ℝ) • Θ t ((2 : ℝ) • x)‖ = 1 / 2 * ‖Θ t ((2 : ℝ) • x)‖ ∧
      ‖(2 : ℝ) • x‖ = 2 * ‖x‖ := fun t x => by
    simp [norm_smul]
  have htwo : ∀ t x, (‖Θ t x‖ ≤ 2 ↔ ‖x‖ ≤ 2) ∧ (‖Θ t x‖ = 2 ↔ ‖x‖ = 2) ∧
      (1 ≤ ‖Θ t x‖ ↔ 1 ≤ ‖x‖) := fun t x => by
    refine ⟨?_, ?_, ?_⟩
    · by_cases hx : r < ‖x‖ ∧ ‖x‖ < 2
      · exact iff_of_true ((hΘ.mem_iff t x).2 hx).2.le hx.2.le
      · rw [hΘ.eq_of_notMem t hx]
    · by_cases hx : r < ‖x‖ ∧ ‖x‖ < 2
      · exact iff_of_false ((hΘ.mem_iff t x).2 hx).2.ne hx.2.ne
      · rw [hΘ.eq_of_notMem t hx]
    · rw [le_iff_lt_or_eq, le_iff_lt_or_eq (b := ‖x‖), eq_comm, eq_comm (b := ‖x‖),
        supported_norm_eq_one hΘ hfix t x, ← not_le, ← not_le, hball t x]
  refine isShellFamily_of_inverse (G := fun t x => (1 / 2 : ℝ) • Θ' t ((2 : ℝ) • x))
    (hs hΘ.1) (hs hΘ'.1) (fun x _ => ?_) (hne hΘ) (hne hΘ') (fun t x _ => ?_) (fun t x _ => ?_)
    (fun t x _ => ?_) (fun t x _ => ?_) (fun t x _ => ?_)
  · rw [hΘ.2.1, smul_smul]
    norm_num
  · rw [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul, (hinv t _).1, smul_smul]
    norm_num
  · rw [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul, (hinv t _).2, smul_smul]
    norm_num
  · rw [roundShell, mem_ofPred_eq, mem_ofPred_eq, (hn t x).1]
    obtain ⟨h2, -, h1⟩ := htwo t ((2 : ℝ) • x)
    rw [(hn t x).2] at h2 h1
    constructor <;> rintro ⟨ha, hb⟩
    · exact ⟨by linarith [h1.1 (by linarith)], by linarith [h2.1 (by linarith)]⟩
    · exact ⟨by linarith [h1.2 (by linarith)], by linarith [h2.2 (by linarith)]⟩
  · obtain ⟨-, h2, -⟩ := htwo t ((2 : ℝ) • x)
    rw [(hn t x).2] at h2
    rw [(hn t x).1]
    constructor <;> intro h
    · linarith [h2.1 (by linarith)]
    · linarith [h2.2 (by linarith)]
  · have h := supported_norm_eq_one hΘ hfix t ((2 : ℝ) • x)
    rw [(hn t x).2] at h
    rw [(hn t x).1]
    constructor <;> intro h'
    · linarith [h.1 (by linarith)]
    · linarith [h.2 (by linarith)]

end Germs

/-- **The collars.**  After the cone over a diffeomorphism of the sphere, a map of the shell is
joined to one that is the identity near the inner sphere and near a given point of the outer
one. -/
theorem exists_shellJoined_collars {D : E₄ → E₄} (hD : IsShellMap D) (z : S₃) :
    ∃ (k : S₃ ≃ₘ⟮𝓡 3, 𝓡 3⟯ S₃) (E : E₄ → E₄),
      (sphereOrientation 3).Preserves (sphereOrientation 3) k ∧
      ShellJoined (D ∘ coneMap k) E ∧ IsShellMap E ∧
      (∃ δ > 0, ∀ x, ‖x‖ < 1 / 2 + δ → E x = x) ∧ ∀ᶠ x in 𝓝 (z : E₄), E x = x := by
  -- the inner sphere becomes fixed
  obtain ⟨g₀, hg₀, hg₀D⟩ := hD.exists_sphereDiffeo (a := 1 / 2) (Or.inr rfl)
  have hk := hg₀.of_inverse g₀.apply_symm_apply (g₀.contMDiff.mdifferentiable (by simp))
    (g₀.symm.contMDiff.mdifferentiable (by simp))
  refine ⟨g₀.symm, ?_⟩
  set D₁ := D ∘ coneMap g₀.symm
  have hD₁ : IsShellMap D₁ := hD.comp (isShellMap_coneMap _ hk)
  have hD₁fix : ∀ p : S₃, D₁ ((1 / 2 : ℝ) • (p : E₄)) = (1 / 2 : ℝ) • (p : E₄) := fun p => by
    show D (coneMap _ _) = _
    rw [coneMap_smul _ _ (by norm_num), hg₀D, g₀.apply_symm_apply]
  -- its germ
  obtain ⟨W₁, hW₁, hsW₁, hD₁s⟩ := hD₁.exists_contDiffOn
  set Φ : E₄ → E₄ := fun x => (2 : ℝ) • D₁ ((1 / 2 : ℝ) • x)
  have hmem₁ : ∀ x ∈ sphere (0 : E₄) 1, (1 / 2 : ℝ) • x ∈ roundShell := fun x hx => by
    rw [roundShell, mem_ofPred_eq, norm_smul, mem_sphere_zero_iff_norm.1 hx]
    norm_num
  have hΦfix : ∀ x ∈ sphere (0 : E₄) 1, Φ x = x := fun x hx => by
    show (2 : ℝ) • D₁ _ = x
    rw [hD₁fix ⟨x, hx⟩, smul_smul]
    norm_num
  have hΦd : ∀ x ∈ sphere (0 : E₄) 1, HasFDerivAt Φ (fderiv ℝ D₁ ((1 / 2 : ℝ) • x)) x :=
    fun x hx => by
      refine ((((hD₁s.contDiffAt (hW₁.mem_nhds (hsW₁ (hmem₁ x hx)))).differentiableAt
        (by simp)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul (1 / 2 : ℝ))).const_smul
          (2 : ℝ)).congr_fderiv ?_
      ext1 v
      simp [smul_smul]
  obtain ⟨Θ₁, hΘ₁, hfix₁, hball₁, hgerm₁⟩ := LinkedBall.exists_supportedFamily_sphereGerm
    (hW₁.preimage (continuous_const_smul (1 / 2 : ℝ))) (fun x hx => hsW₁ (hmem₁ x hx))
    (((hD₁s.comp (contDiff_id.const_smul (1 / 2 : ℝ)).contDiffOn fun x hx => hx)).const_smul
      (2 : ℝ) : ContDiffOn ℝ ∞ Φ _) hΦfix
    (fun x hx => by
      have hx1 := mem_sphere_zero_iff_norm.1 hx
      have hbij : Bijective (fderiv ℝ Φ x) := by
        rw [(hΦd x hx).fderiv]
        exact ((fderiv ℝ D₁ _ : E₄ →ₗ[ℝ] E₄).equivOfDetNeZero
          (hD₁.det_pos _ (hmem₁ x hx)).ne').bijective
      have h := LinkedBall.inner_fderiv_self_pos_of_outer hx1 (hΦd x hx).differentiableAt hbij
        (fun y hy => by rw [hΦfix y hy, mem_sphere_zero_iff_norm.1 hy])
        (by
          filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
            (show ‖x‖ < 2 by rw [hx1]; norm_num)] with y hy hy1
          have h' := (hD₁.bijOn.mapsTo (show (1 / 2 : ℝ) • y ∈ roundShell by
            simp only [roundShell, mem_ofPred_eq, norm_smul, Real.norm_eq_abs]
            norm_num
            constructor <;> linarith)).1
          simp only [Φ, norm_smul, Real.norm_eq_abs]
          norm_num
          linarith)
      rwa [hΦfix x hx] at h)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  obtain ⟨Θ₁', hΘ₁', hinv₁⟩ := hΘ₁.exists_inverse
  obtain ⟨hfix₁', hball₁'⟩ := supported_inverse_sphere hinv₁ hfix₁ hball₁
  set F₁ : ℝ → E₄ → E₄ := fun t x => (1 / 2 : ℝ) • Θ₁' t ((2 : ℝ) • x)
  have hF₁ : IsShellFamily F₁ := isShellFamily_supported_half hΘ₁' hΘ₁
    (fun t x => (hinv₁ t x).symm) hfix₁' hball₁' (by norm_num)
  set D₂ := F₁ 1 ∘ D₁
  have hD₂ : IsShellMap D₂ := (hF₁.isShellMap 1 (right_mem_Icc.2 zero_le_one)).comp hD₁
  have h12 : ShellJoined D₁ D₂ := (hF₁.comp hD₁.isShellFamily).shellJoined
    (fun x _ => by
      show (1 / 2 : ℝ) • Θ₁' 0 ((2 : ℝ) • D₁ x) = D₁ x
      rw [hΘ₁'.2.1, smul_smul]
      norm_num) (fun x _ => rfl)
  have hD₂in : ∀ᶠ x in 𝓝ˢ (sphere (0 : E₄) 1), D₂ ((1 / 2 : ℝ) • x) = (1 / 2 : ℝ) • x := by
    filter_upwards [hgerm₁] with x hx
    show (1 / 2 : ℝ) • Θ₁' 1 ((2 : ℝ) • D₁ ((1 / 2 : ℝ) • x)) = _
    rw [show (2 : ℝ) • D₁ ((1 / 2 : ℝ) • x) = Θ₁ 1 x from hx.symm, (hinv₁ 1 x).1]
  obtain ⟨η, hη, hin⟩ : ∃ η > 0, ∀ x : E₄, |‖x‖ - 1 / 2| ≤ η → D₂ x = x := by
    obtain ⟨O, hO, hSO, hOe⟩ := eventually_nhdsSet_iff_exists.1 hD₂in
    obtain ⟨η, hη, -, hηO⟩ := exists_shell_subset one_pos hO hSO
    refine ⟨η / 2, by positivity, fun x hx => ?_⟩
    have h := hOe ((2 : ℝ) • x) (hηO _ (by
      rw [norm_smul, Real.norm_two, show 2 * ‖x‖ - 1 = 2 * (‖x‖ - 1 / 2) by ring, abs_mul, abs_two]
      linarith))
    rwa [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at h
  -- the outer sphere
  obtain ⟨g, hg, hgD⟩ := hD₂.exists_sphereDiffeo (a := 1) (Or.inl rfl)
  simp only [one_smul] at hgD
  obtain ⟨W₂, hW₂, hsW₂, hD₂s⟩ := hD₂.exists_contDiffOn
  set W₂' := (W₂ ∩ D₂ ⁻¹' {0}ᶜ) with hW₂'
  have hW₂'o : IsOpen W₂' := hD₂s.continuousOn.isOpen_inter_preimage hW₂ isOpen_compl_singleton
  have hgi := hg.of_inverse g.apply_symm_apply (g.contMDiff.mdifferentiable (by simp))
    (g.symm.contMDiff.mdifferentiable (by simp))
  have hcg := isShellMap_coneMap g.symm hgi
  set Ψ : E₄ → E₄ := coneMap g.symm ∘ D₂
  have hΨ : IsShellMap Ψ := hcg.comp hD₂
  have hsph : ∀ x ∈ sphere (0 : E₄) 1, x ∈ roundShell := fun x hx => by
    rw [roundShell, mem_ofPred_eq, mem_sphere_zero_iff_norm.1 hx]
    norm_num
  have hΨfix : ∀ x ∈ sphere (0 : E₄) 1, Ψ x = x := fun x hx => by
    show coneMap g.symm (D₂ x) = x
    rw [hgD ⟨x, hx⟩]
    conv_lhs => rw [← one_smul ℝ ((g ⟨x, hx⟩ : S₃) : E₄)]
    rw [coneMap_smul _ _ one_pos, g.symm_apply_apply, one_smul]
  have hΨs : ContDiffOn ℝ ∞ Ψ W₂' :=
    (contDiffOn_coneMap g.symm.contMDiff).comp (hD₂s.mono inter_subset_left) fun x hx => hx.2
  obtain ⟨Θ₂, hΘ₂, hfix₂, hball₂, hgerm₂⟩ := LinkedBall.exists_supportedFamily_sphereGerm hW₂'o
    (fun x hx => ⟨hsW₂ (hsph x hx), ne_zero_of_mem_roundShell (hD₂.bijOn.mapsTo (hsph x hx))⟩)
    hΨs hΨfix
    (fun x hx => by
      have hx1 := mem_sphere_zero_iff_norm.1 hx
      have hd : DifferentiableAt ℝ Ψ x := by
        obtain ⟨V, hV, hsV, hVs⟩ := hΨ.exists_contDiffOn
        exact (hVs.contDiffAt (hV.mem_nhds (hsV (hsph x hx)))).differentiableAt (by simp)
      have h := LinkedBall.inner_fderiv_self_pos hx1 hd
        ((fderiv ℝ Ψ x : E₄ →ₗ[ℝ] E₄).equivOfDetNeZero (hΨ.det_pos _ (hsph x hx)).ne').bijective
        (fun y hy => by rw [hΨfix y hy, mem_sphere_zero_iff_norm.1 hy])
        (by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
            (show (1 / 2 : ℝ) < ‖x‖ by rw [hx1]; norm_num)] with y hy hy1
          exact (hΨ.bijOn.mapsTo (show y ∈ roundShell from ⟨le_of_lt hy, hy1⟩)).2)
      rwa [hΨfix x hx] at h)
    (show (3 / 4 : ℝ) < 1 by norm_num)
  obtain ⟨Θ₂', hΘ₂', hinv₂⟩ := hΘ₂.exists_inverse
  obtain ⟨hfix₂', hball₂'⟩ := supported_inverse_sphere hinv₂ hfix₂ hball₂
  have hF₂ : IsShellFamily Θ₂' := isShellFamily_supported hΘ₂' hΘ₂
    (fun t x => (hinv₂ t x).symm) hfix₂' hball₂' (by norm_num)
  set D₃ := D₂ ∘ Θ₂' 1
  have hD₃ : IsShellMap D₃ := hD₂.comp (hF₂.isShellMap 1 (right_mem_Icc.2 zero_le_one))
  have h23 : ShellJoined D₂ D₃ := (hD₂.isShellFamily.comp hF₂).shellJoined
    (fun x _ => by
      show D₂ (Θ₂' 0 x) = D₂ x
      rw [hΘ₂'.2.1]) (fun x _ => rfl)
  have hD₃z : ∀ᶠ x in 𝓝 (z : E₄), D₃ x = coneMap g x := by
    have hz1 : (z : E₄) ∈ sphere (0 : E₄) 1 := z.2
    have ht : Tendsto (Θ₂' 1) (𝓝 (z : E₄)) (𝓝 z) := by
      have h := (hΘ₂'.contDiff 1).continuous.tendsto (z : E₄)
      rwa [hfix₂' 1 z hz1] at h
    filter_upwards [ht.eventually (eventually_nhdsSet_iff_forall.1 hgerm₂ z hz1),
      ht.eventually (hW₂'o.mem_nhds ⟨hsW₂ (hsph z hz1),
        ne_zero_of_mem_roundShell (hD₂.bijOn.mapsTo (hsph z hz1))⟩)] with x hx hxW
    rw [(hinv₂ 1 x).2] at hx
    show D₂ (Θ₂' 1 x) = coneMap g x
    conv_rhs => rw [hx]
    exact (coneMap_coneMap g.apply_symm_apply hxW.2).symm
  -- the push
  obtain ⟨Φp, hΦp, hΦz⟩ := exists_push_germ_sphere g hg z
  obtain ⟨ψ, hψ, hψ', -, hψ0, hψ1, -⟩ := hΦp
  set β : E₄ → ℝ := fun x => Real.smoothTransition (8 * ‖x‖ - 6) with hβdef
  set P : ℝ → E₄ → E₄ := fun u x => coneMap (ψ (u * β x)) x
  set P' : ℝ → E₄ → E₄ := fun u x => coneMap (ψ (u * β x)).symm x
  have hβn : ∀ (h : ℝ → S₃ → S₃) (t : ℝ) x, β (coneMap (h t) x) = β x := fun h t x => by
    rw [hβdef]
    simp only [norm_coneMap]
  have hPs : ∀ {h : ℝ → S₃ → S₃},
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × S₃ => h p.1 p.2) →
      ContDiffOn ℝ ∞ (uncurry fun u x => coneMap (h (u * β x)) x) (univ ×ˢ {0}ᶜ) := by
    intro h hh
    have hne : MapsTo (Prod.snd : ℝ × E₄ → E₄) (univ ×ˢ {0}ᶜ) {0}ᶜ := fun p hp => hp.2
    have hn : ContDiffOn ℝ ∞ (fun p : ℝ × E₄ => ‖p.2‖) (univ ×ˢ {0}ᶜ) := fun p hp =>
      ((contDiffAt_norm ℝ (show p.2 ≠ 0 from hp.2)).comp p contDiffAt_snd).contDiffWithinAt
    have hb : ContDiffOn ℝ ∞ (fun p : ℝ × E₄ => p.1 * β p.2) (univ ×ˢ {0}ᶜ) :=
      contDiff_fst.contDiffOn.mul (Real.smoothTransition.contDiff.comp_contDiffOn
        ((contDiffOn_const.mul hn).sub contDiffOn_const))
    exact hn.smul (contMDiffOn_iff_contDiffOn.1 ((contMDiff_coe_sphere.comp hh).comp_contMDiffOn
      (hb.contMDiffOn.prodMk
        (LinkedBall.contMDiffOn_radialDir.comp contDiff_snd.contMDiff.contMDiffOn hne))))
  have hne : ∀ (h : S₃ → S₃) (x : E₄), x ≠ 0 → coneMap h x ≠ 0 := fun h x hx =>
    norm_ne_zero_iff.1 (by rw [norm_coneMap]; exact norm_ne_zero_iff.2 hx)
  have hP : IsShellFamily P := by
    refine isShellFamily_of_inverse (G := P') (hPs (h := fun t => ψ t) hψ)
      (hPs (h := fun t => (ψ t).symm) hψ')
      (fun x hx => ?_) (fun u x => hne _ x) (fun u x => hne _ x) (fun u x hx => ?_)
      (fun u x hx => ?_) (fun u x _ => ?_) (fun u x _ => ?_) (fun u x _ => ?_)
    · show coneMap (ψ (0 * β x)) x = x
      rw [zero_mul, coneMap, hψ0, LinkedBall.coe_radialDir hx,
        smul_inv_smul₀ (norm_ne_zero_iff.2 hx)]
    · show coneMap (ψ (u * β (P u x))).symm (P u x) = x
      rw [show β (P u x) = β x from hβn (fun t => ψ t) _ x]
      exact coneMap_coneMap (ψ _).symm_apply_apply hx
    · show coneMap (ψ (u * β (P' u x))) (P' u x) = x
      rw [show β (P' u x) = β x from hβn (fun t => (ψ t).symm) _ x]
      exact coneMap_coneMap (ψ _).apply_symm_apply hx
    · simp only [P, roundShell, mem_ofPred_eq, norm_coneMap]
    · simp only [P, norm_coneMap]
    · simp only [P, norm_coneMap]
  set D₄ := P 1 ∘ D₃
  have hD₄ : IsShellMap D₄ := (hP.isShellMap 1 (right_mem_Icc.2 zero_le_one)).comp hD₃
  have h34 : ShellJoined D₃ D₄ := (hP.comp hD₃.isShellFamily).shellJoined
    (fun x hx => by
      show coneMap (ψ (0 * β (D₃ x))) (D₃ x) = D₃ x
      rw [zero_mul, coneMap, hψ0, LinkedBall.coe_radialDir (ne_zero_of_mem_roundShell
        (hD₃.bijOn.mapsTo hx)), smul_inv_smul₀ (norm_ne_zero_iff.2 (ne_zero_of_mem_roundShell
        (hD₃.bijOn.mapsTo hx)))]) (fun x _ => rfl)
  have hD₄z : ∀ᶠ x in 𝓝 (z : E₄), D₄ x = x := by
    have hz0 : (z : E₄) ≠ 0 := ne_zero_of_mem_unit_sphere z
    have hdir : Tendsto LinkedBall.radialDir (𝓝 (z : E₄)) (𝓝 z) := by
      have h := (LinkedBall.contMDiffOn_radialDir.continuousOn.continuousAt
        (isOpen_compl_singleton.mem_nhds hz0)).tendsto
      rwa [show LinkedBall.radialDir (z : E₄) = z by
        simpa using LinkedBall.radialDir_smul z one_pos] at h
    filter_upwards [hD₃z, hdir.eventually hΦz, isOpen_compl_singleton.mem_nhds hz0,
      (isOpen_lt continuous_const continuous_norm).mem_nhds
        (show (7 / 8 : ℝ) < ‖(z : E₄)‖ by rw [norm_eq_of_mem_sphere z]; norm_num)]
      with x h1 h2 hx0 hx1
    show coneMap (ψ (1 * β (D₃ x))) (D₃ x) = x
    rw [h1, show β (coneMap g x) = β x from hβn (fun _ => g) 0 x, hβdef]
    dsimp only
    have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
    rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul]
    have e : coneMap g x = ‖x‖ • (g (LinkedBall.radialDir x) : E₄) := rfl
    rw [e, coneMap_smul _ _ hn, hψ1, h2, LinkedBall.coe_radialDir hx0, smul_inv_smul₀ hn.ne']
  -- the identity inside
  set δ := min η (1 / 4) with hδdef
  have hδ : 0 < δ := lt_min hη (by norm_num)
  have hD₄in : ∀ x : E₄, |‖x‖ - 1 / 2| ≤ δ → D₄ x = x := fun x hx => by
    have hx' := abs_le.1 hx
    have hd4 : δ ≤ 1 / 4 := min_le_right _ _
    have h3 : D₃ x = x := by
      show D₂ (Θ₂' 1 x) = x
      rw [hΘ₂'.eq_of_notMem 1 fun h => by linarith [h.1], hin x (hx.trans (min_le_left _ _))]
    show coneMap (ψ (1 * β (D₃ x))) (D₃ x) = x
    have hx0 : x ≠ 0 := fun h => by
      rw [h, norm_zero] at hx'
      linarith
    rw [h3, hβdef]
    dsimp only
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, coneMap, hψ0,
      LinkedBall.coe_radialDir hx0, smul_inv_smul₀ (norm_ne_zero_iff.2 hx0)]
  set E : E₄ → E₄ := fun x => if ‖x‖ < 1 / 2 + δ then x else D₄ x
  have hEeq : EqOn E D₄ {x | 1 / 2 - δ < ‖x‖} := fun x hx => by
    simp only [E]
    split_ifs with h
    · exact (hD₄in x (abs_le.2 ⟨by linarith [show 1 / 2 - δ < ‖x‖ from hx], by linarith⟩)).symm
    · rfl
  have hsub : roundShell ⊆ {x : E₄ | 1 / 2 - δ < ‖x‖} := fun x hx =>
    show 1 / 2 - δ < ‖x‖ by linarith [hx.1]
  have hopen : IsOpen {x : E₄ | 1 / 2 - δ < ‖x‖} := isOpen_lt continuous_const continuous_norm
  refine ⟨E, hk, ?_, hD₄.congr hopen hsub hEeq, ⟨δ, hδ, fun x hx => if_pos hx⟩, ?_⟩
  · exact ((h12.trans h23).trans h34).trans
      (hD₄.isShellFamily.shellJoined (fun x _ => rfl) fun x hx => (hEeq (hsub hx)).symm)
  · filter_upwards [hD₄z, hopen.mem_nhds (hsub (hsph z z.2))] with x hx hx'
    rw [hEeq hx', hx]

end FloerLinks.Ball

end
