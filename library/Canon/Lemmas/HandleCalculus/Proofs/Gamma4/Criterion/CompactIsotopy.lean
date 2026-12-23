import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Criterion.PoleGerm
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.PlaneFamily

/-!
# From paths of the ball to isotopies with compact support

A diffeomorphism supported inside the unit ball which is joined to the identity through
diffeomorphisms keeping the ball is joined to it through ones supported inside the ball: the loop
of maps of the sphere is turned to fix a cap, contracted by Smale's theorem for the plane with a
parameter, and what is left is straightened at the sphere.

## Main results

* `HandleCalculus.Gamma4.exists_fix_sphere`: the path fixing the sphere;
* `HandleCalculus.Gamma4.exists_isotopy_of_ballPath`: the isotopy.
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

namespace HandleCalculus.Gamma4

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The only point of the sphere of height one is the pole. -/
theorem eq_pole_of_mem_sphere {x : E3} (hx : x ∈ sphere (0 : E3) 1) (h : 1 ≤ x 2) : x = pole := by
  have h1 : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
    rw [← Fin.sum_univ_three (fun i => x i ^ 2), ← EuclideanSpace.real_norm_sq_eq,
      mem_sphere_zero_iff_norm.1 hx, one_pow]
  have h0 : x 0 = 0 := pow_eq_zero_iff two_ne_zero |>.1
    (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])
  have h2 : x 1 = 0 := pow_eq_zero_iff two_ne_zero |>.1
    (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])
  have h3 : x 2 = 1 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  ext i
  fin_cases i <;> simp [pole, h0, h2, h3]

/-- A path of the ball from a map which is the identity near the sphere is turned, with the same
ends, into one which fixes the sphere throughout. -/
theorem exists_fix_sphere {g : E3 → E3} {Φ : ℝ → E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3} (hΦ : IsBallPath g Φ)
    (hg : ∀ᶠ x in 𝓝ˢ (sphere (0 : E3) 1), g x = x) :
    ∃ Ψ : ℝ → E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3, IsBallPath g Ψ ∧
      ∀ t, ∀ x ∈ sphere (0 : E3) 1, Ψ t x = x := by
  obtain ⟨Φ₁, hΦ₁, hpole, haxis⟩ := exists_fix_pole hΦ hg
  obtain ⟨Φ₂, hΦ₂, a, ha, hcap⟩ := exists_fix_cap hΦ₁ hg hpole haxis
  set τ := Real.smoothTransition
  let X : ℝ → E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3 := fun p => Φ₂ (τ p)
  have hX : IsBallPath g X := hΦ₂.reparam Real.smoothTransition.contDiff
    Real.smoothTransition.zero Real.smoothTransition.one
  have hXcap : ∀ p, ∀ x ∈ sphere (0 : E3) 1, a < x 2 → X p x = x := fun p => hcap _
  have hXcap' : ∀ p, ∀ x ∈ sphere (0 : E3) 1, a < x 2 → (X p).symm x = x := fun p x hx hxa => by
    conv_lhs => rw [← hXcap p x hx hxa]
    exact (X p).symm_apply_apply x
  have hXend : ∀ p ∉ Icc (0 : ℝ) 1, ∀ x ∈ sphere (0 : E3) 1, X p x = x := fun p hp x hx => by
    obtain ⟨h0, h1⟩ := (hΦ₂.ends hg).self_of_nhdsSet x hx
    rcases not_and_or.1 hp with h | h
    · show Φ₂ (Real.smoothTransition p) x = x
      rwa [Real.smoothTransition.zero_of_nonpos (not_le.1 h).le]
    · show Φ₂ (Real.smoothTransition p) x = x
      rwa [Real.smoothTransition.one_of_one_le (not_le.1 h).le]
  let pl : (E3 → E3) → ℂ → ℂ := fun W z => coneCoord (W (coneLift 1 z))
  have hlift : ∀ z, coneLift 1 z ∈ sphere (0 : E3) 1 := fun z =>
    mem_sphere_zero_iff_norm.2 (norm_coneLift zero_le_one z)
  have hoff : ∀ {W : E3 → E3}, Injective W → (∀ x ∈ sphere (0 : E3) 1, W x ∈ sphere (0 : E3) 1) →
      W pole = pole → ∀ z, W (coneLift 1 z) 2 < ‖W (coneLift 1 z)‖ := fun {W} hW hWS hWp z => by
    rw [mem_sphere_zero_iff_norm.1 (hWS _ (hlift z))]
    by_contra h
    have h1 := hW ((eq_pole_of_mem_sphere (hWS _ (hlift z)) (not_lt.1 h)).trans hWp.symm)
    have h2 := coneLift_apply_two_lt one_pos z
    rw [norm_coneLift zero_le_one, h1] at h2
    simp [pole] at h2
  have hp1 : a < pole 2 := by simpa [pole] using ha
  have hXoff : ∀ p z, X p (coneLift 1 z) 2 < ‖X p (coneLift 1 z)‖ := fun p =>
    hoff (X p).injective (fun x => hX.mem_sphere p) (hXcap p pole pole_mem_sphere hp1)
  have hXoff' : ∀ p z, (X p).symm (coneLift 1 z) 2 < ‖(X p).symm (coneLift 1 z)‖ := fun p =>
    hoff (X p).symm.injective (fun x => hX.symm_mem_sphere p) (hXcap' p pole pole_mem_sphere hp1)
  have hqs : ContDiff ℝ ∞ fun q : ℝ × ℂ => coneLift 1 q.2 :=
    contDiff_coneLift.comp (contDiff_const.prodMk contDiff_snd)
  have hpls : ∀ {W : ℝ → E3 → E3}, ContDiff ℝ ∞ (fun q : ℝ × E3 => W q.1 q.2) →
      (∀ p z, W p (coneLift 1 z) 2 < ‖W p (coneLift 1 z)‖) →
      ContDiff ℝ ∞ fun q : ℝ × ℂ => pl (W q.1) q.2 := fun {W} hW hWo =>
    contDiff_iff_contDiffAt.2 fun q => ContDiffAt.comp q (g := coneCoord)
      (f := fun u : ℝ × ℂ => W u.1 (coneLift 1 u.2)) (contDiffAt_coneCoord (hWo q.1 q.2))
      (hW.comp (contDiff_fst.prodMk hqs)).contDiffAt
  have hl : ∀ p, LeftInverse (pl (X p).symm) (pl (X p)) := fun p z => by
    show coneCoord ((X p).symm (coneLift 1 (coneCoord (X p (coneLift 1 z))))) = z
    have h := coneLift_coneCoord (hXoff p z)
    rw [mem_sphere_zero_iff_norm.1 (hX.mem_sphere p (hlift z))] at h
    rw [h, (X p).symm_apply_apply, coneCoord_coneLift one_pos]
  set R : ℝ := |(1 + a) / (1 - a)| + 1
  have hfK : ∀ p, ∀ z ∉ closedBall (0 : ℂ) R, pl (X p) z = z := fun p z hz => by
    rw [mem_closedBall_zero_iff, not_le] at hz
    have hR1 : 1 ≤ R := le_add_of_nonneg_left (abs_nonneg _)
    have hn : (1 + a) / (1 - a) < Complex.normSq z := by
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [le_abs_self ((1 + a) / (1 - a))]
    rw [div_lt_iff₀ (sub_pos.2 ha)] at hn
    show coneCoord (X p (coneLift 1 z)) = z
    refine (congrArg coneCoord (hXcap p _ (hlift z) ?_)).trans (coneCoord_coneLift one_pos z)
    rw [show coneLift 1 z 2 = (Complex.normSq z - 1) / (Complex.normSq z + 1) by
        simp [coneLift]; ring,
      lt_div_iff₀ (add_pos_of_nonneg_of_pos (Complex.normSq_nonneg z) one_pos)]
    linarith
  have hid : ∀ p, (∀ x ∈ sphere (0 : E3) 1, X p x = x) → ∀ z, pl (X p) z = z := fun p h z => by
    show coneCoord (X p (coneLift 1 z)) = z
    rw [h _ (hlift z), coneCoord_coneLift one_pos]
  obtain ⟨G, Gi, hG, hGi, hGl, hGr, hG0, hG1, hGid, L₀, hL₀, hGL⟩ :=
    HandleCalculus.exists_isotopy_to_compactlySupportedFamily (P := ℝ) (f := fun p => pl (X p))
      (fi := fun p => pl (X p).symm) (hpls (W := fun p x => X p x) hX.contDiff hXoff)
      (hpls (W := fun p x => (X p).symm x) hX.contDiff_symm hXoff') hl (isCompact_closedBall _ _)
      hfK isCompact_Icc fun p hp => hid p (hXend p hp)
  obtain ⟨M, hM⟩ := hL₀.isBounded.subset_closedBall 0
  obtain ⟨Λ, hΛ, hΛ', hΛn, -, hΛcap, hΛid, hΛS⟩ := exists_coneLift hG hGi hGl hGr hG0
    (R := max M 0 + 1) (by positivity) fun s p z hz => hGL s p z fun h => by
      linarith [mem_closedBall_zero_iff.1 (hM h), le_max_left M 0]
  have hΛends : ∀ p, (∀ x ∈ sphere (0 : E3) 1, X p x = x) → ∀ x, (Λ p).symm x = x := fun p h x => by
    conv_lhs => rw [← hΛid p (fun s z => hGid p (hid p h) s z) x]
    exact (Λ p).symm_apply_apply x
  refine ⟨fun p => (X p).trans (Λ p).symm, hX.trans hΛ' hΛ (fun p => ?_)
    (hΛends 0 fun x hx => ((hX.ends hg).self_of_nhdsSet x hx).1)
    (hΛends 1 fun x hx => ((hX.ends hg).self_of_nhdsSet x hx).2), fun p x hx => ?_⟩
  · refine subset_antisymm (image_subset_iff.2 fun x hx => ?_) fun y hy =>
      ⟨Λ p y, ?_, (Λ p).symm_apply_apply y⟩
    · show (Λ p).symm x ∈ closedBall (0 : E3) 1
      rw [mem_closedBall_zero_iff] at hx ⊢
      rwa [← hΛn p, (Λ p).apply_symm_apply]
    · rw [mem_closedBall_zero_iff] at hy ⊢
      rwa [hΛn]
  · show (Λ p).symm (X p x) = x
    suffices h : Λ p x = X p x by rw [← h, (Λ p).symm_apply_apply]
    have hn := mem_sphere_zero_iff_norm.1 hx
    by_cases hx2 : x 2 < 1
    · rw [hΛS p x hx hx2, hG1]
      have h1 := coneLift_coneCoord (hn.symm ▸ hx2 : x 2 < ‖x‖)
      rw [hn] at h1
      have h2 := coneLift_coneCoord (hXoff p (coneCoord x))
      rw [h1, mem_sphere_zero_iff_norm.1 (hX.mem_sphere p hx)] at h2
      show coneLift 1 (coneCoord (X p (coneLift 1 (coneCoord x)))) = X p x
      rw [h1, h2]
    · obtain rfl := eq_pole_of_mem_sphere hx (not_lt.1 hx2)
      rw [hXcap p pole hx hp1]
      refine hΛcap p pole ?_
      rw [norm_pole, mul_one]
      exact (capHeight_lt_one _).le.trans (by simp [pole])

/-- **Compact support.** A diffeomorphism supported inside the ball which is joined to the identity
through diffeomorphisms keeping the ball is joined to it by an isotopy supported inside the
ball. -/
theorem exists_isotopy_of_ballPath {g : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3} {Kg : Set E3} (hKg : IsCompact Kg)
    (hKgb : Kg ⊆ ball 0 1) (hgK : ∀ x ∉ Kg, g x = x) {Φ : ℝ → E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3}
    (hΦ : ContDiff ℝ ∞ fun q : ℝ × E3 => Φ q.1 q.2)
    (hΦ' : ContDiff ℝ ∞ fun q : ℝ × E3 => (Φ q.1).symm q.2)
    (hD : ∀ t, Φ t '' closedBall 0 1 = closedBall 0 1) (h0 : EqOn (Φ 0) g (closedBall 0 1))
    (h1 : EqOn (Φ 1) id (closedBall 0 1)) :
    ∃ J : ℝ → E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3, ContDiff ℝ ∞ (fun q : ℝ × E3 => J q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : ℝ × E3 => (J q.1).symm q.2) ∧ (∀ x, J 0 x = g x) ∧
      (∀ x, J 1 x = x) ∧ ∃ C, IsCompact C ∧ C ⊆ ball (0 : E3) 1 ∧ ∀ t, ∀ x ∉ C, J t x = x := by
  classical
  have hg : ∀ᶠ x in 𝓝ˢ (sphere (0 : E3) 1), g x = x := by
    filter_upwards [hKg.isClosed.isOpen_compl.mem_nhdsSet.2 fun x (hx : x ∈ sphere (0 : E3) 1) h =>
      (mem_ball_zero_iff.1 (hKgb h)).ne (mem_sphere_zero_iff_norm.1 hx)] with x hx
    exact hgK x hx
  obtain ⟨Φ₁, hΦ₁⟩ := exists_isBallPath g hΦ hΦ' hD h0 h1
  obtain ⟨Y, hY, hYS⟩ := exists_fix_sphere hΦ₁ hg
  have hinj : ∀ t x, Injective (fderiv ℝ (Y t) x) := fun t x => by
    rw [← mfderiv_eq_fderiv]
    exact ((Y t).mfderivToContinuousLinearEquiv (by simp) x).injective
  obtain ⟨Θ, hΘ, hΘ', hΘs, hΘl, hΘr, -, hΘfix, hev⟩ := exists_straighten_family isOpen_univ
    (f := fun t x => Y t x) hY.contDiff.contDiffOn (isCompact_sphere (0 : E3) 1) (subset_univ _)
    (fun t _ => hYS t) (fun t _ x hx s hs => injective_segment_of_fix_sphere
      (Y t).contMDiff.contDiff (hinj t) (hYS t)
      (fun y hy => mem_closedBall_zero_iff.1
        ((hY.image_ball t).le (mem_image_of_mem _ (mem_closedBall_zero_iff.2 hy.le)))) hx hs)
    (hY.ends hg) isOpen_univ (subset_univ _)
  set τ := Real.smoothTransition
  have hτ : ∀ p, τ p ∈ Icc (0 : ℝ) 1 := fun p =>
    ⟨Real.smoothTransition.nonneg p, Real.smoothTransition.le_one p⟩
  have hτs : ContDiff ℝ ∞ τ := Real.smoothTransition.contDiff
  let Z : ℝ → E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3 := fun p => (Y (τ p)).trans (Θ 1 (τ p))
  have hZs : ContDiff ℝ ∞ fun q : ℝ × E3 => Z q.1 q.2 :=
    hΘ.comp ((contDiff_const.prodMk (hτs.comp contDiff_fst)).prodMk
      (hY.contDiff.comp ((hτs.comp contDiff_fst).prodMk contDiff_snd)))
  have hZs' : ContDiff ℝ ∞ fun q : ℝ × E3 => (Z q.1).symm q.2 :=
    hY.contDiff_symm.comp ((hτs.comp contDiff_fst).prodMk
      (hΘ'.comp ((contDiff_const.prodMk (hτs.comp contDiff_fst)).prodMk contDiff_snd)))
  have hZD : ∀ p, Z p '' closedBall 0 1 = closedBall 0 1 := fun p => by
    have hcm : ∀ {w : ℝ × E3 → E3}, ContDiff ℝ ∞ w →
        ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ w := fun {w} hw => by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact hw.contMDiff
    have h := image_closedBall_of_fix_sphere (Φ := fun t => Θ (τ t) (τ p))
      (hcm (hΘ.comp (((hτs.comp contDiff_fst).prodMk contDiff_const).prodMk contDiff_snd)))
      (hcm (hΘ'.comp (((hτs.comp contDiff_fst).prodMk contDiff_const).prodMk contDiff_snd)))
      (fun x => by show Θ (τ 0) _ x = x; rw [show τ 0 = 0 from Real.smoothTransition.zero, hΘs])
      (fun t x hx => hΘfix _ (hτ t) _ (hτ p) x hx) 1
    rw [show τ 1 = 1 from Real.smoothTransition.one] at h
    show (fun x => Θ 1 (τ p) (Y (τ p) x)) '' closedBall 0 1 = _
    rw [← image_image (Θ 1 (τ p)) (Y (τ p)), hY.image_ball, h]
  obtain ⟨U, hU, hSU, hUZ⟩ := eventually_nhdsSet_iff_exists.1 hev
  have hfixU : ∀ p, ∀ x ∈ U, Z p x = x ∧ (Z p).symm x = x := fun p x hx => by
    have h : Z p x = x := hUZ x hx _ (hτ p)
    exact ⟨h, by conv_lhs => rw [← h]; exact (Z p).symm_apply_apply x⟩
  let part : (ℝ → E3 → E3) → ℝ → E3 → E3 := fun W p x =>
    if x ∈ closedBall (0 : E3) 1 then W p x else x
  have hsm : ∀ W : ℝ → E3 → E3, ContDiff ℝ ∞ (fun q : ℝ × E3 => W q.1 q.2) →
      (∀ p, ∀ x ∈ U, W p x = x) → ContDiff ℝ ∞ fun q : ℝ × E3 => part W q.1 q.2 :=
    fun W hW hWU => contDiff_iff_contDiffAt.2 fun q => by
      rcases lt_trichotomy ‖q.2‖ 1 with hq | hq | hq
      · refine hW.contDiffAt.congr_of_eventuallyEq ?_
        filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
          (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hq))] with u hu
        exact if_pos (ball_subset_closedBall hu)
      · refine contDiffAt_snd.congr_of_eventuallyEq ?_
        filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
          (hU.mem_nhds (hSU (mem_sphere_zero_iff_norm.2 hq)))] with u hu
        show part W u.1 u.2 = u.2
        simp only [part, hWU _ _ hu, ite_self]
      · refine contDiffAt_snd.congr_of_eventuallyEq ?_
        filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
          (isClosed_closedBall.isOpen_compl.mem_nhds (show q.2 ∈ (closedBall (0 : E3) 1)ᶜ from
            fun h => hq.not_ge (mem_closedBall_zero_iff.1 h)))] with u hu
        exact if_neg hu
  have hinv : ∀ W W' : ℝ → E3 → E3,
      (∀ p, ∀ x ∈ closedBall (0 : E3) 1, W p x ∈ closedBall (0 : E3) 1) →
      (∀ p x, W' p (W p x) = x) → ∀ p x, part W' p (part W p x) = x := fun W W' hW hWW p x => by
    by_cases hx : x ∈ closedBall (0 : E3) 1
    · simp only [part, if_pos hx, if_pos (hW p x hx), hWW]
    · simp only [part, if_neg hx]
  have hz : ∀ p, ∀ x ∈ closedBall (0 : E3) 1, Z p x ∈ closedBall (0 : E3) 1 := fun p x hx =>
    (hZD p).le (mem_image_of_mem _ hx)
  have hz' : ∀ p, ∀ x ∈ closedBall (0 : E3) 1, (Z p).symm x ∈ closedBall (0 : E3) 1 :=
    fun p x hx => by
      obtain ⟨y, hy, rfl⟩ := (hZD p).ge hx
      rwa [(Z p).symm_apply_apply]
  have hJs := hsm (fun p x => Z p x) hZs fun p x hx => (hfixU p x hx).1
  have hJs' := hsm (fun p x => (Z p).symm x) hZs' fun p x hx => (hfixU p x hx).2
  refine ⟨fun p => ⟨⟨part (fun p x => Z p x) p, part (fun p x => (Z p).symm x) p,
      hinv _ _ hz (fun p => (Z p).symm_apply_apply) p,
      hinv _ _ hz' (fun p => (Z p).apply_symm_apply) p⟩,
      (hJs.comp (contDiff_const.prodMk contDiff_id)).contMDiff,
      (hJs'.comp (contDiff_const.prodMk contDiff_id)).contMDiff⟩, hJs, hJs', fun x => ?_,
    fun x => ?_, closedBall 0 1 \ U, (isCompact_closedBall _ _).diff hU, fun x hx => ?_,
    fun p x hx => ?_⟩
  · show part (fun p x => Z p x) 0 x = g x
    by_cases hx : x ∈ closedBall (0 : E3) 1
    · simp only [part, if_pos hx]
      show Θ 1 (τ 0) (Y (τ 0) x) = g x
      rw [show τ 0 = 0 from Real.smoothTransition.zero, hΘl]
      exact hY.start.self_of_nhdsSet x hx
    · simp only [part, if_neg hx]
      exact (hgK x fun h => hx (ball_subset_closedBall (hKgb h))).symm
  · show part (fun p x => Z p x) 1 x = x
    by_cases hx : x ∈ closedBall (0 : E3) 1
    · simp only [part, if_pos hx]
      show Θ 1 (τ 1) (Y (τ 1) x) = x
      rw [show τ 1 = 1 from Real.smoothTransition.one, hΘr]
      exact hY.finish.self_of_nhdsSet x hx
    · simp only [part, if_neg hx]
  · rcases (mem_closedBall_zero_iff.1 hx.1).lt_or_eq with h | h
    · exact mem_ball_zero_iff.2 h
    · exact absurd (hSU (mem_sphere_zero_iff_norm.2 h)) hx.2
  · show part (fun p x => Z p x) p x = x
    by_cases hxD : x ∈ closedBall (0 : E3) 1
    · simp only [part, if_pos hxD]
      exact (hfixU p x (not_not.1 fun h => hx ⟨hxD, h⟩)).1
    · simp only [part, if_neg hxD]

end HandleCalculus.Gamma4

end
