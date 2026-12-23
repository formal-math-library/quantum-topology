/-
Settings of compactness pulled back by a diffeomorphism of space.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.PulledBackFamily

/-!
# Pulled back settings

A diffeomorphism of space carries the curves for a target with one boundary condition to those for
another one, so the hypotheses of compactness pass along it.

## Main result

* `KnotContact.Compactness.IsSetting.pullBack`
-/

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace Manifold

noncomputable section

namespace KnotContact.Compactness

variable {ι : Type*} {L : Set Phase} {R κ : ℝ} {V : Cylinders ι} {T : Target}
  (φ : Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space)

/-- Conical Lagrangians pulled back by a diffeomorphism of space. -/
theorem IsLagrangianCone.preimage (h : IsLagrangianCone L) :
    IsLagrangianCone (cotangentLift φ ⁻¹' L) where
  subset x hx := (cotangentLift_mem_punctured φ).1 (h.subset hx)
  mem_of_mem_closure x hx hx0 := h.mem_of_mem_closure _
    (map_mem_closure (contDiff_cotangentLift φ).continuous hx fun _ h => h)
    (cotangentLift_snd_ne_zero φ hx0)
  scale_mem x hx c hc := by
    rw [mem_preimage, cotangentLift_scaleFibre]
    exact h.scale_mem _ hx c hc
  straight x hx := by
    obtain ⟨ψ, W, hx', hs, h1, h2, hr, hL⟩ := h.straight _ hx
    refine ⟨(liftHomeomorph φ).transOpenPartialHomeomorph ψ, W, hx', fun y hy =>
      (cotangentLift_mem_punctured φ).1 (hs hy), ?_, ?_, hr, fun y hy => hL _ hy⟩
    · exact h1.comp (contDiff_cotangentLift φ).contDiffOn fun y hy => hy
    · exact (contDiff_cotangentLift φ.symm).comp_contDiffOn h2
  inner_eq_zero γ hγ hL t := by
    have h1 := h.inner_eq_zero _ ((contDiff_cotangentLift φ).comp hγ) hL t
    rwa [fderiv_comp_deriv t (differentiableAt_cotangentLift φ _)
      (hγ.differentiable (by simp) t), Function.comp_apply, inner_cotangentLift] at h1

/-- The setting of one target, pulled back by a diffeomorphism of space. -/
theorem IsSetting.pullBack (h : IsSetting {S | S.IsSame T} L R V)
    (φ : Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space) {κ R' : ℝ} (hκ : 0 < κ)
    (hR : ∀ q, ‖q‖ ≤ R' → ‖φ q‖ ≤ R)
    (hV : ∀ i, ∀ z ∈ upperHalf, z ≠ 0 → ‖φ.symm (V.map i z).1‖ ≤ R') :
    IsSetting {S | S.IsSame (T.pullBack φ κ)} (cotangentLift φ ⁻¹' L) R' (V.pullBack φ.symm κ) where
  isFamily := h.isFamily.pullBack φ hκ
  isLagrangianCone := h.isLagrangianCone.preimage φ
  finite := h.finite
  action_ne_zero i := mul_ne_zero hκ.ne' (h.action_ne_zero i)
  isBoundedCurve i := by
    obtain ⟨S, hS, h1, h2⟩ := h.isBoundedCurve i
    have h3 : cotangentLift φ ∘ (V.pullBack φ.symm κ).map i = V.map i :=
      funext fun z => cotangentLift_apply_symm φ (V.map i z)
    have h4 : IsCurve (T.pullBack φ κ).acs (cotangentLift φ ⁻¹' L) upperHalf {0}ᶜ
        ((V.pullBack φ.symm κ).map i) :=
      (isCurve_pullBack_iff φ uniqueDiffOn_upperHalf).2 (h3 ▸ h1.toIsCurve.congr hS.1)
    refine ⟨T.pullBack φ κ, .refl _, ⟨h4, fun z hz => hV i z hz.2 hz.1⟩, fun r hr => ?_⟩
    rw [(Target.IsSame.refl _).halfAction_pullBack φ h4 hr, h3, ← hS.halfAction_eq fun t ht =>
      h1.mapsTo ⟨halfCircle_ne_zero hr t, halfCircle_mem hr.le ht 0⟩, h2 r hr]
    rfl
  map_mul i := by
    obtain ⟨k, hk⟩ := h.map_mul i
    refine ⟨k, fun a ha z hz h0 => ?_⟩
    show cotangentLift φ.symm _ = scaleFibre _ (cotangentLift φ.symm _)
    rw [hk a ha z hz h0, cotangentLift_scaleFibre]
  eq_of_translate i j s hs hij hz := by
    refine h.eq_of_translate i j s hs (mul_left_cancel₀ hκ.ne' hij) fun z hzu h0 => ?_
    have h1 := congrArg (cotangentLift φ) (hz z hzu h0)
    rwa [cotangentLift_scaleFibre, Cylinders.pullBack, cotangentLift_apply_symm,
      cotangentLift_apply_symm] at h1
  exists_eq T' hT' S hS u hu h0 := by
    have hS' : UniqueDiffOn ℝ S := hS.elim (fun h => h ▸ uniqueDiffOn_univ)
      fun h => h ▸ uniqueDiffOn_upperHalf
    obtain ⟨y, hy⟩ := h.exists_eq T (.refl T) S hS _
      (isBoundedCurve_comp φ hR hS' (hT'.isBoundedCurve hu)) fun z hz => by
        have h1 := h0 z hz
        rw [hT'.density_pullBack φ (h.isFamily.contDiffOn_weight T (.refl T)) hS' hu.toIsCurve
          ⟨mem_univ z, hz⟩] at h1
        exact (mul_eq_zero.1 h1).resolve_left hκ.ne'
    exact ⟨cotangentLift φ.symm y, fun z hz => by
      rw [← hy z hz, Function.comp_apply, cotangentLift_symm_apply]⟩
  exists_eq_or T' hT' u hu h0 := by
    have h1 := h.exists_eq_or T (.refl T) _
      (isBoundedCurve_comp φ hR uniqueDiffOn_upperHalf (hT'.isBoundedCurve hu)) fun z hz hz0 => by
        have h1 := h0 z hz hz0
        rw [hT'.density_pullBack φ (h.isFamily.contDiffOn_weight T (.refl T)) uniqueDiffOn_upperHalf
          hu.toIsCurve ⟨hz0, hz⟩] at h1
        exact (mul_eq_zero.1 h1).resolve_left hκ.ne'
    refine h1.imp (fun ⟨y, hy⟩ => ⟨cotangentLift φ.symm y, fun z hz hz0 => ?_⟩)
      fun ⟨i, hi, s, hs, h2⟩ => ⟨i, ?_, s, hs, fun z hz hz0 => ?_⟩
    · rw [← hy z hz hz0, Function.comp_apply, cotangentLift_symm_apply]
    · rw [hT'.halfAction_pullBack φ hu.toIsCurve one_pos, hi]
      rfl
    · rw [← cotangentLift_symm_apply φ (u z)]
      exact (congrArg _ (h2 z hz hz0)).trans (cotangentLift_scaleFibre _ _ _)
  stiff i η hη := by
    obtain ⟨C, hC, h1⟩ := exists_relDist_cotangentLift_le φ R'
    obtain ⟨C', hC', h2⟩ := exists_relDist_cotangentLift_le φ.symm R
    obtain ⟨η', hη', h3⟩ := h.stiff i (η / C') (div_pos hη hC')
    refine ⟨η' / C, div_pos hη' hC, fun T' hT' u x r r' hr hrr' hu hnear => ?_⟩
    have e1 : cotangentLift φ ∘ (V.pullBack φ.symm κ).map i = V.map i :=
      funext fun z => cotangentLift_apply_symm φ (V.map i z)
    have e2 : cotangentLift φ.symm ∘ cotangentLift φ ∘ u = u :=
      funext fun z => cotangentLift_symm_apply φ (u z)
    have key {t t' : ℝ} (ht : r ≤ t) (ht' : t' ≤ r') {z : ℂ} (hz : z ∈ upperHalf)
        (h1 : t ≤ ‖z - x‖) (h2 : ‖z - x‖ ≤ t') :
        ‖(u z).1‖ ≤ R' ∧ ‖φ.symm (V.map i (z - x)).1‖ ≤ R' := by
      refine ⟨hu.norm_le z ⟨⟨by linarith, by linarith⟩, hz⟩, hV i _ ?_ ?_⟩
      · simpa [upperHalf] using hz
      · exact norm_pos_iff.1 (by linarith)
    have h4 := h3 T (.refl T) (cotangentLift φ ∘ u) x r r' hr hrr'
      (isBoundedCurve_comp φ hR uniqueDiffOn_upperHalf (hT'.isBoundedCurve hu)) fun t ht ht' => by
        have h5 := (hnear t ht ht').cotangentLift_comp φ hC.le h1 fun z hz => key ht ht' hz
        rwa [e1, mul_div_cancel₀ _ hC.ne'] at h5
    have h5 := h4.cotangentLift_comp φ.symm hC'.le h2 fun z hz hz1 hz2 => by
      have h6 := key le_rfl le_rfl hz hz1 hz2
      refine ⟨hR _ h6.1, ?_⟩
      have h7 := hR _ h6.2
      rwa [φ.apply_symm_apply] at h7
    rwa [e2, mul_div_cancel₀ _ hC'.ne'] at h5

end KnotContact.Compactness
