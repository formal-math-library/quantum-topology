/-
A knot that is null-homotopic off a parallel of itself is an unknot.
-/
import Canon.Lemmas.Surface.Circle
import Canon.Surgery.ZeroSurgery.Proofs.GenusBound

/-!
# Knots that are null-homotopic off a parallel

A parallel of a knot in a tube about it is isotopic to the knot.  If the knot is null-homotopic in
a set that stays away from the parallel, then so is a curve on the boundary of a thin tube about
the parallel, outside this tube, and by the loop theorem the parallel is an unknot.

## Main results

* `FurtherTheorems.ZeroSurgery.isUnknotInSphere_of_parallel`
-/

noncomputable section

open Set Metric Function Topology Canon
open scoped Manifold ContDiff unitInterval

namespace FurtherTheorems.ZeroSurgery

/-- A smaller disc in each disc of an open solid torus, as a smooth tube. -/
private theorem isSmoothTube_disc {T : Circle × ℂ → SphereThree} (hT : IsOpenEmbedding T)
    (hTl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ T) (w : ℂ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    IsSmoothTube fun p : SolidTorus => T (p.1, w + ρ • (p.2 : ℂ)) := by
  let A : (Circle × ℂ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ) :=
    { toFun := fun p => (p.1, w + ρ • p.2)
      invFun := fun p => (p.1, ρ⁻¹ • (p.2 - w))
      left_inv := fun p => Prod.ext rfl (by
        show ρ⁻¹ • (w + ρ • p.2 - w) = p.2
        rw [add_sub_cancel_left, inv_smul_smul₀ hρ])
      right_inv := fun p => Prod.ext rfl (by
        show w + ρ • ρ⁻¹ • (p.2 - w) = p.2
        rw [smul_inv_smul₀ hρ, add_sub_cancel])
      contMDiff_toFun := contMDiff_fst.prodMk
        ((contDiff_const.add (contDiff_id.const_smul ρ)).contMDiff.comp contMDiff_snd)
      contMDiff_invFun := contMDiff_fst.prodMk
        (((contDiff_id.sub contDiff_const).const_smul ρ⁻¹).contMDiff.comp contMDiff_snd) }
  have hl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (T ∘ A) := fun p =>
    (A.isLocalDiffeomorph p).comp _ _ (hTl (A p))
  exact ⟨T ∘ A, hT.comp A.toHomeomorph.isOpenEmbedding, hl.contMDiff, fun p =>
    ((hl p).mfderivToContinuousLinearEquiv (by simp)).injective, fun _ => rfl⟩

/-- A knot that is null-homotopic in a set whose closure misses a parallel of it in a tube is an
unknot. -/
theorem isUnknotInSphere_of_parallel {T : Circle × ℂ → SphereThree} (hT : IsOpenEmbedding T)
    (hTl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ T) {U : Set SphereThree}
    (κ : C(Circle, U)) (hκ : ∀ z, (κ z : SphereThree) = T (z, 0)) (hnull : κ.Nullhomotopic)
    {w : ℂ} (hw : ‖w‖ ≤ 1) (hwU : ∀ z, T (z, w) ∉ closure U) :
    IsUnknotInSphere (range fun z => T (z, 0)) := by
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 <| by
    rintro rfl
    exact hwU 1 (subset_closure (hκ 1 ▸ (κ 1).2))
  -- a thin tube about the parallel
  obtain ⟨δ, hδ, hδU⟩ : ∃ δ > 0, ∀ v ∈ ball w δ, ∀ z, T (z, v) ∉ closure U := by
    have h1 : {v : ℂ | ∀ z, T (z, v) ∉ closure U} ∈ 𝓝 w := by
      have h2 := (isClosed_closure (s := U)).isOpen_compl.preimage hT.continuous
      obtain ⟨A, B, hA, hB, hAu, hwB, hAB⟩ := generalized_tube_lemma isCompact_univ
        (isCompact_singleton (x := w)) h2 (by rintro ⟨z, v⟩ ⟨-, rfl⟩; exact hwU z)
      exact Filter.mem_of_superset (hB.mem_nhds (hwB rfl)) fun v hv z => hAB ⟨hAu trivial, hv⟩
    obtain ⟨δ, hδ, h⟩ := Metric.mem_nhds_iff.1 h1
    exact ⟨δ, hδ, h⟩
  set ρ := min δ ‖w‖
  have hρ : 0 < ρ := lt_min hδ hw0
  set τ : SolidTorus → SphereThree := fun p => T (p.1, w + ρ • (p.2 : ℂ)) with hτdef
  have hτ : IsSmoothTube τ := isSmoothTube_disc hT hTl w hρ.ne'
  have hτo : ∀ y ∈ τ '' SolidTorus.openPart, ∃ z, ∃ v ∈ ball w ρ, y = T (z, v) := by
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨p.1, _, ?_, rfl⟩
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ.le]
    exact mul_lt_of_lt_one_right hρ hp
  have hUτ : U ⊆ (τ '' SolidTorus.openPart)ᶜ := fun y hy hyτ => by
    obtain ⟨z, v, hv, rfl⟩ := hτo y hyτ
    exact hδU v (ball_subset_ball (min_le_left _ _) hv) z (subset_closure hy)
  -- from the rim of the thin tube to the knot
  have hr : ∀ s : I, 0 ≤ 1 - (s : ℝ) ∧ 1 - (s : ℝ) ≤ 1 := fun s => ⟨sub_nonneg.2 s.2.2, by
    linarith [s.2.1]⟩
  have hmem : ∀ (s : I) (z : Circle), T (z, ((1 - (s : ℝ)) * (1 - ρ / ‖w‖)) • w) ∈
      (τ '' SolidTorus.openPart)ᶜ := fun s z hy => by
    obtain ⟨z', v, hv, h⟩ := hτo _ hy
    obtain rfl := congrArg Prod.snd (hT.injective h)
    have h1 : 0 ≤ 1 - ρ / ‖w‖ := sub_nonneg.2 ((div_le_one hw0).2 (min_le_right _ _))
    have h2 := mul_le_of_le_one_left h1 (hr s).2
    have h3 : ρ / ‖w‖ * ‖w‖ = ρ := div_mul_cancel₀ _ hw0.ne'
    simp only at hv
    rw [mem_ball_iff_norm, show ∀ r : ℝ, r • w - w = (r - 1) • w from fun r => by
      rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs, abs_sub_comm,
      abs_of_nonneg (by linarith [div_nonneg hρ.le hw0.le])] at hv
    nlinarith
  have hc : -(w / (‖w‖ : ℂ)) ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 (by
    rw [norm_neg, norm_div, Complex.norm_real, norm_norm, div_self hw0.ne'])
  let c : Circle := ⟨_, hc⟩
  let γ : C(Circle, Torus) := ⟨fun z => (z, c), by fun_prop⟩
  let H : C(I × Circle, ↥(τ '' SolidTorus.openPart)ᶜ) :=
    ⟨fun p => ⟨_, hmem p.1 p.2⟩, (hT.continuous.comp (by fun_prop)).subtype_mk _⟩
  let γE : C(Circle, ↥(τ '' SolidTorus.openPart)ᶜ) := H.comp ⟨fun z => (0, z), by fun_prop⟩
  let j : C(U, ↥(τ '' SolidTorus.openPart)ᶜ) := ⟨inclusion hUτ, continuous_inclusion hUτ⟩
  have h1 : γE.Homotopic (j.comp κ) := ⟨⟨H, fun z => rfl, fun z => Subtype.ext (by
    show T (z, _) = (κ z : SphereThree)
    rw [hκ]
    simp)⟩⟩
  obtain ⟨y, hy⟩ := hnull.comp_right j
  have h2 := isUnknotInSphere_of_nullhomotopic hτ (γ := γ)
    (Circle.not_nullhomotopic_of_comp_eq_id γ ContinuousMap.fst fun z => rfl) γE (fun z => ?_)
    ⟨y, h1.trans hy⟩
  · refine AreAmbientIsotopic.trans h2 (AreAmbientIsotopic.symm ?_)
    have h3 := areAmbientIsotopic_core_section hT (.const Circle w) fun _ => hw
    convert h3 using 1
    exact congrArg range (funext fun z => by simp [τ, SolidTorus.core])
  · show T (z, _) = T (z, _)
    have h3 : ρ • -(w / (‖w‖ : ℂ)) = -(ρ / ‖w‖) • w := by
      simp only [Complex.real_smul]
      push_cast
      ring
    congr 2
    show ((1 - (0 : ℝ)) * (1 - ρ / ‖w‖)) • w = w + ρ • -(w / (‖w‖ : ℂ))
    rw [h3]
    module

end FurtherTheorems.ZeroSurgery

end
