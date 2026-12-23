/-
Circles on the boundary of the complement of a lens.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.LensBoundary

/-!
# Circles on the boundary of a lens

The boundary of a lens over a surface is the double of a part of the surface. A circle of this part
has a copy on each of the two faces.

## Main results

* `FurtherProofs.FloerNaturality.SideReading.Lens.exists_curve`: circles on the boundary in the
  coordinates of the collar;
* `FurtherProofs.FloerNaturality.SideReading.Lens.exists_copies`: copies of circles.
-/

noncomputable section

open CategoryTheory Set Filter Function Canon FloerAnalysis FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology

universe u v

namespace FurtherProofs.FloerNaturality.SideReading.Lens

variable {X : BasedThreeManifold} {C : Type u} [Category.{v} C] {S : SideFunctor X C}
  {T : BendTheory C} {R : SideReading S T} {V : BasedSide X} (L : R.Lens V)

/-- The way back to the surface along the orbits. -/
theorem contMDiff_back : ContMDiff (𝓡 3) (𝓡 3) ∞ fun y => L.flow (-L.time y) y :=
  L.isCollared.isFlowOf.contMDiff.comp (L.contMDiff_time.neg.prodMk contMDiff_id)

/-- **Circles on the boundary of the lens** in the coordinates of the collar. -/
theorem exists_curve {x : ℝ → R.surface V} {c : ℝ → ℝ} (hx : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ x)
    (hc : ContDiff ℝ ∞ c) (h0 : ∀ t, L.fold (c t - L.height (x t)) + L.height (x t) = 0)
    (hx1 : Periodic x 1) (hc1 : Periodic c 1)
    (hinj : ∀ s t, x s = x t → c s = c t → ∃ n : ℤ, t = s + n)
    (himm : ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) x t (1 : ℝ) = 0 → deriv c t ≠ 0) :
    ∃ γ : SimpleClosedCurve (𝓡 2) (R.surface L.side),
      ∀ t, R.incl L.side (γ t) = L.flow (c t) (R.incl V (x t)) := by
  have hiV := R.isSmoothEmbedding V
  have hi := R.isSmoothEmbedding L.side
  have hcI : ∀ t, c t ∈ Icc (-4 : ℝ) 4 := fun t =>
    Ioo_subset_Icc_self (L.mem_Ioo_of_nonneg (h0 t).ge)
  have hcI' : ∀ t, c t ∈ Icc (-16 : ℝ) 16 := fun t =>
    Icc_subset_Icc (by norm_num) (by norm_num) (hcI t)
  have hκ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun t => L.flow (c t) (R.incl V (x t)) :=
    L.isCollared.isFlowOf.contMDiff.comp (hc.contMDiff.prodMk (hiV.contMDiff.comp hx))
  obtain ⟨b, hb, hbκ⟩ := R.exists_contMDiff_lift L.side hκ fun t =>
    (R.range_incl L.side).le (L.range_incl_side.ge ⟨x t, c t, hcI t, h0 t, rfl⟩)
  refine ⟨⟨b, hb, fun t => hi.isEmbedding.injective (by rw [hbκ, hbκ, hx1, hc1]), fun s t hst => ?_,
    fun t ht => ?_⟩, hbκ⟩
  · have := (L.flow_eq_flow_iff (hcI' s) (hcI' t)).1 (by rw [← hbκ, ← hbκ, hst])
    exact hinj s t this.2 this.1
  · have h1 : differential 𝓘(ℝ, ℝ) (𝓡 3) (R.incl L.side ∘ b) t 1 = 0 := by
      rw [differential_comp (hi.contMDiff.mdifferentiable (by simp) _)
        (hb.mdifferentiable (by simp) _), ContinuousLinearMap.comp_apply]
      exact (congrArg _ ht).trans (map_zero _)
    have hd := (hi.contMDiff.comp hb).mdifferentiable (by simp) t
    have hcb : L.time ∘ R.incl L.side ∘ b = c := funext fun t => by
      simp only [Function.comp_apply, hbκ, L.time_flow (hcI' t)]
    have hxb : (fun y => L.flow (-L.time y) y) ∘ R.incl L.side ∘ b = R.incl V ∘ x :=
      funext fun t => by
        simp only [Function.comp_apply, hbκ, L.time_flow (hcI' t), L.isCollared.isFlowOf.neg_apply]
    refine himm t (hiV.isImmersion.injective_mfderiv (by simp) (x t) ?_) ?_
    · have h2 := congrArg (differential 𝓘(ℝ, ℝ) (𝓡 3) · t 1) hxb
      rw [differential_comp (L.contMDiff_back.mdifferentiable (by simp) _) hd,
        differential_comp (hiV.contMDiff.mdifferentiable (by simp) _)
          (hx.mdifferentiable (by simp) _), ContinuousLinearMap.comp_apply, h1, map_zero] at h2
      exact h2.symm.trans (map_zero _).symm
    · have h2 := congrArg (differential 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) · t 1) hcb
      rw [differential_comp (L.contMDiff_time.mdifferentiable (by simp) _) hd,
        ContinuousLinearMap.comp_apply, h1, map_zero, differential, mfderiv_eq_fderiv] at h2
      exact h2.symm

/-- **Copies of circles** on the two faces of the lens. -/
theorem exists_copies {γ : SimpleClosedCurve (𝓡 2) (R.surface V)} (hγ : ∀ t, 0 < L.height (γ t)) :
    ∃ γ₁ γ₂ : SimpleClosedCurve (𝓡 2) (R.surface L.side),
      (∀ t, R.incl L.side (γ₁ t) = R.incl V (γ t)) ∧
        ∀ t, R.incl L.side (γ₂ t) = L.flow (2 + 2 * L.height (γ t)) (R.incl V (γ t)) := by
  have he := L.isLensHeight.isMorseFunction.1
  have hγ1 : Periodic γ 1 := γ.periodic
  have key : ∀ (r : ℝ), r = 0 ∨ r = 2 → ∃ γ' : SimpleClosedCurve (𝓡 2) (R.surface L.side),
      ∀ t, R.incl L.side (γ' t) = L.flow (r * (1 + L.height (γ t))) (R.incl V (γ t)) := fun r hr =>
    L.exists_curve γ.contMDiff_toFun
      (contDiff_const.mul (contDiff_const.add (he.comp γ.contMDiff_toFun).contDiff)) (fun t => ?_)
      hγ1 (fun t => by rw [hγ1]) (fun s t h _ => γ.injective_mod s t h)
      fun t ht => (γ.immersion t ht).elim
  · obtain ⟨γ₁, h₁⟩ := key 0 (.inl rfl)
    obtain ⟨γ₂, h₂⟩ := key 2 (.inr rfl)
    exact ⟨γ₁, γ₂, fun t => by rw [h₁, zero_mul, L.isCollared.isFlowOf.map_zero],
      fun t => by rw [h₂]; ring_nf⟩
  · have h := L.isFold.apply_of_le (-L.height (γ t)) (by linarith [hγ t])
    rcases hr with rfl | rfl
    · rw [zero_mul, zero_sub, h, neg_add_cancel]
    · rw [show 2 * (1 + L.height (γ t)) - L.height (γ t) = 2 - -L.height (γ t) by ring,
        L.isFold.apply_two_sub, h, neg_add_cancel]

end FurtherProofs.FloerNaturality.SideReading.Lens

end
