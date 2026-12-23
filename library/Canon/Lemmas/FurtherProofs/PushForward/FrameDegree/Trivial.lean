/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.FrameDegree.Basic
import Canon.Lemmas.FurtherProofs.PushForward.FrameDegree.Lift
import Canon.Lemmas.Topology.AngleCocycle.Product

/-!
# Frames of degree zero

Frames over a torus that extend over the product of a simply connected space without nontrivial
line bundles with a circle have degree zero.

## Main results

* `KTheory.CompactOperatorBundle.hasFrameDegree_zero_of_extends`.
-/

noncomputable section

open AngleCocycle Set Topology

namespace KTheory.CompactOperatorBundle

variable {G X H P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G X H P}

/-- **Frames that extend over a simply connected space have degree zero.** -/
theorem hasFrameDegree_zero_of_extends {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    [T2Space Y] [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]
    (hY : HasTrivialLineBundles Y) {f : Y → ℝ → P}
    (hf : Continuous fun q : Y × ℝ => f q.1 q.2) (hper : ∀ y t, f y (t + 1) = f y t)
    (hproj : ∀ y y' t, τ.proj (f y t) = τ.proj (f y' t)) {c : ℝ → Y} (hc : Continuous c)
    (hc1 : ∀ s, c (s + 1) = c s) :
    τ.HasFrameDegree (fun s t => f (c s) t) 0 := by
  let F : Y × UnitAddCircle → P := fun q => Function.Periodic.lift (hper q.1) q.2
  have hF : Continuous F := by
    have hq : IsOpenQuotientMap (Prod.map id ((↑) : ℝ → UnitAddCircle) : Y × ℝ → _) :=
      IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk
    exact hq.isQuotientMap.continuous_iff.2 hf
  have hF₀ : Continuous fun q : Y × UnitAddCircle => F (c 0, q.2) := hF.comp (by fun_prop)
  obtain ⟨ι, _, U, u, z, hU, hcov, hu, huf, hz, hzu⟩ := τ.exists_phaseCocycle hF hF₀ (by
    rintro ⟨y, v⟩
    induction v using QuotientAddGroup.induction_on with
    | H t => exact hproj y (c 0) t)
  have hg : ∀ (a : ι) (v : UnitAddCircle), ∃ θ, (c 0, v) ∈ U a → u a (c 0, v) = phase θ * 1 :=
    fun a v => by
      by_cases hv : (c 0, v) ∈ U a
      · exact (τ.exists_phase_of_act_eq ((huf a _ hv).trans (τ.act_one _).symm)).imp
          fun θ hθ _ => hθ
      · exact ⟨0, fun h => absurd h hv⟩
  choose g hg using hg
  obtain ⟨φ, hφ, hφz, -⟩ := exists_isTrivial₁_extends hU hcov hz (fun v => hY ι _
    (fun a => (hU a).preimage (by fun_prop)) (fun y => hcov (y, v)) _
    (hz.restrict (j := fun y : Y => (y, v)) (π := id) (by fun_prop) fun a => subset_rfl)) (c 0)
    (g := g) (fun a => continuousOn_phase ((hu a).comp (g := fun v => (c 0, v)) (by fun_prop)
      fun v hv => hv) (isStrongOn_const 1 _) (hg a)) fun a b v hv => by
        have h := hzu a b _ hv
        rw [hg a v hv.1, hg b v hv.2, ← mul_assoc, ← phase_add] at h
        rw [phase_mul_inj h, add_sub_cancel_right]
  obtain ⟨θ, hθ, hθu⟩ := exists_isStrongOn_univ hU hcov hu hφ fun a b x hx => by
    rw [← hφz a b x hx]
    exact hzu a b x hx
  refine ⟨fun s t => θ (c s, t), fun v => ?_, fun s t => ?_, fun s t a b => ?_⟩
  · exact (continuousOn_univ.1 (hθ v)).comp ((hc.comp continuous_fst).prodMk
      ((AddCircle.continuous_mk' 1).comp continuous_snd))
  · obtain ⟨a, ha⟩ := hcov (c s, t)
    exact ((congrArg _ (hθu a _ ha)).trans ((τ.act_phase_mul _ _ _).trans (huf a _ ha))).symm
  · have h1 : c (s + a) = c s := by simpa using (Function.Periodic.int_mul hc1 a) s
    have h2 : ((t + b : ℝ) : UnitAddCircle) = t := by
      rw [AddCircle.coe_add, show ((b : ℝ) : UnitAddCircle) = 0 from
        (AddCircle.coe_eq_zero_iff 1).2 ⟨b, zsmul_one b⟩, add_zero]
    simp [h1, h2]

end KTheory.CompactOperatorBundle
