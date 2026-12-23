/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.LoopMonodromy
import Canon.Lemmas.KTheory.LoopMonodromy
import Canon.Lemmas.KTheory.TwistingLifts

/-!
# One splitting determines the monodromy

If one splitting along a closed loop changes by a character in going round, every splitting
does: two of them differ by a continuous family of characters of the torus, which is constant.

## Main results

* `KTheory.CompactOperatorBundle.hasLoopMonodromy_of_splitting`.
-/

open Set
open scoped Topology

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {G X H P ι : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] [Fintype ι]

/-- **One splitting with the character at the ends determines the monodromy.** -/
theorem hasLoopMonodromy_of_splitting (τ : CompactOperatorBundle G X H P) {a : (ι → ℝ) → G}
    {γ : ℝ → X} {ℓ : ι → ℝ} (hγ : γ 1 = γ 0) (S₀ : LoopSplitting τ a γ)
    (w₀ : unitary (H →L[ℂ] H)) (hw₀ : S₀.frame 1 = τ.act (S₀.frame 0) w₀)
    (h₀ : ∀ y : ι → ℝ, w₀ * S₀.rep 1 y =
      phase ((∑ i, ℓ i * y i : ℝ) : UnitAddCircle) * (S₀.rep 0 y * w₀)) :
    τ.HasLoopMonodromy a γ ℓ := by
  refine ⟨hγ, ⟨S₀⟩, fun S w hw y₀ => ?_⟩
  have hproj : ∀ s ∈ Icc (0 : ℝ) 1, τ.proj (S₀.frame s) = τ.proj (S.frame s) := fun s hs => by
    rw [S₀.proj_frame s hs, S.proj_frame s hs]
  have hv : ∀ s, ∃ v, s ∈ Icc (0 : ℝ) 1 → τ.act (S₀.frame s) v = S.frame s := fun s => by
    by_cases hs : s ∈ Icc (0 : ℝ) 1
    · exact (τ.exists_act_eq _ _ (hproj s hs)).imp fun v hv _ => hv
    · exact ⟨1, fun h => absurd h hs⟩
  choose v hv using hv
  have hθ : ∀ q : ℝ × (ι → ℝ), ∃ θ : UnitAddCircle, q.1 ∈ Icc (0 : ℝ) 1 →
      v q.1 * S.rep q.1 q.2 = phase θ * (S₀.rep q.1 q.2 * v q.1) := fun q => by
    by_cases hs : q.1 ∈ Icc (0 : ℝ) 1
    · refine (τ.exists_phase_of_act_eq (p := S₀.frame q.1) ?_).imp fun θ h _ => h
      rw [← τ.act_mul, ← τ.act_mul, hv _ hs, ← S.smul_frame _ hs, ← S₀.smul_frame _ hs,
        ← τ.smul_act, hv _ hs]
    · exact ⟨0, fun h => absurd h hs⟩
  choose θ hθ using hθ
  have hcont : ContinuousOn θ (Icc (0 : ℝ) 1 ×ˢ univ) := by
    intro q hq
    obtain ⟨O, hO, hqO, -, v', hv', hv'e⟩ := τ.exists_act_lift_near
      (f := fun s : Icc (0 : ℝ) 1 => S.frame s) (g := fun s : Icc (0 : ℝ) 1 => S₀.frame s)
      (y₀ := (⟨q.1, hq.1⟩ : Icc (0 : ℝ) 1)) isOpen_univ
      (continuousOn_iff_continuous_domRestrict.1 S.continuous_frame).continuousOn
      (continuousOn_iff_continuous_domRestrict.1 S₀.continuous_frame).continuousOn
      (fun s _ => (hproj _ s.2).symm) trivial
    obtain ⟨O', hO', hOO'⟩ := isOpen_induced_iff.1 hO
    let T : Set (ℝ × (ι → ℝ)) := (Icc (0 : ℝ) 1 ×ˢ univ) ∩ Prod.fst ⁻¹' O'
    have hqT : q.1 ∈ O' := by
      rw [← hOO'] at hqO
      exact hqO
    refine (continuousWithinAt_inter ((hO'.preimage continuous_fst).mem_nhds hqT)).1 ?_
    let g : T → Icc (0 : ℝ) 1 := fun z => ⟨z.1.1, z.2.1.1⟩
    have hg : Continuous g := (continuous_fst.comp continuous_subtype_val).subtype_mk _
    have hgm : ∀ z : T, g z ∈ O := fun z => by
      rw [← hOO']
      exact z.2.2
    have hV : IsStrongOn (fun z : T => v' (g z)) univ :=
      hv'.comp hg.continuousOn fun z _ => hgm z
    have hR : ∀ (S' : LoopSplitting τ a γ),
        IsStrongOn (fun z : T => S'.rep z.1.1 z.1.2) univ := fun S' =>
      (IsStrongOn.comp (u := fun q : ℝ × (ι → ℝ) => S'.rep q.1 q.2) S'.continuous_rep
        continuous_subtype_val.continuousOn fun z _ => z.2.1)
    have hT : Continuous fun z : T => θ z.1 := continuousOn_univ.1 <|
      continuousOn_phase (hV.mul (hR S)) ((hR S₀).mul hV) fun z _ => by
        have h : τ.act (S₀.frame z.1.1) (v' (g z)) = τ.act (S₀.frame z.1.1) (v z.1.1) :=
          (hv'e _ (hgm z)).trans (hv _ z.2.1.1).symm
        obtain ⟨e, he⟩ := τ.exists_phase_of_act_eq h
        rw [he, mul_assoc, hθ z.1 z.2.1.1, mul_phase_mul (S₀.rep z.1.1 z.1.2),
          mul_phase_mul (phase e)]
    exact (continuousOn_iff_continuous_domRestrict.2 hT) q ⟨hq, hqT⟩
  let c : ℝ → (ι → ℝ) → ℂ := fun s y => (AddCircle.toCircle (θ (s, y)) : ℂ)
  have hchar : c 1 = c 0 := by
    refine eq_of_continuous_characters c (fun s hs y y' => ?_) (fun s hs m => ?_)
      ((continuous_subtype_val.comp AddCircle.continuous_toCircle).comp_continuousOn hcont)
    · have h : θ (s, y + y') = θ (s, y) + θ (s, y') := by
        refine phase_mul_inj (u := S₀.rep s (y + y') * v s) ?_
        rw [← hθ (s, y + y') hs, S.rep_add s hs, ← mul_assoc, hθ (s, y) hs, mul_assoc, mul_assoc,
          hθ (s, y') hs, mul_phase_mul, ← mul_assoc, ← phase_add, ← mul_assoc (S₀.rep s y),
          ← S₀.rep_add s hs]
      simp only [c, h, AddCircle.toCircle_add, Circle.coe_mul]
    · have h : θ (s, fun i => (m i : ℝ)) = 0 := by
        refine phase_mul_inj (u := S₀.rep s (fun i => (m i : ℝ)) * v s) ?_
        rw [← hθ (s, fun i => (m i : ℝ)) hs, phase_zero, one_mul, S.rep_int s hs, S₀.rep_int s hs,
          mul_one, one_mul]
      simp [c, h]
  have h01 : θ (1, y₀) = θ (0, y₀) :=
    AddCircle.injective_toCircle one_ne_zero (Subtype.ext (congrFun hchar y₀))
  obtain ⟨e, he⟩ := τ.exists_phase_of_act_eq (p := S₀.frame 0) (u := w₀ * v 1) (w := v 0 * w) (by
    rw [← τ.act_mul, ← τ.act_mul, ← hw₀, hv 1 (by simp), hv 0 (by simp), hw])
  have key : w * S.rep 1 y₀ =
      phase ((∑ i, ℓ i * y₀ i : ℝ) : UnitAddCircle) * (S.rep 0 y₀ * w) := by
    have h1 : w₀ * v 1 * S.rep 1 y₀ =
        phase ((∑ i, ℓ i * y₀ i : ℝ) : UnitAddCircle) * (phase (θ (0, y₀)) *
          (S₀.rep 0 y₀ * (w₀ * v 1))) := by
      rw [mul_assoc, hθ (1, y₀) (by simp), h01]
      dsimp only
      rw [mul_phase_mul w₀, ← mul_assoc w₀, h₀, mul_assoc, mul_assoc,
        mul_phase_mul (phase (θ (0, y₀)))]
    rw [he, mul_phase_mul (S₀.rep 0 y₀), mul_phase_mul (phase (θ (0, y₀))),
      ← mul_assoc (S₀.rep 0 y₀), ← mul_assoc (phase (θ (0, y₀))), ← hθ (0, y₀) (by simp)] at h1
    refine mul_left_cancel (a := phase e * v 0) ?_
    simp only [mul_assoc] at h1 ⊢
    rw [mul_phase_mul (v 0), mul_phase_mul (phase e)]
    exact h1
  have h := congrArg (fun u : unitary (H →L[ℂ] H) => (u : H →L[ℂ] H)) key
  rw [coe_phase_mul, Submonoid.coe_mul, AddCircle.toCircle_apply_mk, div_one] at h
  exact h

end KTheory.CompactOperatorBundle
