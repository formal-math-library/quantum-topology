/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.Average
import Canon.Lemmas.KTheory.StrongFamily
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Averages of the phases of projective cocycles

Let unitary operators depend on an element of a compact group, on a point of a space on which the
group acts and on a time.  If they are the identity at the time zero and form a cocycle of the group
up to phases, then at the time one they become a cocycle after a change of the phases: the phases
have real logarithms, which are averaged over the group.

## Main results

* `KTheory.exists_phase_cocycle`: the change of the phases.
-/

open MeasureTheory Set Topology unitInterval

noncomputable section

namespace KTheory

open AlgAction

/-- A real function on the unit interval that starts at zero and takes integers as values is
zero. -/
theorem eq_zero_of_coe_eq_zero {k : I → ℝ} (hk : Continuous k) (hk₀ : k 0 = 0)
    (h : ∀ t, (k t : UnitAddCircle) = 0) (t : I) : k t = 0 :=
  congrFun ((AddCircle.isCoveringMap_coe (1 : ℝ)).eq_of_comp_eq hk (g₂ := fun _ => 0)
    continuous_const (funext fun s => (h s).trans (AddCircle.coe_zero _).symm) 0 hk₀) t

/-- A homotopy to the circle that starts at zero has a real logarithm. -/
theorem exists_real_lift {A : Type*} [TopologicalSpace A] {θ : I × A → UnitAddCircle}
    (hθ : Continuous θ) (h₀ : ∀ a, θ (0, a) = 0) :
    ∃ κ : I × A → ℝ, Continuous κ ∧ (∀ a, κ (0, a) = 0) ∧ ∀ z, (κ z : UnitAddCircle) = θ z := by
  have h := AddCircle.isCoveringMap_coe (1 : ℝ)
  have h' : ∀ a, (⟨θ, hθ⟩ : C(I × A, UnitAddCircle)) (0, a) =
      ((ContinuousMap.const A (0 : ℝ) a : ℝ) : UnitAddCircle) :=
    fun a => (h₀ a).trans (AddCircle.coe_zero _).symm
  exact ⟨h.liftHomotopy _ _ h', map_continuous _, h.liftHomotopy_zero _ _ h',
    fun z => congrFun (h.liftHomotopy_lifts _ _ h') z⟩

variable {G Q H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace Q] [MulAction G Q] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H]

/-- **A real cocycle of two variables of a compact group is a coboundary**: the average over one of
the variables. -/
theorem exists_real_coboundary {κ : (G × G) × Q → ℝ} (hκ : Continuous κ)
    (hcoc : ∀ g h k q, κ ((g, h), q) + κ ((g * h, k), q) =
      κ ((h, k), g⁻¹ • q) + κ ((g, h * k), q)) :
    ∃ b : G × Q → ℝ, Continuous b ∧
      (∀ g h q, κ ((g, h), q) + b (g * h, q) = b (h, g⁻¹ • q) + b (g, q)) ∧
      ∀ q q', (∀ g h, κ ((g, h), q') = κ ((g, h), q)) → ∀ g, b (g, q') = b (g, q) := by
  let _ := borel G
  have : BorelSpace G := ⟨rfl⟩
  have hi : ∀ f : G → ℝ, Continuous f → Integrable f (probHaar G) := fun f hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  refine ⟨fun z => ∫ k, κ ((z.1, k), z.2) ∂probHaar G, ?_, fun g h q => ?_, fun q q' h g => ?_⟩
  · exact continuousOn_univ.1 (continuousOn_integral_of_compact_support isCompact_univ
      (f := fun (z : G × Q) k => κ ((z.1, k), z.2)) (by fun_prop)
      fun _ x _ hx => absurd (mem_univ x) hx)
  · have h₁ := integral_mul_left_eq_self (μ := probHaar G) (fun k => κ ((g, k), q)) h
    have h₂ : ∫ _, κ ((g, h), q) ∂probHaar G = κ ((g, h), q) := by simp
    change _ + ∫ k, κ ((g * h, k), q) ∂probHaar G =
      ∫ k, κ ((h, k), g⁻¹ • q) ∂probHaar G + ∫ k, κ ((g, k), q) ∂probHaar G
    rw [← h₁, ← h₂, ← integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
      ← integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop))]
    exact integral_congr_ae (.of_forall fun k => hcoc g h k q)
  · exact integral_congr_ae (.of_forall fun k => h g k)

/-- **Phases that make a projective cocycle a cocycle.**  They are the same at points at which the
operators are conjugate. -/
theorem exists_phase_cocycle (hsmul : Continuous fun z : G × Q => z.1 • z.2)
    {W : (G × Q) × I → unitary (H →L[ℂ] H)} (hW : IsStrongOn W univ) (hW₀ : ∀ z, W (z, 0) = 1)
    (hmul : ∀ g h q t, ∃ θ, W ((g, q), t) * W ((h, g⁻¹ • q), t) = phase θ * W ((g * h, q), t)) :
    ∃ β : G × Q → UnitAddCircle, Continuous β ∧
      (∀ g h q, phase (β (g * h, q)) * W ((g * h, q), 1) =
        phase (β (g, q)) * W ((g, q), 1) * (phase (β (h, g⁻¹ • q)) * W ((h, g⁻¹ • q), 1))) ∧
      ∀ (q q' : Q) (u : unitary (H →L[ℂ] H)),
        (∀ (g h : G) t, W ((h, g • q'), t) = star u * W ((h, g • q), t) * u) →
        ∀ g, β (g, q') = β (g, q) := by
  choose θ hθ using hmul
  let Θ : I × ((G × G) × Q) → UnitAddCircle := fun z => θ z.2.1.1 z.2.1.2 z.2.2 z.1
  have hc : Continuous Θ := by
    have hs : Continuous fun z : I × ((G × G) × Q) => z.2.1.1⁻¹ • z.2.2 :=
      hsmul.comp (continuous_snd.fst.fst.inv.prodMk continuous_snd.snd)
    refine continuousOn_univ.1 (continuousOn_phase
      (u := fun z => W ((z.2.1.1, z.2.2), z.1) * W ((z.2.1.2, z.2.1.1⁻¹ • z.2.2), z.1))
      (w := fun z => W ((z.2.1.1 * z.2.1.2, z.2.2), z.1))
      (IsStrongOn.mul (hW.comp ?_ (mapsTo_univ _ _)) (hW.comp ?_ (mapsTo_univ _ _)))
      (hW.comp ?_ (mapsTo_univ _ _)) fun z _ => hθ _ _ _ _)
    · fun_prop
    · exact (((continuous_snd.fst.snd).prodMk hs).prodMk continuous_fst).continuousOn
    · fun_prop
  obtain ⟨κ, hκ, hκ₀, hκθ⟩ := exists_real_lift hc fun z => phase_mul_inj (H := H) (u := 1) (by
    have h := hθ z.1.1 z.1.2 z.2 0
    rw [hW₀, hW₀, hW₀, one_mul] at h
    rw [← h, phase_zero, one_mul])
  obtain ⟨b, hb, hbκ, hbq⟩ := exists_real_coboundary (κ := fun z => κ (1, z)) (by fun_prop)
    fun g h k q => by
      refine sub_eq_zero.1 (eq_zero_of_coe_eq_zero (k := fun t => κ (t, ((g, h), q)) +
        κ (t, ((g * h, k), q)) - (κ (t, ((h, k), g⁻¹ • q)) + κ (t, ((g, h * k), q))))
        (by fun_prop) (by simp only [hκ₀, add_zero, sub_zero]) (fun t => ?_) 1)
      rw [AddCircle.coe_sub, AddCircle.coe_add, AddCircle.coe_add, hκθ, hκθ, hκθ, hκθ, sub_eq_zero]
      refine phase_mul_inj (H := H) (u := W ((g * h * k, q), t)) ?_
      have h₁ := hθ g (h * k) q t
      have h₂ := hθ h k (g⁻¹ • q) t
      have h₃ := hθ (g * h) k q t
      rw [mul_inv_rev, mul_smul] at h₃
      change phase (θ g h q t + θ (g * h) k q t) * _ =
        phase (θ h k (g⁻¹ • q) t + θ g (h * k) q t) * _
      rw [phase_add, mul_assoc, ← h₃, ← mul_assoc, ← hθ, mul_assoc, h₂, mul_phase_mul, h₁,
        ← mul_assoc, ← phase_add, mul_assoc g]
  refine ⟨fun z => -(b z : UnitAddCircle), ?_, fun g h q => ?_, fun q q' u hu g => ?_⟩
  · exact ((AddCircle.continuous_mk' 1).comp hb).neg
  · have h₁ := congrArg (fun x : ℝ => (x : UnitAddCircle)) (hbκ g h q)
    simp only [AddCircle.coe_add, hκθ] at h₁
    change θ g h q 1 + _ = _ at h₁
    change phase (-(b (g * h, q) : UnitAddCircle)) * _ = phase (-(b (g, q) : UnitAddCircle)) * _ *
      (phase (-(b (h, g⁻¹ • q) : UnitAddCircle)) * _)
    rw [mul_phase_mul, mul_assoc (phase _), hθ, ← mul_assoc, ← mul_assoc, ← phase_add, ← phase_add,
      ← neg_add, ← h₁, neg_add_rev, neg_add_cancel_right]
  · refine congrArg (fun x : ℝ => -(x : UnitAddCircle)) (hbq q q' (fun g h => ?_) g)
    refine sub_eq_zero.1 (eq_zero_of_coe_eq_zero (k := fun t => κ (t, ((g, h), q')) -
      κ (t, ((g, h), q))) (by fun_prop) (by simp only [hκ₀, sub_zero]) (fun t => ?_) 1)
    rw [AddCircle.coe_sub, hκθ, hκθ, sub_eq_zero]
    have h₁ : ∀ h, W ((h, q'), t) = star u * W ((h, q), t) * u := fun h => by
      have := hu 1 h t
      rwa [one_smul, one_smul] at this
    refine phase_mul_inj (H := H) (u := W ((g * h, q'), t)) ((hθ g h q' t).symm.trans ?_)
    calc W ((g, q'), t) * W ((h, g⁻¹ • q'), t)
        = star u * (W ((g, q), t) * W ((h, g⁻¹ • q), t)) * u := by
          rw [h₁, hu]
          simp only [mul_assoc]
          rw [← mul_assoc u, Unitary.mul_star_self, one_mul]
      _ = phase (θ g h q t) * W ((g * h, q'), t) := by
          rw [hθ, mul_phase_mul, mul_assoc (phase _), ← h₁]

end KTheory
