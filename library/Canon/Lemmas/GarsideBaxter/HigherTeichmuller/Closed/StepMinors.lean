/-
A deck transformation in the frame of an arc.
-/
import Canon.Lemmas.GarsideBaxter.Anosov.IntervalMap
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Dynamics.ArcFrame

/-!
# A deck transformation in the frame of an arc

In the frame of an arc from `b` to `a`, a deck transformation that takes `b`, a point `z` of the
arc and `a` to three increasing points of the arc is totally positive up to a factor.

## Main statement

* `GarsideBaxter.HigherTeichmuller.exists_smul_isTotallyPositive_arc`
-/

open Matrix FockGoncharov GarsideBaxter.Anosov
open scoped MatrixGroups LinearAlgebra.Projectivization

namespace GarsideBaxter.HigherTeichmuller

variable {m : ℕ} {Γ : Type*} [Group Γ] {ρ₀ : Γ →* PSL(2, ℝ)} {ρ : Γ →* RealPGL m}
  {Ψ : ℙ ℝ (Fin 2 → ℝ) → RealFlag m}

/-- **The step in the frame of an arc.**  If a lift `N` carries `b`, `z`, `a` to increasing points
of the arc, with a point `w` of the arc before them, every lift `B` of the image carries `E⁻` and
`E⁺` to totally positive coordinates `u` and `u v`, and is totally positive up to a factor. -/
theorem exists_smul_isTotallyPositive_arc
    (hequiv : ∀ (γ : Γ) (M : SL(2, ℝ)) (A : GL (Fin m) ℝ), (M : PSL(2, ℝ)) = ρ₀ γ →
      (A : RealPGL m) = ρ γ → ∀ x ∈ geodesicEndpoints ρ₀, Ψ (M • x) = A • Ψ x)
    {g : GL (Fin m) ℝ} {a b z w : ℙ ℝ (Fin 2 → ℝ)} (hga : g • Ψ a = plusFlag m)
    (hgb : g • Ψ b = minusFlag m)
    (harc : IsArcCoordinates ρ₀ Ψ g a b)
    (ha : a ∈ geodesicEndpoints ρ₀) (hb : b ∈ geodesicEndpoints ρ₀)
    (hz : z ∈ geodesicEndpoints ρ₀) (hw : w ∈ geodesicEndpoints ρ₀)
    {γ : Γ} {N : SL(2, ℝ)} {B : GL (Fin m) ℝ} (hN : (N : PSL(2, ℝ)) = ρ₀ γ)
    (hB : (B : RealPGL m) = ρ γ) (hbz : IsInPositiveOrder ![b, z, a])
    (hord : IsInPositiveOrder ![b, N • b, N • z, N • a, a])
    (hbw : IsInPositiveOrder ![b, w, N • b, a]) :
    ∃ u v : GL (Fin m) ℝ, IsTotallyPositiveUnipotent u ∧ IsTotallyPositiveUnipotent v ∧
      g • Ψ (N • b) = u • minusFlag m ∧ g • Ψ (N • a) = (u * v) • minusFlag m ∧
      (g * B * g⁻¹) • minusFlag m = u • minusFlag m ∧
      (g * B * g⁻¹) • plusFlag m = (u * v) • minusFlag m ∧
      ∃ s : ℝ, s ≠ 0 ∧ (s • ((g * B * g⁻¹ : GL (Fin m) ℝ) :
        Matrix (Fin m) (Fin m) ℝ)).IsTotallyPositive := by
  have hmem := fun (x : ℙ ℝ (Fin 2 → ℝ)) (hx : x ∈ geodesicEndpoints ρ₀) =>
    smul_mem_endpoints hN hx
  have h₁ : IsInPositiveOrder ![b, N • b, N • z, a] := by
    convert isInPositiveOrder_comp hord (f := ![0, 1, 2, 4])
      (Fin.strictMono_iff_lt_succ.2 (by decide)) using 1
    funext i
    fin_cases i <;> rfl
  have h₂ : IsInPositiveOrder ![b, N • z, N • a, a] := by
    convert isInPositiveOrder_comp hord (f := ![0, 2, 3, 4])
      (Fin.strictMono_iff_lt_succ.2 (by decide)) using 1
    funext i
    fin_cases i <;> rfl
  obtain ⟨c, hc, hgc⟩ := harc z hz hbz
  obtain ⟨u₁, hu₁, -, hnext₁⟩ := harc w hw (isInPositiveOrder_left hbw)
  obtain ⟨u₂, hu₂, hgNb⟩ := hnext₁ _ (hmem b hb) hbw
  obtain ⟨p, hp, hgp, hnext₂⟩ := harc _ (hmem b hb) (isInPositiveOrder_right hbw)
  obtain rfl : p = u₁ * u₂ := eq_of_smul_minusFlag_eq hp.2.1 hp.1
    (IsTotallyPositiveUnipotent.mul hu₁ hu₂).2.1
    (IsTotallyPositiveUnipotent.mul hu₁ hu₂).1 (hgp.symm.trans hgNb)
  obtain ⟨u₃, hu₃, hgNz⟩ := hnext₂ _ (hmem z hz) h₁
  obtain ⟨q, hq, hgq, hnext₃⟩ := harc _ (hmem z hz) (isInPositiveOrder_left h₂)
  obtain rfl : q = u₁ * u₂ * u₃ := eq_of_smul_minusFlag_eq hq.2.1 hq.1
    (IsTotallyPositiveUnipotent.mul hp hu₃).2.1
    (IsTotallyPositiveUnipotent.mul hp hu₃).1 (hgq.symm.trans hgNz)
  obtain ⟨u₄, hu₄, hgNa⟩ := hnext₃ _ (hmem a ha) h₂
  have move : ∀ x ∈ geodesicEndpoints ρ₀, ∀ F, g • Ψ x = F →
      (g * B * g⁻¹) • F = g • Ψ (N • x) := fun x hx F hF => by
    rw [hequiv γ N B hN hB x hx, ← hF, mul_smul, mul_smul, inv_smul_smul]
  have hminus := (move b hb _ hgb).trans hgNb
  have hplus := (move a ha _ hga).trans hgNa
  refine ⟨u₁ * u₂, u₃ * u₄, hp, IsTotallyPositiveUnipotent.mul hu₃ hu₄, hgNb,
    by rw [hgNa, mul_assoc _ u₃ u₄], hminus,
    by rw [hplus, mul_assoc _ u₃ u₄],
    exists_smul_isTotallyPositive hu₁ hu₂ hu₃ hu₄ hc hplus hminus ((move z hz _ hgc.1).trans hgNz)⟩

end GarsideBaxter.HigherTeichmuller
