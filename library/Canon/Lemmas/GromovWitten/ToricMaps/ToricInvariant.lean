/-
The descendant invariants of a toric Calabi-Yau threefold are integrals over the fixed stable maps.
-/
import Canon.Lemmas.GromovWitten.ToricMaps.FixedClasses
import Canon.Lemmas.GromovWitten.ToricMaps.FixedIntegral
import Canon.Lemmas.GromovWitten.ToricMaps.GraphSum
import Canon.Lemmas.GromovWitten.ToricMaps.InvariantValue
import Canon.Lemmas.GromovWitten.ToricMaps.MapGraphValue

/-!
# Virtual localisation for a toric threefold

The descendant invariants of a toric Calabi-Yau threefold are the integrals of the virtual
localisation formula over the space of the stable maps that the torus fixes.

## Main results

* `GromovWitten.ToricMaps.fixedIntegral_eq_integral`: for generic parameters of the three-torus.
* `GromovWitten.ToricMaps.hasValue_descendantInvariant`: the invariants in `ℚ(s₁, s₂)`.
-/

open FurtherNotions.TorusKnotBrane

noncomputable section

namespace GromovWitten.ToricMaps

variable (X : ToricTriangulation) (g : ℕ) (β : ℤ × ℤ →₀ ℤ) {n : ℕ}

/-- **Virtual localisation for a toric threefold**: for generic parameters `u` of the three-torus,
`fixedIntegral` is the integral of `∏ ψ_k^(a_k) ev_k^* γ_k` over the virtual class of the space of
the stable maps of genus `g` and class `β` that the torus fixes, over the Euler class of the virtual
normal bundle of this space. -/
theorem fixedIntegral_eq_integral {u : Fin 3 → ℂ} (hu : X.IsGeneric u) (a : Fin n → ℕ)
    (γ : Fin n → Fin X.numTriangles → ℂ) : X.fixedIntegral u g β a γ =
      FixedSpace.integral (FixedSpace.virtualClass g n β hu *
        Ring.inverse (FixedSpace.normalClass g n β hu) * (List.ofFn fun k =>
          FixedSpace.psi X g β u k ^ a k * FixedSpace.ev g β k (γ k)).prod) := by
  rw [FixedSpace.integral_eq_finsum, fixedIntegral_eq_finsum]
  refine finsum_congr fun Γ => ?_
  rw [FixedSpace.pullback_glue_integrand, map_smul, smul_eq_mul, mul_left_comm,
    ← Γ.graph.integral_eq_inverse_normalClass Γ.order_eq Γ.exists_slotVertex_eq hu a]
  rfl

/-- **The equivariant descendant invariants of a toric Calabi–Yau threefold are integrals over the
fixed stable maps**: if the parameters `s` of the two-torus that fixes the volume form are linearly
independent over `ℚ`, the invariant `⟨τ_(a₁)(δ₁) ⋯ τ_(aₙ)(δₙ)⟩_(g,β)` has there the value of the
integral of `∏ ψ_k^(a_k) ev_k^* γ_k` over the virtual class of the space of the stable maps of genus
`g` and class `β` that the torus fixes, over the Euler class of the virtual normal bundle of this
space.  Here `γ` is the value of `δ`. -/
theorem hasValue_descendantInvariant {s : Fin 2 → ℂ} (hs : LinearIndependent ℚ s) (a : Fin n → ℕ)
    {γ : Fin n → Fin X.numTriangles → ℂ} {δ : Fin n → Fin X.numTriangles → EquivariantField}
    (hδ : ∀ k σ, HasValue s (δ k σ) (γ k σ)) :
    HasValue s (X.descendantInvariant g β a δ)
      (FixedSpace.integral (FixedSpace.virtualClass g n β (X.isGeneric_of_linearIndependent hs) *
        Ring.inverse (FixedSpace.normalClass g n β (X.isGeneric_of_linearIndependent hs)) *
          (List.ofFn fun k => FixedSpace.psi X g β ![s 0, s 1, 0] k ^ a k *
            FixedSpace.ev g β k (γ k)).prod)) :=
  fixedIntegral_eq_integral X g β (X.isGeneric_of_linearIndependent hs) a γ ▸
    X.hasValue_fixedIntegral hs g β a hδ

end GromovWitten.ToricMaps

end
