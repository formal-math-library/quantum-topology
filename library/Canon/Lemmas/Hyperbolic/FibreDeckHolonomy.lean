/-
The holonomy representation of a monodromy on the deck group of the universal cover.
-/
import Canon.Lemmas.Covering.DeckAutomorphism
import Canon.Lemmas.FareySet.StabilizerTransport
import Canon.Lemmas.Hyperbolic.FibreParabolic

/-!
# The holonomy on the deck group

Let `p : E → S` be the universal cover with deck group `G`, and `r` a holonomy representation of
`φ`, read on `G` as `ρ`: `ρ ((deck c)⁻¹) = r c`. A lift of `φ` equivariant along an automorphism
`α` makes `ρ ∘ α` conjugate to `ρ`, and the stabilisers of a `G`-set with finitely many orbits
permuted by a bijection equivariant along `α`, when infinite cyclic, have parabolic images.

* `Hyperbolic.IsFibreHolonomy.exists_conj_deck`.
* `Hyperbolic.IsFibreHolonomy.isParabolic_deck_stabilizer`.
-/

open MulOpposite
open scoped Manifold MatrixGroups

noncomputable section

universe u

namespace Hyperbolic

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) 1 S]
  {o : Manifold.Orientation 𝓘(ℝ, ℂ) S} {φ : S ≃ₜ S} {x₀ : S}
  {r : FundamentalGroup S x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
  {E : Type*} [TopologicalSpace E] [SimplyConnectedSpace E] {G : Type*} [Group G] [MulAction G E]
  {p : E → S} {hp : IsQuotientCoveringMap p G} {e : p ⁻¹' {x₀}}
  {ρ : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ} {Φ : C(E, E)} {α : G ≃* G}

/-- On the deck group, the automorphism of a lift of the monodromy is, after the holonomy, the
conjugation by an element; the holonomy is injective. -/
theorem IsFibreHolonomy.exists_conj_deck (hr : IsFibreHolonomy o φ r)
    (hρ : ∀ c, ρ (unop (hp.fundamentalGroupToMulOpposite e c))⁻¹ = r c)
    (hΦ : ∀ a, p (Φ a) = φ (p a)) (hα : ∀ (g : G) (a : E), Φ (g • a) = α g • Φ a) :
    Function.Injective ρ ∧ ∃ A, ∀ g, ρ (α g) = A * ρ g * A⁻¹ := by
  have hsurj : ∀ g : G, ∃ c, (unop (hp.fundamentalGroupToMulOpposite e c))⁻¹ = g := fun g => by
    obtain ⟨c, hc⟩ := hp.fundamentalGroupToMulOpposite_surjective e (op g⁻¹)
    exact ⟨c, by rw [hc, unop_op, inv_inv]⟩
  obtain ⟨K, hK, q₀, hq⟩ := hr
  let γ : Path (Φ e.1) e.1 := PathConnectedSpace.somePath _ _
  let δ : Path (φ x₀) x₀ := (γ.map hp.continuous).cast
    (by show φ x₀ = p (Φ e.1); rw [hΦ, show p e.1 = x₀ from e.2]) e.2.symm
  obtain ⟨A, -, hA⟩ := hq.monodromy_conj hK.1 δ
  refine ⟨fun g g' hgg => ?_, A, fun g => ?_⟩
  · obtain ⟨c, rfl⟩ := hsurj g
    obtain ⟨c', rfl⟩ := hsurj g'
    rw [hρ, hρ] at hgg
    rw [hq.injective hgg]
  · obtain ⟨c, rfl⟩ := hsurj g
    rw [hρ, ← hA, ← hρ, map_inv α,
      ← hp.fundamentalGroupToMulOpposite_conj_map (φ := (φ : C(S, S))) hΦ hα e γ δ
        (fun _ => rfl) c]

/-- If a bijection of a `G`-set with finitely many orbits is equivariant along the automorphism of
the monodromy, a generator of infinite order of a stabiliser has parabolic holonomy. -/
theorem IsFibreHolonomy.isParabolic_deck_stabilizer (hr : IsFibreHolonomy o φ r)
    (hρ : ∀ c, ρ (unop (hp.fundamentalGroupToMulOpposite e c))⁻¹ = r c)
    (hΦ : ∀ a, p (Φ a) = φ (p a)) (hα : ∀ (g : G) (a : E), Φ (g • a) = α g • Φ a)
    {C : Type*} [MulAction G C] [Finite (MulAction.orbitRel.Quotient G C)] {Φc : C ≃ C}
    (hΦc : ∀ (g : G) (x : C), Φc (g • x) = α g • Φc x) {c : C} {g : G}
    (hgen : MulAction.stabilizer G c = Subgroup.zpowers g)
    (hinf : ∀ n : ℤ, g ^ n = 1 → n = 0)
    {M : SL(2, ℂ)} (hM : (M : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = ρ g) :
    (Matrix.SpecialLinearGroup.toGL M).IsParabolic := by
  obtain ⟨k, hk, h, hkh⟩ := FareySet.exists_iterate_eq_smul α hΦc c
  have hper := FareySet.iterate_eq_conj_or_inv_conj α hΦc hgen hinf hkh
  -- back to the loops
  let γ : Path (Φ e.1) e.1 := PathConnectedSpace.somePath _ _
  let δ : Path (φ x₀) x₀ := (γ.map hp.continuous).cast
    (by show φ x₀ = p (Φ e.1); rw [hΦ, show p e.1 = x₀ from e.2]) e.2.symm
  let D : FundamentalGroup S x₀ →* G :=
    (MulEquiv.inv' G).symm.toMonoidHom.comp (hp.fundamentalGroupToMulOpposite e)
  have hD : ∀ d, D d = (unop (hp.fundamentalGroupToMulOpposite e d))⁻¹ := fun _ => rfl
  have hbij : Function.Bijective D :=
    (MulEquiv.inv' G).symm.bijective.comp ⟨hp.fundamentalGroupToMulOpposite_injective e,
      hp.fundamentalGroupToMulOpposite_surjective e⟩
  set ψ : FundamentalGroup S x₀ → FundamentalGroup S x₀ := fun d =>
    FundamentalGroup.fundamentalGroupMulEquivOfPath δ
      (FundamentalGroup.map (φ : C(S, S)) x₀ d)
  have hψ : Function.Semiconj D ψ α := fun d => by
    rw [hD, hD, map_inv α, ← hp.fundamentalGroupToMulOpposite_conj_map (φ := (φ : C(S, S)))
      hΦ hα e γ δ (fun _ => rfl) d]
  obtain ⟨c₁, hc₁⟩ := hbij.2 g
  obtain ⟨c₂, hc₂⟩ := hbij.2 h
  have hne : c₁ ≠ 1 := by
    rintro rfl
    rw [map_one] at hc₁
    exact one_ne_zero (hinf 1 (by rw [← hc₁, one_zpow]))
  refine hr.isParabolic_of_periodic_class δ hne hk (h := c₂) ?_
    (hM.trans (by rw [← hc₁, hD, hρ]))
  have hk₁ := (hψ.iterate_right k).eq c₁
  rw [hc₁] at hk₁
  refine hper.imp (fun e₁ => hbij.1 ?_) (fun e₁ => hbij.1 ?_) <;>
    simp only [map_mul, map_inv, hc₁, hc₂, ← e₁] <;> exact hk₁

end Hyperbolic

end
