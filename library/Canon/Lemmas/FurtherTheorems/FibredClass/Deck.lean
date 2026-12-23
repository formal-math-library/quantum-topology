/-
Heights of a real class and deck transformations.
-/
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FurtherTheorems.FibredClass.Height

/-!
# Heights and deck transformations

On a universal cover of `N` a height for a class `v` changes under a deck transformation by a
constant, the value of `v` on the loop that belongs to the transformation.

## Main results

* `FurtherTheorems.FibredClass.IsHeight.apply_sub_eq`: the change does not depend on the point.
* `FurtherTheorems.FibredClass.exists_deck_class`: the change is the value of the class of a loop.
-/

open Manifold3

namespace FurtherTheorems.FibredClass

variable {N Y : Type*} [TopologicalSpace N] [TopologicalSpace Y] {x₀ : N} {π : C(Y, N)}
  {v : RealFirstCohomology N x₀} {h : Y → ℝ}

/-- A height changes under a deck transformation by the same amount at every point. -/
theorem IsHeight.apply_sub_eq [PathConnectedSpace N] [PathConnectedSpace Y] (hh : IsHeight π v h)
    {g : C(Y, Y)} (hg : ∀ z, π (g z) = π z) (y z : Y) : h (g z) - h z = h (g y) - h y := by
  let d : Path y z := PathConnectedSpace.somePath _ _
  let γ : Path y (g y) := PathConnectedSpace.somePath _ _
  let δ : Path x₀ (π y) := PathConnectedSpace.somePath _ _
  let ℓ : Path (π y) (π y) := (γ.map π.continuous).cast rfl (hg y).symm
  let e : Path (π y) (π z) := d.map π.continuous
  let γ' : Path z (g z) := (d.symm.trans γ).trans (d.map g.continuous)
  have h1 := hh.sub_eq δ ℓ γ.toContinuousMap fun t => rfl
  have h2 := hh.sub_eq (δ.trans e) ((e.symm.trans ℓ).trans e) γ'.toContinuousMap fun t => by
    simp only [γ', ℓ, e, Path.coe_toContinuousMap, Path.trans_apply]
    split_ifs <;> simp [hg]
  simp only [Path.coe_toContinuousMap, γ.source, γ.target, γ'.source, γ'.target] at h1 h2
  rw [h1, h2]
  congr 3
  have key : ∀ q : Path.Homotopic.Quotient (π y) x₀,
      (Path.Homotopic.Quotient.mk e).trans ((Path.Homotopic.Quotient.mk e).symm.trans q) = q :=
    fun q => by rw [← Path.Homotopic.Quotient.trans_assoc]; simp
  simp [Path.trans_symm, key]

/-- The deck transformations of a universal cover are classes of loops at the base point: a height
changes under a deck transformation by the value of its class. -/
theorem exists_deck_class [PathConnectedSpace N] [SimplyConnectedSpace Y]
    [LocallyPathConnectedSpace Y] (hπ : IsCoveringMap π) (x₀ : N) :
    ∃ c : (Y ≃ₜ Y) → FundamentalGroup N x₀,
      (∀ g k : Y ≃ₜ Y, (∀ y, π (g y) = π y) → (∀ y, π (k y) = π y) →
        (Commute (c g) (c k) ↔ Commute g k)) ∧
      ∀ (v : RealFirstCohomology N x₀) (h : Y → ℝ), IsHeight π v h →
        ∀ g : Y ≃ₜ Y, (∀ y, π (g y) = π y) → ∀ y, h (g y) - h y = v (.ofMul (c g)) := by
  classical
  obtain ⟨y⟩ : Nonempty Y := inferInstance
  obtain ⟨D, Φ, hD, hΦ⟩ := hπ.exists_deck_mulEquiv_fundamentalGroup y
  let δ : Path x₀ (π y) := PathConnectedSpace.somePath _ _
  let T := FundamentalGroup.fundamentalGroupMulEquivOfPath δ.symm
  have hmem : ∀ g : Y ≃ₜ Y, (∀ z, π (g z) = π z) → g ∈ D := fun g hg => (hD g).2 (funext hg)
  refine ⟨fun g => if hg : g ∈ D then T (Φ ⟨g, hg⟩).unop else 1, fun g k hg hk => ?_,
    fun v h hh g hg z => ?_⟩ <;> dsimp only
  · rw [dif_pos (hmem g hg), dif_pos (hmem k hk), commute_iff_eq, ← map_mul, ← map_mul,
      T.injective.eq_iff, ← MulOpposite.unop_mul, ← MulOpposite.unop_mul,
      MulOpposite.unop_injective.eq_iff, ← map_mul, ← map_mul, Φ.injective.eq_iff,
      ← Subtype.coe_injective.eq_iff, eq_comm]
    rfl
  · rw [dif_pos (hmem g hg)]
    refine (hh.apply_sub_eq (g := (g : C(Y, Y))) hg y z).trans ?_
    let γ : Path y (g y) := PathConnectedSpace.somePath _ _
    let ℓ : Path (π y) (π y) := (γ.map π.continuous).cast rfl (hg y).symm
    rw [hΦ ⟨g, hmem g hg⟩ γ ℓ fun t => rfl]
    have := hh.sub_eq δ ℓ γ.toContinuousMap fun t => rfl
    simp only [Path.coe_toContinuousMap, γ.source, γ.target] at this
    refine this.trans (congrArg (fun a => v (.ofMul a)) ?_)
    rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_apply, Path.symm_symm]
    exact Path.Homotopic.Quotient.trans_assoc (.mk δ) (.mk ℓ) (.mk δ.symm)

end FurtherTheorems.FibredClass
