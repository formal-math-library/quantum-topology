/-
Local cocycles of a surface after a bend are twisted along one circle.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Bumps.Proofs.BendPotentials
import Canon.Lemmas.FurtherProofs.FloerNaturality.Bumps.Proofs.CirclePowers
import Canon.Lemmas.FurtherProofs.FloerNaturality.Bumps.Proofs.CocyclesOn

/-!
# Cocycles that are known off the circle of a bend

A bend adds a handle to a surface.  A local cocycle that is known off the circle of the handle is
known up to a power of one integral cocycle, which jumps across the circle.

## Main result

* `FurtherProofs.FloerNaturality.IsBendPair.exists_twist`
-/

noncomputable section

open Set Filter Function Canon FloerAnalysis IsLocalCocycle
open scoped Topology

namespace FurtherProofs.FloerNaturality.IsBendPair

open BasedSurface

variable {F F' : BasedSurface} {M : Type*} [TopologicalSpace M] {G : Type} [Group G]
  {i : C(F, M)} {i' : C(F', M)} {K : Cut F'} {h : Diffeo F K.base} {B B' A : Set M}

open Classical in
/-- **Twists along the circle.**  A cocycle of the new surface that is known off the circle is known
up to a power of an integral cocycle. -/
theorem exists_twist (H : IsBendPair i i' K h B B') (hA : B' ⊆ A) {φ θ : F' → F' → G}
    (hφ : IsCocycleOn φ (i' ⁻¹' A)) (hθ : ∀ x, i' x ∈ B' → ∀ᶠ y in 𝓝 x, θ x y = 1) {v : F' → G}
    (hv : ∀ x ∉ K.curve.range, i' x ∈ A → ∀ᶠ y in 𝓝 x, φ x y = v x * θ x y * (v y)⁻¹)
    {β : F' → F' → Multiplicative ℤ} (hβ : IsLocalCocycle β)
    (hβ1 : ∀ x, i' x ∉ B → ∀ᶠ y in 𝓝 x, β x y = 1) (hk : Killed β K.curve.range)
    (hp : ∀ {G : Type} [Group G] (g : G), Killed (fun x y => zpowersHom G g (β x y)) univ → g = 1) :
    ∃ (g : G) (u : F' → G), ∀ x, i' x ∈ A →
      ∀ᶠ y in 𝓝 x, φ x y = u x * (θ x y * zpowersHom G g (β x y)) * (u y)⁻¹ := by
  have hC : IsClosed K.curve.range := K.curve.isCompact_range.isClosed
  have hCB : K.curve.range ⊆ i' ⁻¹' B := by
    rintro _ ⟨t, rfl⟩
    exact H.curve_mem t
  -- off the circle the cocycle is trivial near the handle, up to a potential
  let w (x : F') : G := if x ∈ K.curve.range then 1 else v x
  have hwv : ∀ x ∉ K.curve.range, w x = v x := fun x hx => if_neg hx
  have hw : ∀ x ∉ K.curve.range, i' x ∈ A → ∀ᶠ y in 𝓝 x, φ x y = w x * θ x y * (w y)⁻¹ :=
    fun x hx hxA => by
      filter_upwards [hv x hx hxA, hC.isOpen_compl.mem_nhds hx] with y hy hyC
      rw [hy, hwv x hx, hwv y hyC]
  obtain ⟨α, hα, hαφ, hα1⟩ := ((hφ.mono (preimage_mono hA)).gauge w).exists_extension
    (H.isOpen.preimage i'.continuous) hC (hCB.trans (preimage_mono H.subset)) fun x hx => by
      filter_upwards [hw x hx.2 (hA hx.1), hθ x hx.1] with y h1 h2
      rw [h1, h2]
      group
  -- so is the integral one
  obtain ⟨m, hm1, hm⟩ := H.exists_potential hβ hβ1 hk
  obtain ⟨g, u, hu1, hu⟩ := K.exists_gauge_zpow hα hα1 (β := fun x y => (m x)⁻¹ * β x y * m y)
    ⟨fun x => by simp [hβ.self], fun x => (hβ.trans x).mono fun y hy => hy.mono fun z hz => by
      rw [hz]
      group⟩ (fun x hx => by
      filter_upwards [hm x hx] with y hy
      rw [hy]
      group) fun {G} _ g ⟨u, hu⟩ => hp g ⟨fun x => zpowersHom G g (m x) * u x, fun x hx => by
        filter_upwards [hu x hx] with y hy
        rw [hy, map_mul, map_mul, map_inv]
        group⟩
  refine ⟨g, fun x => w x * u x * (zpowersHom G g (m x))⁻¹, fun x hx => ?_⟩
  by_cases hxB : i' x ∈ B'
  · filter_upwards [hαφ x hxB, hθ x hxB, hu x] with y h1 h2 h3
    rw [h1, map_mul, map_mul, map_inv] at h3
    rw [h2, one_mul, ← mul_right_inj (w x)⁻¹, ← mul_left_inj (w y), h3]
    group
  · have hxB' : i' x ∉ B := fun h => hxB (H.subset h)
    filter_upwards [hw x (H.notMem_range hxB') hx, hβ1 x hxB',
      (H.isClosed.isOpen_compl.preimage i'.continuous).mem_nhds hxB'] with y h1 h2 h3
    rw [h1, h2, hm1 x hxB', hm1 y h3, hu1 x (H.notMem_range hxB'), hu1 y (H.notMem_range h3)]
    simp only [map_one, mul_one, inv_one]

end FurtherProofs.FloerNaturality.IsBendPair

end
