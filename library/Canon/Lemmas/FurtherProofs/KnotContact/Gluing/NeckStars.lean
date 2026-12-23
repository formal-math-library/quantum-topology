/-
Discs near buildings of framed discs, in the coordinates of their necks.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Overlap
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.NeckMaps
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.StarLimits

/-!
# Discs near buildings with given coordinates

A map near a building is normalised near each of the discs.  When discs are nearer and nearer to the
building, they converge to it at all points in the coordinates where they are normalised, and the
half circles between the levels may have any size.

## Main result

* `KnotContact.Gluing.IsStar.exists_tendstoStar_of_hasNeckAt`
-/

open Set Filter Topology

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target Cylinders IsSetting IsEndDisc TendstoStar)

variable {𝒯 : Set Target} {L : Set Phase} {R ρ δ : ℝ} {ι ν : Type*} {V : Cylinders ν}
  {N : Phase → Phase} {k K n : ℕ} {k' n' : ι → ℕ} {D : MarkedDisc k n}
  {E : ∀ i, MarkedDisc (k' i) (n' i)} {p : ι → Fin k} {c₀ : ν} {e : Fin k → ν}
  {e' : ∀ i, Fin (k' i) → ν} {T : ℝ → Target} {T₀ : Target} {S₀ S₁ : Subgroup ℝˣ} {e₀ : Fin K → ν}

/-- **Discs near buildings with given coordinates** converge to them at all points in these
coordinates, with half circles of any size between the levels. -/
theorem IsStar.exists_tendstoStar_of_hasNeckAt [Finite ι]
    (h : IsStar 𝒯 L R V N δ D E p c₀ e e' T) (hV : IsSetting 𝒯 L R V) (hT₀ : T₀ ∈ 𝒯)
    (hT : ∀ s b : ℝ, (S₀ = ⊥ → b = 0) → (S₁ = ⊥ → b + s = 0) →
      (T s).IsSame (T₀.scale (Real.exp (-b))))
    (j : Fin K ≃ StarIndex p k') (he : ∀ x, e₀ x = starEnds p e e' (j x))
    (hj : ∀ x y, x < y → source p k' (j x) < source p k' (j y) ∨
      source p k' (j x) = source p k' (j y) ∧ starPoint p E (j x) < starPoint p E (j y))
    {v : ℕ → HalfMap} {y : ℕ → Fin K → ℝ} {w : ℕ → ℂ → Phase} (hy : ∀ m, StrictMono (y m))
    (hw : ∀ m, IsEndDisc T₀ L R V (y m) c₀ e₀ (w m))
    (hvw : ∀ m, ∀ z : UpperHalfPlane, v m z = w m z)
    {ε s a b c : ℕ → ℝ} {a' b' : ℕ → ι → ℝ} (hε : ∀ m, 0 < ε m) (hε0 : Tendsto ε atTop (𝓝 0))
    (hn : ∀ m, HasNeckAt N ρ D E p S₀ S₁ (ε m) (v m) (s m) (a m) (b m) (c m) (a' m) (b' m)) :
    Tendsto s atTop atTop ∧
      (∀ m, IsEndDisc (T (s m)) L R V (fun i => (y m i - b m) / Real.exp (a m)) c₀ e₀
        fun z => scaleFibre (Real.exp (c m)) (w m (b m + Real.exp (a m) * z))) ∧
      ∃ q t r : ℕ → Fin k → ℝ, (∀ m i, q m (p i) = b' m i ∧ t m (p i) = Real.exp (a' m i)) ∧
        ∀ Λ > 0, TendstoStar (source p k') (range p)
          (fun m x => (y m (j.symm x) - b m) / Real.exp (a m))
          (fun m z => scaleFibre (Real.exp (c m)) (w m (b m + Real.exp (a m) * z))) D.point D.map
          (starPoint p E) (lowerMap p E) q t (fun m _ => Real.exp (s m)) fun m i => Λ * r m i := by
  obtain ⟨hs, hD, hE⟩ := tendsto_of_hasNeckAt
    (tendsto_nhdsWithin_iff.2 ⟨hε0, .of_forall hε⟩) hn
  obtain ⟨h1, q, t, r, h2, h3⟩ := h.exists_tendstoStar_of_moved hV hT₀ hT j he hj hy hw hvw hs
    (fun h0 m => (hn m).eq_zero h0) (fun h0 m => (hn m).add_eq_zero h0) hD hE
  exact ⟨hs, h1, q, t, r, h2, fun Λ hΛ => h3.mul_radius hV h.isEndDisc.2
    (T'' := Function.extend p (fun i => (E i).target) fun _ => D.target)
    (fun i hi => (h.isEndDisc_lowerMap (fun i => h.injective.extend_apply _ _ i) i hi).2) hΛ⟩

end KnotContact.Gluing

end
