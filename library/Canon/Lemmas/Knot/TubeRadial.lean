/-
Maps of a 3-manifold that are radial along a tubular neighbourhood of a link.
-/
import Canon.Lemmas.Knot.TubeTopology

/-!
# Radial maps along a tube

A tube `T` of a link parametrizes solid tori by `ℝ × ℂ`, the second factor being the disc
coordinate.  A map of the ambient manifold is radial along `T` when it moves each point
`T i (t, w)` along the ray of `w` in its disc and fixes the points outside the image of the tube.
The homeomorphisms that shrink the solid tori of a tube, and those that compare two tubes of the
same link, are of this kind.

## Main definitions and statements

* `Knot.Tube.IsRadial T h`: the map `h` is radial along the tube `T`.
* `Knot.Tube.IsRadial.apply_link`: a radial map fixes the link pointwise.
* `Knot.Tube.IsRadial.apply_mem_range_iff`, `Knot.Tube.IsRadial.apply_mem_range_link_iff`: a
  radial map preserves the image of each parametrization and each component of the link.
* `Knot.Tube.IsRadial.symm`: the inverse of a radial homeomorphism is radial.
-/

open scoped Manifold

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- The map `h` of the ambient manifold is radial along the tube `T`: it moves every point
`T i (t, w)` of the image of the tube along the ray of `w` in its disc, to a point
`T i (t, ρ w)` with `ρ > 0`, and it fixes the points outside the image of the tube. -/
def IsRadial (T : Tube L) (h : M → M) : Prop :=
  (∀ i t w, ∃ ρ : ℝ, 0 < ρ ∧ h (T i (t, w)) = T i (t, ρ • w)) ∧
    ∀ x, (∀ i p, T i p ≠ x) → h x = x

/-- The identity is radial along every tube. -/
theorem isRadial_id (T : Tube L) : T.IsRadial id :=
  ⟨fun _ _ w => ⟨1, one_pos, by rw [one_smul]; rfl⟩, fun _ _ => rfl⟩

/-- A radial map fixes the link pointwise. -/
theorem IsRadial.apply_link {T : Tube L} {h : M → M} (hh : T.IsRadial h) (i : Fin n) (t : ℝ) :
    h (L i t) = L i t := by
  obtain ⟨ρ, -, hρ⟩ := hh.1 i t 0
  rw [← T.core i t, hρ, smul_zero]

/-- A radial map preserves the image of each parametrization of the tube. -/
theorem IsRadial.apply_mem_range_iff {T : Tube L} {h : M → M} (hh : T.IsRadial h) (i : Fin n)
    (x : M) : h x ∈ Set.range (T i) ↔ x ∈ Set.range (T i) := by
  constructor
  · intro hx
    by_cases hx' : ∃ j p, T j p = x
    · obtain ⟨j, ⟨t, w⟩, rfl⟩ := hx'
      obtain ⟨ρ, -, hρ⟩ := hh.1 j t w
      obtain ⟨⟨t', w'⟩, hq⟩ := hx
      rw [hρ] at hq
      obtain ⟨rfl, -, -⟩ := T.injective hq
      exact Set.mem_range_self _
    · rw [hh.2 x fun j p hp => hx' ⟨j, p, hp⟩] at hx
      exact hx
  · rintro ⟨⟨t, w⟩, rfl⟩
    obtain ⟨ρ, -, hρ⟩ := hh.1 i t w
    rw [hρ]
    exact Set.mem_range_self _

/-- A radial map preserves each component of the link and its complement. -/
theorem IsRadial.apply_mem_range_link_iff {T : Tube L} {h : M → M} (hh : T.IsRadial h)
    (i : Fin n) (x : M) : h x ∈ Set.range (L i) ↔ x ∈ Set.range (L i) := by
  constructor
  · rintro ⟨s, hs⟩
    by_cases hx' : ∃ j p, T j p = x
    · obtain ⟨j, ⟨t, w⟩, rfl⟩ := hx'
      obtain ⟨ρ, hρ0, hρ⟩ := hh.1 j t w
      rw [hρ, ← T.core i s] at hs
      obtain ⟨rfl, h0, -⟩ := T.injective hs
      have hw : w = 0 := by
        rcases smul_eq_zero.1 h0.symm with h1 | h1
        · exact absurd h1 hρ0.ne'
        · exact h1
      rw [hw, T.core]
      exact Set.mem_range_self _
    · rw [hh.2 x fun j p hp => hx' ⟨j, p, hp⟩] at hs
      exact ⟨s, hs⟩
  · rintro ⟨s, rfl⟩
    rw [hh.apply_link]
    exact Set.mem_range_self _

/-- The composition of two maps that are radial along the same tube is radial. -/
theorem IsRadial.comp {T : Tube L} {g h : M → M} (hg : T.IsRadial g) (hh : T.IsRadial h) :
    T.IsRadial (g ∘ h) := by
  refine ⟨fun i t w => ?_, fun x hx => ?_⟩
  · obtain ⟨ρ, hρ0, hρ⟩ := hh.1 i t w
    obtain ⟨σ, hσ0, hσ⟩ := hg.1 i t (ρ • w)
    exact ⟨σ * ρ, mul_pos hσ0 hρ0, by rw [Function.comp_apply, hρ, hσ, smul_smul]⟩
  · rw [Function.comp_apply, hh.2 x hx, hg.2 x hx]

/-- The inverse of a radial homeomorphism is radial. -/
theorem IsRadial.symm {T : Tube L} {h : M ≃ₜ M} (hh : T.IsRadial h) : T.IsRadial h.symm := by
  refine ⟨fun i t w => ?_, fun x hx => ?_⟩
  · have hy : h (h.symm (T i (t, w))) ∈ Set.range (T i) := by
      rw [h.apply_symm_apply]
      exact Set.mem_range_self _
    obtain ⟨⟨t', w'⟩, hq⟩ := (hh.apply_mem_range_iff i _).1 hy
    obtain ⟨ρ, hρ0, hρ⟩ := hh.1 i t' w'
    have h1 : T i (t', ρ • w') = T i (t, w) := by
      rw [← hρ, hq, h.apply_symm_apply]
    obtain ⟨-, hw, k, hk⟩ := T.injective h1
    refine ⟨ρ⁻¹, inv_pos.2 hρ0, ?_⟩
    rw [← hq, ← hw, smul_smul, inv_mul_cancel₀ hρ0.ne', one_smul]
    exact T.apply_eq_iff.2 ⟨rfl, rfl, k, hk⟩
  · rw [h.symm_apply_eq, hh.2 x hx]

end Knot.Tube
