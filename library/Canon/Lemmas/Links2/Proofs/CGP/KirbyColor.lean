import Canon.Bridge.Proofs.CGP.Colours
import Canon.CGP.KirbyDegree

/-!
# Kirby colours and the constants `Δ₊`, `Δ₋`: the proofs' versions and the official ones

The weight modules of the unrolled quantum group of `sl(2)` are the same in the proofs and in the
official definitions, up to the bijection `CGP.Bridge.toOtherObj`. Along it the constants `Δ₊` and
`Δ₋`, which the proofs define as the scalars of an encircled strand and the official definitions by
a closed formula, are equal for every `r ≥ 2`.

A Kirby colour of degree `g` is, in the proofs, the colour `Ω_α` of a number `α` of class `g` that
is no integer. The official notion asks only that the modules in `Ω_α` be simple and projective. The
two agree in all degrees for `r ≥ 3`; for `r = 2` they agree in all degrees but the class of `1`, in
which only the official notion has Kirby colours.

## Main results

* `Published2.Links.KirbyColor.deltaMinus_eq`, `Published2.Links.KirbyColor.deltaPlus_eq`
* `Published2.Links.KirbyColor.isKirbyColour_iff`: equality of the two notions for `r ≥ 3`.
* `Published2.Links.KirbyColor.isKirbyColour_iff_and`: the comparison for all `r ≥ 2`.
* `Published2.Links.KirbyColor.exists_isKirbyColor_two`: the exception at `r = 2`.
-/

noncomputable section

open QuantumGroup UnrolledSl2
open CGP.Bridge (toOtherObj moduleEquiv mapDomain_kirbyColor)

namespace Published2.Links.KirbyColor

variable {r : ℕ} [r.AtLeastTwo]

/-- **The two constants `Δ₋` are equal**, for every `r ≥ 2`: the scalar of a strand encircled by a
`-1`-framed circle with a Kirby colour, and the closed formula. -/
theorem deltaMinus_eq : Canon.UnrolledWeightModule.deltaMinus r = CGP.deltaMinus r :=
  CGP.Bridge.deltaMinus_eq

/-- **The two constants `Δ₊` are equal**, for every `r ≥ 2`: the scalar of a strand encircled by a
`+1`-framed circle with a Kirby colour, and the closed formula. -/
theorem deltaPlus_eq : Canon.UnrolledWeightModule.deltaPlus r = CGP.deltaPlus r :=
  CGP.Bridge.deltaPlus_eq

/-- A number in the class of an integer modulo `2` is an integer. -/
theorem exists_eq_int_of_mk_eq {γ : ℂ} {n : ℤ}
    (h : (γ : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = (n : ℂ)) : ∃ m : ℤ, γ = m := by
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 h)
  simp only [zsmul_eq_mul] at hk
  exact ⟨n - 2 * k, by push_cast; linear_combination hk⟩

/-- **Kirby colours for every `r ≥ 2`**: those of the proofs are the official ones whose degree is
not the class of an integer. -/
theorem isKirbyColour_iff_and {g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} {Ω : WeightModuleB r →₀ ℂ} :
    Canon.UnrolledWeightModule.IsKirbyColour r g (Ω.mapDomain toOtherObj) ↔
      CGP.IsKirbyColor r g Ω ∧ ∀ n : ℤ, g ≠ ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
  constructor
  · rintro ⟨α, hα, rfl, h⟩
    refine ⟨⟨Nat.AtLeastTwo.prop, α, rfl, fun k _ => Or.inl fun n hn => ?_, ?_⟩, fun n hn => ?_⟩
    · exact hα (n - k) (by push_cast; linear_combination hn)
    · exact Finsupp.mapDomain_injective (moduleEquiv r).injective
        (h.trans (mapDomain_kirbyColor α).symm)
    · exact (exists_eq_int_of_mk_eq hn).elim hα
  · rintro ⟨⟨-, γ, rfl, -, rfl⟩, hg⟩
    exact ⟨γ, fun n hn => hg n (by rw [hn]), rfl, mapDomain_kirbyColor γ⟩

/-- **Kirby colours for `r ≥ 3`**: those of the proofs are the official ones. -/
theorem isKirbyColour_iff (hr : 3 ≤ r) {g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    {Ω : WeightModuleB r →₀ ℂ} :
    Canon.UnrolledWeightModule.IsKirbyColour r g (Ω.mapDomain toOtherObj) ↔
      CGP.IsKirbyColor r g Ω := by
  refine isKirbyColour_iff_and.trans (and_iff_left_of_imp ?_)
  rintro ⟨-, γ, rfl, hγ, -⟩ n hn
  obtain ⟨m, rfl⟩ := exists_eq_int_of_mk_eq hn
  have key : ∀ j < r, (r : ℤ) ∣ m + (1 - r + 2 * j) := fun j hj => by
    rcases hγ (1 - r + 2 * j) (Finset.mem_image_of_mem _ (Finset.mem_range.2 hj)) with h | ⟨l, hl⟩
    · exact absurd (by push_cast; rfl) (h (m + (1 - r + 2 * j)))
    · refine ⟨l, Int.cast_injective (α := ℂ) ?_⟩
      push_cast at hl ⊢
      linear_combination hl
  have h2 : (r : ℤ) ∣ 2 := by
    have h := dvd_sub (key 1 (by omega)) (key 0 (by omega))
    ring_nf at h
    exact h
  have := Int.le_of_dvd two_pos h2
  omega

/-- **The exception**: for `r = 2` and the degree of `1` there is an official Kirby colour, and
nothing is a Kirby colour of the proofs. -/
theorem exists_isKirbyColor_two :
    (∃ Ω, CGP.IsKirbyColor 2 ((1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) Ω) ∧
      ∀ Ω, ¬ Canon.UnrolledWeightModule.IsKirbyColour 2
        ((1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) Ω := by
  refine ⟨⟨_, le_rfl, 1, rfl, fun k hk => Or.inr ?_, rfl⟩, ?_⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hk
    exact ⟨j, by push_cast; ring⟩
  · rintro Ω ⟨α, hα, h, -⟩
    exact (exists_eq_int_of_mk_eq (n := 1) (h.trans (by rw [Int.cast_one]))).elim hα

end Published2.Links.KirbyColor

end
