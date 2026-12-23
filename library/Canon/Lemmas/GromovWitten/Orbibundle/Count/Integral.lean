/-
The integral of a quotient of Euler classes counts zeros.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.Count.Values
import Canon.Lemmas.GromovWitten.Orbibundle.Count.ZeroValue

/-!
# Counting the zeros of a map of orbibundles

Let a map of orbibundles, which vanishes only on the zero section, deform into one with finitely
many zeros, all non-degenerate.  If the pull-back of a Thom cocycle of the target is the product of
a Thom cocycle of the source and of a cocycle of the base, then the integral of this cocycle is the
number of the zeros, each divided by the number of its automorphisms.

## Main results

* `GromovWitten.Orbibundle.integral_eq_sum_stabilizerCard`.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set Topology StableMappingClass.Moduli

noncomputable section

namespace GromovWitten.Orbibundle

variable {D v f : ℕ} {B : Type} [TopologicalSpace B] {weight : B → ℕ}
  {chart : B → OrbifoldChart D B} {w : Fin v → ℕ} {w' : Fin f → ℕ} {E : Orbibundle chart w}
  {F : Orbibundle chart w'}

/-- **Counting zeros.** -/
theorem integral_eq_sum_stabilizerCard [T2Space B] [CompactSpace B]
    (hB : IsOrbifoldAtlas weight chart) (hf : f = v + D) (hf0 : f ≠ 0)
    {τ : singularCochain E.Total ℂ (2 * v)} (hτ : E.IsThomCocycle τ)
    {τ' : singularCochain F.Total ℂ (2 * f)} (hτ' : F.IsThomCocycle τ')
    (H : C(unitInterval × E.Total, F.Total))
    (hzero : ∀ x, H (0, x) ∈ range F.zero → x ∈ range E.zero) {Z : Finset E.Total}
    (hZ : ∀ x, H (1, x) ∈ range F.zero ↔ x ∈ Z)
    (hcone : ∀ t x, t ≠ 0 → H (t, x) ∈ range F.zero →
      ∃ s : unitInterval, ∃ z ∈ Z, x = E.scale ((s : ℝ) : ℂ) z)
    (hreg : ∀ x ∈ Z, E.IsRegularZero F (fun x => H (1, x)) x) (c : singularCocyclesB ℂ B ℂ (2 * D))
    (hc : KillsRelCycles (range E.zero) univ (singularCochainMap ℂ ℂ (2 * f)
      (homotopySlice H 0) τ' - cochainCupAux (LinearMap.mul ℂ ℂ) (2 * v) (2 * D) (2 * f) τ
        (singularCochainMap ℂ ℂ (2 * D) E.proj c.1)))
    (hinj : ∀ a : singularCocyclesB ℂ B ℂ (2 * D), KillsRelCycles (range E.zero) univ
      (cochainCupAux (LinearMap.mul ℂ ℂ) (2 * v) (2 * D) (2 * f) τ
        (singularCochainMap ℂ ℂ (2 * D) E.proj a.1)) →
      hB.integral (ComplexCohomology.of (2 * D) (Submodule.Quotient.mk a)) = 0) :
    hB.integral (ComplexCohomology.of (2 * D) (Submodule.Quotient.mk c)) =
      ∑ x ∈ Z, (E.stabilizerCard x : ℂ)⁻¹ := by
  subst hf
  have hcont : Continuous fun p : unitInterval × E.Total => E.scale ((p.1 : ℝ) : ℂ) p.2 :=
    E.continuous_scale.comp ((Complex.continuous_ofReal.comp (by fun_prop)).prodMk continuous_snd)
  -- the zero section and the segments to the zeros of the deformed map
  have hK := (isCompact_range E.zero.continuous).union
    ((isCompact_univ.prod Z.finite_toSet.isCompact).image hcont)
  have hzeros (t x) (h : H (t, x) ∈ range F.zero) : x ∈ range E.zero ∪
      (fun p : unitInterval × E.Total => E.scale ((p.1 : ℝ) : ℂ) p.2) '' univ ×ˢ Z := by
    rcases eq_or_ne t 0 with rfl | ht
    · exact Or.inl (hzero x h)
    · obtain ⟨s, z, hz, rfl⟩ := hcone t x ht h
      exact Or.inr ⟨(s, z), ⟨mem_univ _, hz⟩, rfl⟩
  have hcyc : IsRelCocycleOn (Z : Set E.Total) univ
      (singularCochainMap ℂ ℂ (2 * (v + D)) (homotopySlice H 1) τ') := by
    refine ⟨(hτ'.isRelCocycleOn.1.singularCochainMap ℂ _).mono fun x hx =>
      ⟨mem_univ _, fun h => hx.2 ((hZ x).1 h)⟩, ?_⟩
    rw [← singularCochainMap_singularCoboundary, isVanishingOn_univ_iff.1 hτ'.isRelCocycleOn.2,
      map_zero]
    exact isVanishingOn_zero _ _
  refine (integral_eq_sum_of_values hB hf0 hτ hcyc (a := fun _ => 1) (fun x hx q hq O hO hqO => ?_)
    hK c (fun z hz hdz => ?_) hinj).trans (Finset.sum_congr rfl fun x _ => one_mul _)
  · obtain ⟨g, hg, hor, h⟩ := exists_chain_value_eq_one hτ' (Ψ := homotopySlice H 1) (hreg x hx)
      rfl hq hO hqO
    exact ⟨g, hg, hor, (linearCombination_singularCochainMap_eq ..).trans h⟩
  · have h1 := hτ'.isRelCocycleOn.value_eq_of_homotopy H (fun _ => mem_univ _)
      (fun x hx t ht => hx.2 (hzeros t x ht)) hdz
    have h2 := hc z hz (singularChainsIn_mono (sdiff_subset_sdiff_right subset_union_left) _ hdz)
    rwa [linearCombination_sub_cochain, linearCombination_singularCochainMap_eq, ← h1,
      ← linearCombination_singularCochainMap_eq (R := ℂ), ← linearCombination_sub_cochain] at h2

end GromovWitten.Orbibundle
