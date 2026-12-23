/-
The degree theorem for homogeneous maps of orbibundles.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.Comparison
import Canon.Lemmas.GromovWitten.Orbibundle.Count.Integral
import Canon.Lemmas.GromovWitten.Orbibundle.Normalisation
import Canon.Lemmas.RelativeCohomology.CupCommMixed

/-!
# The degree theorem

Let an equivariant map of orbibundles over a compact orbifold, zero on the zero section alone,
deform into a map with finitely many zeros, all non-degenerate.  Then the integral over the base of
the quotient of the Euler classes, with the parameter equal to one, is the number of these zeros,
each divided by the number of its automorphisms.

## Main results

* `GromovWitten.Orbibundle.integral_eq_sum_zeros`.
-/

open Set Topology AlgebraicTopology StableMappingClass.Recon StableMappingClass.Moduli OpenCochains
  Polynomial

noncomputable section

namespace GromovWitten.Orbibundle

/-- A relative coboundary kills the relative cycles. -/
theorem killsRelCycles_of_mem {X : Type} [TopologicalSpace X] {S : Set X} {n : ℕ}
    {T : singularCochain X ℂ n} (h : T ∈ relativeCoboundaries ℂ X ℂ Sᶜ n) :
    KillsRelCycles S univ T := by
  obtain ⟨θ, hθ, rfl⟩ := mem_relativeCoboundaries_iff.1 h
  intro z _ hdz
  rw [← compl_eq_univ_sdiff] at hdz
  rw [linearCombination_singularCoboundaryTo]
  exact IsVanishingOn.linearCombination_eq_zero (mem_relativeCochains_iff_isVanishingOn.1 hθ) hdz

variable {B : Type} [TopologicalSpace B] [CompactSpace B] [Nonempty B] {D m f : ℕ}
  {weight : B → ℕ} {chart : B → OrbifoldChart D B} {w : Fin (m + 1) → ℕ} {w' : Fin (f + 1) → ℕ}
  {E : Orbibundle chart w} {F : Orbibundle chart w'}

/-- The Thom cocycle commutes with the cocycles of the base, up to relative coboundaries. -/
theorem cup_thomCocycle_comm {k N : ℕ} (hN : 2 * k + (2 * m + 1 + 1) = N + 1)
    (c : singularCocyclesB ℂ B ℂ (2 * k)) :
    cochainCupAux (LinearMap.mul ℂ ℂ) (2 * k) (2 * m + 1 + 1) (N + 1)
        (singularCochainMap ℂ ℂ (2 * k) E.proj c.1) E.thomCocycle.1 -
      cochainCupAux (LinearMap.mul ℂ ℂ) (2 * m + 1 + 1) (2 * k) (N + 1) E.thomCocycle.1
        (singularCochainMap ℂ ℂ (2 * k) E.proj c.1) ∈
      relativeCoboundaries ℂ E.Total ℂ (range E.zero)ᶜ (N + 1) := by
  have hc : singularCoboundary ℂ E.Total ℂ (2 * k)
      (singularCochainMap ℂ ℂ (2 * k) E.proj c.1) = 0 := by
    rw [← singularCochainMap_singularCoboundary, LinearMap.mem_ker.1 c.2, map_zero]
  have h := cochainCupAux_sub_mem_relativeCoboundaries_right (LinearMap.mul ℂ ℂ) hc E.thomCocycle.2
  rwa [hN, ((even_two_mul k).mul_right _).neg_one_pow, one_smul,
    show (LinearMap.mul ℂ ℂ).flip = LinearMap.mul ℂ ℂ from LinearMap.ext₂ fun a b => mul_comm b a]
    at h

/-- A cocycle of the base whose product with the Thom cocycle kills the relative cycles is a
coboundary. -/
theorem mem_singularCoboundaries_of_killsRelCycles {k N : ℕ}
    (hN : 2 * k + (2 * m + 1 + 1) = N + 1) {c : singularCocyclesB ℂ B ℂ (2 * k)}
    (h : KillsRelCycles (range E.zero) univ
      (cochainCupAux (LinearMap.mul ℂ ℂ) (2 * m + 1 + 1) (2 * k) (N + 1) E.thomCocycle.1
        (singularCochainMap ℂ ℂ (2 * k) E.proj c.1))) :
    c.1 ∈ singularCoboundariesB ℂ B ℂ (2 * k) := by
  have h1 : KillsRelCycles (range E.zero) univ
      (cochainCupAux (LinearMap.mul ℂ ℂ) (2 * k) (2 * m + 1 + 1) (N + 1)
        (singularCochainMap ℂ ℂ (2 * k) E.proj c.1) E.thomCocycle.1) := fun z hz hdz => by
    have h2 := killsRelCycles_of_mem (cup_thomCocycle_comm hN c) z hz hdz
    rwa [linearCombination_sub_cochain, h z hz hdz, sub_zero] at h2
  obtain ⟨β, hβ, hβ'⟩ := h1.exists_primitive
  rw [← compl_eq_univ_sdiff] at hβ
  refine E.hasThomIso_thomCocycle.mem_of_eq (n := 2 * k) (N := N) (by omega)
    (LinearMap.mem_ker.1 c.2) ⟨β, mem_relativeCochains_iff_isVanishingOn.2 hβ⟩ ?_
  exact sub_eq_zero.1 (funext fun σ => hβ' σ fun _ => mem_univ _)

omit [Nonempty B] in
/-- The integral of a class is that of its part in the top degree. -/
theorem integral_eq_apply [T2Space B] (hB : IsOrbifoldAtlas weight chart)
    (a : ComplexCohomology B) :
    hB.integral a = hB.integral (ComplexCohomology.of (2 * D) (a (2 * D))) := by
  induction a using DirectSum.induction_on with
  | zero => rw [DirectSum.zero_apply, map_zero, map_zero, map_zero]
  | add a b ha hb => rw [map_add, ha, hb, DirectSum.add_apply, map_add, map_add]
  | of n x =>
    rcases eq_or_ne n (2 * D) with rfl | hn
    · rw [DirectSum.of_eq_same]
      rfl
    · rw [DirectSum.of_eq_of_ne _ _ _ hn.symm, map_zero, map_zero]
      exact hB.integral_of_ne hn x

variable (E) in
/-- The part of degree zero of the Euler class at one is the product of the weights. -/
theorem atOne_eulerPolynomial_sub_apply_zero :
    (atOne B E.eulerPolynomial - (∏ i, (w i : ℂ)) • 1) 0 = 0 := by
  rw [DirectSum.sub_apply, sub_eq_zero, eulerPolynomial, atOne_toPolynomial_apply (j := m + 1) _
    (by omega), ← eulerPolynomial, coeff_eulerPolynomial]

/-- **The degree theorem.** -/
theorem integral_eq_sum_zeros [T2Space B] (hB : IsOrbifoldAtlas weight chart) (hf : f = D + m)
    (H : C(unitInterval × E.Total, F.Total)) (hproj : ∀ x, F.proj (H (0, x)) = E.proj x)
    (hscale : ∀ t x, H (0, E.scale t x) = F.scale t (H (0, x)))
    (hzero : ∀ x, H (0, x) ∈ range F.zero → x ∈ range E.zero) {Z : Finset E.Total}
    (hZ : ∀ x, H (1, x) ∈ range F.zero ↔ x ∈ Z)
    (hcone : ∀ t x, t ≠ 0 → H (t, x) ∈ range F.zero →
      ∃ s : unitInterval, ∃ z ∈ Z, x = E.scale ((s : ℝ) : ℂ) z)
    (hreg : ∀ x ∈ Z, E.IsRegularZero F (fun x => H (1, x)) x) {a : ComplexCohomology B}
    (ha : a * atOne B E.eulerPolynomial = atOne B F.eulerPolynomial) :
    hB.integral a = ∑ x ∈ Z, (E.stabilizerCard x : ℂ)⁻¹ := by
  obtain ⟨p, c, e, hp, hc, he⟩ := exists_eq_mul_eulerPolynomial hf (homotopySlice H 0) hproj
    hscale hzero
  have h1 : a = atOne B (toPolynomial B (ComplexCohomology.of _ p)) := by
    refine sub_eq_zero.1 (eq_zero_of_mul_eq_zero (Finset.prod_ne_zero_iff.2 fun i _ =>
      Nat.cast_ne_zero.2 (E.weight_pos i).ne') E.atOne_eulerPolynomial_sub_apply_zero ?_)
    rw [sub_mul, ha, hp, map_mul, sub_self]
  have h2 : hB.integral a =
      hB.integral (ComplexCohomology.of (2 * D) (Submodule.Quotient.mk c)) := by
    rw [integral_eq_apply, h1, atOne_toPolynomial_apply (j := 0) _ (by omega), hc]
    exact congrArg (fun x => hB.integral (ComplexCohomology.of (2 * D) x))
      (DirectSum.of_eq_same _ _)
  rw [h2]
  refine integral_eq_sum_stabilizerCard hB (by omega) (by omega) E.isThomCocycle_thomCocycle
    F.isThomCocycle_thomCocycle H hzero hZ hcone hreg c ?_ fun b hb => ?_
  · refine killsRelCycles_of_mem (n := 2 * f + 1 + 1) ?_
    have h3 := Submodule.add_mem _ (cup_thomCocycle_comm (E := E) (N := 2 * f + 1) (by omega) c)
      (mem_relativeCoboundaries_succ_iff.2 ⟨e.1, e.2, rfl⟩)
    rwa [sub_add_eq_add_sub, ← he] at h3
  · rw [singularCohomologyB.mk_eq_zero_iff.2 (mem_singularCoboundaries_of_killsRelCycles
      (N := 2 * f + 1) (by omega) hb), map_zero, map_zero]

end GromovWitten.Orbibundle
