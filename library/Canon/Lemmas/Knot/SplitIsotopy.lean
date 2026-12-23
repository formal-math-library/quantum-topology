/-
Split links and isotopy.
-/
import Canon.Lemmas.Knot.SplitSphere
import Canon.Lemmas.Knot.IsotopyExtensionLink
import Canon.Lemmas.Knot.Isotopy

/-!
# Split links and isotopy

An isotopy of links is induced by a homeomorphism of `ℝ³`
(`Knot.Link.IsotopicB.exists_homeomorph`).  Hence the components of a split link
(`Knot.Link.IsSplitLink`) are carried by a homeomorphism of `ℝ³` to the two sides of a plane
(`Knot.Link.IsSplitLink.exists_homeomorph_inner_lt`), and a link with two components one of which
winds around the other is not split (`Knot.Link.not_isSplitLink_of_winding`).  Being split is an
invariant of links up to isotopy (`Knot.Link.IsotopicB.isSplitLink_iff`).
-/

open scoped Manifold

namespace Knot

namespace Link

variable {n : ℕ} {L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- Isotopic links in `ℝ³` are split together. -/
theorem IsotopicB.isSplitLink_iff (h : L.IsotopicB L') : L.IsSplitLink ↔ L'.IsSplitLink :=
  ⟨fun ⟨M, p, r, S, hM, hS⟩ => ⟨M, p, r, S, h.symm.trans hM, hS⟩,
    fun ⟨M, p, r, S, hM, hS⟩ => ⟨M, p, r, S, h.trans hM, hS⟩⟩

/-- A homeomorphism of `ℝ³` carries the components of a split link to the two sides of a plane,
with at least one component on each side. -/
theorem IsSplitLink.exists_homeomorph_inner_lt (hL : L.IsSplitLink) :
    ∃ (h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)) (v : EuclideanSpace ℝ (Fin 3))
      (c : ℝ) (S : Set (Fin n)), v ≠ 0 ∧ S.Nonempty ∧ Sᶜ.Nonempty ∧
        (∀ i ∈ S, ∀ t, inner ℝ v (h (L i t)) < c) ∧ ∀ i ∉ S, ∀ t, c < inner ℝ v (h (L i t)) := by
  obtain ⟨M, p, r, S, hiso, hS, hS', h1, h2⟩ := hL
  obtain ⟨φ, hφ⟩ := hiso.exists_homeomorph
  obtain ⟨g, v, c, hv, g1, g2⟩ :=
    exists_homeomorph_inner_lt_of_forall_dist_lt (Homeomorph.refl _) p r S hS hS' h1 h2
  refine ⟨φ.trans g, v, c, S, hv, hS, hS', fun i hi t => ?_, fun i hi t => ?_⟩
  · simpa [hφ] using g1 i hi t
  · simpa [hφ] using g2 i hi t

/-- A winding-number obstruction to splitting.  Let `L` be a link with two components in `ℝ³`, and
let `f` be a continuous complex function on `ℝ³` that vanishes only on the first component and
whose restriction to the second component is `t ↦ r * exp (i t)`: the second component winds once
around the first.  Then `L` is not split. -/
theorem not_isSplitLink_of_winding
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2)
    {f : EuclideanSpace ℝ (Fin 3) → ℂ} (hf : Continuous f)
    (hf0 : ∀ x, f x = 0 → x ∈ Set.range (L 0)) {r : ℂ}
    (hwind : ∀ t : ℝ, f (L 1 t) = r * Complex.exp (t * Complex.I)) : ¬ L.IsSplitLink := by
  intro hL
  obtain ⟨h, v, c, S, -, ⟨i, hi⟩, ⟨j, hj⟩, h1, h2⟩ := hL.exists_homeomorph_inner_lt
  have hγ : Continuous (L 1) := (L.contDiff 1).continuous
  by_cases h0 : (0 : Fin 2) ∈ S
  · have h1S : (1 : Fin 2) ∉ S := fun h => by
      fin_cases j
      · exact hj h0
      · exact hj h
    refine not_exists_homeomorph_convex_of_winding hγ (L.periodic 1) hf hf0 hwind h
      (U := {x | c < inner ℝ v x}) (convex_halfSpace_gt (innerSL ℝ v).isLinear c) (h2 1 h1S) ?_
    rintro x ⟨t, rfl⟩ hx
    exact lt_asymm (h1 0 h0 t) hx
  · have h1S : (1 : Fin 2) ∈ S := by
      fin_cases i
      · exact absurd hi h0
      · exact hi
    refine not_exists_homeomorph_convex_of_winding hγ (L.periodic 1) hf hf0 hwind h
      (U := {x | inner ℝ v x < c}) (convex_halfSpace_lt (innerSL ℝ v).isLinear c) (h1 1 h1S) ?_
    rintro x ⟨t, rfl⟩ hx
    exact lt_asymm hx (h2 0 h0 t)

end Link

end Knot
