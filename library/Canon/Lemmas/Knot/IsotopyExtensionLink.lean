/-
Isotopic links in a finite-dimensional real vector space are carried to each other by a
homeomorphism of the space that is isotopic to the identity (topological isotopy extension).
-/
import Canon.Knot.Ambient
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.IsotopyExtension

/-!
# Isotopy extension for links in a vector space

For the parametrized links of `Canon.Knot.Basic` in a finite-dimensional real normed space `E`,
a smooth isotopy of links extends to an isotopy of the whole space through homeomorphisms.  The
analysis is in `Canon.Lemmas.Knot.IsotopyExtension` (flow of a Lipschitz extension of the velocity
field of the moving link); this file states the result for `Knot.Link.IsotopicB` and for the ambient
relations of `Canon.Knot.Ambient`.

## Main results

* `Knot.Link.IsotopicB.exists_homeomorph_family`: a continuous family of homeomorphisms `φ u`
  of `E`, starting at the identity, with `φ 1 ∘ L = L'`.
* `Knot.Link.IsotopicB.exists_homeomorph`: a homeomorphism `φ` of `E` with `φ ∘ L = L'`,
  respecting the parametrizations.
* `Knot.Link.IsotopicB.exists_homeomorph_image_carrier`,
  `Knot.Link.IsotopicB.coarseEquivalent_carrier`, `Knot.Link.IsotopicB.ambientIsotopic_carrier`:
  the images of isotopic links are coarsely equivalent and ambient isotopic.
-/

open scoped Manifold ContDiff
open Set

namespace Knot

namespace Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}

/-- **Isotopy extension.** If two links in a finite-dimensional real normed space are isotopic,
there is a family `φ u` of homeomorphisms of the space, continuous in `u` jointly with the point
and with continuous inverses, such that `φ 0` is the identity and `φ 1` carries the first link to
the second, parameter by parameter. -/
theorem IsotopicB.exists_homeomorph_family {L L' : Link 𝓘(ℝ, E) E n} (h : L.IsotopicB L') :
    ∃ φ : ℝ → E ≃ₜ E, Continuous (fun q : ℝ × E => φ q.1 q.2) ∧
      Continuous (fun q : ℝ × E => (φ q.1).symm q.2) ∧ (∀ x, φ 0 x = x) ∧
      ∀ i t, φ 1 (L i t) = L' i t := by
  obtain ⟨F, hF, rfl, rfl⟩ := h
  have hF2 : ∀ i, ContDiff ℝ 2 fun p : ℝ × ℝ => F p.1 i p.2 := fun i =>
    (contMDiff_prod_iff_contDiff.1 (hF i)).of_le (WithTop.coe_le_coe.2 le_top)
  have hper : ∀ u i t, F u i (t + 2 * Real.pi) = F u i t := fun u i t => (F u).periodic i t
  have hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s t, F u i s = F u j t →
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := fun u _ i j s t hst => (F u).injective hst
  have himm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, IsotopyTrack.velT (fun u i t => F u i t) u i t ≠ 0 := by
    intro u _ i t
    have h1 := IsotopyTrack.hasDerivAt_velT (F := fun u i t => F u i t) hF2 u i t
    have h2 : deriv (F u i) t = IsotopyTrack.velT (fun u i t => F u i t) u i t := h1.deriv
    rw [← h2]
    exact (F u).deriv_ne_zero i t
  obtain ⟨φ, hφ1, hφ2, hφ0, hφ⟩ := IsotopyExtension.exists_homeomorph_family
    (F := fun u i t => F u i t) Real.two_pi_pos hF2 hper hinj himm
  exact ⟨φ, hφ1, hφ2, hφ0, fun i t => hφ 1 (right_mem_Icc.2 zero_le_one) i t⟩

/-- If two links in a finite-dimensional real normed space are isotopic, some homeomorphism of the
space carries the first to the second, parameter by parameter. -/
theorem IsotopicB.exists_homeomorph {L L' : Link 𝓘(ℝ, E) E n} (h : L.IsotopicB L') :
    ∃ φ : E ≃ₜ E, ∀ i t, φ (L i t) = L' i t := by
  obtain ⟨φ, -, -, -, hφ⟩ := h.exists_homeomorph_family
  exact ⟨φ 1, hφ⟩

omit [FiniteDimensional ℝ E] in
/-- A map of the ambient space that carries a link to another, parameter by parameter, maps the
image of the first onto the image of the second. -/
theorem image_carrier_eq_of_forall {M : Type*} [TopologicalSpace M] {H : Type*}
    [TopologicalSpace H] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} {L L' : Link I M n}
    {f : M → M} (hf : ∀ i t, f (L i t) = L' i t) : f '' L.carrier = L'.carrier := by
  ext x
  simp only [carrier, mem_image, mem_iUnion, mem_range]
  constructor
  · rintro ⟨y, ⟨i, t, rfl⟩, rfl⟩
    exact ⟨i, t, (hf i t).symm⟩
  · rintro ⟨i, t, rfl⟩
    exact ⟨L i t, ⟨i, t, rfl⟩, hf i t⟩

/-- If two links in a finite-dimensional real normed space are isotopic, some homeomorphism of the
space maps the image of the first onto the image of the second. -/
theorem IsotopicB.exists_homeomorph_image_carrier {L L' : Link 𝓘(ℝ, E) E n} (h : L.IsotopicB L') :
    ∃ φ : E ≃ₜ E, φ '' L.carrier = L'.carrier := by
  obtain ⟨φ, hφ⟩ := h.exists_homeomorph
  exact ⟨φ, image_carrier_eq_of_forall hφ⟩

/-- The images of isotopic links in a finite-dimensional real normed space are coarsely
equivalent. -/
theorem IsotopicB.coarseEquivalent_carrier {L L' : Link 𝓘(ℝ, E) E n} (h : L.IsotopicB L') :
    CoarseEquivalent L.carrier L'.carrier :=
  h.exists_homeomorph_image_carrier

/-- The images of isotopic links in a finite-dimensional real normed space are ambient isotopic:
the isotopy of the links extends to an isotopy of the space through homeomorphisms. -/
theorem IsotopicB.ambientIsotopic_carrier {L L' : Link 𝓘(ℝ, E) E n} (h : L.IsotopicB L') :
    AmbientIsotopic L.carrier L'.carrier := by
  obtain ⟨φ, hφ1, -, hφ0, hφ⟩ := h.exists_homeomorph_family
  refine ⟨fun u => φ u, ?_, ?_, ?_⟩
  · exact hφ1.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  · ext x
    exact hφ0 x
  · exact image_carrier_eq_of_forall hφ

end Link

end Knot
