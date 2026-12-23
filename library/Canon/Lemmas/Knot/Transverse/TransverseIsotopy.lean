/-
Transverse isotopies from segments between transverse links.
-/
import Canon.Knot.Transverse
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.SegmentIsotopy

/-!
# Transverse isotopies

Transverse isotopy is transitive, and two transverse links are transversely isotopic as soon as
all their convex combinations are injective families with positive value of the contact form on
the velocities.

## Main results

* `Knot.Link.TransverselyIsotopic.trans`: transitivity.
* `Knot.Link.transverselyIsotopic_of_segment`: the straight-line transverse isotopy.
-/

open scoped Manifold ContDiff

namespace Knot.Link

variable {n : ℕ}

/-- Transverse isotopy of oriented links with unnumbered components is transitive: the two
isotopies are run one after the other, stopping in between. -/
theorem TransverselyIsotopic.trans {L L' L'' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.TransverselyIsotopic L') (h' : L'.TransverselyIsotopic L'') :
    L.TransverselyIsotopic L'' := by
  obtain ⟨σ, F, hF, hF0, hF1, hFt⟩ := h
  obtain ⟨τ, G, hG, hG0, hG1, hGt⟩ := h'
  have hFτ : IsSmoothFamily fun u => (F u).reindex τ := fun i => hF (τ i)
  have hF' : IsSmoothFamily fun u => (F (Real.smoothTransition (3 * u))).reindex τ :=
    IsSmoothFamily.comp hFτ (φ := fun u => Real.smoothTransition (3 * u))
      (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id))
  have hG' : IsSmoothFamily fun u => G (Real.smoothTransition (3 * u - 2)) :=
    IsSmoothFamily.comp (F := G) hG (φ := fun u => Real.smoothTransition (3 * u - 2))
      (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
  refine ⟨σ * τ, fun u => if u < 1 / 2 then (F (Real.smoothTransition (3 * u))).reindex τ
      else G (Real.smoothTransition (3 * u - 2)),
    IsSmoothFamily.glue hF' hG' (a := 1 / 3) (b := 1 / 2) (c := 2 / 3) (by norm_num) (by norm_num)
      ?_, ?_, ?_, fun u => ?_⟩
  · intro u hu hu'
    have h1 : Real.smoothTransition (3 * u) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    have h2 : Real.smoothTransition (3 * u - 2) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    simp only [h1, h2, hF1, hG0]
  · simp [hF0, reindex_reindex]
  · have h1 : ¬ ((1 : ℝ) < 1 / 2) := by norm_num
    have h2 : Real.smoothTransition (3 * 1 - 2) = 1 :=
      Real.smoothTransition.one_of_one_le (by norm_num)
    simp only [h1, if_false, h2, hG1]
  · dsimp only
    split_ifs
    · exact fun i t => hFt _ (τ i) t
    · exact hGt _

/-- A transverse link is transversely isotopic to itself. -/
theorem IsTransverse.transverselyIsotopic_refl {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsTransverse) :
    L.TransverselyIsotopic L :=
  ⟨1, fun _ => L, fun i => (L.contMDiff i).comp contMDiff_snd, rfl, rfl, fun _ => h⟩

/-- **The straight-line transverse isotopy.**  Two links all whose convex combinations take
different values at different points of the circles and have positive contact form on their
velocities are transversely isotopic. -/
theorem transverselyIsotopic_of_segment (L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (hpos : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ i t,
      0 < standardContactForm ((1 - a) • L i t + a • L' i t)
        ((1 - a) • deriv (L i) t + a • deriv (L' i) t))
    (hinj : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ i j s t,
      (1 - a) • L i s + a • L' i s = (1 - a) • L j t + a • L' j t →
        i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    L.TransverselyIsotopic L' := by
  have hφ : ∀ u : ℝ, Real.smoothTransition u ∈ Set.Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  refine ⟨1, fun u => ofContDiff
    (fun i t => (1 - Real.smoothTransition u) • L i t + Real.smoothTransition u • L' i t)
    (fun i => ((L.contDiff i).const_smul _).add ((L'.contDiff i).const_smul _))
    (fun i t => by
      show (1 - Real.smoothTransition u) • L i (t + 2 * Real.pi) +
        Real.smoothTransition u • L' i (t + 2 * Real.pi) = _
      rw [L.periodic i t, L'.periodic i t])
    (fun i t => by
      rw [deriv_segment]
      intro h0
      have h1 := hpos _ (hφ u) i t
      rw [h0, map_zero] at h1
      exact lt_irrefl _ h1)
    (fun i j s t h => hinj _ (hφ u) i j s t h), ?_, ?_, ?_, ?_⟩
  · intro i
    apply contMDiff_prod_of_contDiff
    have hu : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    have hL : ContDiff ℝ ∞ fun p : ℝ × ℝ => L i p.2 := (L.contDiff i).comp contDiff_snd
    have hL' : ContDiff ℝ ∞ fun p : ℝ × ℝ => L' i p.2 := (L'.contDiff i).comp contDiff_snd
    exact ((contDiff_const.sub hu).smul hL).add (hu.smul hL')
  · ext i t
    simp [Real.smoothTransition.zero]
  · ext i t
    simp [Real.smoothTransition.one]
  · intro u i t
    show 0 < standardContactForm _ (deriv (fun t => (1 - Real.smoothTransition u) • L i t +
      Real.smoothTransition u • L' i t) t)
    rw [deriv_segment]
    exact hpos _ (hφ u) i t

end Knot.Link
