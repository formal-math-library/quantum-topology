/-
Transverse isotopies of links that are subsets of space.
-/
import Canon.Lemmas.Checks.Transverse.Orientation
import Canon.Lemmas.Knot.FamilyThrough
import Canon.Lemmas.Knot.OrientedImage
import Canon.Lemmas.Knot.Transverse.TransverseIsotopy

/-!
# Transverse isotopies of links without parametrisation

Orevkov and Shevchishin take a link to be a subset of space. Their transversal isotopy is a family
`L_t`, `t ∈ [0, 1]`, of links on which the contact form vanishes nowhere, which has parametrisations
that depend smoothly on `t`; only the form orients the links.

## Main results

* `Knot.Link.transverselyIsotopic_of_carrier_eq`: transverse links with the same points are
  transversely isotopic.
* `Knot.Link.transverselyIsotopic_iff_carrier`: transverse isotopy in the sense of Orevkov and
  Shevchishin.
-/

open Set
open scoped Manifold ContDiff

namespace Knot.Link

variable {n : ℕ} {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- Transverse links with the same points are transversely isotopic: both have the direction that
the contact form gives them, so one is the other at an increasing change of parameter. -/
theorem transverselyIsotopic_of_carrier_eq (hL : L.IsTransverse) (hL' : L'.IsTransverse)
    (h : L.carrier = L'.carrier) : L.TransverselyIsotopic L' := by
  obtain ⟨σ, hσ⟩ := exists_perm_range_subset_of_carrier_eq L L' h
  have hex : ∀ i, ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧
      (∀ t, φ (t + 2 * Real.pi) = φ t + 2 * Real.pi) ∧ ∀ t, L' i t = L (σ i) (φ t) := fun i => by
    obtain ⟨t, c, hval, -, hd⟩ := exists_ne_zero_smul_deriv_of_range_subset (L.contDiff (σ i))
      (L.periodic _) (L.deriv_ne_zero _) (fun _ _ h => (L.injective h).2) (L'.contDiff i) (hσ i)
      (L'.deriv_ne_zero i 0)
    refine exists_reparam_of_range_subset (L.contDiff _) (L.periodic _) (L.deriv_ne_zero _)
      (fun _ _ h => (L.injective h).2) (L'.contDiff i) (L'.periodic i) (L'.deriv_ne_zero i)
      (fun _ _ h => (L'.injective h).2) (hσ i) ⟨0, t, hval, c, ?_, hd⟩
    have h1 := hL' i 0
    rw [hd, hval, map_smul, smul_eq_mul] at h1
    exact (pos_iff_pos_of_mul_pos h1).2 (hL _ t)
  choose φ hφ hpos hper hφL using hex
  have hrep : (L.reindex σ).reparam φ hφ hpos hper = L' := by
    ext i t
    simp [hφL]
  obtain ⟨F, hF, h0, h1, hP⟩ := joinedThrough_reparam (P := IsTransverse) (L := L.reindex σ)
    (fun ψ hψ hψpos _ i t => by
      have hd := (((L.contDiff (σ i)).differentiable (by simp)) (ψ i t)).hasDerivAt.scomp t
        (((hψ i).differentiable (by simp)) t).hasDerivAt
      have h2 := mul_pos (hψpos i t) (hL (σ i) (ψ i t))
      rw [← smul_eq_mul, ← map_smul, ← hd.deriv] at h2
      exact h2) φ hφ hpos hper
  exact ⟨σ, F, hF, h0, h1.trans hrep, hP⟩

/-- **Transversal isotopy of links as subsets of space.** Two transverse links are transversely
isotopic exactly when there is a family of links over `[0, 1]`, from the points of the first to
those of the second, with parametrisations that are smooth on the product of `[0, 1]` with the
circles, such that the contact form vanishes nowhere on any link of the family. -/
theorem transverselyIsotopic_iff_carrier (hL : L.IsTransverse) (hL' : L'.IsTransverse) :
    L.TransverselyIsotopic L' ↔
      ∃ F : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n,
        (∀ i, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => F p.1 i p.2) (Icc 0 1 ×ˢ univ)) ∧
          (F 0).carrier = L.carrier ∧ (F 1).carrier = L'.carrier ∧
            ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, standardContactForm (F u i t) (deriv (F u i) t) ≠ 0 := by
  constructor
  · rintro ⟨σ, F, hF, h0, h1, hT⟩
    exact ⟨F, fun i => (contMDiff_prod_iff_contDiff.1 (hF i)).contDiffOn, by simp [h0], by rw [h1],
      fun u _ i t => (hT u i t).ne'⟩
  · rintro ⟨F, hF, h0, h1, hne⟩
    have hmem : ∀ u : ℝ, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
      ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
    have hG : IsSmoothFamily fun u => F (Real.smoothTransition u) := fun i =>
      contMDiff_prod_iff_contDiff.2 ((hF i).comp_contDiff
        ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
        fun p => ⟨hmem p.1, mem_univ _⟩)
    obtain ⟨ε, hε, -⟩ := Checks.Transverse.forall_ne_zero_iff.1
      (hne _ (hmem 0))
    have key : ((F 0).reorient ε).TransverselyIsotopic ((F 1).reorient ε) :=
      (Checks.Transverse.transverselyIsotopic_iff_ne_zero (by simpa using hε)).2
        ⟨1, fun u => (F (Real.smoothTransition u)).reorient ε, hG.reorient ε, by simp, by simp,
          fun u _ i t => by
            rw [Checks.Transverse.standardContactForm_reorient]
            split_ifs
            · exact neg_ne_zero.2 (hne _ (hmem u) i _)
            · exact hne _ (hmem u) i _⟩
    have hend : ((F 1).reorient ε).IsTransverse := by
      obtain ⟨_, _, -, -, h, hT⟩ := key
      exact h ▸ hT 1
    exact ((transverselyIsotopic_of_carrier_eq hL (by simpa using hε) (by simp [h0])).trans
      key).trans (transverselyIsotopic_of_carrier_eq hend hL' (by simp [h1]))

end Knot.Link
