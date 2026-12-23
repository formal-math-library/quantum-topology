/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Scattering.Mutation.Cone
import Canon.Lemmas.FurtherTheorems.ThetaBases.SeedCoordinates
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# The integral points of a cluster chamber

The inside of a set that contains all multiples of its points lies in the convex hull of its
integral points, because the rational points are dense and have integral multiples.  The integral
points of a cluster chamber are the g-vectors of the cluster monomials of its seed.

## Main statements

* `FurtherTheorems.ThetaBases.interior_subset_interior_convexHull`;
* `FurtherTheorems.ThetaBases.interior_fockGoncharovChamber_subset`.
-/

namespace FurtherTheorems.ThetaBases

open Cluster Set

/-- An open set whose points in a dense set all belong to a convex set lies in its interior. -/
theorem subset_interior_of_dense {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {U C D : Set E} (hU : IsOpen U) (hD : Dense D) (hC : Convex ℝ C)
    (h : U ∩ D ⊆ C) : U ⊆ interior C := by
  rcases U.eq_empty_or_nonempty with rfl | hne
  · exact empty_subset _
  have hUC : U ⊆ closure C := (hD.open_subset_closure_inter hU).trans (closure_mono h)
  have hspan : affineSpan ℝ C = ⊤ := by
    have hcl : closure C ⊆ (affineSpan ℝ C : Set E) :=
      closure_minimal (subset_affineSpan ℝ C) (AffineSubspace.closed_of_finiteDimensional _)
    refine top_le_iff.1 ((hU.affineSpan_eq_top hne).symm.le.trans ?_)
    exact affineSpan_le.2 (hUC.trans hcl)
  rw [← hC.interior_closure_eq_interior_of_nonempty_interior
    (hC.interior_nonempty_iff_affineSpan_eq_top.2 hspan)]
  exact interior_maximal hUC hU

variable {ι : Type*} [Fintype ι]

/-- **The integral points of a cone.** The inside of a set that contains the multiples of its points
lies inside the convex hull of its integral points. -/
theorem interior_subset_interior_convexHull (d : ι → ℕ+) {C : Set (ι → ℝ)}
    (hC : ∀ x ∈ C, ∀ n : ℕ, (n : ℝ) • x ∈ C) :
    interior C ⊆ interior (convexHull ℝ
      {p | p ∈ C ∧ ∃ g : ι → ℤ, p = fun i => (dualBasisPoint d g i : ℝ)}) := by
  have hD : DenseRange fun (r : ι → ℚ) (i : ι) => (r i : ℝ) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  refine subset_interior_of_dense isOpen_interior hD (convex_convexHull ℝ _) ?_
  rintro _ ⟨hr, r, rfl⟩
  have hrC := interior_subset hr
  set m : ℕ := ∏ i, (r i).den with hm
  set n : ℕ := m * multiplierLcm d with hn
  have hm0 : 0 < m := Finset.prod_pos fun i _ => (r i).den_pos
  have hn0 : 0 < n := Nat.mul_pos hm0 (Nat.pos_of_ne_zero (multiplierLcm_ne_zero d))
  have hint (i : ι) : ∃ a : ℤ, (m : ℝ) * (r i : ℝ) = a := by
    obtain ⟨c, hc⟩ : (r i).den ∣ m := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    refine ⟨c * (r i).num, ?_⟩
    have h : (((r i).den : ℚ) : ℝ) * (r i : ℝ) = ((r i).num : ℚ) := by
      rw [← Rat.cast_mul, mul_comm, Rat.mul_den_eq_num]
    rw [hc]
    push_cast at h ⊢
    rw [mul_right_comm, h, mul_comm]
  choose a ha using hint
  have hpoint : ((n : ℝ) • fun i => (r i : ℝ)) =
      fun i => (dualBasisPoint d (fun j => a j * (d j : ℕ)) i : ℝ) := by
    funext i
    have hdvd : ((multiplierLcm d / d i : ℕ) : ℝ) * ((d i : ℕ) : ℝ) = multiplierLcm d := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel (coe_dvd_multiplierLcm d i)]
    simp only [cast_dualBasisPoint, hn, Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [← ha, ← hdvd]
    ring
  have h1 := subset_convexHull ℝ {p | p ∈ C ∧ ∃ g : ι → ℤ, p = fun i => (dualBasisPoint d g i : ℝ)}
    ⟨hC _ hrC n, _, hpoint⟩
  have h0 := subset_convexHull ℝ {p | p ∈ C ∧ ∃ g : ι → ℤ, p = fun i => (dualBasisPoint d g i : ℝ)}
    ⟨hC _ hrC 0, 0, by ext i; simp [cast_dualBasisPoint]⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have h := (convex_convexHull ℝ _) h1 h0 (a := (n : ℝ)⁻¹) (b := 1 - (n : ℝ)⁻¹) (by positivity)
    (sub_nonneg.2 (inv_le_one_of_one_le₀ hn1)) (by ring)
  simpa [smul_smul, (zero_lt_one.trans_le hn1).ne'] using h

/-- **The integral points of a cluster chamber.** The inside of the chamber of a seed lies inside
the convex hull of the integral points whose coordinates in this seed are non-negative at the
exchangeable indices. -/
theorem interior_fockGoncharovChamber_subset [DecidableEq ι] {ex : Finset ι} {d : ι → ℕ+}
    {ε : Matrix ι ι ℤ}
    (hε : ∀ i, ∀ j ∈ ex, ((d i : ℕ) : ℤ) * ε i j = -(((d j : ℕ) : ℤ) * ε j i)) (ks : List ex) :
    interior (fockGoncharovChamber ε ks) ⊆ interior (convexHull ℝ {p | ∃ g : ι → ℤ,
      (∀ i ∈ ex, 0 ≤ tropicalXRun ε.transpose (ks.map Subtype.val) g i) ∧
        p = fun i => (dualBasisPoint d g i : ℝ)}) := by
  have hmul : ∀ x ∈ fockGoncharovChamber ε ks, ∀ n : ℕ, (n : ℝ) • x ∈ fockGoncharovChamber ε ks :=
    fun x hx n i hi => by
      rw [seedCoordinates_smul _ _ n.cast_nonneg]
      exact mul_nonneg n.cast_nonneg (hx i hi)
  refine (interior_subset_interior_convexHull d hmul).trans (interior_mono (convexHull_mono ?_))
  rintro _ ⟨hp, g, rfl⟩
  refine ⟨g, fun i hi => ?_, rfl⟩
  have h := hp i hi
  rw [seedCoordinates_dualBasisPoint ks hε] at h
  beta_reduce at h
  rw [cast_dualBasisPoint] at h
  have hpos : (0 : ℝ) < (multiplierLcm d / d i : ℕ) :=
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (Int.natCast_ne_zero.1 (multiplierLcm_div_ne_zero d i)))
  exact_mod_cast nonneg_of_mul_nonneg_right h hpos

end FurtherTheorems.ThetaBases
