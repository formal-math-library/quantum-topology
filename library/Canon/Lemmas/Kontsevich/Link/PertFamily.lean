/-
The perturbation of a smooth family of links by a vertical polynomial field, damped in the
time, is a smooth family of links when the coefficients of the field are small.
-/
import Canon.Lemmas.Kontsevich.Link.PertHeight
import Canon.Lemmas.Kontsevich.Invariance.PertFamily

/-!
# The perturbed family of links

Let `F` be a jointly smooth family of links in Euclidean 3-space.  The curves

`s ↦ F u i s + timeCut u • pertVert S D p (F u i s)`

are the images of the components of the links `F u` under the ambient maps
`x ↦ x + timeCut u • pertVert S D p x` of `Canon/Lemmas/Kontsevich/Invariance/PertFamily.lean`.
The links of the family at the times between `-1` and `2` lie in one closed ball, on which the
ambient maps are injective with injective derivatives when the coefficients `p` are small; at
all other times the ambient maps are the identity.  So for small coefficients the perturbed
curves are the components of links, different components staying disjoint, and these links form
a jointly smooth family.

## Main results

* `Kontsevich.LinkInvariance.exists_norm_linkFamily_le`: the links of a smooth family at the
  times between `-1` and `2` lie in one ball.
* `Kontsevich.LinkInvariance.eventually_exists_pertFamily`: for small coefficients the perturbed
  curves form a smooth family of links.
-/

open scoped Manifold ContDiff Topology
open Set Filter Reidemeister.Smooth

noncomputable section

namespace Kontsevich

namespace LinkInvariance

open Invariance

variable {k : ℕ} {F : ℝ → Link3 k}

/-- The links of a jointly smooth family at the times between `-1` and `2` lie in one ball. -/
theorem exists_norm_linkFamily_le (hF : IsSmoothFamily F) :
    ∃ R : ℝ, ∀ u ∈ Icc (-1 : ℝ) 2, ∀ i s, ‖F u i s‖ ≤ R := by
  choose R hR using fun i =>
    exists_norm_knotFamily_le (F := fun u => (F u).component i) (hF i)
  obtain ⟨M, hM⟩ := (Set.finite_range R).bddAbove
  exact ⟨M, fun u hu i s => (hR i u hu s).trans (hM (mem_range_self i))⟩

/-- **Small perturbations of a family of links are families of links.**  For small coefficients
of the polynomial field, the components of a jointly smooth family of links moved vertically by
the second coordinate of the field, damped in the time, form a jointly smooth family of
links. -/
theorem eventually_exists_pertFamily (hF : IsSmoothFamily F) (S D : ℕ) :
    ∀ᶠ p in 𝓝 (0 : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)),
      ∃ G : ℝ → Link3 k, IsSmoothFamily G ∧ ∀ u i s, G u i s =
        F u i s + (timeCut u * (pertField S D p (F u i s)) 1) •
          EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  obtain ⟨R, hR⟩ := exists_norm_linkFamily_le hF
  filter_upwards [eventually_norm_fderiv_pertVert_le S D
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)] with p hp
  have hVs : ContDiff ℝ ∞ (pertVert S D p) := contDiff_pertVert_right S D p
  have hVd : ∀ x, DifferentiableAt ℝ (pertVert S D p) x :=
    fun x => (hVs.differentiable (by simp)) x
  have hmem : ∀ u ∈ Icc (-1 : ℝ) 2, ∀ i s,
      F u i s ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R :=
    fun u hu i s => mem_closedBall_zero_iff.2 (hR u hu i s)
  -- the ambient maps are injective on the links, with injective derivatives along them
  have hinj : ∀ u i j s t, F u i s + timeCut u • pertVert S D p (F u i s) =
      F u j t + timeCut u • pertVert S D p (F u j t) → F u i s = F u j t := by
    intro u i j s t h
    by_cases hu : u ∈ Icc (-1 : ℝ) 2
    · exact TangleB.injOn_add_smul_of_norm_fderiv_le (convex_closedBall _ _)
        (fun x _ => hVd x) hp (abs_timeCut_le_one u) (hmem u hu i s) (hmem u hu j t) h
    · simpa [timeCut_eq_zero_of_notMem hu] using h
  have hder : ∀ u i s,
      deriv (fun s => F u i s + timeCut u • pertVert S D p (F u i s)) s ≠ 0 := by
    intro u i s h
    have hFd : DifferentiableAt ℝ (F u i) s := ((F u).contDiff i).differentiable (by simp) s
    by_cases hu : u ∈ Icc (-1 : ℝ) 2
    · have hΦ : DifferentiableAt ℝ (fun x => x + timeCut u • pertVert S D p x) (F u i s) :=
        ((hasFDerivAt_id _).add ((hVd _).hasFDerivAt.const_smul (timeCut u))).differentiableAt
      have h1 := fderiv_comp_deriv (l := fun x => x + timeCut u • pertVert S D p x) s hΦ hFd
      have h2 : deriv (F u i) s = 0 :=
        TangleB.eq_zero_of_fderiv_add_smul_eq_zero (hVd _) (hp _ (hmem u hu i s))
          (abs_timeCut_le_one u) (h1.symm.trans h)
      exact (F u).deriv_ne_zero i s h2
    · have h3 : (fun s => F u i s + timeCut u • pertVert S D p (F u i s)) = F u i := by
        funext s
        simp [timeCut_eq_zero_of_notMem hu]
      rw [h3] at h
      exact (F u).deriv_ne_zero i s h
  have hsm : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      F q.1 i q.2 + timeCut q.1 • pertVert S D p (F q.1 i q.2) := fun i =>
    (hF i).add ((contDiff_timeCut.comp contDiff_fst).smul (hVs.comp (hF i)))
  refine ⟨fun u => Knot.Link.ofContDiff
    (fun i s => F u i s + timeCut u • pertVert S D p (F u i s))
    (fun i => (hsm i).comp (contDiff_const.prodMk contDiff_id))
    (fun i s => by simp only [(F u).periodic i s])
    (fun i s => hder u i s)
    (fun i j s t h => (F u).injective (hinj u i j s t h)), hsm,
    fun u i s => ?_⟩
  simp only [Knot.Link.ofContDiff_apply, pertVert, smul_smul]

end LinkInvariance

end Kontsevich

end
