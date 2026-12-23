/-
Disjoint tubes about a knot and about the circles of twists.
-/
import Canon.Bridge.Proofs.Knot.CircleTube
import Canon.Lemmas.Knot.TubeSnoc
import Canon.Lemmas.Knot.TubeSqueeze
import Canon.Lemmas.FurtherProofs.HaydenSundberg.TwistFilling

/-!
# Tubes for twists

A knot that avoids the circles of sites and a tube of the knot are given.  The tube, made thinner,
and thin tubes about the circles are disjoint.

## Main results

* `FurtherProofs.HaydenSundberg.exists_isTwistTubes_squeeze`
-/

noncomputable section

open Set Metric Topology Filter Function
open scoped Manifold ContDiff

namespace FurtherProofs.HaydenSundberg

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {r : ℕ} {κ : Fin r → ℂ × ℝ → N} (hκ : IsTwistSites (𝓡 3) κ)
include hκ

/-- Thin tubes about the circles lie in given neighbourhoods of the circles. -/
theorem eventually_rimTube_comp_mem {U : Set N} (hU : IsOpen U) (i : Fin r)
    (hi : κ i '' twistCircle ⊆ U) : ∀ᶠ s : ℝ in atTop, ∀ q, κ i (rimTube s q) ∈ U :=
  eventually_rimTube_mem (hU.preimage (hκ.isLocalDiffeomorph i).contMDiff.continuous)
    (image_subset_iff.1 hi)

/-- The circle of a site is compact. -/
theorem isCompact_image_twistCircle (i : Fin r) : IsCompact (κ i '' twistCircle) := by
  rw [← image_rimTube_core (s := 0), show {q : Circle × ℂ | q.2 = 0} = univ ×ˢ {0} by ext; simp]
  exact ((isCompact_univ.prod isCompact_singleton).image (continuous_rimTube le_rfl)).image
    (hκ.isLocalDiffeomorph i).contMDiff.continuous

variable [T2Space N]

/-- A tube of a knot within a closed set that avoids the circles is disjoint from thin tubes about
them. -/
theorem exists_isTwistTubes {μ : Circle × ℂ → N} (hμ : Continuous μ) (hinj : Injective μ)
    {C : Set N} (hC : IsClosed C) (hμC : ∀ q, μ q ∈ C) (hd : Disjoint C (twistCircles κ)) :
    ∃ s, IsTwistTubes κ μ s := by
  have hcomp := isCompact_image_twistCircle hκ
  have hdisj : ∀ i j, j ≠ i → Disjoint (κ i '' twistCircle) (κ j '' twistCylinder) := fun i j hij =>
    (hκ.disjoint hij.symm).mono_left (image_mono twistCircle_subset)
  -- the tubes avoid the knot, the cylinders and one another
  have h1 : ∀ᶠ s : ℝ in atTop, ∀ i q, κ i (rimTube s q) ∈ Cᶜ := eventually_all.2 fun i =>
    eventually_rimTube_comp_mem hκ hC.isOpen_compl i fun x hx hxC =>
      disjoint_left.1 hd hxC (mem_iUnion.2 ⟨i, hx⟩)
  have h2 : ∀ᶠ s : ℝ in atTop, ∀ i j, j ≠ i → ∀ q, κ i (rimTube s q) ∈ (κ j '' twistCylinder)ᶜ :=
    eventually_all.2 fun i => eventually_all.2 fun j => by
      by_cases hij : j = i
      · exact .of_forall fun s h => absurd hij h
      · refine (eventually_rimTube_comp_mem hκ (isCompact_twistCylinder.image
          (hκ.isLocalDiffeomorph j).contMDiff.continuous).isClosed.isOpen_compl i fun x hx hx' =>
            disjoint_left.1 (hdisj i j hij) hx hx').mono fun s h _ => h
  have h3 : ∀ᶠ s : ℝ in atTop, ∀ i j, j ≠ i → ∀ q q', κ i (rimTube s q) ≠ κ j (rimTube s q') :=
    eventually_all.2 fun i => eventually_all.2 fun j => by
      by_cases hij : j = i
      · exact .of_forall fun s h => absurd hij h
      · obtain ⟨U, V, hU, hV, hiU, hjV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact (hcomp i)
          (hcomp j) ((hdisj i j hij).mono_right (image_mono twistCircle_subset))
        filter_upwards [eventually_rimTube_comp_mem hκ hU i hiU,
          eventually_rimTube_comp_mem hκ hV j hjV] with s h h' _ q q' e
        exact disjoint_left.1 hUV (h q) (e ▸ h' q')
  obtain ⟨s, hs1, hs2, hs3, hs⟩ := (h1.and (h2.and (h3.and (eventually_ge_atTop 0)))).exists
  refine ⟨s, hκ, hs, hμ, ?_, hs2⟩
  rintro ⟨i, q⟩ ⟨j, q'⟩ e
  revert e
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> intro e
  · exact congrArg (Prod.mk 0) (hinj e)
  · exact absurd (hμC q) ((show μ q = κ j (rimTube s q') from e) ▸ hs1 j q')
  · exact absurd (hμC q') ((show κ i (rimTube s q) = μ q' from e) ▸ hs1 i q)
  · obtain rfl : j = i := by
      by_contra hij
      exact hs3 i j hij q q' e
    exact congrArg (Prod.mk _) (injective_rimTube hs (hκ.injective j e))

/-- **Tubes for twists.**  A tube of a knot that avoids the circles of the sites, made thin enough,
is disjoint from thin tubes about the circles. -/
theorem exists_isTwistTubes_squeeze {K : Knot.Link (𝓡 3) N 1} (T : Knot.Tube K)
    (hK : Disjoint K.carrier (twistCircles κ)) :
    ∃ (S : ℝ) (hS : 0 ≤ S) (s : ℝ),
      IsTwistTubes κ ((T.squeeze (fun _ => S) fun _ => hS).circleTube 0) s := by
  have := K.isManifold
  have hc : IsClosed (twistCircles κ) := isClosed_iUnion_of_finite fun i =>
    (isCompact_image_twistCircle hκ i).isClosed
  obtain ⟨ρ, hρ, h⟩ := T.exists_pos_forall_mem_of_isOpen 0 hc.isOpen_compl fun t =>
    notMem_twistCircles hK 0 t
  have hS : 0 ≤ 1 / ρ ^ 2 := by positivity
  have hν := T.isOpenEmbedding_circleTube 0
  refine ⟨1 / ρ ^ 2, hS, exists_isTwistTubes hκ
    ((T.squeeze (fun _ => 1 / ρ ^ 2) fun _ => hS).isOpenEmbedding_circleTube 0).continuous
    ((T.squeeze (fun _ => 1 / ρ ^ 2) fun _ => hS).injective_circleTube 0)
    (Knot.OpenTube.isClosed_image_closedTube hν.continuous ρ) (fun q => ?_) ?_⟩
  · refine ⟨(q.1, Knot.radialShrink (1 / ρ ^ 2) q.2), show ‖_‖ ≤ ρ from ?_, rfl⟩
    have h1 := Knot.mul_normSq_radialShrink_lt hS q.2
    rw [Complex.normSq_eq_norm_sq, div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)] at h1
    exact (lt_of_pow_lt_pow_left₀ 2 hρ.le h1).le
  · refine disjoint_left.2 ?_
    rintro _ ⟨q, hq, rfl⟩
    exact h _ _ hq

end FurtherProofs.HaydenSundberg

end
