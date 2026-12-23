/-
Links in a normed space are determined, up to isotopy, by their oriented images.
-/
import Canon.Lemmas.Knot.Reparam
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Links with the same oriented image are isotopic

A parametrized link is a family of closed curves.  This file shows that, in a real normed space,
the parametrization does not matter up to isotopy: if every component of `L'` runs inside the
corresponding component of `L`, and in the same direction at one point, then `L'` is obtained from
`L` by an orientation-preserving change of parameter, and the two links are isotopic.

## Main results

* `Knot.Link.exists_continuous_lift_of_range_subset`: a continuous curve with values in the image
  of a simple closed curve `γ` factors through `γ` by a continuous change of parameter.
* `Knot.Link.exists_contDiff_lift_of_range_subset`: the change of parameter is smooth when both
  curves are smooth and the velocity of `γ` vanishes nowhere.
* `Knot.Link.exists_reparam_of_range_subset`: between two simple closed regular curves, one with
  values in the image of the other and the two with the same direction at one point, the change of
  parameter has positive derivative and commutes with the shift by the period.
* `Knot.Link.isotopic_of_range_subset`, `Knot.Link.equivalent_of_range_subset`: two links whose
  components have the same images and the same directions are isotopic, respectively equivalent
  as oriented links when the components correspond by a permutation.
* `Knot.Link.unorientedEquivalent_of_range_subset`, `Knot.Link.unorientedEquivalent_of_carrier_eq`:
  two links with the same image are equivalent as unoriented links.
* `Knot.Link.equivalent_of_carrier_eq`: two links with the same image and the same direction on
  each component are equivalent as oriented links.
-/

open scoped Manifold ContDiff Topology

namespace Knot

namespace Link

/-- A continuous curve `γ'` with values in the image of a closed curve `γ` that is injective
modulo its period is `γ` after a continuous change of parameter.  The closed curve identifies the
circle with its image, and the change of parameter is a lift of `γ'` through the covering of the
circle by the line. -/
theorem exists_continuous_lift_of_range_subset {X : Type*} [TopologicalSpace X] [T2Space X]
    {γ γ' : ℝ → X} (hγ : Continuous γ)
    (hper : Function.Periodic γ (2 * Real.pi))
    (hinj : ∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hγ' : Continuous γ') (hrange : Set.range γ' ⊆ Set.range γ) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ ∀ t, γ' t = γ (φ t) := by
  have : Fact ((0 : ℝ) < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let γb : AddCircle (2 * Real.pi) → X := hper.lift
  have hγb : ∀ s : ℝ, γb (s : AddCircle (2 * Real.pi)) = γ s := fun s => hper.lift_coe s
  have hcont : Continuous γb := continuous_quot_lift _ hγ
  have hinjb : Function.Injective γb := by
    intro x y hxy
    induction x using QuotientAddGroup.induction_on with | _ x => ?_
    induction y using QuotientAddGroup.induction_on with | _ y => ?_
    rw [hγb, hγb] at hxy
    obtain ⟨k, hk⟩ := hinj _ _ hxy
    rw [QuotientAddGroup.eq_iff_sub_mem]
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨k, by rw [hk]; simp⟩
  have hemb := hcont.isClosedEmbedding hinjb
  have hex : ∀ t, ∃ x : AddCircle (2 * Real.pi), γb x = γ' t := by
    intro t
    obtain ⟨s, hs⟩ := hrange ⟨t, rfl⟩
    exact ⟨(s : AddCircle (2 * Real.pi)), by rw [hγb, hs]⟩
  choose g hg using hex
  have hgcont : Continuous g := by
    rw [hemb.isInducing.continuous_iff]
    have h : γb ∘ g = γ' := funext hg
    rw [h]
    exact hγ'
  obtain ⟨s0, hs0⟩ := QuotientAddGroup.mk_surjective (g 0)
  obtain ⟨Φ, ⟨-, hΦ⟩, -⟩ := (AddCircle.isCoveringMap_coe (2 * Real.pi)).existsUnique_continuousMap_lifts
    ⟨g, hgcont⟩ 0 s0 hs0
  refine ⟨Φ, Φ.continuous, fun t => ?_⟩
  have h : ((Φ t : ℝ) : AddCircle (2 * Real.pi)) = g t := congrFun hΦ t
  rw [← hγb, h, hg]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- A smooth curve `γ'` with values in the image of a smooth closed curve `γ` that is injective
modulo its period and has nowhere vanishing velocity is `γ` after a smooth change of parameter.
Near each parameter the change of parameter is recovered from a linear functional that does not
vanish on the velocity of `γ`, by the inverse function theorem on the line. -/
theorem exists_contDiff_lift_of_range_subset {γ γ' : ℝ → F} (hγ : ContDiff ℝ ∞ γ)
    (hper : Function.Periodic γ (2 * Real.pi)) (hderiv : ∀ t, deriv γ t ≠ 0)
    (hinj : ∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hγ' : ContDiff ℝ ∞ γ') (hrange : Set.range γ' ⊆ Set.range γ) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ ∀ t, γ' t = γ (φ t) := by
  obtain ⟨φ, hφ, hφγ⟩ :=
    exists_continuous_lift_of_range_subset hγ.continuous hper hinj hγ'.continuous hrange
  refine ⟨φ, contDiff_iff_contDiffAt.2 fun t0 => ?_, hφγ⟩
  have hv : ‖deriv γ (φ t0)‖ ≠ 0 := norm_ne_zero_iff.2 (hderiv _)
  obtain ⟨ℓ, -, hℓ⟩ := exists_dual_vector ℝ (deriv γ (φ t0)) hv
  have hℓv : ℓ (deriv γ (φ t0)) ≠ 0 := by
    rw [hℓ]
    simpa using hv
  have hh : ContDiff ℝ ∞ fun s => ℓ (γ s) := ℓ.contDiff.comp hγ
  have hhd : HasDerivAt (fun s => ℓ (γ s)) (ℓ (deriv γ (φ t0))) (φ t0) :=
    ℓ.hasFDerivAt.comp_hasDerivAt (φ t0)
      (hγ.differentiable (by simp)).differentiableAt.hasDerivAt
  have hhf : HasFDerivAt (fun s => ℓ (γ s))
      ((ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hℓv) : ℝ ≃L[ℝ] ℝ) : ℝ →L[ℝ] ℝ)
      (φ t0) := hhd.hasFDerivAt_equiv hℓv
  have hinv := hh.contDiffAt.to_localInverse hhf (by simp)
  have hleft : ∀ᶠ s in 𝓝 (φ t0),
      hh.contDiffAt.localInverse hhf (by simp) (ℓ (γ s)) = s :=
    (hh.contDiffAt.hasStrictFDerivAt' hhf (by simp)).eventually_left_inverse
  have hev : ∀ᶠ t in 𝓝 t0, hh.contDiffAt.localInverse hhf (by simp) (ℓ (γ' t)) = φ t := by
    filter_upwards [hφ.continuousAt.eventually hleft] with t ht
    rw [hφγ t]
    exact ht
  have hcomp : ContDiffAt ℝ ∞ (fun t => hh.contDiffAt.localInverse hhf (by simp) (ℓ (γ' t))) t0 := by
    have hinv' : ContDiffAt ℝ ∞ (hh.contDiffAt.localInverse hhf (by simp)) (ℓ (γ' t0)) := by
      rw [hφγ t0]
      exact hinv
    exact ContDiffAt.comp t0 hinv' (ℓ.contDiff.comp hγ').contDiffAt
  exact hcomp.congr_of_eventuallyEq (hev.mono fun t ht => ht.symm)

/-- The velocity of a periodic curve is periodic. -/
theorem deriv_periodic_of_periodic {γ : ℝ → F} {c : ℝ} (hper : Function.Periodic γ c) :
    Function.Periodic (deriv γ) c := by
  intro t
  have h : (fun x => γ (x + c)) = γ := funext hper
  rw [← deriv_comp_add_const, h]

/-- Let `γ` and `γ'` be smooth closed curves, injective modulo the period, with nowhere vanishing
velocities.  If `γ'` runs inside the image of `γ` and has the direction of `γ` at one point, then
`γ'` is `γ` after a smooth change of parameter with positive derivative that commutes with the
shift by the period. -/
theorem exists_reparam_of_range_subset {γ γ' : ℝ → F} (hγ : ContDiff ℝ ∞ γ)
    (hper : Function.Periodic γ (2 * Real.pi)) (hderiv : ∀ t, deriv γ t ≠ 0)
    (hinj : ∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hγ' : ContDiff ℝ ∞ γ') (hper' : Function.Periodic γ' (2 * Real.pi))
    (hderiv' : ∀ t, deriv γ' t ≠ 0)
    (hinj' : ∀ s t, γ' s = γ' t → ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hrange : Set.range γ' ⊆ Set.range γ)
    (horient : ∃ s t, γ' s = γ t ∧ ∃ c : ℝ, 0 < c ∧ deriv γ' s = c • deriv γ t) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧
      (∀ t, φ (t + 2 * Real.pi) = φ t + 2 * Real.pi) ∧ ∀ t, γ' t = γ (φ t) := by
  obtain ⟨φ, hφ, hφγ⟩ := exists_contDiff_lift_of_range_subset hγ hper hderiv hinj hγ' hrange
  have hφd : ∀ t, HasDerivAt φ (deriv φ t) t := fun t =>
    (hφ.differentiable (by simp)).differentiableAt.hasDerivAt
  have hγd : ∀ t, HasDerivAt γ (deriv γ t) t := fun t =>
    (hγ.differentiable (by simp)).differentiableAt.hasDerivAt
  -- the chain rule for `γ' = γ ∘ φ`
  have hchain : ∀ t, deriv γ' t = deriv φ t • deriv γ (φ t) := by
    intro t
    have h : γ' = γ ∘ φ := funext hφγ
    rw [h]
    exact ((hγd (φ t)).scomp t (hφd t)).deriv
  have hne : ∀ t, deriv φ t ≠ 0 := by
    intro t h0
    apply hderiv' t
    rw [hchain t, h0, zero_smul]
  -- the derivative is positive at the point where the directions agree
  obtain ⟨s, t₁, hst, c, hc, hcd⟩ := horient
  have hs : deriv φ s = c := by
    obtain ⟨k, hk⟩ := hinj (φ s) t₁ (by rw [← hφγ s, hst])
    have hφs : φ s = t₁ + k * (2 * Real.pi) := by linarith
    have h1 : deriv γ (φ s) = deriv γ t₁ := by
      rw [hφs]
      exact (deriv_periodic_of_periodic hper).int_mul k t₁
    have h2 : (deriv φ s - c) • deriv γ t₁ = 0 := by
      rw [sub_smul, ← hcd, hchain s, h1, sub_self]
    rcases smul_eq_zero.1 h2 with h3 | h3
    · linarith
    · exact absurd h3 (hderiv t₁)
  have hcontd : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
  have hpos : ∀ t, 0 < deriv φ t := by
    intro t
    by_contra hneg
    have h0 : (0 : ℝ) ∈ Set.range (deriv φ) :=
      mem_range_of_exists_le_of_exists_ge hcontd ⟨t, not_lt.1 hneg⟩ ⟨s, by rw [hs]; exact hc.le⟩
    obtain ⟨t', ht'⟩ := h0
    exact hne t' ht'
  have hmono : StrictMono φ := strictMono_of_deriv_pos hpos
  -- the change of parameter commutes with the shift by the period up to a fixed multiple
  have hmem : ∀ t, φ (t + 2 * Real.pi) - φ t ∈ (AddSubgroup.zmultiples (2 * Real.pi) : Set ℝ) := by
    intro t
    obtain ⟨k, hk⟩ := hinj (φ (t + 2 * Real.pi)) (φ t) (by rw [← hφγ, ← hφγ, hper' t])
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨k, by rw [hk]; simp⟩
  have hdcont : Continuous fun t => φ (t + 2 * Real.pi) - φ t :=
    (hφ.continuous.comp (continuous_id.add continuous_const)).sub hφ.continuous
  have hdisc : IsDiscrete (AddSubgroup.zmultiples (2 * Real.pi) : Set ℝ) :=
    isDiscrete_iff_discreteTopology.2
      (inferInstanceAs (DiscreteTopology (AddSubgroup.zmultiples (2 * Real.pi))))
  have hconst : ∀ t, φ (t + 2 * Real.pi) - φ t = φ (0 + 2 * Real.pi) - φ 0 := fun t =>
    isPreconnected_univ.constant_of_mapsTo hdisc hdcont.continuousOn (fun t _ => hmem t)
      (Set.mem_univ t) (Set.mem_univ 0)
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (hmem 0)
  have hk' : φ (2 * Real.pi) = φ 0 + k * (2 * Real.pi) := by
    have h : k • (2 * Real.pi) = (k : ℝ) * (2 * Real.pi) := by simp
    rw [h] at hk
    simp only [zero_add] at hk
    linarith
  have hpi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hk1 : 1 ≤ k := by
    have h1 : φ 0 < φ (2 * Real.pi) := hmono hpi
    rw [hk'] at h1
    have h2 : (0 : ℝ) < k * (2 * Real.pi) := by linarith
    have h3 : (0 : ℝ) < k := by
      by_contra h
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hpi.le
      linarith
    exact_mod_cast h3
  have hk2 : k ≤ 1 := by
    by_contra hgt
    have h2 : (2 : ℝ) ≤ k := by exact_mod_cast (not_le.1 hgt)
    have h3 : φ 0 + 2 * Real.pi ∈ Set.Ioo (φ 0) (φ (2 * Real.pi)) := by
      refine ⟨by linarith, ?_⟩
      rw [hk']
      nlinarith
    obtain ⟨t', ⟨ht0, ht1⟩, ht'⟩ :=
      intermediate_value_Ioo hpi.le hφ.continuous.continuousOn h3
    obtain ⟨m, hm⟩ := hinj' t' 0 (by rw [hφγ t', hφγ 0, ht', hper (φ 0)])
    have hm' : t' = m * (2 * Real.pi) := by linarith
    have hm0 : (0 : ℝ) < m := by
      by_contra h
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hpi.le
      linarith
    have hm1 : (m : ℝ) < 1 := by
      by_contra h
      have := mul_le_mul_of_nonneg_right (not_lt.1 h) hpi.le
      linarith
    have hm0' : 0 < m := by exact_mod_cast hm0
    have hm1' : m < 1 := by exact_mod_cast hm1
    omega
  have hk1' : k = 1 := le_antisymm hk2 hk1
  refine ⟨φ, hφ, hpos, fun t => ?_, hφγ⟩
  have h := hconst t
  rw [zero_add, hk', hk1'] at h
  simp only [Int.cast_one, one_mul] at h
  linarith

/-- Two links in a normed space are isotopic as soon as every component of the second runs inside
the corresponding component of the first, with the same direction at one point: the second link
is then the first after an orientation-preserving change of parameter on each circle. -/
theorem isotopic_of_range_subset (L L' : Link 𝓘(ℝ, F) F n)
    (hrange : ∀ i, Set.range (L' i) ⊆ Set.range (L i))
    (horient : ∀ i, ∃ s t, L' i s = L i t ∧ ∃ c : ℝ, 0 < c ∧ deriv (L' i) s = c • deriv (L i) t) :
    L.IsotopicB L' := by
  have hex : ∀ i, ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧
      (∀ t, φ (t + 2 * Real.pi) = φ t + 2 * Real.pi) ∧ ∀ t, L' i t = L i (φ t) := fun i =>
    exists_reparam_of_range_subset (L.contDiff i) (L.periodic i) (L.deriv_ne_zero i)
      (fun _ _ h => (L.injective h).2) (L'.contDiff i) (L'.periodic i) (L'.deriv_ne_zero i)
      (fun _ _ h => (L'.injective h).2) (hrange i) (horient i)
  choose φ hφ hpos hper hφL using hex
  exact isotopic_of_reparam φ hφ hpos hper hφL

/-- Two links in a normed space are equivalent as oriented links as soon as, for some matching of
their components, every component of the second runs inside the matching component of the first,
with the same direction at one point. -/
theorem equivalent_of_range_subset (L L' : Link 𝓘(ℝ, F) F n) (σ : Equiv.Perm (Fin n))
    (hrange : ∀ i, Set.range (L' i) ⊆ Set.range (L (σ i)))
    (horient : ∀ i, ∃ s t, L' i s = L (σ i) t ∧
      ∃ c : ℝ, 0 < c ∧ deriv (L' i) s = c • deriv (L (σ i)) t) :
    L.Equivalent L' :=
  ⟨σ, isotopic_of_range_subset (L.reindex σ) L' hrange horient⟩

/-- A smooth curve that runs inside the image of a smooth closed curve `γ` without double points
and with nowhere vanishing velocity is tangent to `γ`: where its own velocity does not vanish, it
is a nonzero multiple of the velocity of `γ` at the same point. -/
theorem exists_ne_zero_smul_deriv_of_range_subset {γ γ' : ℝ → F} (hγ : ContDiff ℝ ∞ γ)
    (hper : Function.Periodic γ (2 * Real.pi)) (hderiv : ∀ t, deriv γ t ≠ 0)
    (hinj : ∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hγ' : ContDiff ℝ ∞ γ') (hrange : Set.range γ' ⊆ Set.range γ) {s : ℝ}
    (hs : deriv γ' s ≠ 0) :
    ∃ t c : ℝ, γ' s = γ t ∧ c ≠ 0 ∧ deriv γ' s = c • deriv γ t := by
  obtain ⟨φ, hφ, hφγ⟩ := exists_contDiff_lift_of_range_subset hγ hper hderiv hinj hγ' hrange
  have hchain : deriv γ' s = deriv φ s • deriv γ (φ s) := by
    have h : γ' = γ ∘ φ := funext hφγ
    rw [h]
    exact (((hγ.differentiable (by simp)).differentiableAt.hasDerivAt).scomp s
      ((hφ.differentiable (by simp)).differentiableAt.hasDerivAt)).deriv
  refine ⟨φ s, deriv φ s, hφγ s, ?_, hchain⟩
  intro h0
  apply hs
  rw [hchain, h0, zero_smul]

/-- Two links in a normed space are equivalent as unoriented links as soon as, for some matching
of their components, every component of the second runs inside the matching component of the
first: the second link is then the first after a change of parameter on each circle, which may
reverse the direction. -/
theorem unorientedEquivalent_of_range_subset (L L' : Link 𝓘(ℝ, F) F n) (σ : Equiv.Perm (Fin n))
    (hrange : ∀ i, Set.range (L' i) ⊆ Set.range (L (σ i))) : L.UnorientedEquivalent L' := by
  have hex : ∀ i, ∃ t c : ℝ, L' i 0 = L (σ i) t ∧ c ≠ 0 ∧
      deriv (L' i) 0 = c • deriv (L (σ i)) t :=
    fun i => exists_ne_zero_smul_deriv_of_range_subset (L.contDiff _) (L.periodic _)
      (L.deriv_ne_zero _) (fun _ _ h => (L.injective h).2) (L'.contDiff i) (hrange i)
      (L'.deriv_ne_zero i 0)
  choose τ c hval hc hd using hex
  refine ⟨σ, fun i => decide (c i < 0), isotopic_of_range_subset _ L' (fun i => ?_) fun i => ?_⟩
  · rintro x hx
    obtain ⟨t, rfl⟩ := hrange i hx
    refine ⟨flip (decide (c i < 0)) t, ?_⟩
    simp only [reorient_apply, reindex_apply, flip_flip]
  · by_cases h : c i < 0
    · have hfun : ((L.reindex σ).reorient fun i => decide (c i < 0)) i = fun t => L (σ i) (-t) := by
        funext t
        simp [flip, h]
      refine ⟨0, -τ i, ?_, -c i, by linarith, ?_⟩
      · rw [hfun]
        simp only [neg_neg]
        exact hval i
      · rw [hfun, deriv_comp_neg, neg_neg, smul_neg, neg_smul, neg_neg, hd]
    · have hfun : ((L.reindex σ).reorient fun i => decide (c i < 0)) i = L (σ i) := by
        funext t
        simp [flip, h]
      refine ⟨0, τ i, ?_, c i, lt_of_le_of_ne (not_lt.1 h) (hc i).symm, ?_⟩
      · rw [hfun, hval]
      · rw [hfun, hd]

/-- An unoriented link is its image: two links in a normed space with the same image are
equivalent as unoriented links. -/
theorem unorientedEquivalent_of_carrier_eq (L L' : Link 𝓘(ℝ, F) F n)
    (h : L.carrier = L'.carrier) : L.UnorientedEquivalent L' := by
  obtain ⟨σ, hσ⟩ := exists_perm_range_subset_of_carrier_eq L L' h
  exact unorientedEquivalent_of_range_subset L L' σ hσ

/-- An oriented link is its image together with a direction on each component: two links in a
normed space with the same image are equivalent as oriented links as soon as every component of
the second has, at one of its points, the direction of the first link there. -/
theorem equivalent_of_carrier_eq (L L' : Link 𝓘(ℝ, F) F n) (h : L.carrier = L'.carrier)
    (horient : ∀ i, ∃ j s t, L' i s = L j t ∧
      ∃ c : ℝ, 0 < c ∧ deriv (L' i) s = c • deriv (L j) t) : L.Equivalent L' := by
  obtain ⟨σ, hσ⟩ := exists_perm_range_subset_of_carrier_eq L L' h
  refine equivalent_of_range_subset L L' σ hσ fun i => ?_
  obtain ⟨j, s, t, hst, hc⟩ := horient i
  obtain ⟨t', ht'⟩ := hσ i ⟨s, rfl⟩
  have hj : σ i = j := (L.injective (ht'.trans hst)).1
  subst hj
  exact ⟨s, t, hst, hc⟩

end Link

end Knot
