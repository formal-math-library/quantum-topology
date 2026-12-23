/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Cluster.Scattering.MiddleProduct
import Canon.Lemmas.Cluster.Scattering.LineSumUnique
import Canon.Lemmas.Cluster.Scattering.MiddleProduct
import Canon.Lemmas.Cluster.Scattering.MiddleValues

/-!
# Structure constants, translations by `N` and the choice of the section

In a cluster diagram a translation that has height zero on every degree moves the structure
constants with it, a vanishing structure constant has no pair of broken lines near its point, and
two representatives of the cluster diagram have the same structure constants.  For principal
coefficients the structure constant of `A` is therefore the same for every section of the
projection `M° ⊕ N → M°` and every representative, and the set `Θ` of `A_prin` is stable under
the translations by `N`.

## Main statements

* `FurtherTheory.MiddleProduct.hasStructureConstant_translate_iff`;
* `FurtherTheory.MiddleProduct.hasAStructureConstant_iff_sum_of_section`;
* `FurtherTheory.MiddleProduct.hasAStructureConstant_iff_of_isClusterDiagram`;
* `FurtherTheory.MiddleProduct.mem_thetaIndexSet_translate_iff`.
-/

noncomputable section

open Filter Topology

namespace FurtherTheory.MiddleProduct

open Cluster Cluster.ScatteringDiagram

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {B : Matrix ι ex ℤ}
  {k : Type*} [Field k] [CharZero k] {𝔇 𝔇' : ScatteringDiagram B k} {d : ι → ℕ+}
  {p q r : ι → ℤ} {c : k}

/-- The coefficients of products of theta functions are the same for two cluster diagrams of one
seed. -/
theorem productCoeff_eq_of_isClusterDiagram (h : 𝔇.IsClusterDiagram d)
    (h' : 𝔇'.IsClusterDiagram d) (p q : ι → ℤ) (ν : ex →₀ ℕ) :
    (𝔇.rescale d).productCoeff p q ν = (𝔇'.rescale d).productCoeff p q ν := by
  obtain ⟨z, hz, hfar⟩ := exists_isFarPoint (p + q + wallExponent B ν) ν
  rw [← productCoeff_eq h.skew (h.isConsistentFamily_rescale h.skew) p q hz hfar,
    ← productCoeff_eq h'.skew (h'.isConsistentFamily_rescale h'.skew) p q hz hfar,
    h.lineSeries_eq h' p hz, h.lineSeries_eq h' q hz]

/-- A structure constant is the coefficient of the product in the degree of its point, and zero
at the points of no degree. -/
theorem hasStructureConstant_iff (h : 𝔇.IsClusterDiagram d)
    (hinj : Function.Injective (wallExponent B)) (hp : IsMultiplierExponent d p)
    (hq : IsMultiplierExponent d q) :
    𝔇.HasStructureConstant d p q r c ↔
      (∃ ν, r = p + q + wallExponent B ν ∧ c = (𝔇.rescale d).productCoeff p q ν) ∨
        ((∀ ν, r ≠ p + q + wallExponent B ν) ∧ c = 0) := by
  refine ⟨fun hc => ?_, ?_⟩
  · by_cases hr : ∃ ν, r = p + q + wallExponent B ν
    · obtain ⟨ν, rfl⟩ := hr
      exact Or.inl ⟨ν, rfl, hc.unique (h.hasStructureConstant_productCoeff hinj hp hq ν)⟩
    · push Not at hr
      exact Or.inr ⟨hr, hc.unique (h.hasStructureConstant_zero hp hq hr)⟩
  · rintro (⟨ν, rfl, rfl⟩ | ⟨hr, rfl⟩)
    · exact h.hasStructureConstant_productCoeff hinj hp hq ν
    · exact h.hasStructureConstant_zero hp hq hr

/-- Every point has a structure constant. -/
theorem exists_hasStructureConstant (h : 𝔇.IsClusterDiagram d)
    (hinj : Function.Injective (wallExponent B)) (hp : IsMultiplierExponent d p)
    (hq : IsMultiplierExponent d q) (r : ι → ℤ) :
    ∃ c, 𝔇.HasStructureConstant d p q r c := by
  by_cases hr : ∃ ν, r = p + q + wallExponent B ν
  · obtain ⟨ν, rfl⟩ := hr
    exact ⟨_, h.hasStructureConstant_productCoeff hinj hp hq ν⟩
  · push Not at hr
    exact ⟨_, h.hasStructureConstant_zero hp hq hr⟩

/-- The structure constants do not depend on the representative of the cluster diagram. -/
theorem hasStructureConstant_iff_of_isClusterDiagram (h : 𝔇.IsClusterDiagram d)
    (h' : 𝔇'.IsClusterDiagram d) (hinj : Function.Injective (wallExponent B))
    (hp : IsMultiplierExponent d p) (hq : IsMultiplierExponent d q) :
    𝔇.HasStructureConstant d p q r c ↔ 𝔇'.HasStructureConstant d p q r c := by
  rw [hasStructureConstant_iff h hinj hp hq, hasStructureConstant_iff h' hinj hp hq]
  simp only [productCoeff_eq_of_isClusterDiagram h h']

/-- A vanishing structure constant has no pair of broken lines near its point, by positivity. -/
theorem eventually_brokenLinePairs_eq_empty (h : 𝔇.IsClusterDiagram d)
    (hinj : Function.Injective (wallExponent B)) (hp : IsMultiplierExponent d p)
    (hq : IsMultiplierExponent d q) (hc : 𝔇.HasStructureConstant d p q r 0) :
    ∀ᶠ z in 𝓝 (fun i => (r i : ℝ)), LinearIndependent ℚ z →
      𝔇.brokenLinePairs d z p q r = ∅ := by
  rcases (hasStructureConstant_iff h hinj hp hq).1 hc with ⟨ν, hν, h0⟩ | ⟨hr, -⟩
  · filter_upwards [h.eventually_brokenLinePairs hinj hp hq hν] with z hz hg
    exact (hz (IsGenericOn.of_linearIndependent hg)).2 h0.symm
  · exact Eventually.of_forall fun z _ => h.brokenLinePairs_eq_empty hp hq hr z

/-- Translations `s`, `t` of height zero on every degree carry the structure constants along:
`α(p + s, q + t, r + (s + t)) = α(p, q, r)`. -/
theorem hasStructureConstant_translate_iff (h : 𝔇.IsClusterDiagram d)
    (hinj : Function.Injective (wallExponent B)) (hp : IsMultiplierExponent d p)
    (hq : IsMultiplierExponent d q) {s t : ι → ℤ}
    (hs : IsMultiplierExponent d s) (ht : IsMultiplierExponent d t)
    (hs0 : ∀ ν : ex →₀ ℕ, wallHeight ν s = 0) (ht0 : ∀ ν : ex →₀ ℕ, wallHeight ν t = 0) :
    𝔇.HasStructureConstant d (p + s) (q + t) (r + (s + t)) c ↔
      𝔇.HasStructureConstant d p q r c := by
  have hB := h.skew
  have hF := h.isConsistentFamily_rescale hB
  have hpc : ∀ ν, (𝔇.rescale d).productCoeff (p + s) (q + t) ν =
      (𝔇.rescale d).productCoeff p q ν := fun ν => by
    rw [productCoeff_add_of_wallHeight_eq_zero hB hF hs0, productCoeff_comm hB hF p (q + t),
      productCoeff_add_of_wallHeight_eq_zero hB hF ht0, productCoeff_comm hB hF q p]
  have hiff : ∀ ν, r + (s + t) = p + s + (q + t) + wallExponent B ν ↔
      r = p + q + wallExponent B ν := fun ν => by
    rw [show p + s + (q + t) + wallExponent B ν = p + q + wallExponent B ν + (s + t) by abel,
      add_left_inj]
  rw [hasStructureConstant_iff h hinj
      ((multiplierLattice d).add_mem hp hs : IsMultiplierExponent d (p + s))
      ((multiplierLattice d).add_mem hq ht : IsMultiplierExponent d (q + t)),
    hasStructureConstant_iff h hinj hp hq]
  simp only [hpc, ne_eq, hiff]

end General

section Principal

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {B : Matrix ι ex ℤ}
  {k : Type*} [Field k] [CharZero k] {d : ι → ℕ+}
  {𝔇 𝔇' : ScatteringDiagram (principalCoefficientMatrix B d) k}

omit [DecidableEq ι] in
/-- A lift of a point of `M°` is its lift `(p, 0)` translated by a point of `N`. -/
theorem dualBasisPoint_elim_eq_add (d : ι → ℕ+) (p n : ι → ℤ) :
    dualBasisPoint (Sum.elim d d) (Sum.elim p n) =
      dualBasisPoint (Sum.elim d d) (Sum.elim p 0) +
        dualBasisPoint (Sum.elim d d) (Sum.elim 0 n) := by
  funext x
  rcases x with i | i <;> simp [dualBasisPoint]

/-- `α((p, a), (q, b), (r, n + (a + b))) = α((p, 0), (q, 0), (r, n))`. -/
theorem hasStructureConstant_lift_iff (h : 𝔇.IsClusterDiagram (Sum.elim d d))
    (p q r a b n : ι → ℤ) (c : k) :
    𝔇.HasStructureConstant (Sum.elim d d) (dualBasisPoint (Sum.elim d d) (Sum.elim p a))
        (dualBasisPoint (Sum.elim d d) (Sum.elim q b))
        (dualBasisPoint (Sum.elim d d) (Sum.elim r (n + (a + b)))) c ↔
      𝔇.HasStructureConstant (Sum.elim d d) (dualBasisPoint (Sum.elim d d) (Sum.elim p 0))
        (dualBasisPoint (Sum.elim d d) (Sum.elim q 0))
        (dualBasisPoint (Sum.elim d d) (Sum.elim r n)) c := by
  rw [dualBasisPoint_elim_eq_add d p a, dualBasisPoint_elim_eq_add d q b,
    show dualBasisPoint (Sum.elim d d) (Sum.elim r (n + (a + b))) =
      dualBasisPoint (Sum.elim d d) (Sum.elim r n) +
        (dualBasisPoint (Sum.elim d d) (Sum.elim 0 a) +
          dualBasisPoint (Sum.elim d d) (Sum.elim 0 b)) by
      funext x
      rcases x with i | i <;> simp [dualBasisPoint, mul_add]]
  exact hasStructureConstant_translate_iff h (wallExponent_principal_injective B d)
    (isMultiplierExponent_dualBasisPoint _ _) (isMultiplierExponent_dualBasisPoint _ _)
    (isMultiplierExponent_dualBasisPoint _ _) (isMultiplierExponent_dualBasisPoint _ _)
    (fun ν => wallHeight_dualBasisPoint_inr ν a) fun ν => wallHeight_dualBasisPoint_inr ν b

/-- The structure constant of `A` is the sum of finitely many non-zero structure constants of
`A_prin`: no separate condition on the pairs of broken lines is needed. -/
theorem hasAStructureConstant_iff_sum (h : 𝔇.IsClusterDiagram (Sum.elim d d))
    (p q r : ι → ℤ) (c : k) :
    𝔇.HasAStructureConstant h p q r c ↔
      ∃ β : (ι → ℤ) →₀ k,
        (∀ n : ι → ℤ, 𝔇.HasStructureConstant (Sum.elim d d)
          (dualBasisPoint (Sum.elim d d) (Sum.elim p 0))
          (dualBasisPoint (Sum.elim d d) (Sum.elim q 0))
          (dualBasisPoint (Sum.elim d d) (Sum.elim r n)) (β n)) ∧
        (β.sum fun _ b => b) = c := by
  refine ⟨fun ⟨β, hβ, _, hc⟩ => ⟨β, hβ, hc⟩, fun ⟨β, hβ, hc⟩ =>
    ⟨β, hβ, ⟨β.support, fun n hn => ?_⟩, hc⟩⟩
  exact eventually_brokenLinePairs_eq_empty h (wallExponent_principal_injective B d)
    (isMultiplierExponent_dualBasisPoint _ _) (isMultiplierExponent_dualBasisPoint _ _)
    (Finsupp.notMem_support_iff.1 hn ▸ hβ n)

/-- The structure constant of `A` is the same for every section of `M° ⊕ N → M°`: the lifts
`(p, σ p)` and `(q, σ q)` give the sum of the lifts `(p, 0)` and `(q, 0)`. -/
theorem hasAStructureConstant_iff_sum_of_section (h : 𝔇.IsClusterDiagram (Sum.elim d d))
    (σ : (ι → ℤ) → ι → ℤ) (p q r : ι → ℤ) (c : k) :
    𝔇.HasAStructureConstant h p q r c ↔
      ∃ β : (ι → ℤ) →₀ k,
        (∀ n : ι → ℤ, 𝔇.HasStructureConstant (Sum.elim d d)
          (dualBasisPoint (Sum.elim d d) (Sum.elim p (σ p)))
          (dualBasisPoint (Sum.elim d d) (Sum.elim q (σ q)))
          (dualBasisPoint (Sum.elim d d) (Sum.elim r n)) (β n)) ∧
        (β.sum fun _ b => b) = c := by
  rw [hasAStructureConstant_iff_sum h]
  set e : (ι → ℤ) ≃ (ι → ℤ) := Equiv.addRight (σ p + σ q)
  constructor
  · rintro ⟨β, hβ, hc⟩
    refine ⟨β.equivMapDomain e, fun n => ?_, by rw [Finsupp.sum_equivMapDomain]; exact hc⟩
    have hn := hβ (e.symm n)
    rw [← hasStructureConstant_lift_iff h p q r (σ p) (σ q)] at hn
    rw [Finsupp.equivMapDomain_apply]
    rwa [show e.symm n + (σ p + σ q) = n from e.apply_symm_apply n] at hn
  · rintro ⟨β, hβ, hc⟩
    refine ⟨β.equivMapDomain e.symm, fun n => ?_, by rw [Finsupp.sum_equivMapDomain]; exact hc⟩
    rw [Finsupp.equivMapDomain_apply, Equiv.symm_symm,
      ← hasStructureConstant_lift_iff h p q r (σ p) (σ q)]
    exact hβ _

/-- The structure constant of `A` does not depend on the representative of the cluster
diagram. -/
theorem hasAStructureConstant_iff_of_isClusterDiagram (h : 𝔇.IsClusterDiagram (Sum.elim d d))
    (h' : 𝔇'.IsClusterDiagram (Sum.elim d d)) (p q r : ι → ℤ) (c : k) :
    𝔇.HasAStructureConstant h p q r c ↔ 𝔇'.HasAStructureConstant h' p q r c := by
  simp only [hasAStructureConstant_iff_sum,
    hasStructureConstant_iff_of_isClusterDiagram h h' (wallExponent_principal_injective B d)
      (isMultiplierExponent_dualBasisPoint _ _) (isMultiplierExponent_dualBasisPoint _ _)]

/-- The set `Θ` of `A_prin` is stable under the translations by `N`. -/
theorem mem_thetaIndexSet_translate_iff (h : 𝔇.IsClusterDiagram (Sum.elim d d))
    (g n : ι → ℤ) :
    dualBasisPoint (Sum.elim d d) (Sum.elim g n) ∈ 𝔇.thetaIndexSet h ↔
      dualBasisPoint (Sum.elim d d) (Sum.elim g 0) ∈ 𝔇.thetaIndexSet h := by
  simp only [thetaIndexSet, chamberThetaExponents, finiteThetaExponents, Set.mem_ofPred_eq,
    isMultiplierExponent_dualBasisPoint, true_and]
  refine forall₃_congr fun Q _ hli => ?_
  have hg := IsGenericOn.of_linearIndependent hli
  rw [h.finite_iff_finite_support_lineSum (wallExponent_principal_injective B d) hg
      (isMultiplierExponent_dualBasisPoint _ _),
    h.finite_iff_finite_support_lineSum (wallExponent_principal_injective B d) hg
      (isMultiplierExponent_dualBasisPoint _ _)]
  suffices heq : (𝔇.rescale (Sum.elim d d)).lineSeries 1
      (dualBasisPoint (Sum.elim d d) (Sum.elim g n)) Q =
      (𝔇.rescale (Sum.elim d d)).lineSeries 1
        (dualBasisPoint (Sum.elim d d) (Sum.elim g 0)) Q by
    rw [show (𝔇.rescale (Sum.elim d d)).lineSum 1
        (dualBasisPoint (Sum.elim d d) (Sum.elim g n)) Q =
      (𝔇.rescale (Sum.elim d d)).lineSum 1
        (dualBasisPoint (Sum.elim d d) (Sum.elim g 0)) Q from
      funext fun ν => congrArg (MvPowerSeries.coeff ν) heq]
  rw [dualBasisPoint_elim_eq_add d g n]
  exact lineSeries_add_of_wallHeight_eq_zero h.skew (h.isConsistentFamily_rescale h.skew)
    (fun ν => wallHeight_dualBasisPoint_inr ν n) _ hg

end Principal

end FurtherTheory.MiddleProduct
