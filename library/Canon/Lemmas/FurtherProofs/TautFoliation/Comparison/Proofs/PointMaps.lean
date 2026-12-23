/-
Composites of the operators of the basepoints.
-/
import Canon.Lemmas.FloerAnalysis.EN.Domain
import Canon.Lemmas.FloerAnalysis.LINK.HatEntries
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.TriangleEndsInputs
import Canon.Lemmas.FurtherProofs.TautFoliation.Comparison.Domains
import Canon.Lemmas.FurtherProofs.TautFoliation.Comparison.Followed
import Canon.Lemmas.FurtherProofs.TautFoliation.SeveralPoints.CoefficientMaps

/-!
# Composites of the operators of the basepoints

The operator of a basepoint counts the discs that pass once over it and over no other basepoint.
An entry of a composite of such operators that is not zero comes from a domain without negative
coefficient, which has at every basepoint the number of its operators in the composite.  So a
composite is easy to compute along a chain of generators whose steps are the regions of the
basepoints.

## Main definitions

* `FurtherProofs.TautFoliation.pointMap`: the operator of a basepoint.

## Main results

* `FurtherProofs.TautFoliation.exists_hasDomain_of_prod_ne_zero`: the entries of a composite.
* `FurtherProofs.TautFoliation.prod_pointMap_apply`: the composite along a chain.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Link Finsupp
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.TautFoliation

variable (D : PointedDiagram) (J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
  TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x)

/-- The operator of a basepoint on the hat complex: it counts the discs that pass once over this
basepoint and over no other one. -/
def pointMap (i : Fin D.k) : (D.Generator →₀ ZMod 2) →ₗ[ZMod 2] (D.Generator →₀ ZMod 2) :=
  coefficientMap (minusDifferential (range ∘ D.lower) (range ∘ D.upper) D.w J) (single i 1)

variable {D J} {A : AnalyticData D} (hJ : A.IsPath J) {gr : D.Generator → ℤ}
  (hgr : IsMaslovRule D gr)
include hJ hgr

/-- An entry of an operator comes from a domain without negative coefficient. -/
theorem exists_hasDomain_of_pointMap_ne_zero {i : Fin D.k} {y v : D.Generator}
    (h : pointMap D J i (single y 1) v ≠ 0) :
    ∃ f, HasDomain D y v f ∧ (∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f p) ∧
      ∀ m, f (D.w m) = (single i 1 : Fin D.k →₀ ℕ) m := by
  have : Finite ↥(torus (range ∘ D.lower) ∩ torus (range ∘ D.upper)) := D.finite_generator
  obtain ⟨φ, -, ⟨-, hw⟩, O, u, hu, -⟩ := HatDifferential.exists_class_of_diskCount_ne_zero
    ((coeff_minusDifferential_apply (J := J) hgr y v (single i 1)).symm.trans_ne
      ((coefficientMap_single_apply _ y v).symm.trans_ne h))
  obtain ⟨F, ⟨-, -, hV, -, hBV, -⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨f, hf, hpos⟩ := exists_nonneg_isDomain (fun i => (D.isClosed_circles i).1)
    (fun i => (D.isClosed_circles i).2) A.meetsEveryRegion hV hBV hJ.2.1 hu
  exact ⟨f, ⟨φ, hf⟩, hpos, fun m => ((hf _ (D.w_notMem m) _).1 ((hw m _).2 rfl)).symm⟩

/-- An entry of a composite comes from a domain without negative coefficient. -/
theorem exists_hasDomain_of_prod_ne_zero (l : List (Fin D.k)) {y v : D.Generator}
    (h : (l.map (pointMap D J)).prod (single y 1) v ≠ 0) :
    ∃ f, HasDomain D y v f ∧ (∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f p) ∧
      ∀ m, f (D.w m) = l.count m := by
  classical
  induction l generalizing v with
  | nil =>
    obtain rfl : y = v := by
      by_contra hne
      exact h (by simp [hne])
    exact ⟨0, .refl y, fun _ _ => le_rfl, fun m => rfl⟩
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ← mem_support_iff] at h
    obtain ⟨v', hv', h'⟩ := exists_mem_support _ h
    obtain ⟨f, hf, hpos, hw⟩ := ih (mem_support_iff.1 hv')
    obtain ⟨f', hf', hpos', hw'⟩ :=
      exists_hasDomain_of_pointMap_ne_zero hJ hgr (mem_support_iff.1 h')
    refine ⟨f + f', hf.trans hf', fun p hp => add_nonneg (hpos p hp) (hpos' p hp), fun m => ?_⟩
    rw [Pi.add_apply, hw, hw', List.count_cons, single_apply]
    push_cast
    simp

section Chain

variable {g : Finset (Fin D.k) → D.Generator}
  (hg : ∀ A i, i ∉ A → HasDomain D (g A) (g (insert i A)) ((baseRegion D i).indicator 1))
include hg

omit hJ hgr in
/-- The domains along a chain. -/
theorem hasDomain_chain (A B : Finset (Fin D.k)) (h : Disjoint A B) :
    HasDomain D (g A) (g (A ∪ B)) (∑ i ∈ B, (baseRegion D i).indicator 1) := by
  classical
  induction B using Finset.induction_on with
  | empty => simpa using HasDomain.refl (g A)
  | insert i B hi ih =>
    obtain ⟨h1, h2⟩ := Finset.disjoint_insert_right.1 h
    rw [Finset.sum_insert hi, add_comm, Finset.union_insert]
    exact (ih h2).trans (hg _ i (by simp [h1, hi]))

/-- **The composite along a chain.** -/
theorem prod_pointMap_apply (hadm : D.IsAdmissible)
    (hcount : ∀ A i, i ∉ A → pointMap D J i (single (g A) 1) (g (insert i A)) = 1)
    {l : List (Fin D.k)} (hl : l.Nodup) {v : D.Generator} {f : D.Surface → ℤ}
    (hf : HasDomain D v (g Finset.univ) f)
    (hpos : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f p)
    (hw : ∀ m, f (D.w m) = if m ∈ l then 0 else 1) :
    (l.map (pointMap D J)).prod (single (g ∅) 1) v =
      open Classical in if v = g l.toFinset then 1 else 0 := by
  classical
  induction l generalizing v f with
  | nil =>
    rw [List.map_nil, List.prod_nil, Module.End.one_apply, List.toFinset_nil, single_apply]
    exact if_congr eq_comm rfl rfl
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.1 hl
    have hstart : ∀ m, (∑ j ∈ l.toFinsetᶜ, (baseRegion D j).indicator 1 : D.Surface → ℤ) (D.w m) =
        if m ∈ l then 0 else 1 := fun m => by
      rw [sum_indicator_baseRegion _ (w_mem_baseRegion m)]
      simp [ite_not]
    have hl' : HasDomain D (g l.toFinset) (g Finset.univ)
        (∑ j ∈ l.toFinsetᶜ, (baseRegion D j).indicator 1) :=
      Finset.union_compl l.toFinset ▸ hasDomain_chain hg _ _ disjoint_compl_right
    -- only one term contributes
    have key : ∀ y, (l.map (pointMap D J)).prod (single (g ∅) 1) y ≠ 0 →
        pointMap D J i (single y 1) v ≠ 0 → y = g l.toFinset ∧ v = g (insert i l.toFinset) := by
      intro y hy h
      obtain ⟨f', hf', hpos', hw'⟩ := exists_hasDomain_of_pointMap_ne_zero hJ hgr h
      have hsum : ∀ m, (f' + f) (D.w m) = if m ∈ l then 0 else 1 := fun m => by
        rw [Pi.add_apply, hw, hw']
        by_cases hm : m = i
        · subst hm
          simp [hi]
        · simp [hm]
      have hpos2 : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ (f' + f) p :=
        fun p hp => add_nonneg (hpos' p hp) (hpos p hp)
      have hy' := ih hl (hf'.trans hf) hpos2 hsum
      obtain rfl : y = g l.toFinset := by
        by_contra hne
        exact hy (hy'.trans (if_neg hne))
      refine ⟨rfl, hf'.eq_of_eqOn (hg _ i (by simpa using hi)) fun p hp => ?_⟩
      have h1 := (hf'.trans hf).eqOn_of_nonneg hadm hl' hpos2 (fun p hp h => by simp [h])
        (fun m => (hsum m).trans (hstart m).symm) hp
      by_cases hp' : ∀ j, p ∉ baseRegion D j
      · have h2 := hpos p hp
        have h3 := hpos' p hp
        simp only [Pi.add_apply, Finset.sum_apply, Set.indicator_of_notMem (hp' _),
          Finset.sum_const_zero] at h1 ⊢
        omega
      · obtain ⟨j, hj⟩ := not_forall_not.1 hp'
        have h2 := sum_indicator_baseRegion {i} hj
        rw [Finset.sum_singleton] at h2
        rw [hf'.apply_eq hj, hw', h2]
        simp [single_apply, eq_comm]
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, apply_apply_eq_sum,
      List.toFinset_cons]
    split_ifs with hv
    · subst hv
      have h1 := ih hl hl' (fun p hp => by
        rw [Finset.sum_apply]
        exact Finset.sum_nonneg fun j _ => indicator_nonneg (fun _ _ => zero_le_one) p) hstart
      rw [if_pos rfl] at h1
      rw [Finset.sum_eq_single (g l.toFinset), h1, hcount _ i (by simpa using hi), one_mul]
      · intro y hy hne
        by_contra h
        exact hne (key y (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)).1
      · intro h
        exact absurd h (by simp [h1])
    · refine Finset.sum_eq_zero fun y hy => ?_
      by_contra h
      exact hv (key y (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)).2

end Chain

end FurtherProofs.TautFoliation

end
