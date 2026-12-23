/-
Multiplicities and boundaries of the 2-chains of a Heegaard diagram.
-/
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Published3.HeegaardDiagram.TwoChain

/-!
# Two-chains of a Heegaard diagram

A 2-chain is the same thing as the function of its multiplicities, which is constant on the regions
and zero on the curves.  The coefficient at a crossing of the boundary of the `α`-part of its
boundary can be read in every positive crossing chart.

## Main results

* `Published3.HeegaardDiagram.TwoChain.multiplicity_of_mem`: the multiplicity in a region.
* `Published3.HeegaardDiagram.TwoChain.ext_multiplicity`: the multiplicities determine a 2-chain.
* `Published3.HeegaardDiagram.TwoChain.alphaBoundary_eq`: the boundary in a positive chart.
* `Published3.HeegaardDiagram.TwoChain.isPeriodicDomain_iff_alphaBoundary`: the periodic domains by
  their boundaries.
* `Published3.HeegaardDiagram.add_mem_domains`, `Published3.HeegaardDiagram.neg_mem_domains`: sums
  and opposites of domains.
-/

open Set FloerAnalysis FloerAnalysis.CornerChart
open scoped Manifold

noncomputable section

namespace Published3.HeegaardDiagram

variable {S : Type*} [TopologicalSpace S] {d k : ℕ} {a b : Fin d → Set S}

/-- A crossing is an intersection point. -/
theorem mem_intersectionPoints_of_isCrossing {p : S} (h : IsCrossing a b p) :
    p ∈ intersectionPoints a b := by
  obtain ⟨c, hc⟩ := h
  have h0 := hc.2.2 0 (by simp)
  rw [hc.2.1] at h0
  exact ⟨h0.1.2 rfl, h0.2.2 rfl⟩

namespace TwoChain

variable (φ ψ : TwoChain a b)

/-- The multiplicity at a point of a region is the coefficient of the region. -/
theorem multiplicity_of_mem (R : Region a b) {p : S} (hp : p ∈ R.1) : φ.multiplicity p = φ R := by
  obtain ⟨_, q, hq, rfl⟩ := R
  have hp' : p ∈ offCurves a b := connectedComponentIn_subset _ _ hp
  rw [multiplicity, dif_pos hp']
  exact congrArg φ (Subtype.ext (connectedComponentIn_eq hp).symm)

/-- The multiplicity at a point of the curves is zero. -/
theorem multiplicity_of_notMem {p : S} (hp : p ∉ offCurves a b) : φ.multiplicity p = 0 :=
  dif_neg hp

/-- The multiplicity is the same at all points of a region. -/
theorem multiplicity_eq_of_mem_component {p q : S} (hp : p ∈ offCurves a b)
    (hq : q ∈ connectedComponentIn (offCurves a b) p) : φ.multiplicity q = φ.multiplicity p :=
  (φ.multiplicity_of_mem ⟨_, mem_image_of_mem _ hp⟩ hq).trans
    (φ.multiplicity_of_mem ⟨_, mem_image_of_mem _ hp⟩ (mem_connectedComponentIn hp)).symm

variable {φ ψ} in
/-- Two 2-chains with the same multiplicities are equal. -/
theorem ext_multiplicity (h : ∀ p ∈ offCurves a b, φ.multiplicity p = ψ.multiplicity p) :
    φ = ψ := by
  ext R
  obtain ⟨_, q, hq, rfl⟩ := R
  have hm := mem_connectedComponentIn hq
  rw [← φ.multiplicity_of_mem _ hm, ← ψ.multiplicity_of_mem _ hm, h q hq]

/-- The multiplicity at a point is additive. -/
theorem multiplicity_add (p : S) :
    (φ + ψ : TwoChain a b).multiplicity p = φ.multiplicity p + ψ.multiplicity p := by
  by_cases hp : p ∈ offCurves a b
  · simp only [multiplicity, dif_pos hp, Finsupp.add_apply]
  · simp only [multiplicity, dif_neg hp, add_zero]

/-- The multiplicity of the opposite 2-chain. -/
theorem multiplicity_neg (p : S) : (-φ : TwoChain a b).multiplicity p = -φ.multiplicity p := by
  by_cases hp : p ∈ offCurves a b
  · simp only [multiplicity, dif_pos hp, Finsupp.neg_apply]
  · simp only [multiplicity, dif_neg hp, neg_zero]

/-- A region with coefficient `n` has the multiplicity `n` in the region and zero elsewhere. -/
theorem multiplicity_single (R : Region a b) (n : ℤ) (p : S) :
    multiplicity (Finsupp.single R n) p = (R.1).indicator (fun _ => n) p := by
  classical
  by_cases hp : p ∈ offCurves a b
  · rw [multiplicity, dif_pos hp, Finsupp.single_apply, indicator_apply]
    refine if_congr ⟨?_, fun h => ?_⟩ rfl rfl
    · rintro rfl
      exact mem_connectedComponentIn hp
    · obtain ⟨_, q, hq, rfl⟩ := R
      exact Subtype.ext (connectedComponentIn_eq h)
  · rw [multiplicity_of_notMem _ hp, indicator_of_notMem]
    rintro h
    obtain ⟨_, q, hq, rfl⟩ := R
    exact hp (connectedComponentIn_subset _ _ h)

/-- The multiplicities of a 2-chain are constant on the regions. -/
theorem multiplicity_const : ∀ x ∉ curveUnion a ∪ curveUnion b,
    ∀ y ∈ connectedComponentIn (curveUnion a ∪ curveUnion b)ᶜ x,
      φ.multiplicity y = φ.multiplicity x :=
  fun _ hx _ hy => φ.multiplicity_eq_of_mem_component hx hy

/-- When there are finitely many regions, every function that is constant on them is off the curves
the function of the multiplicities of a 2-chain. -/
theorem exists_multiplicity_eq [Finite (Region a b)] {f : S → ℤ}
    (hf : ∀ p ∈ offCurves a b, ∀ q ∈ connectedComponentIn (offCurves a b) p, f q = f p) :
    ∃ φ : TwoChain a b, ∀ p ∈ offCurves a b, φ.multiplicity p = f p := by
  refine ⟨Finsupp.equivFunOnFinite.symm fun R => regionValue f R.1, fun p hp => ?_⟩
  have hne : (connectedComponentIn (offCurves a b) p).Nonempty := ⟨p, mem_connectedComponentIn hp⟩
  rw [multiplicity, dif_pos hp, Finsupp.equivFunOnFinite_symm_apply_apply, regionValue,
    dif_pos hne]
  exact hf p hp _ hne.some_mem

end TwoChain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H S] [IsManifold I 1 S] {o : Manifold.Orientation I S}

namespace TwoChain

variable (φ ψ : TwoChain a b) {p : S} {c : OpenPartialHomeomorph (univ : Set S) ℂ}

/-- The coefficient at a crossing of the boundary of the `α`-part of the boundary, read in any
positive crossing chart. -/
theorem alphaBoundary_eq (hc : Manifold3.IsCrossingChart univ (curveUnion a) (curveUnion b) p c)
    (ho : IsPositiveChart o c) :
    φ.alphaBoundary o p = -alternatingSum φ.multiplicity c := by
  have h : ∃ c, Manifold3.IsCrossingChart univ (curveUnion a) (curveUnion b) p c ∧
      IsPositiveChart o c := ⟨c, hc, ho⟩
  rw [alphaBoundary, dif_pos h, ← IsPositiveChart.alternatingSum_eq φ.multiplicity_const
    h.choose_spec.1 hc h.choose_spec.2 ho, alternatingSum]
  ring

/-- At a point without a crossing chart the coefficient is zero. -/
theorem alphaBoundary_of_not_isCrossing (h : ¬ IsCrossing a b p) : φ.alphaBoundary o p = 0 :=
  dif_neg fun ⟨c, hc, _⟩ => h ⟨c, hc⟩

/-- When every intersection point has a positive crossing chart, the periodic domains are the
2-chains without multiplicity at the basepoints with `∂(∂(φ)|_α) = 0`. -/
theorem isPeriodicDomain_iff_alphaBoundary
    (h : ∀ p ∈ intersectionPoints a b, ∃ c,
      Manifold3.IsCrossingChart univ (curveUnion a) (curveUnion b) p c ∧ IsPositiveChart o c)
    {w : Fin k → S} :
    φ.IsPeriodicDomain w ↔ (∀ p, φ.alphaBoundary o p = 0) ∧ ∀ i, φ.multiplicity (w i) = 0 := by
  have h5 : ∀ g : ZMod 4 → ℤ, ∑ j : ZMod 4, (-1) ^ j.val * g j = g 0 - g 1 + g 2 - g 3 :=
    fun g => (Fin.sum_univ_four _).trans (by
      show (-1) ^ 0 * g 0 + (-1) ^ 1 * g 1 + (-1) ^ 2 * g 2 + (-1) ^ 3 * g 3 = _
      ring)
  constructor
  · refine fun hφ => ⟨fun p => ?_, fun i => hφ.2.1 _ (mem_range_self i)⟩
    by_cases hp : p ∈ intersectionPoints a b
    · obtain ⟨c, hc, hco⟩ := h p hp
      rw [φ.alphaBoundary_eq hc hco, alternatingSum,
        ← h5 fun j => φ.multiplicity (quadrantPoint c j), hφ.2.2 p hp c hc (quadrantPoint c)
          fun j => ⟨_, middle_mem_sector j, rfl⟩, neg_zero]
    · exact φ.alphaBoundary_of_not_isCrossing fun h => hp (mem_intersectionPoints_of_isCrossing h)
  · rintro ⟨hφ, hw⟩
    refine ⟨fun p hp q hq => φ.multiplicity_const p hp.2 q (by rwa [compl_eq_univ_sdiff]),
      forall_mem_range.2 hw, fun p hp c hc q hq => ?_⟩
    obtain ⟨c', hc', hco⟩ := h p hp
    have h0 : alternatingSum φ.multiplicity c' = 0 := by
      rw [← neg_eq_zero, ← φ.alphaBoundary_eq hc' hco, hφ]
    have h4 : alternatingSum φ.multiplicity c = 0 := by
      rcases alternatingSum_eq_or_neg φ.multiplicity_const hc hc' with h1 | h1 <;> simp [h1, h0]
    have hq' : ∀ j, φ.multiplicity (q j) = φ.multiplicity (quadrantPoint c j) := fun j => by
      obtain ⟨z, hz, hzq⟩ := hq j
      exact hzq ▸ apply_eq_quadrantPoint φ.multiplicity_const hc hz
    simp only [hq']
    exact (h5 _).trans h4

/-- The boundary is additive. -/
theorem alphaBoundary_add :
    (φ + ψ : TwoChain a b).alphaBoundary o p = φ.alphaBoundary o p + ψ.alphaBoundary o p := by
  by_cases h : ∃ c, Manifold3.IsCrossingChart univ (curveUnion a) (curveUnion b) p c ∧
      IsPositiveChart o c
  · simp only [alphaBoundary, dif_pos h, multiplicity_add]
    ring
  · simp only [alphaBoundary, dif_neg h, add_zero]

/-- The boundary of the opposite 2-chain. -/
theorem alphaBoundary_neg : (-φ : TwoChain a b).alphaBoundary o p = -φ.alphaBoundary o p := by
  by_cases h : ∃ c, Manifold3.IsCrossingChart univ (curveUnion a) (curveUnion b) p c ∧
      IsPositiveChart o c
  · simp only [alphaBoundary, dif_pos h, multiplicity_neg]
    ring
  · simp only [alphaBoundary, dif_neg h, neg_zero]

end TwoChain

variable {w : Fin k → S} {x y z : SymmetricProductSpace S d} {φ ψ : TwoChain a b}

/-- A domain from `x` to `y` and one from `y` to `z` add to a domain from `x` to `z`. -/
theorem add_mem_domains (hφ : φ ∈ domains o a b w x y) (hψ : ψ ∈ domains o a b w y z) :
    φ + ψ ∈ domains o a b w x z := by
  refine ⟨fun p => ?_, fun i => ?_⟩
  · rw [φ.alphaBoundary_add, hφ.1, hψ.1]
    ring
  · rw [φ.multiplicity_add, hφ.2, hψ.2, add_zero]

/-- The opposite of a domain from `x` to `y` is a domain from `y` to `x`. -/
theorem neg_mem_domains (hφ : φ ∈ domains o a b w x y) : -φ ∈ domains o a b w y x := by
  refine ⟨fun p => ?_, fun i => ?_⟩
  · rw [φ.alphaBoundary_neg, hφ.1, neg_sub]
  · rw [φ.multiplicity_neg, hφ.2, neg_zero]

end Published3.HeegaardDiagram
