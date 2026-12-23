/-
The intersection polynomial of chains in general position is their equivariant index.
-/
import Canon.Lemmas.Bordism.FundamentalCycleCollar
import Canon.Lemmas.Knot.Blanchfield.CrossingCount
import Canon.Lemmas.Knot.Blanchfield.EquivariantIndex

/-!
# Counting the meetings with the translates

For chains in general position every translate of the 2-chain has an intersection number with
the 1-chain, and the polynomial that counts the signs of the meetings is the equivariant
intersection number.

## Main results

* `Knot.intersectionPolynomial_eq_equivariantIndex`: the comparison.
-/

open CategoryTheory Simplicial Opposite Set Metric AlgebraicTopology LaurentPolynomial
open scoped Manifold

noncomputable section

namespace Knot

variable {E : Type} [TopologicalSpace E] {t : E ≃ₜ E}
  {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {p : E → K.complement}
  (hp : IsInfiniteCyclicCovering p t)

/-- A translate of a simplex in coordinates. -/
theorem simplexInCoordinates_singularSimplexMap {p : E → EuclideanSpace ℝ (Fin 4)}
    {f : C(E, E)} (hf : ∀ e, p (f e) = p e) {m : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of E)) _⦋m⦌) :
    simplexInCoordinates p (singularSimplexMap m f σ) = simplexInCoordinates p σ := by
  funext x
  by_cases h : Fin.cons (1 - ∑ i, x i) x ∈ stdSimplex ℝ (Fin (m + 1))
  · simp only [simplexInCoordinates, dif_pos h]
    exact hf _
  · simp only [simplexInCoordinates, dif_neg h]

/-- The frame of a meeting with a translate is that of the simplex. -/
theorem crossingDet_singularSimplexMap {p : E → EuclideanSpace ℝ (Fin 4)}
    {f : C(E, E)} (hf : ∀ e, p (f e) = p e) (σ : (TopCat.toSSet.obj (TopCat.of E)) _⦋1⦌)
    (τ : (TopCat.toSSet.obj (TopCat.of E)) _⦋2⦌) (x : stdSimplex ℝ (Fin 2))
    (y : stdSimplex ℝ (Fin 3)) :
    crossingDet p σ (singularSimplexMap 2 f τ) x y = crossingDet p σ τ x y := by
  rw [crossingDet, crossingDet, simplexInCoordinates_singularSimplexMap hf τ]

/-- Finite sums of 1-chains. -/
theorem equivariantIndex_sum_left {ι : Type*} (s : Finset ι) (f : ι → singularChain E 1)
    {c : singularChain E 2} (h : ∀ i ∈ s, IsAdmissible t (f i) c) :
    IsAdmissible t (∑ i ∈ s, f i) c ∧
      equivariantIndex hp (∑ i ∈ s, f i) c = ∑ i ∈ s, equivariantIndex hp (f i) c := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨⟨?_, Avoids.zero_left⟩, ?_⟩
    · rw [Finset.sum_empty, map_zero]
      exact Avoids.zero_left
    · simpa using equivariantIndex_zero_left hp
  | insert i s hi ih =>
    obtain ⟨h₁, h₂⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have hi' := h i (Finset.mem_insert_self i s)
    simp only [Finset.sum_insert hi]
    exact ⟨hi'.add_left h₁, by rw [equivariantIndex_add_left hp hi' h₁, h₂]⟩

/-- Finite sums of 2-chains. -/
theorem equivariantIndex_sum_right {ι : Type*} (s : Finset ι) {α : singularChain E 1}
    (f : ι → singularChain E 2) (h : ∀ i ∈ s, IsAdmissible t α (f i)) :
    IsAdmissible t α (∑ i ∈ s, f i) ∧
      equivariantIndex hp α (∑ i ∈ s, f i) = ∑ i ∈ s, equivariantIndex hp α (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨⟨Avoids.zero_left.symm, ?_⟩, ?_⟩
    · rw [Finset.sum_empty, map_zero]
      exact Avoids.zero_left.symm
    · simpa using equivariantIndex_eq_zero_of_avoids hp (c := 0) (α := α) Avoids.zero_left.symm
  | insert i s hi ih =>
    obtain ⟨h₁, h₂⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have hi' := h i (Finset.mem_insert_self i s)
    simp only [Finset.sum_insert hi]
    exact ⟨hi'.add_right h₁, by rw [equivariantIndex_add_right hp hi' h₁, h₂]⟩

/-- Simplices that only meet translates in their interiors have intersection numbers. -/
theorem isAdmissible_single {σ : (TopCat.toSSet.obj (TopCat.of E)) _⦋1⦌}
    {τ : (TopCat.toSSet.obj (TopCat.of E)) _⦋2⦌}
    (hint : ∀ z ∈ translateMeetings t σ τ, (∀ i, 0 < z.2.1.1 i) ∧ ∀ i, 0 < z.2.2.1 i) :
    IsAdmissible t (Finsupp.single σ 1) (Finsupp.single τ 1) := by
  have hσ := ChainsDisjoint.mem_biUnion (Finsupp.single σ (1 : ℤ))
  refine ⟨fun k => ChainsDisjoint.of_mem (singularChainBoundary_single_mem σ 1)
    (singularChainPush_mem_singularChainsIn 2 ((t ^ k : E ≃ₜ E) : C(E, E))
      (fun x hx => mem_image_of_mem _ hx) (ChainsDisjoint.mem_biUnion (Finsupp.single τ (1 : ℤ))))
    (disjoint_left.2 ?_),
    fun k => ChainsDisjoint.of_mem hσ
      (singularChainPush_mem_singularChainsIn 1 ((t ^ k : E ≃ₜ E) : C(E, E))
        (fun x hx => mem_image_of_mem _ hx) (singularChainBoundary_single_mem τ 1))
      (disjoint_left.2 ?_)⟩
  · rintro _ ⟨r, ⟨i, hi⟩, rfl⟩ ⟨e, he, hek⟩
    simp only [mem_iUnion, Finsupp.mem_support_iff, ne_eq, mem_range] at he
    obtain ⟨τ', hτ', y, rfl⟩ := he
    obtain rfl : τ' = τ := Finset.mem_singleton.1
      (Finsupp.support_single_subset (Finsupp.mem_support_iff.2 hτ'))
    exact ((hint (k, r, y) hek.symm).1 i).ne' hi
  · rintro e he ⟨_, ⟨r, ⟨i, hi⟩, rfl⟩, hek⟩
    simp only [mem_iUnion, Finsupp.mem_support_iff, ne_eq, mem_range] at he
    obtain ⟨σ', hσ', x, rfl⟩ := he
    obtain rfl : σ' = σ := Finset.mem_singleton.1
      (Finsupp.support_single_subset (Finsupp.mem_support_iff.2 hσ'))
    exact ((hint (k, x, r) hek.symm).2 i).ne' hi

/-- **Two simplices.**  Their equivariant intersection number counts the signs of the meetings. -/
theorem equivariantIndex_single {σ : (TopCat.toSSet.obj (TopCat.of E)) _⦋1⦌}
    {τ : (TopCat.toSSet.obj (TopCat.of E)) _⦋2⦌}
    (hσ : Manifold.IsSmoothOnSimplex 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)) 1
      fun x => (((p (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋1⦌) σ x) : K.complement) :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)))
    (hτ : Manifold.IsSmoothOnSimplex 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)) 2
      fun y => (((p (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋2⦌) τ y) : K.complement) :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)))
    (h : (translateMeetings t σ τ).Finite ∧ ∀ z ∈ translateMeetings t σ τ,
      (∀ i, 0 < z.2.1.1 i) ∧ (∀ i, 0 < z.2.2.1 i) ∧
        crossingDet (fun e => ((p e : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
          EuclideanSpace ℝ (Fin 4))) σ τ z.2.1 z.2.2 ≠ 0) :
    equivariantIndex hp (Finsupp.single σ 1) (Finsupp.single τ 1) =
      ∑ z ∈ h.1.toFinset, C ((SignType.sign (crossingDet (fun e =>
        ((p e : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)))
          σ τ z.2.1 z.2.2) : ℤ)) * T z.1 := by
  classical
  set P : E → EuclideanSpace ℝ (Fin 4) := fun e =>
    ((p e : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))
  have := hp.1.t2Space
  refine LaurentPolynomial.ext fun k => ?_
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
    ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ← Finset.sum_filter]
  have hPk : ∀ e, P (((t ^ k : E ≃ₜ E) : C(E, E)) e) = P e := fun e =>
    congrArg (fun x : K.complement => ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4))) (apply_zpow_eq hp k e)
  rw [coeff_equivariantIndex, translateIndex, translate, singularChainPush_single,
    crossingIndex_single_eq_sum_sign (sphereProjection hp) _ σ _
      ((h.1.toFinset.filter fun z => z.1 = k).image Prod.snd) ?_ ?_ ?_ ?_ ?_]
  · rw [Finset.sum_image]
    · exact Finset.sum_congr rfl fun z _ => by rw [← crossingDet_singularSimplexMap hPk]; rfl
    · intro z hz z' hz' he
      exact Prod.ext ((Finset.mem_filter.1 hz).2.trans (Finset.mem_filter.1 hz').2.symm) he
  · intro z
    simp only [Finset.mem_image, Finset.mem_filter, Finite.mem_toFinset]
    constructor
    · exact fun hz => ⟨(k, z), ⟨hz, rfl⟩, rfl⟩
    · rintro ⟨⟨j, w⟩, ⟨hw, rfl : j = k⟩, rfl : w = z⟩
      exact hw
  all_goals intro z hz
  all_goals simp only [Finset.mem_image, Finset.mem_filter, Finite.mem_toFinset] at hz
  all_goals obtain ⟨⟨j, w⟩, ⟨hw, rfl : j = k⟩, rfl : w = z⟩ := hz
  · exact ⟨(h.2 _ hw).1, (h.2 _ hw).2.1⟩
  · exact differentiableAt_simplexInCoordinates P σ hσ (h.2 _ hw).1
  · show DifferentiableAt ℝ (simplexInCoordinates P _) _
    rw [simplexInCoordinates_singularSimplexMap hPk]
    exact differentiableAt_simplexInCoordinates P τ hτ (h.2 _ hw).2.1
  · show crossingDet P σ _ _ _ ≠ 0
    rw [crossingDet_singularSimplexMap hPk]
    exact (h.2 _ hw).2.2

/-- **Counting the meetings with the translates.**  For chains in general position the
intersection polynomial is the equivariant intersection number, which is defined. -/
theorem intersectionPolynomial_eq_equivariantIndex (α : singularChain E 1) (c : singularChain E 2)
    (h : InGeneralPosition (fun e => ((p e : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4))) t α c) :
    IsAdmissible t α c ∧
      intersectionPolynomial (fun e => ((p e : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4))) t α c = equivariantIndex hp α c := by
  obtain ⟨hα, hc, hm⟩ := h
  have hpair : ∀ σ ∈ α.support, ∀ τ ∈ c.support,
      IsAdmissible t (Finsupp.single σ (1 : ℤ)) (Finsupp.single τ (1 : ℤ)) := fun σ hσ τ hτ =>
    isAdmissible_single fun z hz =>
      ⟨((hm σ hσ τ hτ).2 z hz).1, ((hm σ hσ τ hτ).2 z hz).2.1⟩
  have hinner : ∀ σ ∈ α.support, IsAdmissible t (Finsupp.single σ (1 : ℤ)) c ∧
      equivariantIndex hp (Finsupp.single σ 1) c = ∑ τ ∈ c.support,
        C (c τ) * equivariantIndex hp (Finsupp.single σ 1) (Finsupp.single τ 1) := by
    intro σ hσ
    obtain ⟨h₁, h₂⟩ := equivariantIndex_sum_right hp c.support
      (fun τ => c τ • Finsupp.single τ (1 : ℤ))
      fun τ hτ => (hpair σ hσ τ hτ).zsmul_right (c τ)
    rw [show (∑ τ ∈ c.support, c τ • Finsupp.single τ (1 : ℤ)) = c by
      simpa [Finsupp.sum] using c.sum_single] at h₁ h₂
    exact ⟨h₁, h₂.trans (Finset.sum_congr rfl fun τ hτ =>
      equivariantIndex_zsmul_right hp (hpair σ hσ τ hτ) _)⟩
  obtain ⟨h₁, h₂⟩ := equivariantIndex_sum_left hp α.support
    (fun σ => α σ • Finsupp.single σ (1 : ℤ)) (c := c)
    fun σ hσ => (hinner σ hσ).1.zsmul_left (α σ)
  rw [show (∑ σ ∈ α.support, α σ • Finsupp.single σ (1 : ℤ)) = α by
    simpa [Finsupp.sum] using α.sum_single] at h₁ h₂
  refine ⟨h₁, ?_⟩
  rw [h₂]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  rw [equivariantIndex_zsmul_left hp (hinner σ hσ).1, (hinner σ hσ).2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ hτ => ?_
  dsimp only
  rw [finsum_mem_eq_finite_toFinset_sum _ (hm σ hσ τ hτ).1,
    equivariantIndex_single hp (hα σ hσ) (hc τ hτ) (hm σ hσ τ hτ), Finset.mul_sum,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => by simp only [map_mul]; ring

end Knot
