/-
Products of relative classes of the four-manifold of a Heegaard triple.
-/
import Canon.Lemmas.HeegaardFloer.TripleManifold.Proofs.ChernRelation
import Canon.Lemmas.HeegaardFloer.TripleManifold.Proofs.DomainClass

/-!
# Products of relative classes of the four-manifold of a Heegaard triple

A rational class of degree two of the four-manifold of a pointed triple, relative to the boundary,
has a pair `A`, `B` of combinations of the circles of the first two families whose difference is one
of the circles of the third family.  The values of the class on the two-cycles are intersection
numbers with `B`, and the product of two classes is an intersection number of their pairs.

## Main definitions

* `FloerAnalysis.TripleManifold.IsRelationPair hT A B`: the pairs.
* `FloerAnalysis.TripleManifold.HasRelation Q h hT φ A B`: the pair of a relative class.

## Main results

* `FloerAnalysis.TripleManifold.HasRelation.linearCombination_cochainCup`: the product.
-/

open Set Topology Function AlgebraicTopology HeegaardFloer SingularSimplex Bruschlinsky Module
open SingularCochain
open FloerTheory.AbsoluteGrading FloerTheory.CobordismDegree
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FloerAnalysis.TripleManifold

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b c : Fin d → Circle → S} {z : S} (hT : IsPointedTriple a b c z)

/-- The class of a combination of the circles of a family. -/
def familySum (i : Fin 3) (j : Fin d → ℤ) : H1 S →ₗ[ℤ] ℚ :=
  ∑ k, (j k : ℚ) • circleClass ℚ (circles hT i k)

/-- The classes `A` and `B` are combinations of the circles of the first two families, and their
difference is one of those of the third family. -/
def IsRelationPair (A B : H1 S →ₗ[ℤ] ℚ) : Prop :=
  A ∈ systemSpan ℚ hT.2.1 ∧ B ∈ systemSpan ℚ hT.2.2.1 ∧ A - B ∈ systemSpan ℚ hT.2.2.2.1

variable {hT} {Q : LinearMap.BilinForm ℚ (H1 S →ₗ[ℤ] ℚ)} {A B A' B' A₁ B₁ : H1 S →ₗ[ℤ] ℚ}

/-- The products of two pairs are symmetric. -/
theorem IsRelationPair.apply_comm [CompactSpace S] (hQ : IsIntersectionForm ℚ Q) (halt : Q.IsAlt)
    (h : IsRelationPair hT A B) (h' : IsRelationPair hT A' B') : Q B A' = Q B' A := by
  have h1 := hQ.systemSpan_isotropic hT.2.1 _ h.1 _ h'.1
  have h2 := hQ.systemSpan_isotropic hT.2.2.1 _ h.2.1 _ h'.2.1
  have h3 := hQ.systemSpan_isotropic hT.2.2.2.1 _ h.2.2 _ h'.2.2
  have h4 := LinearMap.IsAlt.neg halt A B'
  simp only [map_sub, LinearMap.sub_apply, h1, h2] at h3
  linarith

/-- A pair has a non-zero multiple that is the boundary of a triply periodic domain. -/
theorem IsRelationPair.exists_hasPeriodicBoundary (h : IsRelationPair hT A B) :
    ∃ (m : ℤ) (ja jb jc : Fin d → ℤ) (P : S → ℤ), m ≠ 0 ∧
      HasPeriodicBoundary a b c z P ja jb jc ∧ (m : ℚ) • (A - B) = familySum hT 2 jc := by
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (Submodule.neg_mem _ h.1)
  obtain ⟨s, hs⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 h.2.1
  obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 h.2.2
  obtain ⟨m, hm⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (Sum.elim r (Sum.elim s t))
  choose k hk using hm
  have hk' : ∀ i, (k i : ℚ) = (m : ℤ) * Sum.elim r (Sum.elim s t) i := fun i => by
    simpa [zsmul_eq_mul] using hk i
  have hscale : ∀ {γ : Fin d → H1 S →ₗ[ℤ] ℚ} {r : Fin d → ℚ} {j : Fin d → ℤ},
      (∀ i, (j i : ℚ) = (m : ℤ) * r i) →
        ((m : ℤ) : ℚ) • ∑ i, r i • γ i = ∑ i, (j i : ℚ) • γ i := fun {γ r j} hj => by
    simp [Finset.smul_sum, smul_smul, hj]
  have h1 := hscale (γ := fun i => circleClass ℚ (circleMap (hT.2.1.1 i))) fun i => hk' (.inl i)
  have h2 := hscale (γ := fun i => circleClass ℚ (circleMap (hT.2.2.1.1 i)))
    fun i => hk' (.inr (.inl i))
  have h3 := hscale (γ := fun i => circleClass ℚ (circleMap (hT.2.2.2.1.1 i)))
    fun i => hk' (.inr (.inr i))
  simp only [Sum.elim_inl, Sum.elim_inr] at h1 h2 h3
  rw [hr] at h1
  rw [hs] at h2
  rw [ht] at h3
  obtain ⟨P, hP⟩ := exists_periodicBoundary hT (ja := fun i => k (.inl i))
    (jb := fun i => k (.inr (.inl i))) (jc := fun i => k (.inr (.inr i)))
    (LinearMap.ext fun u => by
      have h4 : ((m : ℤ) : ℚ) • -A + ((m : ℤ) : ℚ) • B + ((m : ℤ) : ℚ) • (A - B) = 0 := by module
      rw [h1, h2, h3] at h4
      have h5 := LinearMap.congr_fun h4 u
      simp only [LinearMap.add_apply, sum_smul_circleClass_apply, LinearMap.zero_apply] at h5
      exact_mod_cast h5)
  exact ⟨m, _, _, _, P, nonZeroDivisors.coe_ne_zero m, hP, h3⟩

/-- A pair is determined, up to elements with the product zero with all pairs, by the products with
the boundaries of the triply periodic domains. -/
theorem IsRelationPair.apply_eq_of_forall [CompactSpace S] (hQ : IsIntersectionForm ℚ Q)
    (hB : B ∈ systemSpan ℚ hT.2.2.1) (hB₁ : B₁ ∈ systemSpan ℚ hT.2.2.1)
    (h : ∀ P ja jb jc, HasPeriodicBoundary a b c z P ja jb jc →
      Q B (familySum hT 2 jc) = Q B₁ (familySum hT 2 jc)) (h' : IsRelationPair hT A' B') :
    Q B A' = Q B₁ A' := by
  obtain ⟨m, ja, jb, jc, P, hm, hP, hmA⟩ := h'.exists_hasPeriodicBoundary
  have h1 := h P ja jb jc hP
  have h2 := hQ.systemSpan_isotropic hT.2.2.1 _ hB _ h'.2.1
  have h3 := hQ.systemSpan_isotropic hT.2.2.1 _ hB₁ _ h'.2.1
  rw [← hmA, map_smul, map_smul, smul_right_inj (Int.cast_ne_zero.2 hm), map_sub, map_sub, h2, h3,
    sub_zero, sub_zero] at h1
  exact h1

variable {ι : Fin 3 → S → Manifold3.handlebody d}
  {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {o : Manifold.Orientation (𝓡∂ 4) X} {h : Space ι ≃ₜ X}
  {ζ : singularChain X 2} {j : Fin 3 → Fin d → ℤ}

omit [T2Space X] [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X] in
/-- The boundary in the circles of a two-cycle is a pair. -/
theorem HasCircleBoundary.isRelationPair (hj : HasCircleBoundary h (circles hT) ζ j) :
    IsRelationPair hT (-familySum hT 0 (j 0)) (familySum hT 1 (j 1)) ∧
      -familySum hT 0 (j 0) - familySum hT 1 (j 1) = familySum hT 2 (j 2) := by
  obtain ⟨p, -, -, hp, -⟩ := hj
  have hmem : ∀ i (j : Fin d → ℤ), familySum hT i j ∈ systemSpan ℚ (isAttachingFamily hT i) :=
    fun i j => Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have h0 : ∑ i, familySum hT i (j i) = 0 := LinearMap.ext fun u => by
    have h1 := sum_degree_eq_zero_of_boundary hT.1 (ι := Fin 3 × Fin d)
      (hp.trans (Fintype.sum_prod_type fun x : Fin 3 × Fin d =>
        j x.1 x.2 • loopChain (circles hT x.1 x.2)).symm) u
    rw [Fintype.sum_prod_type] at h1
    simp only [familySum, LinearMap.sum_apply, LinearMap.smul_apply, circleClass_apply,
      smul_eq_mul, LinearMap.zero_apply]
    exact_mod_cast h1
  rw [Fin.sum_univ_three] at h0
  have h1 : -familySum hT 0 (j 0) - familySum hT 1 (j 1) = familySum hT 2 (j 2) := by
    rw [← sub_eq_zero, ← neg_eq_zero, ← h0]
    abel
  exact ⟨⟨Submodule.neg_mem _ (hmem 0 _), hmem 1 _, h1 ▸ hmem 2 _⟩, h1⟩

variable (h Q) in
/-- The relative class of `φ` has the pair `A`, `B`: its value on a two-cycle is the intersection
number of `B` with the boundary of the cycle in the circles of the third family. -/
def HasRelation (hT : IsPointedTriple a b c z) (φ : singularCochain X ℚ 2) (A B : H1 S →ₗ[ℤ] ℚ) :
    Prop :=
  IsRelationPair hT A B ∧ ∀ ζ j, HasCircleBoundary h (circles hT) ζ j →
    Finsupp.linearCombination ℤ φ ζ = Q B (familySum hT 2 (j 2))

/-- A relative cocycle has a pair, which gives its square. -/
theorem exists_hasRelation (hX : IsTripleManifold a b c o h) (hQ : IsIntersectionForm ℚ Q)
    (halt : Q.IsAlt) (hn : Q.Nondegenerate) [FiniteDimensional ℚ (H1 S →ₗ[ℤ] ℚ)]
    (hdim : finrank ℚ (H1 S →ₗ[ℤ] ℚ) = 2 * d)
    (φ : relativeCocycles ℚ X ℚ ((𝓡∂ 4).boundary X) 2) :
    ∃ A B, HasRelation Q h hT φ.1 A B ∧
      ∀ y, Manifold.IsFundamentalCycle o y → cupValue φ.1 y = Q B A := by
  have : CompactSpace S := hT.1.compactSpace
  have : Nonempty S := ⟨z⟩
  have : CompactSpace (Space ι) := compactSpace_space ι
  have : CompactSpace X := h.compactSpace
  obtain ⟨A, hA, B, hB, hC, ⟨y', hy', hAB⟩, hval⟩ := exists_relation hT hX hQ halt hn hdim φ
  have h0 : ∀ {V : Set X} {u : singularChain X 2}, (∀ x ∈ V, shadow h x = vertex 2) →
      u ∈ singularChainsIn X V 2 → Finsupp.linearCombination ℤ φ.1 u = 0 := fun hV hu =>
    IsVanishingOn.linearCombination_eq_zero (mem_relativeCochains_iff_forall.1 φ.2.1)
      (singularChainsIn_mono (fun x hx => (hX.mem_boundary_iff_shadow x).2 ⟨2, hV x hx⟩) 2 hu)
  refine ⟨A, B, ⟨⟨hA, hB, hC⟩, fun ζ j hj => ?_⟩, fun y hy =>
    (IsCupSquare.eq ⟨y, φ, hy, rfl, rfl⟩ ⟨y', φ, hy', rfl, rfl⟩).trans hAB⟩
  obtain ⟨P, hP⟩ := hj.exists_hasPeriodicBoundary hT
  obtain ⟨p, u, hu, v, hv, w, hw, hd, hζ⟩ := exists_isDomainCycle (h := h) hT hX.isHandlebodyOf hP
  have h1 := hj.combination 1 (-1) (hζ.hasCircleBoundary_circles hT hX.isHandlebodyOf)
  rw [one_smul, one_smul, neg_one_smul, neg_one_smul, add_neg_cancel] at h1
  obtain ⟨e, he⟩ := h1.exists_boundary_eq fun i => (hX.isHandlebodyOf i).isEmbedding
  have h3 : Finsupp.linearCombination ℤ φ.1 w = Q (familySum hT 2 (j 2)) B := hval (j 2) w hw hd
  have h2 := linearCombination_singularCoboundary_eq (R := ℚ) 2 φ.1 e
  rw [mem_singularCocycles_iff.1 φ.2.2, he, map_add, map_neg, map_sub, map_add, map_add,
    h0 (V := range (edge h)) (by rintro _ ⟨p, rfl⟩; exact shadow_base h _)
      (singularChainPush_mem_singularChainsIn_of_forall 2 (edge h) mem_range_self p),
    h0 (by rintro _ ⟨p, rfl⟩; exact shadow_handle h _ _) hu,
    h0 (by rintro _ ⟨p, rfl⟩; exact shadow_handle h _ _) hv, h3, ← LinearMap.IsAlt.neg halt] at h2
  have h4 : Finsupp.linearCombination ℤ (0 : singularCochain X ℚ (2 + 1)) e = 0 := by simp
  linarith

section Products

variable (hX : IsTripleManifold a b c o h) (hQ : IsIntersectionForm ℚ Q) (halt : Q.IsAlt)
  (hn : Q.Nondegenerate) [FiniteDimensional ℚ (H1 S →ₗ[ℤ] ℚ)]
  (hdim : finrank ℚ (H1 S →ₗ[ℤ] ℚ) = 2 * d) {φ φ' : relativeCocycles ℚ X ℚ ((𝓡∂ 4).boundary X) 2}
  {y : singularChain X (2 + 2)}

omit [FiniteDimensional ℚ (H1 S →ₗ[ℤ] ℚ)] in
include hX hQ in
/-- Two pairs with equal values have equal products. -/
theorem IsRelationPair.apply_eq_of_hasCircleBoundary (hB : B ∈ systemSpan ℚ hT.2.2.1)
    (hB₁ : B₁ ∈ systemSpan ℚ hT.2.2.1)
    (he : ∀ (ζ : singularChain X 2) j, HasCircleBoundary h (circles hT) ζ j →
      Q B (familySum hT 2 (j 2)) = Q B₁ (familySum hT 2 (j 2))) (h' : IsRelationPair hT A' B') :
    Q B A' = Q B₁ A' := by
  have : CompactSpace S := hT.1.compactSpace
  refine IsRelationPair.apply_eq_of_forall hQ hB hB₁ (fun P ja jb jc hP => ?_) h'
  obtain ⟨p, u, -, v, -, w, -, -, hζ⟩ := exists_isDomainCycle (h := h) hT hX.isHandlebodyOf hP
  exact he _ _ (IsDomainCycle.hasCircleBoundary_circles (j := ![ja, jb, jc]) hT
    hX.isHandlebodyOf hζ)

include hX hQ halt hn hdim in
/-- Each pair of a relative class gives its square. -/
theorem HasRelation.cupValue_eq (hφ : HasRelation Q h hT φ.1 A B)
    (hy : Manifold.IsFundamentalCycle o y) : cupValue φ.1 y = Q B A := by
  have : CompactSpace S := hT.1.compactSpace
  obtain ⟨A₁, B₁, h₁, hval⟩ := exists_hasRelation (hT := hT) hX hQ halt hn hdim φ
  have key : ∀ {A' B'}, IsRelationPair hT A' B' → Q B A' = Q B₁ A' := fun h' =>
    IsRelationPair.apply_eq_of_hasCircleBoundary hX hQ hφ.1.2.1 h₁.1.2.1
      (fun ζ j hj => (hφ.2 ζ j hj).symm.trans (h₁.2 ζ j hj)) h'
  rw [hval y hy, ← key h₁.1, hφ.1.apply_comm hQ halt h₁.1, ← key hφ.1]

include hX hQ halt hn hdim in
/-- **The product of two relative classes** is the intersection number of their pairs. -/
theorem HasRelation.linearCombination_cochainCup (hφ : HasRelation Q h hT φ.1 A B)
    (hφ' : HasRelation Q h hT φ'.1 A' B') (hy : Manifold.IsFundamentalCycle o y) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℚ ℚ) 2 2 φ.1 φ'.1) y = Q B A' := by
  have : CompactSpace S := hT.1.compactSpace
  have h1 := hφ.cupValue_eq hX hQ halt hn hdim hy
  have h2 := hφ'.cupValue_eq hX hQ halt hn hdim hy
  have h3 : HasRelation Q h hT (φ + φ').1 (A + A') (B + B') := by
    refine ⟨⟨Submodule.add_mem _ hφ.1.1 hφ'.1.1, Submodule.add_mem _ hφ.1.2.1 hφ'.1.2.1, ?_⟩,
      fun ζ j hj => ?_⟩
    · rw [add_sub_add_comm]
      exact Submodule.add_mem _ hφ.1.2.2 hφ'.1.2.2
    · rw [map_add, LinearMap.add_apply, ← hφ.2 ζ j hj, ← hφ'.2 ζ j hj]
      exact linearCombination_add_cochain _ _ _
  have h4 := h3.cupValue_eq hX hQ halt hn hdim hy
  have h5 := hφ.1.apply_comm hQ halt hφ'.1
  have h6 := Published2.FundamentalChain.linearCombination_eq_zero_of_mem_relativeCoboundaries
    (AlgebraicTopology.cochainCup_sub_mem_relativeCoboundaries (LinearMap.mul ℚ ℚ) φ.2 φ'.2) hy.2.1
  rw [show (LinearMap.mul ℚ ℚ).flip = LinearMap.mul ℚ ℚ from
    LinearMap.ext₂ fun a b => mul_comm b a, linearCombination_sub_cochain] at h6
  simp only [cupValue, Submodule.coe_add, map_add, LinearMap.add_apply,
    linearCombination_add_cochain] at h1 h2 h4
  norm_num at h6
  linarith

end Products

end FloerAnalysis.TripleManifold
