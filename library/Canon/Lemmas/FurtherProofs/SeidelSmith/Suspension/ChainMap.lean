/-
The map of Floer complexes along a motion, and the operators that it respects.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Blocks

/-!
# The map of complexes along a motion

The strips of the suspension from the time one to the time zero count a map from the Floer complex
at the time zero to that at the time one.  It is injective on cohomology.  An operator on the
complex of the suspension that commutes with the differential and does not lead back has operators
at the two times among its blocks.  They commute with the differentials, and the map respects them
on cohomology.

## Main definitions

* `SeidelSmith.EmbedsCohomology D C D' C' f`: the map `f` of complexes is injective on cohomology.

## Main results

* `SeidelSmith.embedsCohomology_of_blocks`, `SeidelSmith.sub_mem_range_of_blocks`: the map and the
  operators, for matrices.
* `SeidelSmith.embedsCohomology_of_countMap`: the map and the operators, on parts of the complexes.
-/

open Set Metric HeegaardFloer EmbeddedKahler Function
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

/-- The map `f` between two graded complexes carries cycles to cycles and boundaries to boundaries,
keeps the degrees and is injective on cohomology. -/
structure EmbedsCohomology {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (D : V →ₗ[R] V) (C : ℤ → Submodule R V) (D' : W →ₗ[R] W)
    (C' : ℤ → Submodule R W) (f : V →ₗ[R] W) : Prop where
  map_cycle : ∀ z, D z = 0 → D' (f z) = 0
  map_boundary : ∀ z, f (D z) ∈ LinearMap.range D'
  mem_range : ∀ z, D z = 0 → f z ∈ LinearMap.range D' → z ∈ LinearMap.range D
  map_part : ∀ k, ∀ z ∈ C k, f z ∈ C' k

namespace EmbedsCohomology

variable {R U V W : Type*} [CommRing R] [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] {D : U →ₗ[R] U} {C : ℤ → Submodule R U} {D' : V →ₗ[R] V}
  {C' : ℤ → Submodule R V} {D'' : W →ₗ[R] W} {C'' : ℤ → Submodule R W}

theorem of_equiv (e : U ≃ₗ[R] V) (he : ∀ v, D' (e v) = e (D v)) (hC : ∀ k, ∀ v ∈ C k, e v ∈ C' k) :
    EmbedsCohomology D C D' C' e.toLinearMap where
  map_cycle z hz := (he z).trans (by rw [hz, map_zero])
  map_boundary z := ⟨e z, he z⟩
  mem_range z _ h := by
    obtain ⟨w, hw⟩ := h
    exact ⟨e.symm w, e.injective (by rw [← he, e.apply_symm_apply]; exact hw)⟩
  map_part := hC

theorem comp {g : V →ₗ[R] W} {f : U →ₗ[R] V} (hg : EmbedsCohomology D' C' D'' C'' g)
    (hf : EmbedsCohomology D C D' C' f) : EmbedsCohomology D C D'' C'' (g ∘ₗ f) where
  map_cycle z hz := hg.map_cycle _ (hf.map_cycle z hz)
  map_boundary z := by
    obtain ⟨w, hw⟩ := hf.map_boundary z
    rw [LinearMap.comp_apply, ← hw]
    exact hg.map_boundary w
  mem_range z hz h := hf.mem_range z hz (hg.mem_range _ (hf.map_cycle z hz) h)
  map_part k z hz := hg.map_part k _ (hf.map_part k z hz)

end EmbedsCohomology

section Blocks

variable {R A B G : Type*} [CommRing R] [Fintype A] [Fintype B] [Fintype G] [DecidableEq A]
  [DecidableEq B] (e : (A ⊕ A) ⊕ (B ⊕ A) ≃ G) {N X : Matrix G G R} {D X₀ : Matrix A A R}
  {D' X₁ : Matrix B B R} {Q : Matrix B A R}

/-- **The block from the last corner to the third** of a matrix of square zero anticommutes with the
differentials there and is injective on cohomology. -/
theorem embedsCohomology_of_blocks (hN : N * N = 0)
    (hzero : ∀ i j, ¬ blockCorner i ≤ blockCorner j → N (e i) (e j) = 0) {ε ε' : A → Rˣ}
    (h₀₁ : ∀ x y, N (e (.inl (.inl x))) (e (.inl (.inr y))) = if x = y then (ε x : R) else 0)
    (h₁₃ : ∀ x y, N (e (.inl (.inr x))) (e (.inr (.inr y))) = if x = y then (ε' x : R) else 0)
    (hD : ∀ x y, N (e (.inr (.inr x))) (e (.inr (.inr y))) = D x y)
    (hD' : ∀ x y, N (e (.inr (.inl x))) (e (.inr (.inl y))) = D' x y)
    (hQ : ∀ x y, N (e (.inr (.inl x))) (e (.inr (.inr y))) = Q x y) {deg : A → ℤ} {deg' : B → ℤ}
    (hdeg : ∀ x y, Q x y ≠ 0 → deg' x = deg y) :
    matrixMap D' ∘ₗ matrixMap Q + matrixMap Q ∘ₗ matrixMap D = 0 ∧
      EmbedsCohomology (matrixMap D) (fun k => Finsupp.supported R R {x | deg x = k})
        (matrixMap D') (fun k => Finsupp.supported R R {x | deg' x = k}) (matrixMap Q) := by
  obtain ⟨-, hDQ, P, K, hP, hK, -⟩ := exists_homotopy_of_blocks e hN hzero h₀₁ h₁₃ hD hD' hQ
  have h1 : matrixMap D' ∘ₗ matrixMap Q + matrixMap Q ∘ₗ matrixMap D = 0 := by
    rw [← matrixMap_mul, ← matrixMap_mul, ← map_add, hDQ, map_zero]
  have h2 : matrixMap D ∘ₗ matrixMap P + matrixMap P ∘ₗ matrixMap D' = 0 := by
    rw [← matrixMap_mul, ← matrixMap_mul, ← map_add, hP, map_zero]
  have h3 : matrixMap P ∘ₗ matrixMap Q + LinearMap.id + (matrixMap D ∘ₗ matrixMap K +
      matrixMap K ∘ₗ matrixMap D) = 0 := by
    rw [← matrixMap_mul, ← matrixMap_mul, ← matrixMap_mul,
      ← Matrix.toLin_one (Finsupp.basisSingleOne (R := R)), ← map_add, ← map_add, ← map_add, hK,
      map_zero]
  have h1' := fun z => eq_neg_of_add_eq_zero_left (LinearMap.congr_fun h1 z)
  refine ⟨h1, fun z hz => ?_, fun z => ⟨-matrixMap Q z, ?_⟩, fun z hz ⟨w, hw⟩ =>
    ⟨matrixMap P w - matrixMap K z, ?_⟩, fun k z hz => map_supported_le
      (S := {x | deg x = k}) (T := {x | deg' x = k})
      (fun x (hx : deg x = k) y hy => (hdeg y x hy).trans hx) ⟨z, hz, rfl⟩⟩
  · exact (h1' z).trans (by rw [LinearMap.comp_apply, hz, map_zero, neg_zero])
  · rw [map_neg]
    exact neg_eq_iff_eq_neg.2 (h1' z)
  · have h := LinearMap.congr_fun h3 z
    have h' := LinearMap.congr_fun h2 w
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply, hz, hw,
      LinearMap.id_apply, map_zero, add_zero] at h h'
    rw [map_sub]
    linear_combination (norm := module) h' - h

/-- **A matrix that commutes** with the given one: the block from the last corner to the third
respects it on cohomology. -/
theorem sub_mem_range_of_blocks (hNX : N * X = X * N)
    (hN : ∀ i j, ¬ blockCorner i ≤ blockCorner j → N (e i) (e j) = 0)
    (hX : ∀ i j, ¬ blockCorner i ≤ blockCorner j → X (e i) (e j) = 0)
    (hD : ∀ x y, N (e (.inr (.inr x))) (e (.inr (.inr y))) = D x y)
    (hD' : ∀ x y, N (e (.inr (.inl x))) (e (.inr (.inl y))) = D' x y)
    (hQ : ∀ x y, N (e (.inr (.inl x))) (e (.inr (.inr y))) = Q x y)
    (h₀ : ∀ x y, X (e (.inr (.inr x))) (e (.inr (.inr y))) = X₀ x y)
    (h₁ : ∀ x y, X (e (.inr (.inl x))) (e (.inr (.inl y))) = X₁ x y) :
    matrixMap X₀ ∘ₗ matrixMap D = matrixMap D ∘ₗ matrixMap X₀ ∧
      matrixMap X₁ ∘ₗ matrixMap D' = matrixMap D' ∘ₗ matrixMap X₁ ∧ ∀ z, matrixMap D z = 0 →
        matrixMap Q (matrixMap X₀ z) - matrixMap X₁ (matrixMap Q z) ∈
          LinearMap.range (matrixMap D') := by
  obtain ⟨hX₀, hX₁, Y, hY⟩ := exists_homotopy_of_blocks_commute e hNX hN hX hD hD' hQ h₀ h₁
  have h4 : matrixMap D' ∘ₗ matrixMap Y + matrixMap Q ∘ₗ matrixMap X₀ =
      matrixMap X₁ ∘ₗ matrixMap Q + matrixMap Y ∘ₗ matrixMap D := by
    rw [← matrixMap_mul, ← matrixMap_mul, ← matrixMap_mul, ← matrixMap_mul, ← map_add, hY, map_add]
  refine ⟨by rw [← matrixMap_mul, ← matrixMap_mul, hX₀], by
    rw [← matrixMap_mul, ← matrixMap_mul, hX₁], fun z hz => ⟨-matrixMap Y z, ?_⟩⟩
  have h := LinearMap.congr_fun h4 z
  simp only [LinearMap.add_apply, LinearMap.comp_apply, hz, map_zero, add_zero] at h
  rw [map_neg]
  linear_combination (norm := module) -h

end Blocks

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {F : ℝ → M → M} {L₀ L₁ : Set M}
  {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {O : Set (M × PlanePair)}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (M × PlanePair)} {deg : ℝ → M → ℤ}

/-- The entries inside one part multiply as if there were no others, when all entries lead to larger
parts. -/
theorem submatrix_mul_submatrix {R G H S : Type*} [CommRing R] [Fintype G] [Fintype H]
    [PartialOrder S] {N X : Matrix G G R} {st : G → S} {s : S} {j : H → G}
    (hN : ∀ p q, N p q ≠ 0 → st q ≤ st p) (hX : ∀ p q, X p q ≠ 0 → st q ≤ st p) (hj : Injective j)
    (hs : ∀ p, st p = s ↔ p ∈ range j) :
    N.submatrix j j * X.submatrix j j = (N * X).submatrix j j := by
  ext a b
  refine Finset.sum_of_injOn j hj.injOn (by simp) (fun p _ hp => by_contra fun h => hp ?_)
    fun _ _ => rfl
  have ha := (hs (j a)).2 ⟨a, rfl⟩
  have hb := (hs (j b)).2 ⟨b, rfl⟩
  simpa using (hs p).1 (((hN _ _ (left_ne_zero_of_mul h)).trans_eq ha).antisymm
    (hb.symm.trans_le (hX _ _ (right_ne_zero_of_mul h))))

/-- **The map of complexes along a motion**, for all numbers `c` of the strips of the suspension
that are zero where there are none and units where there is one: it is injective on cohomology.  For
every operator that commutes with the differential and does not lead back, the blocks at the two
times commute with the differentials, and the map respects them on cohomology.  The numbers `c₀`,
`c₁` and `q` are those in the part `s` of the complexes, where `st` sorts the common points and the
numbers lead from every part to larger ones. -/
theorem embedsCohomology_of_countMap (hA : IsSuspension J O A) (hO : ∀ p ∈ O, p.2 ∉ restRegion)
    (hi : HasIndices A (restingSet L₀) (movingSet F L₁) (suspendedDegree deg))
    (hlt : ∀ x y u, IsDiscBetween L₀ (F 0 '' L₁) (J 0) x y u → (∃ z z', u z ≠ u z') →
      deg 0 y < deg 0 x) {R : Type*} [CommRing R]
    (hfin : (restingSet L₀ ∩ movingSet F L₁).Finite)
    {c : ↥(restingSet L₀ ∩ movingSet F L₁) → ↥(restingSet L₀ ∩ movingSet F L₁) → R}
    (hzero : ∀ p q, (rigidStrips A (restingSet L₀) (movingSet F L₁) p.1 q.1).ncard = 0 → c p q = 0)
    (hone : ∀ p q, (rigidStrips A (restingSet L₀) (movingSet F L₁) p.1 q.1).ncard = 1 →
      IsUnit (c p q)) (hc : countMap c ∘ₗ countMap c = 0) {S I I' : Type*} [PartialOrder S]
    {st : M → S} {s : S} (hst : ∀ p q, c p q ≠ 0 → st q.1.1 ≤ st p.1.1)
    {i : I → ↥(L₀ ∩ F 0 '' L₁)} {i' : I' → ↥(L₀ ∩ F 1 '' L₁)} (hinj : Injective i)
    (hinj' : Injective i') (hs : ∀ x, st x.1 = s ↔ x ∈ range i)
    (hs' : ∀ x, st x.1 = s ↔ x ∈ range i') {c₀ : I → I → R} {c₁ : I' → I' → R} {q : I' → I → R}
    (h₀ : ∀ x y hx hy, c ⟨((i x).1, corners (true, true)), hx⟩
      ⟨((i y).1, corners (true, true)), hy⟩ = c₀ x y)
    (h₁ : ∀ x y hx hy, c ⟨((i' x).1, corners (true, false)), hx⟩
      ⟨((i' y).1, corners (true, false)), hy⟩ = c₁ x y)
    (hq : ∀ x y hx hy, c ⟨((i' x).1, corners (true, false)), hx⟩
      ⟨((i y).1, corners (true, true)), hy⟩ = q x y) :
    countMap c₁ ∘ₗ countMap q + countMap q ∘ₗ countMap c₀ = 0 ∧
      EmbedsCohomology (countMap c₀) (fun k => Finsupp.supported R R {x | deg 0 (i x).1 = k})
        (countMap c₁) (fun k => Finsupp.supported R R {x | deg 1 (i' x).1 = k}) (countMap q) ∧
      ∀ b : ↥(restingSet L₀ ∩ movingSet F L₁) → ↥(restingSet L₀ ∩ movingSet F L₁) → R,
        (∀ i j, ¬ blockCorner i ≤ blockCorner j →
          b (cornersEquiv F L₀ L₁ i) (cornersEquiv F L₀ L₁ j) = 0) →
        (∀ p q, b p q ≠ 0 → st q.1.1 ≤ st p.1.1) →
        countMap c ∘ₗ countMap b = countMap b ∘ₗ countMap c →
        ∀ (b₀ : I → I → R) (b₁ : I' → I' → R),
          (∀ x y hx hy, b ⟨((i x).1, corners (true, true)), hx⟩
            ⟨((i y).1, corners (true, true)), hy⟩ = b₀ x y) →
          (∀ x y hx hy, b ⟨((i' x).1, corners (true, false)), hx⟩
            ⟨((i' y).1, corners (true, false)), hy⟩ = b₁ x y) →
          countMap b₀ ∘ₗ countMap c₀ = countMap c₀ ∘ₗ countMap b₀ ∧
            countMap b₁ ∘ₗ countMap c₁ = countMap c₁ ∘ₗ countMap b₁ ∧ ∀ z, countMap c₀ z = 0 →
              countMap q (countMap b₀ z) - countMap b₁ (countMap q z) ∈
                LinearMap.range (countMap c₁) := by
  classical
  have := hfin.fintype
  obtain ⟨_, _⟩ := finite_fibres hfin
  have := Fintype.ofFinite ↥(L₀ ∩ F 0 '' L₁)
  have := Fintype.ofFinite ↥(L₀ ∩ F 1 '' L₁)
  have := Fintype.ofInjective i hinj
  have := Fintype.ofInjective i' hinj'
  obtain ⟨hb, ⟨ε, hε⟩, ε', hε'⟩ := exists_blocks_of_count hA hO hi hlt hzero hone
  set g : (I ⊕ I) ⊕ (I' ⊕ I) → (↥(L₀ ∩ F 0 '' L₁) ⊕ ↥(L₀ ∩ F 0 '' L₁)) ⊕
    (↥(L₀ ∩ F 1 '' L₁) ⊕ ↥(L₀ ∩ F 0 '' L₁)) := Sum.map (Sum.map i i) (Sum.map i' i) with hgdef
  have hg : ∀ x, blockCorner (g x) = blockCorner x := by
    rintro ((x | x) | (x | x)) <;> rfl
  set j := fun x => cornersEquiv F L₀ L₁ (g x)
  have hj : Injective j := (cornersEquiv F L₀ L₁).injective.comp
    ((hinj.sumMap hinj).sumMap (hinj'.sumMap hinj))
  have hr : ∀ p : ↥(restingSet L₀ ∩ movingSet F L₁), st p.1.1 = s ↔ p ∈ range j := fun p => by
    obtain ⟨x, rfl⟩ := (cornersEquiv F L₀ L₁).surjective p
    have h : cornersEquiv F L₀ L₁ x ∈ range j ↔ x ∈ range g := by simp [j]
    rw [h]
    rcases x with (x | x) | (x | x)
    · exact (hs x).trans (by simp [hgdef])
    · exact (hs x).trans (by simp [hgdef])
    · exact (hs' x).trans (by simp [hgdef])
    · exact (hs x).trans (by simp [hgdef])
  rw [countMap_eq_matrixMap, ← matrixMap_mul, LinearEquiv.map_eq_zero_iff] at hc
  simp only [countMap_eq_matrixMap]
  have key := embedsCohomology_of_blocks (Equiv.refl _) (N := (Matrix.of c).submatrix j j)
    ((submatrix_mul_submatrix (N := Matrix.of c) (X := Matrix.of c) hst hst hj hr).trans
      (by rw [hc]; rfl))
    (fun x y hxy => hb (g x) (g y) (by rwa [hg, hg])) (ε := ε ∘ i) (ε' := ε' ∘ i)
    (fun x y => (hε (i x) (i y)).trans (if_congr hinj.eq_iff rfl rfl))
    (fun x y => (hε' (i x) (i y)).trans (if_congr hinj.eq_iff rfl rfl)) (D := Matrix.of c₀)
    (D' := Matrix.of c₁) (Q := Matrix.of q) (fun x y => h₀ x y _ _) (fun x y => h₁ x y _ _)
    (fun x y => hq x y _ _) (deg := fun x => deg 0 (i x).1) (deg' := fun x => deg 1 (i' x).1)
    fun x y hy => ?_
  · refine ⟨key.1, key.2, fun b hb0 hbst hcb b₀ b₁ hb₀ hb₁ => ?_⟩
    rw [← matrixMap_mul, ← matrixMap_mul] at hcb
    exact sub_mem_range_of_blocks (Equiv.refl _) (N := (Matrix.of c).submatrix j j)
      (X := (Matrix.of b).submatrix j j)
      (((submatrix_mul_submatrix (N := Matrix.of c) (X := Matrix.of b) hst hbst hj hr).trans
        (congrArg (fun N => N.submatrix j j) (LinearEquiv.injective _ hcb))).trans
          (submatrix_mul_submatrix (N := Matrix.of b) (X := Matrix.of c) hbst hst hj hr).symm)
      (fun x y hxy => hb (g x) (g y) (by rwa [hg, hg]))
      (fun x y hxy => hb0 (g x) (g y) (by rwa [hg, hg])) (fun x y => h₀ x y _ _)
      (fun x y => h₁ x y _ _) (fun x y => hq x y _ _) (fun x y => hb₀ x y _ _)
      fun x y => hb₁ x y _ _
  · have h := suspendedDegree_eq_add_one hA hi (cornersEquiv F L₀ L₁ (.inr (.inl (i' x)))).2
      (cornersEquiv F L₀ L₁ (.inr (.inr (i y)))).2 fun h =>
        hy ((hq x y _ _).symm.trans (hzero _ _ h))
    rw [suspendedDegree_cornersEquiv, suspendedDegree_cornersEquiv] at h
    exact add_right_cancel h

end SeidelSmith
