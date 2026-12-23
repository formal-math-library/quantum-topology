import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-!
# The relative position of a flag and a subspace

Let the basis `b` of a vector space be sorted into blocks by `ρ : J → ℕ`, so that it spans a flag.
The position of the flag with respect to a subspace `S` is given by the dimensions of the sums of
its steps with `S`, and by a set `P` of basis vectors that is a basis modulo `S`, compatible with
the flag.
-/

open Module Submodule

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {K E J : Type*} [Field K] [AddCommGroup E] [Module K E]

/-- A finite family of vectors, sorted into blocks, contains an independent subfamily such that the
blocks from any one on are spanned by the members of the subfamily in these blocks. -/
theorem exists_linearIndepOn_levels [Finite J] (v : J → E) (ρ : J → ℕ) :
    ∃ P : Set J, LinearIndepOn K v P ∧ ∀ j, v j ∈ span K (v '' {p | p ∈ P ∧ ρ j ≤ ρ p}) := by
  obtain ⟨B, hB⟩ := (Set.finite_range ρ).bddAbove
  have key (i : ℕ) : ∃ P ⊆ {j | B < ρ j + i}, LinearIndepOn K v P ∧
      ∀ j, B < ρ j + i → v j ∈ span K (v '' {p | p ∈ P ∧ ρ j ≤ ρ p}) := by
    induction i with
    | zero =>
      exact ⟨∅, Set.empty_subset _, linearIndepOn_empty K v, fun j hj =>
        absurd (hB ⟨j, rfl⟩) (not_le.2 hj)⟩
    | succ i ih =>
      obtain ⟨P, hP, hi, hs⟩ := ih
      obtain ⟨Q, hQ, hPQ, hspan, hQi⟩ := exists_linearIndepOn_extension hi
        (hP.trans fun j hj => show B < ρ j + (i + 1) from Nat.lt_succ_of_lt hj)
      refine ⟨Q, hQ, hQi, fun j hj => ?_⟩
      by_cases h : B < ρ j + i
      · exact span_mono (Set.image_mono fun p (hp : p ∈ P ∧ _) => And.intro (hPQ hp.1) hp.2)
          (hs j h)
      · refine span_mono (Set.image_mono fun p hp => And.intro hp ?_) (hspan ⟨j, hj, rfl⟩)
        have : B < ρ p + (i + 1) := hQ hp
        omega
  obtain ⟨P, -, hi, hs⟩ := key (B + 1)
  exact ⟨P, hi, fun j => hs j (by omega)⟩

/-- The span of a finite family of vectors has dimension at least `c` exactly if `c` of them are
independent. -/
theorem le_finrank_span_range_iff [Finite J] (v : J → E) (c : ℕ) :
    c ≤ finrank K (span K (Set.range v)) ↔ ∃ g : Fin c → J, LinearIndependent K (v ∘ g) := by
  constructor
  · intro h
    obtain ⟨P, hi, hs⟩ := exists_linearIndepOn_levels (K := K) v fun _ => 0
    have := Fintype.ofFinite P
    have e : span K (Set.range v) = span K (Set.range fun p : P => v p) := by
      refine le_antisymm (span_le.2 ?_) (span_mono (Set.range_comp_subset_range _ _))
      rintro _ ⟨j, rfl⟩
      have := hs j
      simpa [Set.image_eq_range] using this
    rw [e, finrank_span_eq_card hi] at h
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (α := Fin c) (β := P) (by simpa using h)
    exact ⟨fun i => g i, hi.comp g g.injective⟩
  · rintro ⟨g, hg⟩
    have : FiniteDimensional K (span K (Set.range v)) :=
      FiniteDimensional.span_of_finite K (Set.finite_range v)
    have h := finrank_span_eq_card hg
    rw [Fintype.card_fin] at h
    exact h.ge.trans (finrank_mono (span_mono (Set.range_comp_subset_range g v)))

/-- The dimension of a subspace is the sum of those of a smaller subspace and of the quotient. -/
theorem finrank_eq_finrank_map_mkQ_add [FiniteDimensional K E] {S W : Submodule K E} (h : S ≤ W) :
    finrank K W = finrank K (W.map S.mkQ) + finrank K S := by
  have hk : LinearMap.ker (S.mkQ.domRestrict W) = S.comap W.subtype := by
    ext x
    simp
  rw [← LinearMap.finrank_range_add_finrank_ker (S.mkQ.domRestrict W), LinearMap.range_domRestrict,
    hk, (comapSubtypeEquivOfLe h).finrank_eq]

variable [Fintype J] (b : Basis J K E) (S : Submodule K E) (ρ : J → ℕ)

/-- Some members of a basis that is sorted into blocks are a basis modulo the subspace `S`,
compatible with the blocks. -/
theorem exists_finset_finrank_sup :
    ∃ P : Finset J, S ⊔ span K (b '' P) = ⊤ ∧ ∀ r,
      finrank K ↥(span K (b '' {j | r ≤ ρ j}) ⊔ S) + (P.filter (ρ · < r)).card =
        Fintype.card J := by
  have : FiniteDimensional K E := b.finiteDimensional_of_finite
  obtain ⟨P, hi, hs⟩ := exists_linearIndepOn_levels (K := K) (S.mkQ ∘ b) ρ
  classical
  have hmap (r : ℕ) : (span K (b '' {j | r ≤ ρ j}) ⊔ S).map S.mkQ =
      span K ((S.mkQ ∘ b) '' {p | p ∈ P ∧ r ≤ ρ p}) := by
    rw [Submodule.map_sup, Submodule.map_span, ← Set.image_comp, mkQ_map_self, sup_bot_eq]
    refine le_antisymm (span_le.2 ?_) (span_mono (Set.image_mono fun p hp => hp.2))
    rintro _ ⟨j, hj, rfl⟩
    exact span_mono (Set.image_mono fun p (hp : p ∈ P ∧ _) => And.intro hp.1 (le_trans hj hp.2))
      (hs j)
  have key (r : ℕ) : finrank K ↥(span K (b '' {j | r ≤ ρ j}) ⊔ S) =
      (P.toFinset.filter (r ≤ ρ ·)).card + finrank K S := by
    rw [finrank_eq_finrank_map_mkQ_add le_sup_right, hmap, Set.image_eq_range]
    congr 1
    refine (finrank_span_eq_card (hi.mono (t := {p | p ∈ P ∧ r ≤ ρ p}) fun p hp => hp.1)).trans ?_
    rw [Fintype.card_subtype]
    congr 1
    ext p
    simp
  have h₀ : finrank K E = P.toFinset.card + finrank K S := by
    have := key 0
    rw [show {j | 0 ≤ ρ j} = Set.univ from Set.eq_univ_of_forall fun _ => Nat.zero_le _,
      Set.image_univ, b.span_eq, top_sup_eq, finrank_top] at this
    simpa using this
  refine ⟨P.toFinset, ?_, fun r => ?_⟩
  · rw [eq_top_iff, ← b.span_eq, ← comap_map_mkQ, Submodule.map_span, ← Set.image_comp, span_le]
    rintro _ ⟨j, rfl⟩
    exact span_mono (Set.image_mono fun p (hp : p ∈ P ∧ _) => Set.mem_toFinset.2 hp.1) (hs j)
  · rw [key, ← finrank_eq_card_basis b, h₀, add_right_comm]
    congr 1
    rw [add_comm, ← Finset.card_filter_add_card_filter_not (s := P.toFinset) (ρ · < r)]
    simp

/-- If the sums of the steps of a flag with the subspace `S` are not larger than the set `P` of
basis vectors allows, and `S` has vectors `c q` with the coordinates of a unit vector outside `P`,
then these vectors span `S`, and each of them lies in the step of its basis vector. -/
theorem repr_eq_sum_of_finrank_le [DecidableEq J] {P : Finset J}
    (h : ∀ r, finrank K ↥(span K (b '' {j | r ≤ ρ j}) ⊔ S) + (P.filter (ρ · < r)).card ≤
      Fintype.card J)
    {c : {q // q ∉ P} → E} (hc : ∀ q, c q ∈ S)
    (hc' : ∀ q q' : {q // q ∉ P}, b.repr (c q) q' = if q = q' then 1 else 0) :
    (∀ s ∈ S, ∀ p, b.repr s p = ∑ q : {q // q ∉ P}, b.repr s q * b.repr (c q) p) ∧
      ∀ (q : {q // q ∉ P}) p, ρ p < ρ q → b.repr (c q) p = 0 := by
  have : FiniteDimensional K E := b.finiteDimensional_of_finite
  let L (r : ℕ) : E →ₗ[K] ({p // p ∈ P.filter (ρ · < r)} → K) := LinearMap.pi fun p =>
    b.coord p - ∑ q : {q // q ∉ P}, b.repr (c q) p • b.coord q
  have hL (r : ℕ) (w : E) (p) : L r w p =
      b.repr w p - ∑ q : {q // q ∉ P}, b.repr w q * b.repr (c q) p := by
    simp [L, LinearMap.sum_apply, mul_comm]
  have hQ (w : E) (q' : {q // q ∉ P}) :
      b.repr w q' = ∑ q : {q // q ∉ P}, b.repr w q * b.repr (c q) q' := by
    simp [hc']
  have hker (r : ℕ) : span K (b '' {j | r ≤ ρ j}) ⊔ S ≤ LinearMap.ker (L r) := by
    refine (eq_of_le_of_finrank_le (S₁ := LinearMap.ker (L r)) (fun w hw => ?_) ?_).ge
    · rw [← sub_add_cancel w (∑ q : {q // q ∉ P}, b.repr w q • c q)]
      refine add_mem (mem_sup_left (b.mem_span_image.2 fun p hp => ?_))
        (mem_sup_right (sum_mem fun q _ => smul_mem _ _ (hc q)))
      by_contra hpr
      refine Finsupp.mem_support_iff.1 hp ?_
      have e : b.repr (w - ∑ q : {q // q ∉ P}, b.repr w q • c q) p =
          b.repr w p - ∑ q : {q // q ∉ P}, b.repr w q * b.repr (c q) p := by
        simp
      rw [e]
      by_cases hpP : p ∈ P
      · rw [← hL r w ⟨p, Finset.mem_filter.2 ⟨hpP, not_le.1 hpr⟩⟩, LinearMap.mem_ker.1 hw]
        rfl
      · rw [← hQ w ⟨p, hpP⟩, sub_self]
    · have h₁ := LinearMap.finrank_range_add_finrank_ker (L r)
      have h₂ := (LinearMap.range (L r)).finrank_le
      rw [finrank_fintype_fun_eq_card, Fintype.card_coe] at h₂
      have h₃ := finrank_eq_card_basis b
      have h₄ := h r
      omega
  constructor
  · intro s hs p
    by_cases hp : p ∈ P
    · have := congrFun (LinearMap.mem_ker.1 (hker (ρ p + 1) (mem_sup_right hs)))
        ⟨p, Finset.mem_filter.2 ⟨hp, Nat.lt_succ_self _⟩⟩
      rw [hL] at this
      exact sub_eq_zero.1 this
    · exact hQ s ⟨p, hp⟩
  · intro q p hqp
    have hne : (q : J) ≠ p := fun e => hqp.ne (by rw [e])
    by_cases hp : p ∈ P
    · have := congrFun (LinearMap.mem_ker.1 (hker (ρ q) (mem_sup_left
        (subset_span ⟨(q : J), le_refl (ρ q), rfl⟩)))) ⟨p, Finset.mem_filter.2 ⟨hp, hqp⟩⟩
      rw [hL] at this
      simpa [Finsupp.single_apply, hne, Subtype.coe_inj] using this
    · rw [hc' q ⟨p, hp⟩, if_neg fun e => hne (congrArg Subtype.val e)]

end ComparisonTheorems.GeometricCanonicalBasis
