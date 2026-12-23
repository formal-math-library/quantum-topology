/-
Maximal heads in the classical and in the dual Garside structure.
-/
import Canon.Garside.Basic
import Canon.Lemmas.BraidGroup.BandPositive
import Canon.Lemmas.Coxeter.Deligne.Exhaustion
import Canon.Topology.Knot.Braid.Garside.Lattice

/-!
# Maximal heads

The maximal head of a positive element is its longest simple left divisor. The official
`BraidGroup.IsMaximalHead` takes it for the band generators and the element `δ` of the braid group.
The proof of Deligne's theorem takes it for the standard generators and the lift of the longest
element, in every Artin group of finite type. Both are the notion `IsLongestHead`, written with the
official simple elements of a group with generators `S` and an element `Δ`.

## Main results

* `Published3.Links.MaximalHead.isMaximalHead_iff`: the official maximal head.
* `Published3.Links.MaximalHead.garsideHead_eq_iff`: the head of the proof.
* `Published3.Links.MaximalHead.isMaximalHead_garsideHead_iff`: both together.
-/

namespace Published3.Links.MaximalHead

/-- The element `A` is a **longest simple left divisor** of `Q`: it is simple for the generators `S`
and the element `Δ`, it divides `Q` on the left with a positive quotient, and no simple left
divisor is longer. -/
def IsLongestHead {G : Type*} [Group G] (S : Set G) (Δ Q A : G) : Prop :=
  A ∈ Garside.simples S Δ ∧ A⁻¹ * Q ∈ Submonoid.closure S ∧
    ∀ A' ∈ Garside.simples S Δ, A'⁻¹ * Q ∈ Submonoid.closure S →
      Garside.positiveLength S A' ≤ Garside.positiveLength S A

section Band

open BraidGroup

variable {n : ℕ}

/-- The official length of a positive braid is the length for the band generators. -/
theorem positiveLength_eq (A : BraidGroup n) :
    positiveLength A = Garside.positiveLength (Set.range (bandGenerator (n := n))) A := by
  refine congrArg sInf (Set.ext fun k => ⟨?_, ?_⟩)
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w.map bandGenerator, by rw [List.length_map, hw], fun y hy => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hy
      exact ⟨a, rfl⟩, rfl⟩
  · rintro ⟨l, hl, hS, rfl⟩
    obtain ⟨w, rfl⟩ : l ∈ Set.range (List.map (bandGenerator (n := n))) := by
      rw [Set.range_list_map]
      exact hS
    exact ⟨w, by rw [← hl, List.length_map], rfl⟩

/-- **The official maximal head** is the longest simple left divisor for the band generators and
the element `δ`. -/
theorem isMaximalHead_iff {Q A : BraidGroup n} :
    IsMaximalHead Q A ↔ IsLongestHead (Set.range bandGenerator) (dualGarside n) Q A := by
  have hs : ∀ {A : BraidGroup n}, IsCanonicalFactor A ↔
      A ∈ Garside.simples (Set.range (bandGenerator (n := n))) (dualGarside n) :=
    mem_canonicalSet_iff
  simp only [IsMaximalHead, IsLeftWeighted, IsLongestHead, ← hs, ← positiveLength_eq]
  constructor
  · rintro ⟨P, rfl, hA, hP, h⟩
    refine ⟨hA, by rwa [inv_mul_cancel_left], fun A' hA' hP' => h A' _ hA' hP' (by group)⟩
  · rintro ⟨hA, hP, h⟩
    refine ⟨A⁻¹ * Q, by group, hA, hP, fun A' P' hA' hP' e => h A' hA' ?_⟩
    rw [mul_inv_cancel_left] at e
    rwa [← e, inv_mul_cancel_left]

end Band

section Artin

variable {B : Type*} (M : CoxeterMatrix B) [Fintype B] [DecidableEq B]

/-- A positive element is as long as its image only if it is the lift of the image. -/
theorem eq_positiveLift {x : M.BraidGroup}
    (hx : x ∈ Submonoid.closure (Set.range M.braidGenerator)) :
    M.toCoxeterSystem.length (CoxeterMatrix.BraidGroup.toCoxeterGroup M x) ≤ M.braidLength x ∧
      (M.braidLength x ≤ M.toCoxeterSystem.length (CoxeterMatrix.BraidGroup.toCoxeterGroup M x) →
        M.positiveLift (CoxeterMatrix.BraidGroup.toCoxeterGroup M x) = x) := by
  induction hx using Submonoid.closure_induction_left with
  | one => simp [M.braidLength_one, M.positiveLift_one]
  | mul_left y hy z hz ih =>
    obtain ⟨s, rfl⟩ := hy
    rw [map_mul, CoxeterMatrix.BraidGroup.toCoxeterGroup_braidGenerator, M.braidLength_mul,
      M.braidLength_generator]
    have h1 := M.toCoxeterSystem.length_mul_le (M.simple s)
      (CoxeterMatrix.BraidGroup.toCoxeterGroup M z)
    have h2 := M.toCoxeterSystem.length_simple s
    rw [M.toCoxeterSystem_simple] at h2
    refine ⟨by omega, fun h => ?_⟩
    rw [M.positiveLift_mul (by omega), M.positiveLift_simple, ih.2 (by omega)]

/-- The length of a positive lift as a word in the generators. -/
theorem positiveLength_positiveLift (u : M.Group) :
    Garside.positiveLength (Set.range M.braidGenerator) (M.positiveLift u) =
      M.toCoxeterSystem.length u := by
  have hl : ∀ l : List M.BraidGroup, (∀ y ∈ l, y ∈ Set.range M.braidGenerator) →
      M.braidLength l.prod = l.length := fun l => by
    induction l with
    | nil => simp [M.braidLength_one]
    | cons a l ih =>
      intro h
      obtain ⟨s, rfl⟩ := h a (by simp)
      rw [List.prod_cons, M.braidLength_mul, M.braidLength_generator,
        ih fun y hy => h y (by simp [hy]), List.length_cons]
      push_cast
      ring
  have hset : {k : ℕ | ∃ l : List M.BraidGroup, l.length = k ∧
      (∀ y ∈ l, y ∈ Set.range M.braidGenerator) ∧ l.prod = M.positiveLift u} =
      {M.toCoxeterSystem.length u} := by
    ext k
    constructor
    · rintro ⟨l, rfl, h, hp⟩
      have := hl l h
      rw [hp, M.braidLength_positiveLift] at this
      exact_mod_cast this.symm
    · rintro rfl
      obtain ⟨l, hl, hl'⟩ := M.exists_list_of_mem_positive (M.positiveLift_mem u)
      rw [M.braidLength_positiveLift] at hl'
      refine ⟨l.map M.braidGenerator, ?_, fun y hy => ?_, hl⟩
      · rw [List.length_map]
        exact_mod_cast hl'.symm
      · obtain ⟨s, -, rfl⟩ := List.mem_map.1 hy
        exact ⟨s, rfl⟩
  rw [Garside.positiveLength, hset, csInf_singleton]

variable [Finite M.Group]

/-- The simple elements of a finite-type Artin group are the lifts of the Coxeter group. -/
theorem mem_simples_iff {A : M.BraidGroup} :
    A ∈ Garside.simples (Set.range M.braidGenerator) (M.positiveLift M.longest) ↔
      ∃ u, M.positiveLift u = A := by
  constructor
  · rintro ⟨hA, hA'⟩
    have h1 := eq_positiveLift M hA
    have h2 := eq_positiveLift M hA'
    have h3 := M.braidLength_mul A (A⁻¹ * M.positiveLift M.longest)
    rw [mul_inv_cancel_left, M.braidLength_positiveLift] at h3
    have h4 := M.toCoxeterSystem.length_mul_le
      (CoxeterMatrix.BraidGroup.toCoxeterGroup M A)
      (CoxeterMatrix.BraidGroup.toCoxeterGroup M (A⁻¹ * M.positiveLift M.longest))
    rw [← map_mul, mul_inv_cancel_left, M.toCoxeterGroup_positiveLift] at h4
    exact ⟨_, h1.2 (by omega)⟩
  · rintro ⟨u, rfl⟩
    refine ⟨M.positiveLift_mem u, ?_⟩
    have h : M.positiveLift M.longest =
        M.positiveLift u * M.positiveLift (u⁻¹ * M.longest) := by
      rw [← M.positiveLift_mul (by rw [mul_inv_cancel_left]; exact (M.isPrefix_longest u).symm),
        mul_inv_cancel_left]
    rw [h, inv_mul_cancel_left]
    exact M.positiveLift_mem _

/-- **Maximal heads.** The head of an element of the Garside monoid is the longest simple left
divisor of its image in the Artin group, for the standard generators and the lift of the longest
element. -/
theorem garsideHead_eq_iff (m : M.GarsideMonoid) (u : M.Group) :
    M.garsideHead m = u ↔ IsLongestHead (Set.range M.braidGenerator) (M.positiveLift M.longest)
      (M.garsideLift m) (M.positiveLift u) := by
  -- the head is a left divisor, and the simple left divisors are its prefixes
  have hdiv : (M.positiveLift (M.garsideHead m))⁻¹ * M.garsideLift m ∈
      Submonoid.closure (Set.range M.braidGenerator) := by
    have h := congrArg M.garsideLift (M.garsideSimple_head_mul m)
    rw [map_mul, M.garsideLift_simple] at h
    rw [← h, inv_mul_cancel_left]
    exact M.mrange_garsideLift.le ⟨_, rfl⟩
  have hpre : ∀ v, (M.positiveLift v)⁻¹ * M.garsideLift m ∈
      Submonoid.closure (Set.range M.braidGenerator) → M.IsPrefix v (M.garsideHead m) := by
    intro v hv
    obtain ⟨m', hm'⟩ := M.mrange_garsideLift.ge hv
    have h : M.garsideSimple v * m' = m := M.garsideLift_injective (by
      rw [map_mul, hm', M.garsideLift_simple, mul_inv_cancel_left])
    rw [← h, M.garsideHead_simple_mul]
    exact M.isPrefix_mul ((M.isPrefix_inv_mul_longest_iff v _).1 (M.prefixMeet_right _ _))
  constructor
  · rintro rfl
    refine ⟨(mem_simples_iff M).2 ⟨_, rfl⟩, hdiv, fun A' hA' h => ?_⟩
    obtain ⟨v, rfl⟩ := (mem_simples_iff M).1 hA'
    have := hpre v h
    rw [positiveLength_positiveLift, positiveLength_positiveLift]
    unfold CoxeterMatrix.IsPrefix at this
    omega
  · rintro ⟨-, h1, h2⟩
    have h3 := h2 _ ((mem_simples_iff M).2 ⟨_, rfl⟩) hdiv
    rw [positiveLength_positiveLift, positiveLength_positiveLift] at h3
    exact ((hpre u h1).eq_of_length_le M h3).symm

/-- **One notion for two structures.** The official maximal head of a braid and the head of an
element of the Garside monoid of an Artin group are both the longest simple left divisor: the one
for the band generators and `δ`, the other for the standard generators and the lift of the longest
element. -/
theorem isMaximalHead_garsideHead_iff {n : ℕ} (Q A : BraidGroup n) (m : M.GarsideMonoid)
    (u : M.Group) :
    (BraidGroup.IsMaximalHead Q A ↔ IsLongestHead (Set.range BraidGroup.bandGenerator)
        (BraidGroup.dualGarside n) Q A) ∧
      (M.garsideHead m = u ↔ IsLongestHead (Set.range M.braidGenerator) (M.positiveLift M.longest)
        (M.garsideLift m) (M.positiveLift u)) :=
  ⟨isMaximalHead_iff, garsideHead_eq_iff M m u⟩

end Artin

end Published3.Links.MaximalHead
