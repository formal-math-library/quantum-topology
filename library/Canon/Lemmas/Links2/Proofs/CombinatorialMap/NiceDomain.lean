/-
Positive domains of nice diagrams, on darts and as domains of the official combinatorial maps.
-/
import Canon.Lemmas.FloerAnalysis.NICE.Classify
import Canon.Lemmas.Links2.Proofs.CombinatorialMap.CurveMap
import Canon.Published2.CurveMap.Domain

/-!
# Domains of nice diagrams

The proofs about nice Heegaard diagrams classify the non-negative domains of index one on the darts
of two families of circles. They count the index as a sum over the corners of bigons and over the
corners at the two generators. The official notions are the domains from `x` to `y` of a
`Published2.CurveMap`, the nice diagrams and the Maslov index by Lipshitz's formula.

The domains of the proofs are the official ones of a nice diagram, with two further conditions and
one liberty. The generators have one crossing on every circle, and a domain without boundary along
one of the two families is zero. At a crossing in only one of the generators the domain may begin or
end, so that it may run from `x` to `y` in one part and from `y` to `x` in another. This amounts to
an exchange of crossings between `x` and `y`, and the index does not change with it.

## Main results

* `Published2.Links.CurveMap.isNiceDomain_iff`
* `Published2.Links.CurveMap.indexSum_eq`, `Published2.Links.CurveMap.maslovIndex_exchange`
-/

open Equiv.Perm FloerAnalysis

namespace Published2.Links.CurveMap

variable {D V E F : Type*} [Finite D] (N : Published2.CurveMap D V E F)

/-- The region of a corner has as many corners as the walk around it has steps. -/
theorem natCard_face_eq (d : D) :
    Nat.card {d' // N.face d' = N.face d} = Function.minimalPeriod (toDartMap N).next d := by
  classical
  have : Fintype D := Fintype.ofFinite D
  have hset : {d' | N.face d' = N.face d} =
      MulAction.orbit (Subgroup.zpowers (toDartMap N).next) d := by
    ext d'
    rw [Set.mem_ofPred_eq, face_eq_iff, sameCycle_comm, MulAction.mem_orbit_iff]
    exact ⟨fun ⟨i, hi⟩ => ⟨⟨_ ^ i, i, rfl⟩, hi⟩, fun ⟨⟨_, i, rfl⟩, hi⟩ => ⟨i, hi⟩⟩
  have h := MulAction.minimalPeriod_eq_card (toDartMap N).next d
  rw [← Nat.card_eq_fintype_card, ← hset] at h
  exact h.symm

/-- The same corners belong to bigons. -/
theorem next_next_eq_iff (d : D) : (toDartMap N).next ((toDartMap N).next d) = d ↔
    Nat.card {d' // N.face d' = N.face d} = 2 := by
  have h1 : Function.minimalPeriod (toDartMap N).next d ≠ 1 := fun h => by
    have h' := (toDartMap N).colour_next d
    rw [Function.minimalPeriod_eq_one_iff_isFixedPt.1 h] at h'
    simp at h'
  rw [natCard_face_eq, ← (Nat.dvd_prime Nat.prime_two).trans (or_iff_right h1)]
  exact Function.isPeriodicPt_iff_minimalPeriod_dvd (f := (toDartMap N).next) (x := d) (n := 2)

/-- The same diagrams are nice. -/
theorem isNice_iff (w : Set F) : N.IsNice w ↔
    ∀ d, ¬ N.face d ∈ w → (toDartMap N).IsSquareAt d ∨
      (toDartMap N).next ((toDartMap N).next d) = d := by
  simp only [CurveMap.IsNice, isSquareAt_iff, next_next_eq_iff, or_comm]

/-- A set of crossings with **one crossing on every circle**, as the generators of the Floer complex
have it. The circle of a dart is found by going straight on at each crossing. -/
def IsGenerator (x : Set V) : Prop :=
  ∀ d, ∃! v, v ∈ x ∧ ∃ m : ℕ, N.vert ((toDartMap N).east^[m] d) = v

/-- The regions `w` of the basepoints of a Heegaard diagram meet **every component of the complement
of either family**: a domain that avoids them and has no boundary along one family is zero. -/
def IsPointed (w : Set F) : Prop :=
  ∀ s, s = N.first ∨ s = N.firstᶜ → ∀ g : D → ℤ, N.IsRegionConstant g →
    (∀ d, N.face d ∈ w → g d = 0) → (∀ d, N.edge d ∈ s → g (N.flip d) = g d) → g = 0

/-- The darts at a crossing. -/
theorem atVertex_iff {d d' : D} : (toDartMap N).AtVertex d d' ↔ N.vert d' = N.vert d := by
  constructor
  · have h (d : D) : N.vert (N.rot d) = N.vert d :=
      (N.vert_eq_iff _ _).2 (sameCycle_apply_left.2 (.refl _ _))
    rintro (rfl | rfl | rfl | rfl)
    exacts [rfl, h _, (h _).trans (h _), (h _).trans ((h _).trans (h _))]
  · intro h
    obtain ⟨n, rfl⟩ := ((N.vert_eq_iff _ _).1 h.symm).exists_nat_pow_eq
    clear h
    induction n with
    | zero => exact DartMap.atVertex_refl _ d
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact ih.rot

/-- The generators are those of the proofs. -/
theorem isGenerator_iff (x : Set V) : IsGenerator N x ↔
    (∀ d, ∃ m : ℕ, N.vert ((toDartMap N).east^[m] d) ∈ x) ∧
      ∀ d (m : ℕ), N.vert d ∈ x → N.vert ((toDartMap N).east^[m] d) ∈ x →
        (toDartMap N).AtVertex d ((toDartMap N).east^[m] d) := by
  simp only [atVertex_iff]
  constructor
  · intro h
    refine ⟨fun d => ?_, fun d m h0 hm => ?_⟩
    · obtain ⟨_, ⟨hv, m, rfl⟩, -⟩ := h d
      exact ⟨m, hv⟩
    · exact (h d).unique ⟨hm, m, rfl⟩ ⟨h0, 0, rfl⟩
  · rintro ⟨h1, h2⟩ d
    obtain ⟨m, hm⟩ := h1 d
    refine ⟨_, ⟨hm, m, rfl⟩, ?_⟩
    rintro _ ⟨hn, n, rfl⟩
    obtain h | h := le_total m n
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
      rw [Function.iterate_add_apply] at hn ⊢
      exact h2 _ k hm hn
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
      rw [Function.iterate_add_apply] at hm ⊢
      exact (h2 _ k hn hm).symm

/-- The components of the complements have the basepoints that the proofs ask for. -/
theorem isPointed_iff (w : Set F) : IsPointed N w ↔
    ∀ (e : Bool) (g : D → ℤ), (toDartMap N).IsFaceConstant g → (∀ d, N.face d ∈ w → g d = 0) →
      (∀ d, (toDartMap N).colour d = e → g ((toDartMap N).flip d) = g d) → g = 0 := by
  have ht (d : D) : (toDartMap N).colour d = false ↔ N.edge d ∈ N.firstᶜ := by
    rw [Set.mem_compl_iff, ← colour_toDartMap, Bool.not_eq_true]
  simp only [isFaceConstant_iff, Bool.forall_bool, ht, colour_toDartMap]
  exact ⟨fun h => ⟨h _ (.inr rfl), h _ (.inl rfl)⟩, fun h s hs => by
    obtain rfl | rfl := hs
    exacts [h.2, h.1]⟩

/-- The integer `s` is zero when `a` and `b` are equivalent, and a sign when they are not. -/
private def IsSign (a b : Prop) (s : ℤ) : Prop :=
  (a ↔ b) ∧ s = 0 ∨ ¬ (a ↔ b) ∧ (s = 1 ∨ s = -1)

private theorem IsSign.or_iff {a b : Prop} {s : ℤ} (h : IsSign a b s) :
    (a ∧ b ∨ s = 1) ∨ (a ∧ b ∨ s = -1) ↔ a ∨ b := by
  unfold IsSign at h
  grind

private theorem and_iff_of_sign {a b : Prop} {s : ℤ} :
    (a ∧ b ∨ s = 1) ∧ (a ∧ b ∨ s = -1) ↔ a ∧ b := by
  grind

open Classical in
private theorem IsSign.neg_eq {a b : Prop} {s : ℤ} (h : IsSign a b s) :
    -s = (if a ∧ b ∨ s = -1 then 1 else 0) - if a ∧ b ∨ s = 1 then 1 else 0 := by
  unfold IsSign at h
  grind

open Classical in
private theorem isSign_of_exchange {a b a' b' : Prop} {s : ℤ} (hu : a' ∨ b' ↔ a ∨ b)
    (hi : a' ∧ b' ↔ a ∧ b) (h : s = (if a' then 1 else 0) - (if b' then 1 else 0) ∨
      -s = (if a' then 1 else 0) - if b' then 1 else 0) : IsSign a b s := by
  unfold IsSign
  grind

/-- The alternating sum of the coefficients of a domain around the crossing of a dart. -/
private def defect (f : D → ℤ) (d : D) : ℤ :=
  f d + f (N.rot (N.rot d)) - f (N.rot d) - f (N.rot (N.rot (N.rot d)))

private theorem defect_rot (f : D → ℤ) (d : D) : defect N f (N.rot d) = -defect N f d := by
  rw [defect, defect, N.rot_four]
  ring

private theorem vert_rot (d : D) : N.vert (N.rot d) = N.vert d :=
  (N.vert_eq_iff _ _).2 (sameCycle_apply_left.2 (.refl _ _))

/-- The darts of the first family at one crossing have the same alternating sum. -/
private theorem defect_congr (f : D → ℤ) {d d' : D} (hd : N.edge d ∈ N.first)
    (hd' : N.edge d' ∈ N.first) (he : N.vert d' = N.vert d) : defect N f d' = defect N f d := by
  obtain rfl | rfl | rfl | rfl := (atVertex_iff N).2 he
  · rfl
  · exact absurd hd ((N.edge_rot_mem_iff d).1 hd')
  · exact (defect_rot N f (N.rot d)).trans (by rw [defect_rot, neg_neg])
  · refine absurd hd' (mt (N.edge_rot_mem_iff (N.rot (N.rot d))).1 (not_not.2 ?_))
    exact (N.edge_rot_mem_iff _).2 (mt (N.edge_rot_mem_iff d).1 (not_not.2 hd))

/-- Every crossing has a dart of the first family. -/
private theorem exists_first (v : V) : ∃ d, N.vert d = v ∧ N.edge d ∈ N.first := by
  obtain ⟨d, rfl⟩ := N.vert_surjective v
  by_cases hd : N.edge d ∈ N.first
  exacts [⟨d, rfl, hd⟩, ⟨N.rot d, vert_rot N d, (N.edge_rot_mem_iff d).2 hd⟩]

open Classical in
/-- The alternating sums are signs at the crossings in exactly one of `x` and `y`, and zero at the
others, if and only if they are those of the boundary `y' - x'` for an exchange of `x` and `y`. -/
private theorem isSign_iff (x y : Set V) (f : D → ℤ) :
    (∀ d, IsSign (N.vert d ∈ x) (N.vert d ∈ y) (defect N f d)) ↔
      ∃ x' y', x' ∪ y' = x ∪ y ∧ x' ∩ y' = x ∩ y ∧ ∀ d, N.edge d ∈ N.first →
        f (N.rot d) + f (N.rot (N.rot (N.rot d))) - f d - f (N.rot (N.rot d)) =
          (if N.vert d ∈ y' then 1 else 0) - if N.vert d ∈ x' then 1 else 0 := by
  constructor
  · intro h
    let z (e : ℤ) : Set V :=
      {v | v ∈ x ∧ v ∈ y ∨ ∃ d, N.vert d = v ∧ N.edge d ∈ N.first ∧ defect N f d = e}
    have hz (e : ℤ) {d : D} (hd : N.edge d ∈ N.first) :
        N.vert d ∈ z e ↔ N.vert d ∈ x ∧ N.vert d ∈ y ∨ defect N f d = e :=
      or_congr Iff.rfl
        ⟨fun ⟨_, h1, h2, h3⟩ => (defect_congr N f hd h2 h1).symm.trans h3, fun h => ⟨d, rfl, hd, h⟩⟩
    refine ⟨z 1, z (-1), Set.ext fun v => ?_, Set.ext fun v => ?_, fun d hd => ?_⟩
    · obtain ⟨d, rfl, hd⟩ := exists_first N v
      rw [Set.mem_union, hz _ hd, hz _ hd, (h d).or_iff, Set.mem_union]
    · obtain ⟨d, rfl, hd⟩ := exists_first N v
      rw [Set.mem_inter_iff, hz _ hd, hz _ hd, and_iff_of_sign, Set.mem_inter_iff]
    · have := (h d).neg_eq
      simp only [← hz _ hd] at this
      refine Eq.trans (by rw [defect]; ring) (this.trans ?_)
      congr!
  · rintro ⟨x', y', hu, hi, h⟩ d
    refine isSign_of_exchange (Set.ext_iff.1 hu (N.vert d)) (Set.ext_iff.1 hi (N.vert d)) ?_
    by_cases hd : N.edge d ∈ N.first
    · have := h d hd
      exact .inl (by rw [defect]; linarith)
    · have := h (N.rot d) ((N.edge_rot_mem_iff d).2 hd)
      rw [N.rot_four, vert_rot] at this
      exact .inr (by rw [defect]; linarith)

/-- **Domains of nice diagrams.** The non-negative domains from `x` to `y` of the proofs are the
official domains of a nice diagram from `x'` to `y'`, for the sets `x'` and `y'` that arise from `x`
and `y` by an exchange of crossings. Here `x` and `y` have one crossing on every circle, and every
component of the complement of either family has a basepoint. -/
theorem isNiceDomain_iff (w : Set F) (x y : Set V) (f : D → ℤ) :
    (toDartMap N).IsNiceDomain (N.face · ∈ w) (N.vert · ∈ x) (N.vert · ∈ y) f ↔
      N.IsNice w ∧ IsPointed N w ∧ IsGenerator N x ∧ IsGenerator N y ∧ 0 ≤ f ∧
        ∃ x' y', x' ∪ y' = x ∪ y ∧ x' ∩ y' = x ∩ y ∧ N.IsConnectingDomain w x' y' f := by
  rw [isNice_iff, isPointed_iff, isGenerator_iff, isGenerator_iff]
  constructor
  · intro h
    obtain ⟨x', y', hu, hi, hb⟩ := (isSign_iff N x y f).1 fun d => by
      by_cases hd : N.vert d ∈ x ↔ N.vert d ∈ y
      · have hb := (CurveMap.isBalancedAt_vert N f d).1 ((balanced_iff N f d).1 (h.balanced d hd))
        exact .inl ⟨hd, by rw [defect]; linarith⟩
      · exact .inr ⟨hd, h.defect d hd⟩
    exact ⟨h.nice, h.eq_zero_of_no_jump, ⟨h.fst_line, h.fst_unique⟩, ⟨h.snd_line, h.snd_unique⟩,
      h.nonneg, x', y', hu, hi, (isFaceConstant_iff N f).1 h.faceConstant, h.zero_of_marked,
      fun v => by
        obtain ⟨d, rfl, hd⟩ := exists_first N v
        exact (CurveMap.firstBoundary_vert N f hd).trans (hb d hd)⟩
  · rintro ⟨h1, h2, ⟨h3, h4⟩, ⟨h5, h6⟩, h7, x', y', hu, hi, h⟩
    have hs := (isSign_iff N x y f).2 ⟨x', y', hu, hi, fun d hd =>
      (CurveMap.firstBoundary_vert N f hd).symm.trans (h.boundary _)⟩
    refine ⟨(isFaceConstant_iff N f).2 h.isRegionConstant, h7, h.eq_zero, h1, h2,
      fun d => by rw [← vert_rot N d]; rfl, fun d => by rw [← vert_rot N d]; rfl, h3, h5, h4, h6,
      fun d hd => ?_, fun d hd => ?_⟩
    · have := ((hs d).resolve_right fun h => h.1 hd).2
      rw [defect] at this
      rw [balanced_iff, CurveMap.isBalancedAt_vert]
      linarith
    · exact ((hs d).resolve_left fun h => hd h.1).2

/-- The sum of the proofs is four times the Maslov index, for every function that is zero on the
marked regions of a nice diagram, and so for every domain in it. -/
theorem indexSum_eq [Fintype D] {w : Set F} (hw : N.IsNice w) (x y : Set V) {f : D → ℤ}
    (hf : ∀ d, N.face d ∈ w → f d = 0) :
    ((toDartMap N).indexSum (N.vert · ∈ x) (N.vert · ∈ y) f : ℚ) = 4 * N.maslovIndex x y f := by
  classical
  have he : 4 * N.eulerMeasure f =
      ∑ d with (toDartMap N).next ((toDartMap N).next d) = d, (f d : ℚ) := by
    rw [CurveMap.eulerMeasure, finsum_eq_sum_of_fintype, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [next_next_eq_iff]
    by_cases hd : N.face d ∈ w
    · simp [hf d hd]
    · obtain h | h := hw d hd
      · rw [if_pos h, h]
        norm_num
        ring
      · rw [CurveMap.IsSquareAt] at h
        rw [h]
        norm_num
  have hp (z : Set V) : 4 * N.pointMeasure z f = ∑ d with N.vert d ∈ z, (f d : ℚ) := by
    rw [CurveMap.pointMeasure, finsum_eq_sum_of_fintype, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [finsum_eq_if]
    split_ifs <;> ring
  rw [CurveMap.maslovIndex, mul_add, mul_add, he, hp, hp, DartMap.indexSum]
  push_cast
  congr!

/-- An exchange of crossings between `x` and `y` does not change the Maslov index. -/
theorem maslovIndex_exchange {x y x' y' : Set V} (hu : x' ∪ y' = x ∪ y) (hi : x' ∩ y' = x ∩ y)
    (f : D → ℤ) : N.maslovIndex x' y' f = N.maslovIndex x y f := by
  have h (a b : Set V) : N.pointMeasure a f + N.pointMeasure b f =
      N.pointMeasure (a ∪ b) f + N.pointMeasure (a ∩ b) f :=
    (finsum_mem_union_inter (s := N.vert ⁻¹' a) (t := N.vert ⁻¹' b) (Set.toFinite _)
      (Set.toFinite _)).symm
  rw [CurveMap.maslovIndex, CurveMap.maslovIndex, add_assoc, add_assoc, h x', h x, hu, hi]

end Published2.Links.CurveMap
