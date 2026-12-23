import Canon.Lemmas.Diagram.Adequate
import Canon.Lemmas.Khovanov.Torsion.ExtremeEdge
import Canon.Lemmas.Khovanov.Torsion.Pairing
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Sym.Sym2

/-!
# Two-torsion from cycles of the all-`A` state graph

Let `D` be an `A`-adequate diagram and `C` a set of crossings that meets every circle of the
all-`A` state an even number of times, that is, a cycle modulo two of the state graph.  If `C` is
odd, there is a class of order two in height `1` of the bracket, in the second lowest degree.  If
`C` is even, not empty, and no two of its crossings join the same pair of circles, there is one in
height `2`, in the third lowest degree.

## Main statements

* `KhovanovB.hasTwoTorsionPairing_of_odd`: an odd cycle.
* `KhovanovB.hasTwoTorsionPairing_of_even`: an even cycle without parallel edges.
* `KhovanovB.exists_hasTwoTorsionPairing_of_cycle`: a nonempty cycle without parallel edges.
-/

namespace KhovanovB

open Diagram CubeCommutes

variable {D : PD}

/-- The state of the empty set is the all-`A` state. -/
theorem trueState_empty : trueState D ∅ = fun _ => false :=
  funext fun _ => trueState_eq_false (Finset.notMem_empty _)

/-- The differential of a sum of basis chains. -/
theorem differential_sum_single {ι : Type*} (s : Finset ι) (f : ι → EnhancedState D)
    (t : EnhancedState D) :
    differential ℤ D (∑ i ∈ s, Pi.single (f i) (1 : ℤ)) t = ∑ i ∈ s, incidence D (f i) t := by
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [differential_apply, Fintype.sum_eq_single (f i) fun x hx => by
    rw [Pi.single_eq_of_ne hx, zero_mul], Pi.single_eq_same, one_mul, Int.cast_id]

/-- The value of a sum of basis chains on a chain. -/
theorem sum_mul_sum_single {ι : Type*} (s : Finset ι) (f : ι → EnhancedState D)
    (g : EnhancedState D → ℤ) :
    ∑ t, g t * (∑ i ∈ s, Pi.single (f i) (1 : ℤ) : EnhancedState D → ℤ) t =
      ∑ i ∈ s, g (f i) := by
  simp only [Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_eq_single (f i) fun x hx => by rw [Pi.single_eq_of_ne hx, mul_zero],
    Pi.single_eq_same, mul_one]

/-- A sum of basis chains of one bidegree lies in it. -/
theorem sum_single_mem_bracketPiece {ι : Type*} (s : Finset ι) (f : ι → EnhancedState D) {i j : ℤ}
    (h : ∀ k ∈ s, (f k).height = i ∧ (f k).qDegree = j) :
    (∑ k ∈ s, Pi.single (f k) (1 : ℤ)) ∈ bracketPiece ℤ D i j := by
  refine Submodule.sum_mem _ fun k hk x hx => ?_
  rcases eq_or_ne x (f k) with rfl | hne
  · exact h k hk
  · exact absurd (Pi.single_eq_of_ne hne _) hx

/-- An indicator of one of two different points is the sum of their indicators. -/
theorem ite_or_eq_add {α : Type*} [DecidableEq α] {p q : α} (h : p ≠ q) (w : α) :
    (if w = p ∨ w = q then (1 : ZMod 2) else 0) =
      (if p = w then 1 else 0) + (if q = w then 1 else 0) := by
  by_cases h1 : p = w
  · subst h1; simp [h.symm]
  · by_cases h2 : q = w
    · subst h2; simp [h1]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

section Adequate

variable (hD : IsMergeSplit D)
  (hA : ∀ c : D.Crossing,
    D.dartCircle (trueState D ∅) (c, 0) ≠ D.dartCircle (trueState D ∅) (c, 2))

include hD hA in
/-- One 1-smoothing in an `A`-adequate diagram leaves one circle less. -/
theorem card_circle_singleton (a : D.Crossing) :
    Fintype.card (D.Circle (trueState D {a})) + 1 = Fintype.card (D.Circle (trueState D ∅)) := by
  have h := card_circle_update_of_ne hD (trueState_eq_false (Finset.notMem_empty a)) (hA a)
  rw [update_trueState] at h
  exact h

include hD hA in
/-- After the 1-smoothing at `a` the circles through another crossing `b` coincide exactly when
`b` joins the same two circles of the all-`A` state as `a`. -/
theorem dartCircle_singleton_eq_iff (a b : D.Crossing) :
    D.dartCircle (trueState D {a}) (b, 0) = D.dartCircle (trueState D {a}) (b, 2) ↔
      s(D.dartCircle (trueState D ∅) (a, 0), D.dartCircle (trueState D ∅) (a, 2)) =
        s(D.dartCircle (trueState D ∅) (b, 0), D.dartCircle (trueState D ∅) (b, 2)) := by
  have h := (refines_of_ne hD (trueState_eq_false (Finset.notMem_empty a)) (hA a)).2.2
    (D.edgeOf (b, 0)) (D.edgeOf (b, 2))
  rw [update_trueState] at h
  refine Iff.trans h ?_
  have hb := hA b
  change D.circleOf (trueState D ∅) (D.edgeOf (b, 0)) ≠
    D.circleOf (trueState D ∅) (D.edgeOf (b, 2)) at hb
  rw [Sym2.eq_iff]
  constructor
  · rintro (h' | ⟨h1 | h1, h2 | h2⟩)
    · exact absurd h' hb
    · exact absurd (h1.trans h2.symm) hb
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h2.symm, h1.symm⟩
    · exact absurd (h1.trans h2.symm) hb
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inr ⟨Or.inl h1.symm, Or.inr h2.symm⟩
    · exact Or.inr ⟨Or.inr h2.symm, Or.inl h1.symm⟩

include hD hA in
/-- **An odd cycle of the all-`A` state graph.** -/
theorem hasTwoTorsionPairing_of_odd (C : Finset D.Crossing) (hC : Odd C.card)
    (hdeg : ∀ u, ∑ c ∈ C, ((if D.dartCircle (trueState D ∅) (c, 0) = u then (1 : ZMod 2) else 0) +
      (if D.dartCircle (trueState D ∅) (c, 2) = u then 1 else 0)) = 0) :
    HasTwoTorsionPairing D 1 (2 - (Fintype.card (D.Circle (trueState D ∅)) : ℤ)) := by
  have hy : (∑ v, Pi.single (oneAt (trueState D ∅) v) (1 : ℤ)) ∈
      bracketPiece ℤ D (1 - 1) (2 - (Fintype.card (D.Circle (trueState D ∅)) : ℤ)) :=
    sum_single_mem_bracketPiece _ _ fun v _ => by
      rw [qDegree_oneAt, height_of_state_eq (x := oneAt (trueState D ∅) v) (T := ∅) rfl]
      simp
  have hu : ∀ c ∈ C, (allX (trueState D {c})).height = 1 ∧
      (allX (trueState D {c})).qDegree = 2 - (Fintype.card (D.Circle (trueState D ∅)) : ℤ) := by
    intro c _
    rw [qDegree_allX, height_of_state_eq (x := allX (trueState D {c})) (T := {c}) rfl]
    have := card_circle_singleton hD hA c
    simp
    omega
  have hval : ∀ c : D.Crossing,
      differential ℤ D (∑ v, Pi.single (oneAt (trueState D ∅) v) (1 : ℤ))
        (allX (trueState D {c})) = 2 := by
    intro c
    have h := sum_incidence_oneAt_allX hD (trueState_eq_false (Finset.notMem_empty c)) (hA c)
    rw [update_trueState, edgeSign_trueState_empty, mul_one] at h
    rw [differential_sum_single]
    exact h
  refine ⟨_, hy, _, sum_single_mem_bracketPiece C (fun c => allX (trueState D {c})) hu,
    ?_, ?_, ?_⟩
  · intro t
    by_cases ht : differential ℤ D (∑ v, Pi.single (oneAt (trueState D ∅) v) (1 : ℤ)) t = 0
    · rw [ht]; exact dvd_zero _
    · obtain ⟨h1, h2⟩ := hD.differential_mem_bracketPiece ℤ hy t ht
      obtain ⟨T, hT, hTs⟩ := exists_state_eq_trueState (x := t) (k := 1) (by simpa using h1)
      obtain ⟨c, rfl⟩ := Finset.card_eq_one.1 hT
      have htX : t = allX (trueState D {c}) := by
        obtain ⟨s, l⟩ := t
        obtain rfl : s = trueState D {c} := hTs
        refine eq_allX_of_qDegree _ l ?_
        have := card_circle_singleton hD hA c
        omega
      rw [htX, hval]
  · intro x
    rw [sum_mul_sum_single C (fun c => allX (trueState D {c})) (incidence D x)]
    by_cases hx : ∑ c ∈ C, incidence D x (allX (trueState D {c})) = 0
    · rw [hx]; exact dvd_zero _
    obtain ⟨c₁, hc₁, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    obtain ⟨h1, h2⟩ := hD.incidence_ne_zero hne
    rw [(hu c₁ hc₁).1] at h1
    rw [(hu c₁ hc₁).2] at h2
    obtain ⟨T, hT, hTs⟩ := exists_state_eq_trueState (x := x) (k := 0) (by simp; omega)
    rw [Finset.card_eq_zero] at hT
    subst hT
    obtain ⟨s, l⟩ := x
    obtain rfl : s = trueState D ∅ := hTs
    obtain ⟨v, hv⟩ := exists_eq_oneAt_of_qDegree (trueState D ∅) l (by omega)
    rw [hv]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1
    rw [Int.cast_sum, ← hdeg v]
    refine Finset.sum_congr rfl fun c _ => ?_
    have h := incidence_oneAt_allX hD (trueState_eq_false (Finset.notMem_empty c)) (hA c) v
    rw [update_trueState, insert_empty_eq] at h
    rw [h, ← ite_or_eq_add (hA c) v]
    split <;> simp [edgeSign_cast_zmod_two]
  · rw [sum_mul_sum_single C (fun c => allX (trueState D {c}))]
    simp only [hval, Finset.sum_const, nsmul_eq_mul]
    obtain ⟨k, hk⟩ := hC
    omega

include hD in
/-- The sum of the entries into a state over two merged crossings. -/
theorem sum_incidence_pair_allX {a b : D.Crossing} (hab : a ≠ b)
    (h : D.dartCircle (trueState D {a}) (b, 0) ≠ D.dartCircle (trueState D {a}) (b, 2)) :
    ∑ v, incidence D (oneAt (trueState D {a}) v) (allX (trueState D {a, b})) =
      2 * edgeSign (trueState D {a}) b := by
  have hb : trueState D {a} b = false := trueState_eq_false (by simp [hab.symm])
  have h1 := sum_incidence_oneAt_allX hD hb h
  rw [update_trueState, Finset.pair_comm] at h1
  exact h1

include hD in
/-- The sum of the entries into a state over two crossings that join the same circles. -/
theorem sum_incidence_pair_oneAt {a b : D.Crossing} (hab : a ≠ b)
    (h : D.dartCircle (trueState D {a}) (b, 0) = D.dartCircle (trueState D {a}) (b, 2))
    (w : D.Circle (trueState D {a, b})) :
    ∑ v, incidence D (oneAt (trueState D {a}) v) (oneAt (trueState D {a, b}) w) =
      edgeSign (trueState D {a}) b := by
  have hb : trueState D {a} b = false := trueState_eq_false (by simp [hab.symm])
  revert w
  rw [Finset.pair_comm, ← update_trueState]
  exact fun w => sum_incidence_oneAt_oneAt hD hb h w

include hD hA in
/-- Two 1-smoothings at crossings that join different pairs of circles leave two circles less. -/
theorem card_circle_pair_of_ne {a b : D.Crossing} (hab : a ≠ b)
    (h : D.dartCircle (trueState D {a}) (b, 0) ≠ D.dartCircle (trueState D {a}) (b, 2)) :
    Fintype.card (D.Circle (trueState D {a, b})) + 2 = Fintype.card (D.Circle (trueState D ∅)) := by
  have hb : trueState D {a} b = false := trueState_eq_false (by simp [hab.symm])
  have h1 := card_circle_update_of_ne hD hb h
  rw [update_trueState, Finset.pair_comm] at h1
  have := card_circle_singleton hD hA a
  omega

include hD hA in
/-- Two 1-smoothings at crossings that join the same circles keep the number of circles. -/
theorem card_circle_pair_of_eq {a b : D.Crossing} (hab : a ≠ b)
    (h : D.dartCircle (trueState D {a}) (b, 0) = D.dartCircle (trueState D {a}) (b, 2)) :
    Fintype.card (D.Circle (trueState D {a, b})) = Fintype.card (D.Circle (trueState D ∅)) := by
  have hb : trueState D {a} b = false := trueState_eq_false (by simp [hab.symm])
  have h1 := card_circle_update_of_eq hD hb h
  rw [update_trueState, Finset.pair_comm] at h1
  have := card_circle_singleton hD hA a
  omega

include hD hA in
/-- **An even cycle of the all-`A` state graph without parallel edges.** -/
theorem hasTwoTorsionPairing_of_even (C : Finset D.Crossing) (hne : C.Nonempty)
    (hC : Even C.card)
    (hpar : ∀ a ∈ C, ∀ b ∈ C,
      s(D.dartCircle (trueState D ∅) (a, 0), D.dartCircle (trueState D ∅) (a, 2)) =
        s(D.dartCircle (trueState D ∅) (b, 0), D.dartCircle (trueState D ∅) (b, 2)) → a = b)
    (hdeg : ∀ u, ∑ c ∈ C, ((if D.dartCircle (trueState D ∅) (c, 0) = u then (1 : ZMod 2) else 0) +
      (if D.dartCircle (trueState D ∅) (c, 2) = u then 1 else 0)) = 0) :
    HasTwoTorsionPairing D 2 (4 - (Fintype.card (D.Circle (trueState D ∅)) : ℤ)) := by
  obtain ⟨c₀, hc₀⟩ := hne
  set V : ℤ := (Fintype.card (D.Circle (trueState D ∅)) : ℤ) with hV
  set S : Finset D.Crossing := Finset.univ.filter fun c =>
    s(D.dartCircle (trueState D ∅) (c, 0), D.dartCircle (trueState D ∅) (c, 2)) =
      s(D.dartCircle (trueState D ∅) (c₀, 0), D.dartCircle (trueState D ∅) (c₀, 2)) with hS
  have hnon : ∀ a ∈ C, ∀ b ∈ C, a ≠ b →
      D.dartCircle (trueState D {a}) (b, 0) ≠ D.dartCircle (trueState D {a}) (b, 2) :=
    fun a ha b hb hab h =>
      hab (hpar a ha b hb ((dartCircle_singleton_eq_iff hD hA a b).1 h))
  have hy : (∑ p ∈ S.sigma fun c => (Finset.univ : Finset (D.Circle (trueState D {c}))),
      Pi.single (oneAt (trueState D {p.1}) p.2) (1 : ℤ)) ∈ bracketPiece ℤ D (2 - 1) (4 - V) := by
    refine sum_single_mem_bracketPiece _ _ fun p _ => ?_
    rw [qDegree_oneAt, height_of_state_eq (x := oneAt (trueState D {p.1}) p.2) (T := {p.1}) rfl]
    have := card_circle_singleton hD hA p.1
    simp
    omega
  have hu : ∀ T ∈ C.powersetCard 2, (allX (trueState D T)).height = 2 ∧
      (allX (trueState D T)).qDegree = 4 - V := by
    intro T hT
    obtain ⟨hTC, hT2⟩ := Finset.mem_powersetCard.1 hT
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hT2
    have := card_circle_pair_of_ne hD hA hab
      (hnon a (hTC (by simp)) b (hTC (by simp)) hab)
    rw [qDegree_allX, height_of_state_eq (x := allX (trueState D {a, b})) (T := {a, b}) rfl, hT2]
    simp
    omega
  -- the boundary of the chain on a state with two 1-smoothings
  have hpair : ∀ a b : D.Crossing, a ≠ b → ∀ t : EnhancedState D, t.state = trueState D {a, b} →
      differential ℤ D (∑ p ∈ S.sigma fun c => (Finset.univ : Finset (D.Circle (trueState D {c}))),
          Pi.single (oneAt (trueState D {p.1}) p.2) (1 : ℤ)) t =
        (if a ∈ S then ∑ v, incidence D (oneAt (trueState D {a}) v) t else 0) +
          (if b ∈ S then ∑ v, incidence D (oneAt (trueState D {b}) v) t else 0) := by
    intro a b hab t ht
    rw [differential_sum_single, Finset.sum_sigma]
    rw [← Fintype.sum_ite_mem S]
    refine Fintype.sum_eq_add a b hab ?_
    rintro c ⟨hca, hcb⟩
    split
    · refine Finset.sum_eq_zero fun v _ => ?_
      by_contra h
      obtain ⟨k, -, hk⟩ := exists_insert_of_incidence_ne_zero
        (x := oneAt (trueState D {c}) v) (T := {c}) rfl ht h
      have : c ∈ ({a, b} : Finset D.Crossing) := by rw [hk]; simp
      simp [hca, hcb] at this
    · rfl
  have hcast : ∀ (T : Finset D.Crossing), T ∈ C.powersetCard 2 → ∃ g : ℤ,
      differential ℤ D (∑ p ∈ S.sigma fun c => (Finset.univ : Finset (D.Circle (trueState D {c}))),
          Pi.single (oneAt (trueState D {p.1}) p.2) (1 : ℤ)) (allX (trueState D T)) = 2 * g ∧
        (g : ZMod 2) = if c₀ ∈ T then 1 else 0 := by
    intro T hT
    obtain ⟨hTC, hT2⟩ := Finset.mem_powersetCard.1 hT
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hT2
    have ha : a ∈ C := hTC (by simp)
    have hb : b ∈ C := hTC (by simp)
    have hmem : ∀ c ∈ C, (c ∈ S ↔ c = c₀) := fun c hc => by
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hpar c hc c₀ hc₀, fun h => by rw [h]⟩
    have hc₀S : c₀ ∈ S := (hmem c₀ hc₀).2 rfl
    have hA' := sum_incidence_pair_allX hD hab (hnon a ha b hb hab)
    have hB' := sum_incidence_pair_allX hD hab.symm (hnon b hb a ha hab.symm)
    rw [Finset.pair_comm b a] at hB'
    rw [hpair a b hab _ rfl, hA', hB']
    refine ⟨(if a ∈ S then edgeSign (trueState D {a}) b else 0) +
      (if b ∈ S then edgeSign (trueState D {b}) a else 0), ?_, ?_⟩
    · split <;> split <;> ring
    · by_cases h1 : a = c₀
      · have h2 : b ≠ c₀ := fun h => hab (h1.trans h.symm)
        simp [hmem b hb, h1, h2, hc₀S, edgeSign_cast_zmod_two]
      · by_cases h2 : b = c₀
        · simp [hmem a ha, h1, h2, hc₀S, edgeSign_cast_zmod_two]
        · simp [hmem a ha, hmem b hb, h1, h2, Ne.symm h1, Ne.symm h2]
  have hfilter : ∀ c ∈ C, (C.powersetCard 2).filter (fun T => c ∈ T) =
      (C.erase c).image fun b => {c, b} := by
    intro c hc
    ext T
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨⟨hTC, hT2⟩, hcT⟩
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hT2
      rcases Finset.mem_insert.1 hcT with rfl | h
      · exact ⟨b, ⟨hab.symm, hTC (by simp)⟩, rfl⟩
      · rw [Finset.mem_singleton] at h
        subst h
        exact ⟨a, ⟨hab, hTC (by simp)⟩, Finset.pair_comm _ _⟩
    · rintro ⟨b, ⟨hbc, hb⟩, rfl⟩
      exact ⟨⟨Finset.insert_subset hc (Finset.singleton_subset_iff.2 hb),
        Finset.card_pair hbc.symm⟩, by simp⟩
  have hinj : ∀ c : D.Crossing, Set.InjOn (fun b => ({c, b} : Finset D.Crossing))
      (C.erase c : Set D.Crossing) := by
    intro c a ha b _ h
    have hac : a ≠ c := (Finset.mem_erase.1 ha).1
    have : a ∈ ({c, b} : Finset D.Crossing) := by
      rw [← show ({c, a} : Finset D.Crossing) = {c, b} from h]; simp
    simpa [hac] using this
  refine ⟨_, hy, _,
    sum_single_mem_bracketPiece (C.powersetCard 2) (fun T => allX (trueState D T)) hu, ?_, ?_, ?_⟩
  · intro t
    by_cases ht : differential ℤ D (∑ p ∈ S.sigma fun c =>
        (Finset.univ : Finset (D.Circle (trueState D {c}))),
        Pi.single (oneAt (trueState D {p.1}) p.2) (1 : ℤ)) t = 0
    · rw [ht]; exact dvd_zero _
    obtain ⟨h1, h2⟩ := hD.differential_mem_bracketPiece ℤ hy t ht
    obtain ⟨T, hT, hTs⟩ := exists_state_eq_trueState (x := t) (k := 2) (by simpa using h1)
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hT
    obtain ⟨s, l⟩ := t
    obtain rfl : s = trueState D {a, b} := hTs
    rw [hpair a b hab _ rfl]
    by_cases hp : D.dartCircle (trueState D {a}) (b, 0) = D.dartCircle (trueState D {a}) (b, 2)
    · have hSab : a ∈ S ↔ b ∈ S := by
        simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and,
          (dartCircle_singleton_eq_iff hD hA a b).1 hp]
      have hp' := (dartCircle_singleton_eq_iff hD hA b a).2
        ((dartCircle_singleton_eq_iff hD hA a b).1 hp).symm
      obtain ⟨w, hw⟩ := exists_eq_oneAt_of_qDegree (trueState D {a, b}) l (by
        have := card_circle_pair_of_eq hD hA hab hp
        omega)
      rw [hw]
      have hB : ∀ w : D.Circle (trueState D {a, b}),
          ∑ v, incidence D (oneAt (trueState D {b}) v) (oneAt (trueState D {a, b}) w) =
            edgeSign (trueState D {b}) a := by
        rw [Finset.pair_comm]
        exact fun w => sum_incidence_pair_oneAt hD hab.symm hp' w
      rw [sum_incidence_pair_oneAt hD hab hp w, hB w]
      by_cases haS : a ∈ S
      · rw [if_pos haS, if_pos (hSab.1 haS), edgeSign_singleton_add hab]; exact dvd_zero _
      · rw [if_neg haS, if_neg (fun h => haS (hSab.2 h))]; simp
    · have hp' : D.dartCircle (trueState D {b}) (a, 0) ≠ D.dartCircle (trueState D {b}) (a, 2) :=
        fun h => hp ((dartCircle_singleton_eq_iff hD hA a b).2
          ((dartCircle_singleton_eq_iff hD hA b a).1 h).symm)
      have hw : (⟨trueState D {a, b}, l⟩ : EnhancedState D) = allX (trueState D {a, b}) :=
        eq_allX_of_qDegree _ l (by
          have := card_circle_pair_of_ne hD hA hab hp
          omega)
      have hB := sum_incidence_pair_allX hD hab.symm hp'
      rw [Finset.pair_comm b a] at hB
      rw [hw, sum_incidence_pair_allX hD hab hp, hB]
      exact dvd_add (by split <;> simp) (by split <;> simp)
  · intro x
    rw [sum_mul_sum_single (C.powersetCard 2) (fun T => allX (trueState D T)) (incidence D x)]
    by_cases hx : ∑ T ∈ C.powersetCard 2, incidence D x (allX (trueState D T)) = 0
    · rw [hx]; exact dvd_zero _
    obtain ⟨T₁, hT₁, hne₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    obtain ⟨h1, h2⟩ := hD.incidence_ne_zero hne₁
    rw [(hu T₁ hT₁).1] at h1
    rw [(hu T₁ hT₁).2] at h2
    obtain ⟨T', hT', hTs⟩ := exists_state_eq_trueState (x := x) (k := 1) (by simp; omega)
    obtain ⟨c, rfl⟩ := Finset.card_eq_one.1 hT'
    obtain ⟨s, l⟩ := x
    obtain rfl : s = trueState D {c} := hTs
    obtain ⟨w, hw⟩ := exists_eq_oneAt_of_qDegree (trueState D {c}) l (by
      have := card_circle_singleton hD hA c
      omega)
    rw [hw] at hne₁ ⊢
    have hcT : ∀ T : Finset D.Crossing,
        incidence D (oneAt (trueState D {c}) w) (allX (trueState D T)) ≠ 0 → c ∈ T := fun T h => by
      obtain ⟨k, -, hk⟩ := exists_insert_of_incidence_ne_zero
        (x := oneAt (trueState D {c}) w) (y := allX (trueState D T)) rfl rfl h
      rw [hk]; simp
    have hc : c ∈ C := (Finset.mem_powersetCard.1 hT₁).1 (hcT T₁ hne₁)
    rw [← Finset.sum_filter_of_ne (p := fun T => c ∈ T) fun T _ h => hcT T h, hfilter c hc,
      Finset.sum_image (hinj c)]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1
    rw [Int.cast_sum]
    have hstep : ∀ b ∈ C.erase c,
        ((incidence D (oneAt (trueState D {c}) w) (allX (trueState D {c, b})) : ℤ) : ZMod 2) =
          (if D.dartCircle (trueState D {c}) (b, 0) = w then 1 else 0) +
            (if D.dartCircle (trueState D {c}) (b, 2) = w then 1 else 0) := by
      intro b hb
      obtain ⟨hbc, hbC⟩ := Finset.mem_erase.1 hb
      have hm := hnon c hc b hbC hbc.symm
      have h := incidence_oneAt_allX hD (trueState_eq_false (T := {c}) (c := b) (by simp [hbc]))
        hm w
      rw [update_trueState, Finset.pair_comm] at h
      rw [h, ← ite_or_eq_add hm w]
      split <;> simp [edgeSign_cast_zmod_two]
    rw [Finset.sum_congr rfl hstep]
    have hcw : D.dartCircle (trueState D {c}) (c, 0) = D.dartCircle (trueState D {c}) (c, 2) := by
      have h := (refines_of_ne hD (trueState_eq_false (Finset.notMem_empty c)) (hA c)).2.1
      rw [update_trueState] at h
      exact h
    classical
    let G : D.Circle (trueState D ∅) → ZMod 2 := fun v =>
      if ∃ d, D.dartCircle (trueState D ∅) d = v ∧ D.dartCircle (trueState D {c}) d = w then 1 else 0
    have hG : ∀ d : D.Dart, G (D.dartCircle (trueState D ∅) d) =
        if D.dartCircle (trueState D {c}) d = w then 1 else 0 := by
      intro d
      refine if_congr ⟨?_, fun h => ⟨d, rfl, h⟩⟩ rfl rfl
      rintro ⟨d', hd', hw'⟩
      have h := ((refines_of_ne hD (trueState_eq_false (Finset.notMem_empty c)) (hA c)).2.2
        (D.edgeOf d) (D.edgeOf d')).2 (Or.inl hd'.symm)
      rw [update_trueState] at h
      exact Eq.trans h hw'
    have htot : ∑ b ∈ C, ((if D.dartCircle (trueState D {c}) (b, 0) = w then (1 : ZMod 2) else 0) +
        (if D.dartCircle (trueState D {c}) (b, 2) = w then 1 else 0)) = 0 := by
      have h0 : ∑ v, G v * ∑ b ∈ C,
          ((if D.dartCircle (trueState D ∅) (b, 0) = v then (1 : ZMod 2) else 0) +
            (if D.dartCircle (trueState D ∅) (b, 2) = v then 1 else 0)) = 0 :=
        Finset.sum_eq_zero fun v _ => by rw [hdeg v, mul_zero]
      refine Eq.trans ?_ h0
      simp only [Finset.mul_sum, mul_add, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq, if_pos (Finset.mem_univ _),
        if_pos (Finset.mem_univ _), hG, hG]
    rw [← Finset.add_sum_erase C _ hc, hcw] at htot
    have htwo : ∀ z : ZMod 2, z + z = 0 := by decide
    rw [htwo, zero_add] at htot
    exact htot
  · rw [sum_mul_sum_single (C.powersetCard 2) (fun T => allX (trueState D T))]
    obtain ⟨g, hg⟩ : ∃ g : Finset D.Crossing → ℤ, ∀ T ∈ C.powersetCard 2,
        differential ℤ D (∑ p ∈ S.sigma fun c =>
          (Finset.univ : Finset (D.Circle (trueState D {c}))),
          Pi.single (oneAt (trueState D {p.1}) p.2) (1 : ℤ)) (allX (trueState D T)) = 2 * g T ∧
          (g T : ZMod 2) = if c₀ ∈ T then 1 else 0 := by
      choose g hg using hcast
      exact ⟨fun T => if h : T ∈ C.powersetCard 2 then g T h else 0,
        fun T hT => by simpa [hT] using hg T hT⟩
    rw [Finset.sum_congr rfl fun T hT => (hg T hT).1, ← Finset.mul_sum]
    intro h4
    have h2 : (2 : ℤ) ∣ ∑ T ∈ C.powersetCard 2, g T := by omega
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 h2
    rw [Int.cast_sum, Finset.sum_congr rfl fun T hT => (hg T hT).2, Finset.sum_boole,
      hfilter c₀ hc₀, Finset.card_image_of_injOn (hinj c₀), Finset.card_erase_of_mem hc₀,
      ZMod.natCast_eq_zero_iff_even] at h0
    obtain ⟨k, hk⟩ := hC
    obtain ⟨m, hm⟩ := h0
    have := Finset.card_pos.2 ⟨c₀, hc₀⟩
    omega

include hD in
/-- **A cycle of the all-`A` state graph without parallel edges.**  A nonempty set of crossings of
an `A`-adequate diagram, no two joining the same pair of circles of the all-`A` state, that meets
every circle an even number of times gives a pairing modulo four. -/
theorem exists_hasTwoTorsionPairing_of_cycle (hAd : D.IsAAdequate) (C : Finset D.Crossing)
    (hne : C.Nonempty)
    (hpar : ∀ a ∈ C, ∀ b ∈ C,
      s(D.dartCircle (fun _ => false) (a, 0), D.dartCircle (fun _ => false) (a, 2)) =
        s(D.dartCircle (fun _ => false) (b, 0), D.dartCircle (fun _ => false) (b, 2)) → a = b)
    (hdeg : ∀ u, ∑ c ∈ C, ((if D.dartCircle (fun _ => false) (c, 0) = u then (1 : ZMod 2) else 0) +
      (if D.dartCircle (fun _ => false) (c, 2) = u then 1 else 0)) = 0) :
    ∃ i j : ℤ, HasTwoTorsionPairing D i j := by
  have hA := D.isAAdequate_iff_dartCircle_ne.1 hAd
  rw [← trueState_empty (D := D)] at hA
  revert hdeg
  rw [← trueState_empty (D := D)] at hpar ⊢
  intro hdeg
  rcases Nat.even_or_odd C.card with h | h
  · exact ⟨_, _, hasTwoTorsionPairing_of_even hD hA C hne h hpar hdeg⟩
  · exact ⟨_, _, hasTwoTorsionPairing_of_odd hD hA C h hdeg⟩

end Adequate

end KhovanovB
