/-
The crossings of positive arcs with the two webs of a cycle step.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepTurns
import Canon.Lemmas.LinkPoly.FoamEvaluation.PieceWalk
import Canon.Lemmas.LinkPoly.FoamEvaluation.PlaneCrossings

/-!
# Crossings at a cycle step

The vertices through which positive arcs go up are read off the flows of the pigments.  So away
from the cycle of a step they are the same for both webs.  On a cycle along which the first web has
no flow or the flow one backwards it has no such vertex, and where the second web runs along the
whole cycle they are the points where one pigment leaves the cycle and the other stays.

* `FoamCat.mem_upCrossings_iff_flow`: splits in terms of flows.
* `FoamCat.notMem_upCrossings_of_back`: none along the first web.
* `FoamCat.mem_upCrossings_iff_of_forth`: those along the second web.
-/

open GlFoam

namespace FoamCat

variable {n : ℕ} [NeZero n] {N m : ℕ} {Γ Γ' : PlaneWeb} {P : Fin n → ℝ × ℝ} {i j : Fin N}

omit [NeZero n] in
/-- A pigment that flows is on a segment. -/
theorem exists_segment_of_pigmentFlow {γ : Fin Γ.numEdges → Finset (Fin N)} {p q : ℝ × ℝ}
    (h : Γ.pigmentFlow γ i p q = 1) : ∃ e, Γ.tail e = p ∧ Γ.head e = q ∧ i ∈ γ e := by
  by_contra hno
  simp only [not_exists, not_and] at hno
  by_cases hex : ∃ e, s(Γ.tail e, Γ.head e) = s(p, q)
  · obtain ⟨e, he⟩ := hex
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [Γ.pigmentFlow_eq, if_neg (hno e rfl rfl)] at h
      omega
    · rw [Γ.pigmentFlow_swap, Γ.pigmentFlow_eq] at h
      split_ifs at h
      omega
  · rw [Γ.pigmentFlow_eq_zero γ i fun e he => hex ⟨e, he⟩] at h
    omega

/-- A web that flows has a segment. -/
theorem exists_segment_of_netFlow {p q : ℝ × ℝ} (h : 0 < Γ.netFlow p q) :
    ∃ e, Γ.tail e = p ∧ Γ.head e = q := by
  by_contra hno
  simp only [not_exists, not_and] at hno
  by_cases hex : ∃ e, Γ.tail e = q ∧ Γ.head e = p
  · obtain ⟨e, ht, hh⟩ := hex
    have e₁ := PlaneWeb.netFlow_eq ht hh
    have e₂ : Γ.netFlow p q = -Γ.netFlow q p := by
      simp only [PlaneWeb.netFlow]
      ring
    omega
  · rw [PlaneWeb.netFlow_eq_zero fun x => ⟨fun hx => hno x hx.1 hx.2, fun hx => hex ⟨x, hx⟩⟩] at h
    exact lt_irrefl _ h

/-- **Splits in terms of flows.** -/
theorem mem_upCrossings_iff_flow {γ : Fin Γ.numEdges → Finset (Fin N)} {p : ℝ × ℝ} :
    p ∈ Γ.upCrossings γ i j ↔ ∃ q r s, 0 < Γ.netFlow q p ∧ Γ.pigmentFlow γ i p r = 1 ∧
      Γ.pigmentFlow γ j p s = 1 ∧ TurnsLeft (q - p) (s - p) (r - p) := by
  constructor
  · rintro ⟨x, y, w, rfl, hy, hw, hi, hj, ht⟩
    refine ⟨Γ.tail x, Γ.head y, Γ.head w, ?_, ?_, ?_, by simpa using ht⟩
    · rw [PlaneWeb.netFlow_eq rfl rfl]
      exact_mod_cast Γ.thickness_pos x
    · rw [← hy, Γ.pigmentFlow_eq, if_pos hi]
    · rw [← hw, Γ.pigmentFlow_eq, if_pos hj]
  · rintro ⟨q, r, s, hq, hr, hs, ht⟩
    obtain ⟨x, rfl, hx⟩ := exists_segment_of_netFlow hq
    obtain ⟨y, hy, rfl, hi⟩ := exists_segment_of_pigmentFlow hr
    obtain ⟨w, hw, rfl, hj⟩ := exists_segment_of_pigmentFlow hs
    exact ⟨x, y, w, hx, hy, hw, hi, hj, by simpa using ht⟩

section Side

variable {γ : Fin Γ.numEdges → Finset (Fin N)} (hγ : Γ.IsColouring γ)
include hγ

/-- A pigment does not flow against the flow. -/
theorem pigmentFlow_nonpos {p q : ℝ × ℝ} (h : Γ.netFlow p q ≤ 0) : Γ.pigmentFlow γ i p q ≤ 0 := by
  have e : Γ.netFlow q p = -Γ.netFlow p q := by
    simp only [PlaneWeb.netFlow]
    ring
  rw [Γ.pigmentFlow_swap γ i q p]
  rcases pigmentFlow_nonneg hγ (p := q) (q := p) (by omega) i with h' | h' <;> omega

variable (hP : Function.Injective P) (hn : 3 ≤ n)
  (hval : ∀ p, Set.ncard {q | ∃ x, (unionTail Γ Γ' x = p ∧ unionHead Γ Γ' x = q) ∨
    (unionTail Γ Γ' x = q ∧ unionHead Γ Γ' x = p)} ≤ 3)
  (hside : ∀ k, Γ.Joins (P k) (P (k + 1)) ∨ Γ'.Joins (P k) (P (k + 1)))
include hP hn hval hside

/-- **No split along a cycle that runs back**: if the flow along the sides is zero or one
backwards, no vertex of the cycle is a split. -/
theorem notMem_upCrossings_of_back
    (hflow : ∀ k, Γ.netFlow (P k) (P (k + 1)) = 0 ∨ Γ.netFlow (P k) (P (k + 1)) = -1) (k : Fin n) :
    P k ∉ Γ.upCrossings γ i j := by
  rw [mem_upCrossings_iff_flow]
  rintro ⟨q, r, s, hq, hr, hs, ht⟩
  have hrs : r ≠ s := by
    rintro rfl
    exact not_turnsLeft_self _ _ ht
  obtain ⟨o, ho, hall⟩ := exists_leg hP hn hγ hval hside k
  have at_leg : ∀ {x t}, Γ.pigmentFlow γ x (P k) t = 1 → t = P (k - 1) ∨ t = o := by
    intro x t hx
    obtain ⟨e, he, rfl, -⟩ := exists_segment_of_pigmentFlow hx
    rcases hall e _ (by rw [he]) with h | h | h
    · rw [h] at hx
      have := pigmentFlow_nonpos hγ (i := x) (p := P k) (q := P (k + 1))
        (by rcases hflow k with e | e <;> omega)
      omega
    exacts [.inl h, .inr h]
  -- the pigment along the side before and the one that leaves the cycle are both on the next side
  have key : ∀ x y, Γ.pigmentFlow γ x (P k) (P (k - 1)) = 1 → Γ.pigmentFlow γ y (P k) o = 1 →
      False := by
    intro x y hx hy
    have e₁ : Γ.pigmentFlow γ x (P (k - 1)) (P k) = -1 := by
      rw [Γ.pigmentFlow_swap, hx]
    have e₂ : Γ.pigmentFlow γ y (P (k - 1)) (P k) ≤ 0 := pigmentFlow_nonpos hγ (by
      have := hflow (k - 1)
      rw [sub_add_cancel] at this
      omega)
    have tx := ho x
    have ty := ho y
    have pos : 0 ≤ Γ.pigmentFlow γ x (P k) o := by
      rcases Γ.pigmentFlow_sign γ (P k) o with h | h
      · rcases h x with h | h <;> omega
      · rcases h y with h | h <;> omega
    rw [turnFlow] at tx ty
    rcases hflow k with h | h
    · rw [pigmentFlow_eq_zero_of_netFlow hγ h] at tx
      omega
    · obtain ⟨a, ha⟩ := exists_pigment_back hγ h
      rw [ha] at tx ty
      by_cases hxa : x = a <;> by_cases hya : y = a
      · subst hxa hya
        simp only [if_true] at tx ty
        omega
      all_goals simp only [hxa, hya, if_true, if_false] at tx ty; omega
  rcases at_leg hr with rfl | rfl <;> rcases at_leg hs with rfl | rfl
  · exact hrs rfl
  · exact key _ _ hr hs
  · exact key _ _ hs hr
  · exact hrs rfl

/-- **The splits along a cycle that runs on**: the points where one pigment leaves the cycle and
the other stays, in the order that the side of the cycle gives. -/
theorem mem_upCrossings_iff_of_forth {left : Bool}
    (hflow : ∀ k, 0 < Γ.netFlow (P k) (P (k + 1)))
    (hout : ∀ k q, q ≠ P (k + 1) → q ≠ P (k - 1) → Γ.Joins (P k) q →
      if left then TurnsLeft (P (k + 1) - P k) (P (k - 1) - P k) (q - P k)
      else TurnsLeft (P (k - 1) - P k) (P (k + 1) - P k) (q - P k)) (k : Fin n) :
    P k ∈ Γ.upCrossings γ i j ↔
      Γ.pigmentFlow γ (if left then i else j) (P k) (P (k + 1)) = 1 ∧
        turnFlow Γ γ P (if left then j else i) k = 1 := by
  rw [mem_upCrossings_iff_flow]
  obtain ⟨o, ho, hall⟩ := exists_leg hP hn hγ hval hside k
  have hprev : 0 < Γ.netFlow (P (k - 1)) (P k) := by
    have := hflow (k - 1)
    rwa [sub_add_cancel] at this
  have swap : ∀ p q, Γ.netFlow q p = -Γ.netFlow p q := fun p q => by
    simp only [PlaneWeb.netFlow]
    ring
  have back : ∀ x, Γ.pigmentFlow γ x (P k) (P (k - 1)) ≤ 0 := fun x =>
    pigmentFlow_nonpos hγ (by rw [swap]; omega)
  have joins : ∀ x, Γ.pigmentFlow γ x (P k) o = 1 → Γ.Joins (P k) o := fun x hx => by
    obtain ⟨e, he, hh, -⟩ := exists_segment_of_pigmentFlow hx
    exact Γ.joins_of_segment e (by rw [he, hh])
  have along : ∀ x, (Γ.pigmentFlow γ x (P (k - 1)) (P k) = 0 ∨
      Γ.pigmentFlow γ x (P (k - 1)) (P k) = 1) ∧ (Γ.pigmentFlow γ x (P k) (P (k + 1)) = 0 ∨
        Γ.pigmentFlow γ x (P k) (P (k + 1)) = 1) := fun x =>
    ⟨pigmentFlow_nonneg hγ hprev.le x, pigmentFlow_nonneg hγ (hflow k).le x⟩
  -- the order about a point where a pigment leaves the cycle
  have order : ∀ x, Γ.pigmentFlow γ x (P k) o = 1 → o ≠ P (k + 1) →
      if left then TurnsLeft (P (k - 1) - P k) (o - P k) (P (k + 1) - P k)
      else TurnsLeft (P (k - 1) - P k) (P (k + 1) - P k) (o - P k) := fun x hx hne => by
    have := hout k o hne (fun h => by
      have := back x
      rw [← h, hx] at this
      omega) (joins x hx)
    cases left
    · exact this
    · exact this.rotate
  constructor
  · rintro ⟨q, r, s, hq, hr, hs, ht⟩
    have hrs : r ≠ s := by
      rintro rfl
      exact not_turnsLeft_self _ _ ht
    have at_leg : ∀ {x t}, Γ.pigmentFlow γ x (P k) t = 1 → t = P (k + 1) ∨ t = o := by
      intro x t hx
      obtain ⟨e, he, rfl, -⟩ := exists_segment_of_pigmentFlow hx
      rcases hall e _ (by rw [he]) with h | h | h
      · exact .inl h
      · rw [h] at hx
        have := back x
        omega
      · exact .inr h
    have comes : ∀ x, Γ.pigmentFlow γ x (P k) o = 1 → q = P (k - 1) := by
      intro x hx
      obtain ⟨e, rfl, he⟩ := exists_segment_of_netFlow hq
      rcases hall e _ (by rw [he, Sym2.eq_swap]) with h | h | h
      · rw [h, swap] at hq
        have := hflow k
        omega
      · exact h
      · rw [h, swap] at hq
        have := pigmentFlow_nonpos hγ (i := x) (p := P k) (q := o) (by omega)
        omega
    rcases at_leg hr with rfl | rfl <;> rcases at_leg hs with rfl | rfl
    · exact absurd rfl hrs
    · have hord := order _ hs hrs.symm
      rw [comes _ hs] at ht
      cases left
      · exact absurd hord ht.not_swap
      · exact ⟨hr, (ho j).trans hs⟩
    · have hord := order _ hr hrs
      rw [comes _ hr] at ht
      cases left
      · exact ⟨hs, (ho i).trans hr⟩
      · exact absurd hord ht.not_swap
    · exact absurd rfl hrs
  · rintro ⟨h₁, h₂⟩
    have hleave := (ho _).symm.trans h₂
    have hne : o ≠ P (k + 1) := fun h => by
      rw [h] at hleave
      have := along (if left then j else i)
      rw [turnFlow] at h₂
      omega
    have hord := order _ hleave hne
    cases left
    · exact ⟨P (k - 1), o, P (k + 1), hprev, hleave, h₁, hord⟩
    · exact ⟨P (k - 1), P (k + 1), o, hprev, h₁, hleave, hord⟩

end Side

/-- There are finitely many splits. -/
theorem finite_upCrossings (γ : Fin Γ.numEdges → Finset (Fin N)) (i j : Fin N) :
    (Γ.upCrossings γ i j).Finite :=
  (Set.finite_range Γ.head).subset fun _ ⟨x, _, _, hx, _⟩ => ⟨x, hx⟩

open Classical in
/-- **The splits after a step.**  Where the first web runs back or rests along the cycle and the
second runs on, the splits of the second are those of the first and the points where one pigment
leaves the cycle and the other stays. -/
theorem ncard_upCrossings_step {left : Bool} (h : IsCycleStep Γ Γ' m P left)
    (D : MvPolynomial.symmetricSubalgebra (Fin m) ℤ) (c : Colouring N h.foam)
    (hback : ∀ k, Γ.netFlow (P k) (P (k + 1)) = 0 ∨ Γ.netFlow (P k) (P (k + 1)) = -1)
    (hforth : ∀ k, 0 < Γ'.netFlow (P k) (P (k + 1))) (i j : Fin N) :
    (Γ'.upCrossings ((h.slab D).topPigments c) i j).ncard =
      (Γ.upCrossings ((h.slab D).bottomPigments c) i j).ncard +
        (Finset.univ.filter fun k => Γ'.pigmentFlow ((h.slab D).topPigments c)
            (if left then i else j) (P k) (P (k + 1)) = 1 ∧
          turnFlow Γ ((h.slab D).bottomPigments c) P (if left then j else i) k = 1).card := by
  set γ := (h.slab D).bottomPigments c
  set γ' := (h.slab D).topPigments c
  have hγ : Γ.IsColouring γ := (h.slab D).isColouring_bottomPigments c
  have hγ' : Γ'.IsColouring γ' := (h.slab D).isColouring_topPigments c
  have off : ∀ p, (∀ k, P k ≠ p) → (p ∈ Γ'.upCrossings γ' i j ↔ p ∈ Γ.upCrossings γ i j) := by
    intro p hp
    have flow : ∀ x q, Γ'.pigmentFlow γ' x p q = Γ.pigmentFlow γ x p q := fun x q => by
      have e : Γ'.pigmentFlow γ' x p q =
          Γ.pigmentFlow γ x p q + if x ∈ c.1 h.membraneFacet then polygonTurns P p q else 0 :=
        h.isPigmentStep D c x p q
      rw [e, polygonTurns_eq_zero_of_not_corner hp, ite_self, add_zero]
    have net : ∀ q, Γ'.netFlow q p = Γ.netFlow q p := fun q => by
      rw [← Γ'.sum_pigmentFlow γ' hγ'.1, ← Γ.sum_pigmentFlow γ hγ.1]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Γ'.pigmentFlow_swap γ' x p q, flow, ← Γ.pigmentFlow_swap γ x p q]
    simp only [mem_upCrossings_iff_flow, flow, net]
  have on := fun k => mem_upCrossings_iff_of_forth (i := i) (j := j) (left := left) hγ' h.injective
    h.three_le h.symm.valence (fun k => (h.joins_side k).symm) hforth
    (fun k q h₁ h₂ h₃ => h.outside k q h₁ h₂ (.inr h₃)) k
  have turn : ∀ x k, turnFlow Γ' γ' P x k = turnFlow Γ γ P x k :=
    turnFlow_step h.injective h.three_le (h.isPigmentStep D c)
  have none := fun k => notMem_upCrossings_of_back (i := i) (j := j) hγ h.injective h.three_le
    h.valence h.joins_side hback k
  have hset : Γ'.upCrossings γ' i j = Γ.upCrossings γ i j ∪ P '' ↑(Finset.univ.filter fun k =>
      Γ'.pigmentFlow γ' (if left then i else j) (P k) (P (k + 1)) = 1 ∧
        turnFlow Γ γ P (if left then j else i) k = 1) := by
    ext p
    by_cases hp : ∃ k, P k = p
    · obtain ⟨k, rfl⟩ := hp
      rw [on, Set.mem_union, or_iff_right (none k), h.injective.mem_set_image, turn]
      simp
    · rw [not_exists] at hp
      rw [off p hp, Set.mem_union, or_iff_left]
      rintro ⟨k, -, hk⟩
      exact hp k hk
  rw [hset, Set.ncard_union_eq _ (finite_upCrossings _ _ _) (Set.toFinite _),
    Set.ncard_image_of_injective _ h.injective, Set.ncard_coe_finset]
  refine Set.disjoint_left.2 ?_
  rintro _ hp ⟨k, -, rfl⟩
  exact none k hp

end FoamCat
