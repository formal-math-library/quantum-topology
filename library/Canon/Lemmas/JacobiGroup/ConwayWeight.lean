/-
A weight of uni-trivalent graphs on circles that satisfies the STU relation.
-/
import Canon.Lemmas.JacobiGroup.PulledApart

/-!
# The Conway weight of a uni-trivalent graph on circles

The weight is the signed number of the choices of a side for the disc at each trivalent vertex for
which the surface of the graph has one boundary component. On chord diagrams it is the weight of the
leading coefficients of the Conway polynomial.

## Main definitions

* `UniTrivalentGraph.conwayWeight`: the weight.

## Main results

* `UniTrivalentGraph.conwayWeight_eq_of_equiv`: it does not depend on the names of the half-edges.
* `UniTrivalentGraph.conwayWeight_eq_zero`: it vanishes on a graph with an isolated chord.
* `UniTrivalentGraph.conwayWeight_eq_sub`: the STU relation.
-/

open Circle Function Relation Set

namespace UniTrivalentGraph

variable {α K : Type*}

section Weight

variable (D : UniTrivalentGraph α) (p : α → K × Circle)

/-- The choices of a side for the disc at each trivalent vertex. -/
def states : Finset (D.HalfEdge → Bool) :=
  {ε | (∀ h, ε (D.rot h) = ε h) ∧ ∀ h, D.rot h = h → ε h = true}

/-- The sign of a choice of sides: a factor `-1` for each disc that is not turned over. The product
runs over the half-edges: in a choice of sides (`D.states`) a foot has the value `true` and counts
`1`, and the three half-edges at a disc have the same value, whose cube is the factor of the disc. -/
def stateSign (ε : D.HalfEdge → Bool) : ℤ := ∏ h, if ε h then 1 else -1

open Classical in
/-- The signed number of choices of sides that give a surface with one boundary component. -/
noncomputable def conwayWeight : ℤ :=
  ∑ ε ∈ D.states with D.HasOneBoundary p ε, D.stateSign ε

end Weight

section Basic

variable {D : UniTrivalentGraph α} {p : α → K × Circle}

theorem mem_states {ε : D.HalfEdge → Bool} :
    ε ∈ D.states ↔ (∀ h, ε (D.rot h) = ε h) ∧ ∀ h, D.rot h = h → ε h = true := by
  simp [states]

open Classical in
/-- A graph with an isolated chord has weight `0`. -/
theorem conwayWeight_eq_zero (hp : Injective p) {k : D.HalfEdge} (h : D.IsNext p k (D.pair k)) :
    D.conwayWeight p = 0 :=
  Finset.sum_eq_zero fun _ hε =>
    absurd (Finset.mem_filter.1 hε).2 (not_hasOneBoundary_of_isNext_pair hp h)

/-- A chord diagram whose surface has one boundary component has weight `1`. -/
theorem conwayWeight_eq_one (h : ∀ h, D.rot h = h) (hB : D.HasOneBoundary p fun _ => true) :
    D.conwayWeight p = 1 := by
  classical
  have h1 : (D.states.filter fun ε => D.HasOneBoundary p ε) = {fun _ => true} := by
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_filter.2 ⟨mem_states.2 ?_, hB⟩,
      fun ε hε => funext fun x => (mem_states.1 (Finset.mem_filter.1 hε).1).2 x (h x)⟩
    exact ⟨fun _ => rfl, fun _ _ => rfl⟩
  rw [conwayWeight, h1, Finset.sum_singleton]
  simp [stateSign]

/-- Graphs with the same edges, cyclic orders and order of the feet have the same weight. -/
theorem conwayWeight_eq_of_equiv {β : Type*} {D' : UniTrivalentGraph β} {q : β → K × Circle}
    (e : D.HalfEdge ≃ D'.HalfEdge) (hpair : ∀ h, D'.pair (e h) = e (D.pair h))
    (hrot : ∀ h, D'.rot (e h) = e (D.rot h))
    (hnext : ∀ h h', D'.IsNext q (e h) (e h') ↔ D.IsNext p h h') :
    D'.conwayWeight q = D.conwayWeight p := by
  classical
  have hturn (s : Bool) (h : D.HalfEdge) : D'.turn s (e h) = e (D.turn s h) := by
    cases s <;> simp [turn, hrot]
  have hstep (ε : D'.HalfEdge → Bool) (h h' : D.HalfEdge) :
      D'.Step q ε (e h) (e h') ↔ D.Step p (ε ∘ e) h h' := by
    simp [Step, hpair, hnext, hrot, hturn]
  have hB (ε : D'.HalfEdge → Bool) : D.HasOneBoundary p (ε ∘ e) ↔ D'.HasOneBoundary q ε :=
    forall_eqvGen_iff (ρ := e) (e := e.symm) (fun h h' hh => .rel _ _ ((hstep ε h h').2 hh))
      (fun t t' ht => .rel _ _ ((hstep ε _ _).1 (by simpa using ht)))
      (fun h => by simpa using .refl _) e.apply_symm_apply
  refine Finset.sum_equiv (e.symm.arrowCongr (.refl _)) (fun ε => ?_) fun ε _ => ?_
  · change _ ↔ ε ∘ e ∈ _
    rw [Finset.mem_filter, Finset.mem_filter, hB, mem_states, mem_states]
    exact and_congr_left' (and_congr (e.forall_congr fun h => by rw [hrot]; rfl).symm
      (e.forall_congr fun h => by rw [hrot, e.apply_eq_iff_eq]; rfl).symm)
  · exact (e.prod_comp fun h => if ε h then (1 : ℤ) else -1).symm

end Basic

variable {S R : UniTrivalentGraph α} {p : α → K × Circle} {h₀ : S.HalfEdge}

namespace IsPulledApart

variable {s : Bool} {e : R.HalfEdge → S.HalfEdge} {y z : R.HalfEdge} {ε : S.HalfEdge → Bool}
  (hR : IsPulledApart S R p h₀ s e y z)

include hR

theorem eq_of_mem_states (hε : ε ∈ S.states) (hs : ε (S.pair h₀) = s) :
    ε (e y) = s ∧ ε (e z) = s := by
  have hturn (k : S.HalfEdge) : ε (S.turn s k) = ε k := by
    cases s <;> simp [turn, (mem_states.1 hε).1]
  rw [← hR.turn_fst, hturn, ← hR.turn_pair, hturn]
  exact ⟨hs, hs⟩

omit hR in
/-- The choice of sides for the discs that stay. -/
def restrict (e : R.HalfEdge → S.HalfEdge) (ε : S.HalfEdge → Bool) (t : R.HalfEdge) : Bool :=
  if R.rot t = t then true else ε (e t)

theorem stateSign_eq (hε : ε ∈ S.states) (hs : ε (S.pair h₀) = s) :
    S.stateSign ε = (if s then 1 else -1) * R.stateSign (restrict e ε) := by
  have hyz := hR.eq_of_mem_states hε hs
  have hu : (Finset.univ : Finset S.HalfEdge) =
      insert h₀ (insert (S.pair h₀) (Finset.univ.image e)) := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff,
      hR.mem_range]
    tauto
  have h1 (g : S.HalfEdge → ℤ) : ∏ k, g k = g h₀ * (g (S.pair h₀) * ∏ t, g (e t)) := by
    rw [hu, Finset.prod_insert, Finset.prod_insert,
      Finset.prod_image fun _ _ _ _ h => hR.injective h]
    · simp [hR.mem_range]
    · simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, hR.mem_range,
        not_or]
      exact ⟨(S.pair_ne h₀).symm, by simp⟩
  have h2 (t : R.HalfEdge) : (if ε (e t) then (1 : ℤ) else -1) =
      (if restrict e ε t then 1 else -1) *
        if t ∈ ({y, z} : Finset _) then (if s then 1 else -1) else 1 := by
    rw [restrict]
    by_cases hty : t = y
    · simp [hty, hR.rot_fst, hyz.1]
    by_cases htz : t = z
    · simp [htz, hR.rot_snd, hyz.2]
    by_cases ht : R.rot t = t
    · simp [hty, htz, ht, (mem_states.1 hε).2 (e t) ((hR.rot_eq t hty htz).trans (congrArg e ht))]
    · simp [hty, htz, ht]
  rw [stateSign, h1, (mem_states.1 hε).2 h₀ hR.isLeg.rot_self, hs, if_pos rfl, one_mul, stateSign]
  simp only [h2]
  rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const,
    Finset.card_pair hR.fst_ne_snd]
  cases s <;> simp

theorem restrict_mem_states (hε : ε ∈ S.states) : restrict e ε ∈ R.states := by
  refine mem_states.2 ⟨fun t => ?_, fun t ht => if_pos ht⟩
  by_cases ht : R.rot t = t
  · rw [ht]
  · have hr : R.rot (R.rot t) ≠ R.rot t := fun h' => ht (R.rot_injective h')
    rw [restrict, restrict, if_neg ht, if_neg hr, ← hR.rot_eq t, (mem_states.1 hε).1]
    · rintro rfl
      exact ht hR.rot_fst
    · rintro rfl
      exact ht hR.rot_snd

/-- Each choice of sides for the other discs extends to the one that is pulled apart. -/
theorem exists_restrict_eq {ε' : R.HalfEdge → Bool} (hε' : ε' ∈ R.states) :
    ∃ ε ∈ S.states, ε (S.pair h₀) = s ∧ restrict e ε = ε' := by
  have hε' := mem_states.1 hε'
  let ε : S.HalfEdge → Bool := extend e (fun t => if t = y ∨ t = z then s else ε' t)
    fun k => if k = h₀ then true else s
  have h1 (t : R.HalfEdge) : ε (e t) = if t = y ∨ t = z then s else ε' t :=
    hR.injective.extend_apply _ _ _
  have h2 : ε h₀ = true := (extend_apply' _ _ _ fun ⟨t, ht⟩ =>
    ((hR.mem_range _).1 ⟨t, ht⟩).1 rfl).trans (if_pos rfl)
  have h3 : ε (S.pair h₀) = s := (extend_apply' _ _ _ fun ⟨t, ht⟩ =>
    ((hR.mem_range _).1 ⟨t, ht⟩).2 rfl).trans (if_neg (S.pair_ne h₀))
  have h4 : ε (e y) = s := (h1 y).trans (if_pos (.inl rfl))
  have h5 : ε (e z) = s := (h1 z).trans (if_pos (.inr rfl))
  have h6 {t : R.HalfEdge} (hty : t ≠ y) (htz : t ≠ z) : ε (e t) = ε' t :=
    (h1 t).trans (if_neg (not_or.2 ⟨hty, htz⟩))
  have h7 (k : S.HalfEdge) : ε (S.turn s k) = ε k := by
    rcases hR.mem_cases k with ⟨t, rfl⟩ | rfl | rfl
    · by_cases hty : t = y
      · rw [hty, hR.turn_fst, h5, h4]
      by_cases htz : t = z
      · rw [htz, hR.turn_snd, h3, h5]
      rw [hR.turn_eq hty htz, h6 hty htz, h6]
      · cases s
        · exact hε'.1 t
        · exact (hε'.1 _).trans (hε'.1 t)
      · exact fun h' => hty (turn_injective s (h'.trans (turn_of_rot_eq hR.rot_fst).symm))
      · exact fun h' => htz (turn_injective s (h'.trans (turn_of_rot_eq hR.rot_snd).symm))
    · rw [turn_of_rot_eq hR.isLeg.rot_self]
    · rw [hR.turn_pair, h4, h3]
  refine ⟨ε, mem_states.2 ⟨fun k => ?_, fun k hk => ?_⟩, h3, funext fun t => ?_⟩
  · cases s
    · exact h7 k
    · have h8 := (h7 (S.turn true k)).trans (h7 k)
      simpa only [turn, if_true, S.rot_rot_rot] using h8
  · rcases hR.mem_cases k with ⟨t, rfl⟩ | rfl | rfl
    · have hty : t ≠ y := fun h' => hR.rot_fst_ne (h' ▸ hk)
      have htz : t ≠ z := fun h' => hR.rot_snd_ne (h' ▸ hk)
      exact (h6 hty htz).trans (hε'.2 t (hR.injective ((hR.rot_eq t hty htz).symm.trans hk)))
    · exact h2
    · exact absurd hk hR.isLeg.rot_pair_ne
  · rw [restrict, h1]
    split_ifs with h8 h9
    · exact (hε'.2 t h8).symm
    · rcases h9 with rfl | rfl
      · exact absurd hR.rot_fst h8
      · exact absurd hR.rot_snd h8
    · rfl

theorem restrict_injOn : InjOn (restrict e) {ε | ε ∈ S.states ∧ ε (S.pair h₀) = s} := by
  rintro ε ⟨hε, hs⟩ ε' ⟨hε', hs'⟩ heq
  have h1 := hR.eq_of_mem_states hε hs
  have h2 := hR.eq_of_mem_states hε' hs'
  funext k
  rcases hR.mem_cases k with ⟨t, rfl⟩ | rfl | rfl
  · by_cases hty : t = y
    · rw [hty, h1.1, h2.1]
    by_cases htz : t = z
    · rw [htz, h1.2, h2.2]
    by_cases ht : R.rot t = t
    · have hk := (hR.rot_eq t hty htz).trans (congrArg e ht)
      rw [(mem_states.1 hε).2 _ hk, (mem_states.1 hε').2 _ hk]
    · have h3 := congrFun heq t
      rwa [restrict, restrict, if_neg ht, if_neg ht] at h3
  · rw [(mem_states.1 hε).2 _ hR.isLeg.rot_self, (mem_states.1 hε').2 _ hR.isLeg.rot_self]
  · rw [hs, hs']

open Classical in
/-- The part of the weight with a given side of the disc that is pulled apart. -/
theorem sum_stateSign_eq (hp : Injective p) :
    ∑ ε ∈ S.states with S.HasOneBoundary p ε ∧ ε (S.pair h₀) = s, S.stateSign ε =
      (if s then 1 else -1) * R.conwayWeight p := by
  rw [conwayWeight, Finset.mul_sum]
  have hB {ε : S.HalfEdge → Bool} (hε : ε ∈ S.states) (hs : ε (S.pair h₀) = s) :
      S.HasOneBoundary p ε ↔ R.HasOneBoundary p (restrict e ε) :=
    hR.hasOneBoundary_iff hp (mem_states.1 hε).1 hs fun t ht => if_neg ht
  refine Finset.sum_bij (fun ε _ => restrict e ε) (fun ε hε => ?_) (fun ε hε ε' hε' h' => ?_)
    (fun ε' hε' => ?_) fun ε hε => ?_
  · obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hε
    exact Finset.mem_filter.2 ⟨hR.restrict_mem_states h1, (hB h1 h3).1 h2⟩
  · obtain ⟨h1, -, h3⟩ := Finset.mem_filter.1 hε
    obtain ⟨h1', -, h3'⟩ := Finset.mem_filter.1 hε'
    exact hR.restrict_injOn ⟨h1, h3⟩ ⟨h1', h3'⟩ h'
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hε'
    obtain ⟨ε, hε, hs, rfl⟩ := hR.exists_restrict_eq h1
    exact ⟨ε, Finset.mem_filter.2 ⟨hε, (hB hε hs).2 h2, hs⟩, rfl⟩
  · obtain ⟨h1, -, h3⟩ := Finset.mem_filter.1 hε
    exact hR.stateSign_eq h1 h3

end IsPulledApart

/-- The STU relation for the weight. -/
theorem conwayWeight_eq_sub {T U : UniTrivalentGraph α} (hp : Injective p) (h : S.IsLeg h₀)
    {a b : α} (hab : S.IsFirstAfter p h₀ a b) (hT : S.IsSTUResolution T h₀ a b)
    (hU : S.IsSTUResolution U h₀ b a) :
    S.conwayWeight p = T.conwayWeight p - U.conwayWeight p := by
  classical
  obtain ⟨e, y, z, hR⟩ := IsSTUResolution.exists_isPulledApart (s := true) h hab hT
  obtain ⟨e', y', z', hR'⟩ := IsSTUResolution.exists_isPulledApart (s := false) h hab hU
  have h1 := hR.sum_stateSign_eq hp
  have h2 := hR'.sum_stateSign_eq hp
  rw [if_pos rfl, one_mul] at h1
  rw [if_neg Bool.false_ne_true, neg_one_mul] at h2
  rw [sub_eq_add_neg, ← h1, ← h2, conwayWeight,
    ← Finset.sum_filter_add_sum_filter_not _ fun ε => ε (S.pair h₀) = true, Finset.filter_filter,
    Finset.filter_filter]
  simp only [Bool.not_eq_true]

end UniTrivalentGraph
