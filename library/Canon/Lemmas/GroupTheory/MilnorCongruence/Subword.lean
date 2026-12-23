/-
Coefficients of power series in non-commuting variables, modulo an integer, at subwords.
-/
import Canon.Lemmas.GroupTheory.MagnusGeneral
import Canon.Lemmas.RingTheory.FreeSeriesCoeff

/-!
# Word coefficients modulo an integer at the subwords of a word

Fix a word `u` and an integer `d`. The series whose coefficients at all subwords (not necessarily
connected) of `u` are divisible by `d` form a two-sided ideal, because cutting a subword in two
gives two subwords. This file records the consequences for the Magnus expansion that are used
for the indeterminacy of Milnor's numbers.

## Main results

* `FreeGroup.dvd_magnusCoeff_mul_mul_sub`: multiplying on both sides a series whose coefficients at
  the nonempty proper subwords of `u` vanish modulo `d` changes the coefficient at `u` by the
  product with the constant terms only.
* `FreeGroup.dvd_magnusCoeff_conj_sub`: conjugation does not change the coefficient at `u`
  modulo `d` under that hypothesis.
* `FreeGroup.magnusCongruenceSubgroup`: the normal subgroup of the elements that are congruent
  to `1` at every subword, with the terms of the lower central series past the length of `u`
  inside it.
* `List.exists_sublist_isRotated`: a sublist of a rotation is a rotation of a sublist.
-/

open GradedCompletion FreeAlgebra
open scoped List

namespace List

variable {α : Type*}

/-- A sublist of a rotation of a list is a rotation of a sublist of the list. -/
theorem exists_sublist_isRotated {K L L' : List α} (hK : K <+ L') (h : L ~r L') :
    ∃ K', K' <+ L ∧ K' ~r K := by
  obtain ⟨n, hn⟩ := h
  rw [rotate_eq_drop_append_take_mod] at hn
  rw [← hn, sublist_append_iff] at hK
  obtain ⟨K₁, K₂, rfl, h₁, h₂⟩ := hK
  refine ⟨K₂ ++ K₁, ?_, isRotated_append⟩
  calc K₂ ++ K₁ <+ L.take (n % L.length) ++ L.drop (n % L.length) := h₂.append h₁
    _ = L := take_append_drop _ _

end List

namespace FreeGroup

variable {X : Type*}

/-- The coefficient of the word `v` in the Magnus expansion, over the integers, of `w`. -/
noncomputable def magnusSubwordCoeff (v : List X) (w : FreeGroup X) : ℤ :=
  wordCoeffL ℤ (FreeMonoid.ofList v) (magnus ℤ X w : GradedCompletion (gradedPart ℤ X))

/-- The Magnus expansion has constant term `1`. -/
theorem magnusCoeff_nil (w : FreeGroup X) : magnusSubwordCoeff [] w = 1 := by
  rw [magnusSubwordCoeff, wordCoeffL_apply]
  have h0 : component (gradedPart ℤ X) 0
      (magnus ℤ X w : GradedCompletion (gradedPart ℤ X)) = 1 :=
    component_zero_eq_one (φ := magnus ℤ X)
      (fun x => by rw [component_magnus_of, if_pos rfl]) w
  change (basisFreeMonoid ℤ X).repr (component (gradedPart ℤ X) 0 _) _ = 1
  rw [h0]
  exact repr_one_nil ℤ

/-- The coefficient of a word in a product of expansions, by cutting the word in two. -/
theorem magnusCoeff_mul (v : List X) (g h : FreeGroup X) :
    magnusSubwordCoeff v (g * h) =
      ∑ i ∈ Finset.range (v.length + 1), magnusSubwordCoeff (v.take i) g * magnusSubwordCoeff (v.drop i) h := by
  rw [magnusSubwordCoeff, _root_.map_mul, Units.val_mul, wordCoeffL_mul]
  rfl

/-- The expansion of the unit has no terms of positive degree. -/
theorem magnusCoeff_one {v : List X} (hv : v ≠ []) : magnusSubwordCoeff v (1 : FreeGroup X) = 0 := by
  classical
  rw [magnusSubwordCoeff, _root_.map_one, Units.val_one, wordCoeffL_one, if_neg]
  exact fun h => hv (FreeMonoid.ofList.injective h)

/-- The coefficient of a word in the expansion of a generator. -/
theorem magnusCoeff_of [DecidableEq X] (v : List X) (x : X) :
    magnusSubwordCoeff v (of x) = if v = [] then 1 else if v = [x] then 1 else 0 := by
  classical
  rw [magnusSubwordCoeff, magnus_of, map_add, wordCoeffL_one, wordCoeffL_magnusVar]
  by_cases h0 : v = []
  · subst h0
    have h2 : FreeMonoid.ofList ([] : List X) ≠ FreeMonoid.of x := fun h =>
      List.cons_ne_nil _ _ (FreeMonoid.ofList.injective h.symm)
    rw [if_pos FreeMonoid.ofList_nil, if_neg h2, if_pos rfl, add_zero]
  · have h1 : FreeMonoid.ofList v ≠ 1 := fun h => h0 (FreeMonoid.ofList.injective h)
    rw [if_neg h0, if_neg h1, zero_add]
    exact if_congr ⟨fun h => FreeMonoid.ofList.injective h,
      fun h => congrArg FreeMonoid.ofList h⟩ rfl rfl

/-- The coefficient of a word in the expansion of `x * w`. -/
theorem magnusCoeff_of_mul [DecidableEq X] (v : List X) (x : X) (w : FreeGroup X) :
    magnusSubwordCoeff v (of x * w) =
      magnusSubwordCoeff v w + if v.head? = some x then magnusSubwordCoeff v.tail w else 0 := by
  rw [magnusCoeff_mul]
  rcases v with _ | ⟨a, v⟩
  · simp [magnusCoeff_nil]
  · rw [List.length_cons, Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero]
    · simp [magnusCoeff_of, ite_mul, add_comm]
    · intro i hi
      rw [Finset.mem_range] at hi
      have hlen : ((a :: v).take (i + 1 + 1)).length = i + 2 := by simp; omega
      rw [magnusCoeff_of, if_neg, if_neg, zero_mul]
      · intro h
        rw [h, List.length_singleton] at hlen
        omega
      · intro h
        rw [h, List.length_nil] at hlen
        omega

/-- The coefficient of a word in the expansion of `w * x`. -/
theorem magnusCoeff_mul_of [DecidableEq X] (v : List X) (x : X) (w : FreeGroup X) :
    magnusSubwordCoeff v (w * of x) =
      magnusSubwordCoeff v w + if v.getLast? = some x then magnusSubwordCoeff v.dropLast w else 0 := by
  rw [magnusCoeff_mul]
  rcases List.eq_nil_or_concat v with rfl | ⟨v, a, rfl⟩
  · simp [magnusCoeff_nil]
  · rw [List.concat_eq_append, List.length_append, List.length_singleton,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero]
    · rw [List.take_of_length_le (l := v ++ [a]) (i := v.length + 1) (by simp)]
      simp [magnusCoeff_of, mul_ite, add_comm]
    · intro i hi
      rw [Finset.mem_range] at hi
      have hlen : ((v ++ [a]).drop i).length = v.length + 1 - i := by simp
      rw [magnusCoeff_of, if_neg, if_neg, mul_zero]
      · intro h
        rw [h, List.length_singleton] at hlen
        omega
      · intro h
        rw [h, List.length_nil] at hlen
        omega

/-- The elements of a free group whose Magnus coefficients at all nonempty subwords of `u` are
divisible by `d`. -/
def magnusCongruenceSubgroup (d : ℤ) (u : List X) : Subgroup (FreeGroup X) where
  carrier := {g | ∀ v, v <+ u → v ≠ [] → d ∣ magnusSubwordCoeff v g}
  one_mem' := fun v _ hv => by rw [magnusCoeff_one hv]; exact dvd_zero d
  mul_mem' := fun {g h} hg hh v hv hv0 => by
    rw [magnusCoeff_mul]
    refine Finset.dvd_sum fun i _ => ?_
    by_cases hi : v.take i = []
    · refine Dvd.dvd.mul_left (hh _ ((List.drop_sublist i v).trans hv) ?_) _
      intro hd
      exact hv0 (by rw [← List.take_append_drop i v, hi, hd, List.append_nil])
    · exact Dvd.dvd.mul_right (hg _ ((List.take_sublist i v).trans hv) hi) _
  inv_mem' := fun {g} hg v => by
    induction v using List.reverseRecOn with
    | nil => intro _ h; exact absurd rfl h
    | append_singleton v a ih =>
      intro hv _
      have h := magnusCoeff_mul (v ++ [a]) g⁻¹ g
      rw [inv_mul_cancel, magnusCoeff_one (by simp), Finset.sum_range_succ, List.take_length,
        List.drop_length, magnusCoeff_nil, mul_one] at h
      rw [eq_neg_of_add_eq_zero_right h.symm]
      refine dvd_neg.mpr (Finset.dvd_sum fun i hi => ?_)
      rw [Finset.mem_range] at hi
      refine Dvd.dvd.mul_left (hg _ ((List.drop_sublist _ _).trans hv) ?_) _
      intro hd
      have := congrArg List.length hd
      simp only [List.length_drop, List.length_nil] at this
      omega

/-- Membership in the congruence subgroup. -/
theorem mem_magnusCongruenceSubgroup {d : ℤ} {u : List X} {g : FreeGroup X} :
    g ∈ magnusCongruenceSubgroup d u ↔ ∀ v, v <+ u → v ≠ [] → d ∣ magnusSubwordCoeff v g :=
  Iff.rfl

/-- Multiplying on both sides by expansions a series whose coefficients at the nonempty proper
subwords of `u` vanish modulo `d`: the coefficient at `u` is unchanged modulo `d`, apart from
the constant term. -/
theorem dvd_magnusCoeff_mul_mul_sub {d : ℤ} {u : List X} (g h w : FreeGroup X)
    (hw : ∀ v, v <+ u → v ≠ [] → v ≠ u → d ∣ magnusSubwordCoeff v w) :
    d ∣ magnusSubwordCoeff u (g * w * h) - magnusSubwordCoeff u w - magnusSubwordCoeff u (g * h) +
      magnusSubwordCoeff u (1 : FreeGroup X) := by
  classical
  rcases eq_or_ne u [] with rfl | hu
  · simp [magnusCoeff_nil]
  rw [magnusCoeff_one hu, add_zero]
  have key : ∀ i ≤ u.length, ∀ j ≤ i,
      d ∣ magnusSubwordCoeff (u.take j) g * magnusSubwordCoeff ((u.take i).drop j) w *
          magnusSubwordCoeff (u.drop i) h -
        ((if j = 0 ∧ i = u.length then magnusSubwordCoeff u w else 0) +
          if j = i then magnusSubwordCoeff (u.take i) g * magnusSubwordCoeff (u.drop i) h else 0) := by
    intro i hi j hj
    by_cases hji : j = i
    · subst hji
      have : ¬(j = 0 ∧ j = u.length) := fun h0 =>
        hu (List.length_eq_zero_iff.mp (h0.2.symm.trans h0.1))
      rw [if_neg this, if_pos rfl, List.drop_eq_nil_of_le (by simp), magnusCoeff_nil, mul_one,
        zero_add, sub_self]
      exact dvd_zero d
    · by_cases htop : j = 0 ∧ i = u.length
      · obtain ⟨rfl, rfl⟩ := htop
        rw [if_pos ⟨rfl, rfl⟩, if_neg hji]
        simp [magnusCoeff_nil]
      · rw [if_neg htop, if_neg hji, add_zero, sub_zero]
        refine Dvd.dvd.mul_right (Dvd.dvd.mul_left (hw _ ?_ ?_ ?_) _) _
        · exact (List.drop_sublist _ _).trans (List.take_sublist _ _)
        · intro h0
          have := congrArg List.length h0
          simp only [List.length_drop, List.length_take, List.length_nil] at this
          omega
        · intro h0
          have := congrArg List.length h0
          simp only [List.length_drop, List.length_take] at this
          exact htop ⟨by omega, by omega⟩
  have hexp : magnusSubwordCoeff u (g * w * h) = ∑ i ∈ Finset.range (u.length + 1),
      ∑ j ∈ Finset.range (i + 1), magnusSubwordCoeff (u.take j) g *
        magnusSubwordCoeff ((u.take i).drop j) w * magnusSubwordCoeff (u.drop i) h := by
    rw [magnusCoeff_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [magnusCoeff_mul, Finset.sum_mul,
      show (u.take i).length = i by rw [List.length_take]; omega]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [List.take_take, min_eq_left (by omega)]
  have hsum : magnusSubwordCoeff u w + magnusSubwordCoeff u (g * h) =
      ∑ i ∈ Finset.range (u.length + 1), ∑ j ∈ Finset.range (i + 1),
        ((if j = 0 ∧ i = u.length then magnusSubwordCoeff u w else 0) +
          if j = i then magnusSubwordCoeff (u.take i) g * magnusSubwordCoeff (u.drop i) h else 0) := by
    simp only [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single_of_mem u.length (Finset.mem_range.mpr (Nat.lt_succ_self _)),
        Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos _)), if_pos ⟨rfl, rfl⟩]
      · intro b _ hb
        rw [if_neg fun h0 => hb h0.1]
      · intro b _ hb
        exact Finset.sum_eq_zero fun j _ => if_neg fun h0 => hb h0.2
    · rw [magnusCoeff_mul]
      exact Finset.sum_congr rfl fun i _ => by simp
  rw [sub_sub, hexp, hsum, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i hi => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun j hj => ?_
  rw [Finset.mem_range] at hi hj
  exact key i (by omega) j (by omega)

/-- Conjugation does not change the coefficient at `u` modulo `d` when the coefficients at the
nonempty proper subwords of `u` are divisible by `d`. -/
theorem dvd_magnusCoeff_conj_sub {d : ℤ} {u : List X} (g w : FreeGroup X)
    (hw : ∀ v, v <+ u → v ≠ [] → v ≠ u → d ∣ magnusSubwordCoeff v w) :
    d ∣ magnusSubwordCoeff u (g * w * g⁻¹) - magnusSubwordCoeff u w := by
  have h := dvd_magnusCoeff_mul_mul_sub g g⁻¹ w hw
  rwa [mul_inv_cancel, sub_add_cancel] at h

/-- Congruence at every subword of `u` is invariant under conjugation. -/
instance magnusCongruenceSubgroup_normal (d : ℤ) (u : List X) :
    (magnusCongruenceSubgroup d u).Normal where
  conj_mem w hw g v hv hv0 := by
    have h1 : d ∣ magnusSubwordCoeff v w := hw v hv hv0
    have h2 := dvd_magnusCoeff_conj_sub (d := d) g w
      (u := v) fun v' hv' h0 _ => hw v' (hv'.trans hv) h0
    simpa using dvd_add h2 h1

/-- Past the length of `u`, the terms of the lower central series are congruent to `1` at every
subword of `u`. -/
theorem lowerCentralSeries_le_magnusCongruenceSubgroup {d : ℤ} {u : List X} {n : ℕ}
    (hn : u.length ≤ n) :
    (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries n ≤ magnusCongruenceSubgroup d u := by
  intro g hg v hv hv0
  obtain ⟨_, -, h, -⟩ := exists_leadsIn_leadsWith_of_mem_lowerCentralSeries
    (q := (1 : ℤ)) (φ := magnus ℤ X) (fun x => by rw [component_magnus_of, if_pos rfl])
    (fun x => by rw [component_magnus_of, if_neg one_ne_zero, if_pos rfl]; exact (one_smul ℤ _).symm) n hg
  classical
  have h' := mem_degreeGE_iff.mp h (FreeMonoid.ofList v)
    (lt_of_le_of_lt (hv.length_le.trans hn) (Nat.lt_succ_self n))
  have hv1 : FreeMonoid.ofList v ≠ 1 := fun h0 => hv0 (FreeMonoid.ofList.injective h0)
  rw [map_sub, wordCoeffL_one, if_neg hv1, sub_zero] at h'
  rw [magnusSubwordCoeff, h']
  exact dvd_zero d

end FreeGroup
