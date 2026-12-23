/-
The indeterminacy of Milnor's numbers: the algebraic statement.
-/
import Canon.Lemmas.GroupTheory.MilnorCongruence.Substitution

/-!
# The indeterminacy of Milnor's numbers

Let `lam j` be words of a free group, one for each letter, thought of as longitudes. The number
of the sequence `v ++ [i]` is the coefficient of `v` in the Magnus expansion of `lam i`. If an
integer `d` divides the numbers of all rotations of proper subsequences of `u ++ [j]`, of length
at least two, then the relations `[x_i, lam i]` are congruent to `1` at every subword of `u`.
Consequently the number of `u ++ [j]` modulo `d` does not change when the generators are
conjugated and the longitudes changed accordingly, modulo these relations and a term of the
lower central series past the length of `u` (Milnor).

## Main results

* `FreeGroup.commutator_mem_magnusCongruenceSubgroup`: the relations are congruent to `1`.
* `FreeGroup.milnor_congruence`: the invariance, together with that of the condition on `d`.
-/

open FreeAlgebra
open scoped List commutatorElement

namespace FreeGroup

variable {X : Type*}

/-- `J` is a rotation of a proper subsequence of `I` and has at least two entries. -/
def IsRotatedSubindex (I J : List X) : Prop :=
  2 ≤ J.length ∧ ∃ K, K <+ I ∧ K.length < I.length ∧ K ~r J

/-- `d` divides the coefficients that give the numbers of all rotations of proper subsequences
of `I`. -/
def DvdSubindices (d : ℤ) (lam : X → FreeGroup X) (I : List X) : Prop :=
  ∀ v i, IsRotatedSubindex I (v ++ [i]) → d ∣ magnusSubwordCoeff v (lam i)

/-- A rotated proper subsequence of one of `I` is one of `I`. -/
theorem IsRotatedSubindex.trans {I J J' : List X} (h : IsRotatedSubindex I J)
    (h' : IsRotatedSubindex J J') : IsRotatedSubindex I J' := by
  obtain ⟨K, hK, hKI, hKJ⟩ := h.2
  obtain ⟨K', hK', hK'J, hK'r⟩ := h'.2
  obtain ⟨M, hM, hMK⟩ := List.exists_sublist_isRotated hK' hKJ
  refine ⟨h'.1, M, hM.trans hK, ?_, hMK.trans hK'r⟩
  rw [hMK.perm.length_eq]
  have := hKJ.perm.length_eq
  omega

/-- The condition on `d` passes to rotated proper subsequences. -/
theorem DvdSubindices.of_isRotatedSubindex {d : ℤ} {lam : X → FreeGroup X} {I J : List X}
    (h : DvdSubindices d lam I) (hJ : IsRotatedSubindex I J) : DvdSubindices d lam J :=
  fun v i hv => h v i (hJ.trans hv)

/-- A nonempty proper subword `v` of `u`, followed by `j`, is a subindex of `u` followed
by `j`. -/
theorem isRotatedSubindex_append {u v : List X} (j : X) (hv : v <+ u) (hv0 : v ≠ [])
    (hvu : v ≠ u) : IsRotatedSubindex (u ++ [j]) (v ++ [j]) := by
  have h1 : 0 < v.length := List.length_pos_of_ne_nil hv0
  refine ⟨by simp; omega, v ++ [j], hv.append (List.Sublist.refl _), ?_, List.IsRotated.refl _⟩
  have : v.length ≠ u.length := fun h => hvu (hv.eq_of_length h)
  have := hv.length_le
  simp
  omega

/-- Two expansions that agree modulo `d` at all nonempty subwords of `u` differ by an element
of the congruence subgroup. -/
theorem mul_inv_mem_magnusCongruenceSubgroup {d : ℤ} {u : List X} {g h : FreeGroup X}
    (hgh : ∀ v, v <+ u → v ≠ [] → d ∣ magnusSubwordCoeff v g - magnusSubwordCoeff v h) :
    g * h⁻¹ ∈ magnusCongruenceSubgroup d u := by
  suffices H : ∀ n, ∀ v : List X, v.length = n → v <+ u → v ≠ [] →
      d ∣ magnusSubwordCoeff v (g * h⁻¹) from fun v => H _ v rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v hlen hv hv0
    obtain ⟨w, b, rfl⟩ : ∃ w b, v = w ++ [b] :=
      ⟨v.dropLast, v.getLast hv0, (List.dropLast_append_getLast hv0).symm⟩
    have e := magnusCoeff_mul (w ++ [b]) (g * h⁻¹) h
    rw [inv_mul_cancel_right, Finset.sum_range_succ, List.take_length, List.drop_length,
      magnusCoeff_nil, mul_one, List.length_append, List.length_singleton, Finset.sum_range_succ',
      List.take_zero, List.drop_zero, magnusCoeff_nil, one_mul] at e
    have e' : magnusSubwordCoeff (w ++ [b]) (g * h⁻¹) =
        (magnusSubwordCoeff (w ++ [b]) g - magnusSubwordCoeff (w ++ [b]) h) -
          ∑ i ∈ Finset.range w.length, magnusSubwordCoeff ((w ++ [b]).take (i + 1)) (g * h⁻¹) *
            magnusSubwordCoeff ((w ++ [b]).drop (i + 1)) h := by
      rw [e]
      ring
    rw [e']
    refine dvd_sub (hgh _ hv hv0) (Finset.dvd_sum fun i hi => Dvd.dvd.mul_right ?_ _)
    rw [Finset.mem_range] at hi
    refine ih (i + 1) ?_ _ ?_ ((List.take_sublist _ _).trans hv) ?_
    · simp at hlen
      omega
    · simp
      omega
    · intro h0
      have := congrArg List.length h0
      simp at this

/-- **The relations.** If `d` divides the numbers of the subindices of `I`, then each relation
`[x_i, lam i]` is congruent to `1` at every subword of a proper subword `u` of `I`. -/
theorem commutator_mem_magnusCongruenceSubgroup {d : ℤ} {lam : X → FreeGroup X} {u I : List X}
    (H : DvdSubindices d lam I) (hu : u <+ I) (hI : u.length < I.length) (i : X) :
    ⁅of i, lam i⁆ ∈ magnusCongruenceSubgroup d u := by
  classical
  rw [commutatorElement_def, show of i * lam i * (of i)⁻¹ * (lam i)⁻¹ =
    (of i * lam i) * (lam i * of i)⁻¹ by group]
  refine mul_inv_mem_magnusCongruenceSubgroup fun v hv hv0 => ?_
  rw [magnusCoeff_of_mul, magnusCoeff_mul_of, add_sub_add_left_eq_sub]
  have hlen : v.length < I.length := hv.length_le.trans_lt hI
  have hvI : v <+ I := hv.trans hu
  by_cases h1 : v = [i]
  · subst h1
    simp
  refine dvd_sub ?_ ?_
  · split_ifs with hh
    · obtain ⟨v', rfl⟩ : ∃ v', v = i :: v' := by
        rcases v with _ | ⟨a, v'⟩
        · exact absurd rfl hv0
        · exact ⟨v', by rw [Option.some_inj.mp hh]⟩
      refine H v' i ⟨?_, i :: v', hvI, hlen, List.IsRotated.cons_append_singleton⟩
      rcases v' with _ | ⟨a, v'⟩
      · exact absurd rfl h1
      · simp
    · exact dvd_zero d
  · split_ifs with hh
    · obtain ⟨v', rfl⟩ : ∃ v', v = v' ++ [i] :=
        ⟨v.dropLast, (List.dropLast_append_getLast? i hh).symm⟩
      rw [List.dropLast_concat]
      refine H v' i ⟨?_, v' ++ [i], hvI, hlen, List.IsRotated.refl _⟩
      rcases v' with _ | ⟨a, v'⟩
      · exact absurd rfl h1
      · simp
    · exact dvd_zero d

/-- The congruence subgroup contains the relations and the lower central series past `u`. -/
theorem normalClosure_sup_lowerCentralSeries_le {d : ℤ} {lam : X → FreeGroup X} {u I : List X}
    (H : DvdSubindices d lam I) (hu : u <+ I) (hI : u.length < I.length) {n : ℕ}
    (hn : u.length ≤ n) :
    Subgroup.normalClosure (Set.range fun i => ⁅of i, lam i⁆) ⊔
        (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries n ≤
      magnusCongruenceSubgroup d u := by
  refine sup_le (Subgroup.normalClosure_le_normal ?_)
    (lowerCentralSeries_le_magnusCongruenceSubgroup hn)
  rintro _ ⟨i, rfl⟩
  exact commutator_mem_magnusCongruenceSubgroup H hu hI i

/-- Right multiplication by an element congruent to `1` at every subword of `u` does not change
the coefficient at `u` modulo `d`. -/
theorem dvd_magnusCoeff_mul_mem_sub {d : ℤ} {u : List X} (g : FreeGroup X) {k : FreeGroup X}
    (hk : k ∈ magnusCongruenceSubgroup d u) : d ∣ magnusSubwordCoeff u (g * k) - magnusSubwordCoeff u g := by
  rcases eq_or_ne u [] with rfl | hu
  · simp [magnusCoeff_nil]
  have h := dvd_magnusCoeff_mul_mul_sub (d := d) g 1 k fun v hv hv0 _ => hk v hv hv0
  rw [mul_one, mul_one, magnusCoeff_one hu, add_zero] at h
  have := dvd_add h (hk u (List.Sublist.refl u) hu)
  rwa [show magnusSubwordCoeff u (g * k) - magnusSubwordCoeff u k - magnusSubwordCoeff u g + magnusSubwordCoeff u k =
    magnusSubwordCoeff u (g * k) - magnusSubwordCoeff u g by ring] at this

/-- One sequence: the coefficient of the new longitude agrees with the old one modulo `d`. -/
theorem dvd_magnusCoeff_sub_of_dvdSubindices {d : ℤ} {lam lam' h : X → FreeGroup X} {n : ℕ}
    (hrel : ∀ i, (h i * lam i * (h i)⁻¹)⁻¹ *
        lift (fun x => h x * of x * (h x)⁻¹) (lam' i) ∈
      Subgroup.normalClosure (Set.range fun i => ⁅of i, lam i⁆) ⊔
        (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries n)
    {u : List X} {j : X} (hn : u.length ≤ n) (H : DvdSubindices d lam (u ++ [j]))
    (H' : DvdSubindices d lam' (u ++ [j])) :
    d ∣ magnusSubwordCoeff u (lam' j) - magnusSubwordCoeff u (lam j) := by
  have hk := normalClosure_sup_lowerCentralSeries_le H (List.sublist_append_left u [j])
    (by simp) hn (hrel j)
  have h1 := dvd_magnusCoeff_mul_mem_sub (h j * lam j * (h j)⁻¹) hk
  rw [mul_inv_cancel_left] at h1
  have h2 := dvd_magnusCoeff_conj_sub (d := d) (u := u) (h j) (lam j) fun v hv hv0 hvu =>
    H v j (isRotatedSubindex_append j hv hv0 hvu)
  have h3 := dvd_magnusCoeff_lift_conj_sub (d := d) (u := u) h (lam' j) fun v hv hv0 hvu =>
    H' v j (isRotatedSubindex_append j hv hv0 hvu)
  have := dvd_sub (dvd_add h1 h2) h3
  rwa [show ∀ a b c e : ℤ, a - b + (b - c) - (a - e) = e - c from fun a b c e => by ring] at this

/-- **Milnor's indeterminacy.** If the generators are conjugated by `h` and the new longitudes
`lam'` correspond to the old ones modulo the relations and the term `n` of the lower central
series, then for the sequences `I` with at most `n + 1` entries `d` divides the numbers of all
subindices of `I` for `lam` exactly when it does for `lam'`, and then the numbers of `I` agree
modulo `d`. -/
theorem milnor_congruence {d : ℤ} {lam lam' h : X → FreeGroup X} {n : ℕ}
    (hrel : ∀ i, (h i * lam i * (h i)⁻¹)⁻¹ *
        lift (fun x => h x * of x * (h x)⁻¹) (lam' i) ∈
      Subgroup.normalClosure (Set.range fun i => ⁅of i, lam i⁆) ⊔
        (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries n)
    (u : List X) (j : X) (hn : u.length ≤ n) :
    (DvdSubindices d lam (u ++ [j]) ↔ DvdSubindices d lam' (u ++ [j])) ∧
      (DvdSubindices d lam (u ++ [j]) →
        d ∣ magnusSubwordCoeff u (lam' j) - magnusSubwordCoeff u (lam j)) := by
  suffices H : ∀ k, ∀ (u : List X) (j : X), u.length = k → k ≤ n →
      (DvdSubindices d lam (u ++ [j]) ↔ DvdSubindices d lam' (u ++ [j])) by
    have := H _ u j rfl hn
    exact ⟨this, fun h0 => dvd_magnusCoeff_sub_of_dvdSubindices hrel hn h0 (this.mp h0)⟩
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro u j hu hk
    have hlt : ∀ {v : List X} {i : X}, IsRotatedSubindex (u ++ [j]) (v ++ [i]) →
        v.length < k := by
      rintro v i ⟨-, K, -, hK, hKr⟩
      have := hKr.perm.length_eq
      simp at hK this
      omega
    constructor
    · intro H v i hv
      have hv' := hlt hv
      have Hv := H.of_isRotatedSubindex hv
      have h1 := dvd_magnusCoeff_sub_of_dvdSubindices hrel (hv'.le.trans hk) Hv
        ((ih _ hv' v i rfl (hv'.le.trans hk)).mp Hv)
      simpa using dvd_add h1 (H v i hv)
    · intro H v i hv
      have hv' := hlt hv
      have Hv := H.of_isRotatedSubindex hv
      have h1 := dvd_magnusCoeff_sub_of_dvdSubindices hrel (hv'.le.trans hk)
        ((ih _ hv' v i rfl (hv'.le.trans hk)).mpr Hv) Hv
      simpa using dvd_sub (H v i hv) h1

end FreeGroup
