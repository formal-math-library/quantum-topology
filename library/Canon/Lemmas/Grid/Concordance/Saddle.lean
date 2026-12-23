/-
Cluster families across a switch of two `X`s and across a change of a marked column.
-/
import Canon.Lemmas.Grid.Concordance.FamilyMap
import Canon.Lemmas.Grid.Concordance.Switch
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.CharP.Two

/-!
# Cluster families across a saddle

Two diagrams with switched `X`s have the same complex.  A cluster family of the one gives one of
the other: a saddle that joins two clusters lowers the level by one, one that joins two components
of one cluster keeps it, one that splits a component raises it by one.  The marked column of a
component may be moved along the component.

* `Grid.Diagram.IsSwitch`: the switch, the first diagram having one component more.
* `Grid.Diagram.exists_familyMap_change_mark`,
  `Grid.Diagram.IsSwitch.exists_familyMap_merge_clusters`,
  `Grid.Diagram.IsSwitch.exists_familyMap_merge_within`,
  `Grid.Diagram.IsSwitch.exists_familyMap_split`: the maps of families.
* `Grid.Diagram.IsSwitch.merge_within`, `Grid.Diagram.IsSwitch.split`: on cluster families.
-/

open Finset Equiv

namespace Grid

namespace Diagram

variable {n l : ℕ} {G G' : Diagram n}

/-- The second diagram arises from the first, which has one component more, by a switch of the
`X`s of two adjacent columns. -/
def IsSwitch (G G' : Diagram n) : Prop :=
  G'.O = G.O ∧ (∃ j j' : Fin n, (j : ℕ) + 1 = j' ∧ G'.X = G.X * Equiv.swap j j') ∧
    Fintype.card G.Component = Fintype.card G'.Component + 1

theorem IsSwitch.totalLevel_le (h : IsSwitch G G') (K : ℤ) :
    G.totalLevel K ≤ G'.totalLevel K := by
  obtain ⟨hO, ⟨j, j', hj, hX⟩, hl⟩ := h
  refine totalLevel_le_of_forall (δ := 0) (fun x => ?_) (by omega)
  simpa using totalAlexander_le_of_switch hj hO hX hl x

theorem IsSwitch.totalLevel_le_add_one (h : IsSwitch G G') (K : ℤ) :
    G'.totalLevel K ≤ G.totalLevel (K + 1) := by
  obtain ⟨hO, ⟨j, j', hj, hX⟩, hl⟩ := h
  exact totalLevel_le_of_forall (δ := 1)
    (fun x => le_totalAlexander_add_one_of_switch hj hO hX hl x) le_rfl

theorem totalLevel_mono (G : Diagram n) {K K' : ℤ} (h : K ≤ K') :
    G.totalLevel K ≤ G.totalLevel K' :=
  totalLevel_le_of_forall (δ := 0) (fun x => by omega) (by omega)

/-- Twice a chain is zero. -/
private theorem add_self_chain (z : Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) :
    z + z = 0 := by
  ext x m
  simp [CharTwo.add_self_eq_zero]

/-- Transversals by counting. -/
theorem isTransversal_iff {cl : Fin l → ℕ} {T : Finset (Fin l)} :
    IsTransversal cl T ↔ ∀ i, (T.filter fun t => cl t = cl i).card = 1 := by
  refine forall_congr' fun i => ?_
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨t, ⟨ht, hti⟩, hu⟩
    refine ⟨t, Finset.ext fun u => ?_⟩
    rw [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun hu' => hu u hu', fun h => h ▸ ⟨ht, hti⟩⟩
  · rintro ⟨t, ht⟩
    have h := Finset.mem_singleton_self t
    rw [← ht, Finset.mem_filter] at h
    exact ⟨t, h, fun u hu => Finset.mem_singleton.1 (ht ▸ Finset.mem_filter.2 hu)⟩

/-- The members of a cluster in the image of a set with one more element. -/
private theorem card_filter_insert_map {cl : Fin (l + 1) → ℕ} (b : Fin (l + 1))
    (T : Finset (Fin l)) {u : Fin (l + 1)} (hu : u ∉ T.map b.succAboveEmb) (c : ℕ) :
    ((insert u (T.map b.succAboveEmb)).filter fun t => cl t = c).card =
      (T.filter fun t => cl (b.succAbove t) = c).card + if cl u = c then 1 else 0 := by
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem fun hm => hu (Finset.mem_of_mem_filter _ hm),
      Finset.filter_map, Finset.card_map]
    rfl
  · rw [Finset.filter_map, Finset.card_map, add_zero]
    rfl

private theorem not_mem_map_succAbove (b : Fin (l + 1)) (T : Finset (Fin l)) :
    b ∉ T.map b.succAboveEmb := by
  simp [Fin.succAbove_ne]

/-- Two diagrams with the same `O`s have the same defects. -/
theorem familyDiff_eq_of_O_eq {m : Fin l → Fin n} (hO : G'.O = G.O) :
    G'.familyDiff m = G.familyDiff m := by
  funext v u T
  rw [familyDiff, familyDiff, differential_eq_of_O_eq hO]

/-- **A change of a marked column along its component** is a map of families. -/
theorem exists_familyMap_change_mark {m : Fin l → Fin n} {cl : Fin l → ℕ} (a : Fin l)
    {q : Fin n} (hq : G.comp (m a) = G.comp q) :
    ∃ Φ, IsFamilyMap G G m (Function.update m a q) cl cl 0 Φ := by
  obtain ⟨H, hH, hHl, hHd, hHt⟩ := G.exists_totalHomotopy hq
  have hup : ∀ g g' T, G.familyDiff (Function.update m a q) g g' T = G.familyDiff m g g' T +
      extend a (fun S => ((MvPolynomial.X (m a) : MvPolynomial (Fin n) (ZMod 2)) +
        MvPolynomial.X q) • g S) T := by
    intro g g' T
    rw [familyDiff, familyDiff, familySum, familySum, extend]
    have hrest : ∀ U ⊆ T, a ∉ U →
        (∑ t ∈ U, ((MvPolynomial.X (Function.update m a q t) : MvPolynomial (Fin n) (ZMod 2)) •
          g (T.erase t) + g' (T.erase t))) =
        ∑ t ∈ U, ((MvPolynomial.X (m t) : MvPolynomial (Fin n) (ZMod 2)) •
          g (T.erase t) + g' (T.erase t)) := fun U _ hU =>
      Finset.sum_congr rfl fun t ht => by rw [Function.update_of_ne fun h : t = a => hU (h ▸ ht)]
    by_cases ha : a ∈ T
    · rw [if_pos ha, ← Finset.add_sum_erase T _ ha, ← Finset.add_sum_erase T _ ha,
        hrest _ (Finset.erase_subset a T) (Finset.notMem_erase a T), Function.update_self,
        add_smul]
      linear_combination (norm := abel) -chain_add_self
        ((MvPolynomial.X (m a) : MvPolynomial (Fin n) (ZMod 2)) • g (T.erase a))
    · rw [if_neg ha, hrest T subset_rfl ha, add_zero]
  refine ⟨fun v T => v T + extend a (fun S => H (v S)) T, ⟨fun v v' => ?_, fun v u T => ?_,
    fun v L hl T => ?_, fun v e hd T => ?_, fun v L hv T => ?_⟩⟩
  · funext T
    by_cases ha : a ∈ T
    · simp only [extend, if_pos ha, Pi.add_apply, map_add]
      abel
    · simp [extend, ha]
  · rw [show (fun T => v T + extend a (fun S => H (v S)) T) = v + extend a fun S => H (v S) from
        rfl,
      show (fun T => u T + extend a (fun S => H (u S)) T) = u + extend a fun S => H (u S) from rfl,
      familyDiff_add, Pi.add_apply, hup, hup, familyDiff_extend]
    unfold extend
    by_cases ha : a ∈ T
    · simp only [if_pos ha, Finset.notMem_erase, if_false, smul_zero, add_zero]
      rw [familyDiff_homotopy hH]
      linear_combination (norm := abel) chain_add_self (((MvPolynomial.X (m a) :
        MvPolynomial (Fin n) (ZMod 2)) + MvPolynomial.X q) • v (T.erase a))
    · simp [ha]
  · rw [add_zero]
    refine add_mem (hl T) ?_
    unfold extend
    split_ifs with ha
    · refine G.totalLevel_mono ?_ (hHl _ _ (hl (T.erase a)))
      have := Finset.card_erase_add_one ha
      omega
    · exact zero_mem _
  · refine add_mem (hd T) ?_
    unfold extend
    split_ifs with ha
    · convert hHd _ _ (hd (T.erase a)) using 2
      have := Finset.card_erase_add_one ha
      omega
    · exact zero_mem _
  · simp only [extend]
    split_ifs with ha
    · rw [map_add, hHt, add_zero]
      exact hv.topCoeff_eq T
    · rw [add_zero]
      exact hv.topCoeff_eq T

/-- **A saddle that joins two clusters** is a map of families that lowers the level by one. -/
theorem IsSwitch.exists_familyMap_merge_clusters (h : IsSwitch G G') {m : Fin (l + 1) → Fin n}
    {cl : Fin (l + 1) → ℕ} (a : Fin l) (b : Fin (l + 1))
    (hab : G'.comp (m (b.succAbove a)) = G'.comp (m b)) (hne : cl (b.succAbove a) ≠ cl b) :
    ∃ Φ, IsFamilyMap G G' m (m ∘ b.succAbove) cl
      (fun t => if cl (b.succAbove t) = cl b then cl (b.succAbove a) else cl (b.succAbove t))
      (-1) Φ := by
  obtain ⟨H, hH, hHl, hHd, hHt⟩ := G'.exists_totalHomotopy hab
  have hO := h.1
  have hclu : (numClusters fun t => if cl (b.succAbove t) = cl b then cl (b.succAbove a)
      else cl (b.succAbove t)) + 1 = numClusters cl := by
    unfold numClusters
    rw [← Finset.card_erase_add_one (s := univ.image cl) (a := cl b)
      (Finset.mem_image_of_mem _ (Finset.mem_univ _))]
    congr 2
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨t, rfl⟩
      split_ifs with ht
      · exact ⟨hne, _, rfl⟩
      · exact ⟨ht, _, rfl⟩
    · rintro ⟨hc, u, rfl⟩
      obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq (fun hu => hc (by rw [hu]) : u ≠ b)
      exact ⟨t, if_neg hc⟩
  set s := b.succAboveEmb
  let Ψ : (Finset (Fin (l + 1)) → Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) →
      Finset (Fin (l + 1)) → Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2) :=
    fun v U => contract b v U + H (v U) + contract (s a) v U
  have hval : ∀ v (T : Finset (Fin l)), Ψ v (T.map s) = v (insert b (T.map s)) + H (v (T.map s)) +
      if a ∈ T then 0 else v (insert (b.succAbove a) (T.map s)) := fun v T => by
    have hm : s a ∈ T.map s ↔ a ∈ T := Finset.mem_map' s
    have hb : b ∉ T.map s := not_mem_map_succAbove b T
    simp only [Ψ, contract, if_neg hb, hm]
    rfl
  refine ⟨fun v T => Ψ v (T.map s), ⟨fun v v' => ?_, fun v u T => ?_, fun v L hl T => ?_,
    fun v e hd T => ?_, fun v L hv T => ?_⟩⟩
  · funext T
    simp only [Ψ, contract, Pi.add_apply, map_add]
    split_ifs <;> abel
  · show G'.familyDiff (m ∘ s) (fun S => Ψ v (S.map s)) (fun S => Ψ u (S.map s)) T =
      Ψ (G.familyDiff m v u) (T.map s)
    rw [← familyDiff_map, ← familyDiff_eq_of_O_eq (G := G) (G' := G') hO,
      show Ψ v = contract b v + (fun U => H (v U)) + contract (s a) v from rfl,
      show Ψ u = contract b u + (fun U => H (u U)) + contract (s a) u from rfl,
      familyDiff_add, familyDiff_add, Pi.add_apply, Pi.add_apply, familyDiff_contract,
      familyDiff_contract, familyDiff_homotopy hH, add_smul]
    simp only [Ψ, s, Fin.coe_succAboveEmb]
    linear_combination (norm := abel)
      chain_add_self ((MvPolynomial.X (m b) : MvPolynomial (Fin n) (ZMod 2)) •
        v (T.map b.succAboveEmb)) + chain_add_self
      ((MvPolynomial.X (m (b.succAbove a)) : MvPolynomial (Fin n) (ZMod 2)) •
        v (T.map b.succAboveEmb)) + chain_add_self (u (T.map b.succAboveEmb))
  · rw [hval]
    have hb := h.totalLevel_le _ (hl (insert b (T.map s)))
    rw [Finset.card_insert_of_notMem (not_mem_map_succAbove b T), Finset.card_map] at hb
    have hc := hHl _ _ (h.totalLevel_le _ (hl (T.map s)))
    rw [Finset.card_map] at hc
    refine add_mem (add_mem (G'.totalLevel_mono (by push_cast; omega) hb)
      (G'.totalLevel_mono (by omega) hc)) ?_
    split_ifs with ha
    · exact zero_mem _
    · have hd := h.totalLevel_le _ (hl (insert (b.succAbove a) (T.map s)))
      rw [Finset.card_insert_of_notMem (by simpa [s] using ha), Finset.card_map] at hd
      exact G'.totalLevel_mono (by push_cast; omega) hd
  · have key : ∀ {k : ℤ} {z}, z ∈ G.maslovPiece (ZMod 2) k →
        k = (numClusters fun t => if cl (b.succAbove t) = cl b then cl (b.succAbove a)
          else cl (b.succAbove t)) + e - (T.card : ℤ) →
        z ∈ G'.maslovPiece (ZMod 2) ((numClusters fun t => if cl (b.succAbove t) = cl b then
          cl (b.succAbove a) else cl (b.succAbove t)) + e - (T.card : ℤ)) := fun hz hk => by
      rw [maslovPiece_eq_of_O_eq hO, ← hk]
      exact hz
    rw [hval]
    refine add_mem (add_mem (key (hd _) ?_) ?_) ?_
    · rw [Finset.card_insert_of_notMem (not_mem_map_succAbove b T), Finset.card_map]
      push_cast
      omega
    · refine key (k := (numClusters cl : ℤ) + e - (T.map s).card - 1) ?_ ?_
      · rw [← maslovPiece_eq_of_O_eq hO]
        refine hHd _ _ ?_
        rw [maslovPiece_eq_of_O_eq hO]
        exact hd _
      · rw [Finset.card_map]
        omega
    · split_ifs with ha
      · exact zero_mem _
      · refine key (hd _) ?_
        rw [Finset.card_insert_of_notMem (by simpa [s] using ha), Finset.card_map]
        push_cast
        omega
  · rw [hval]
    have hcnt : ∀ c, c ≠ cl b → c ≠ cl (b.succAbove a) →
        (T.filter fun t => (if cl (b.succAbove t) = cl b then cl (b.succAbove a)
          else cl (b.succAbove t)) = c) = T.filter fun t => cl (b.succAbove t) = c := by
      intro c h1 h2
      refine Finset.filter_congr fun t _ => ?_
      split_ifs with ht
      · exact iff_of_false (Ne.symm h2) (by rw [ht]; exact Ne.symm h1)
      · exact Iff.rfl
    have hcnt2 : (T.filter fun t => (if cl (b.succAbove t) = cl b then cl (b.succAbove a)
          else cl (b.succAbove t)) = cl (b.succAbove a)).card =
        (T.filter fun t => cl (b.succAbove t) = cl b).card +
          (T.filter fun t => cl (b.succAbove t) = cl (b.succAbove a)).card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun t _ h1 h2 =>
        hne (h2.symm.trans h1))]
      congr 1
      ext t
      simp only [Finset.mem_union, Finset.mem_filter]
      split_ifs with ht <;> tauto
    set P := (T.filter fun t => cl (b.succAbove t) = cl (b.succAbove a)).card with hP
    set Q := (T.filter fun t => cl (b.succAbove t) = cl b).card with hQ
    let Rest : Prop := ∀ i, cl i ≠ cl b → cl i ≠ cl (b.succAbove a) →
      (T.filter fun t => cl (b.succAbove t) = cl i).card = 1
    have hnew : IsTransversal (fun t => if cl (b.succAbove t) = cl b then cl (b.succAbove a)
        else cl (b.succAbove t)) T ↔ Q + P = 1 ∧ Rest := by
      rw [isTransversal_iff]
      constructor
      · intro hT
        refine ⟨?_, fun i hi hi' => ?_⟩
        · have h1 := hT a
          simp only [if_neg hne] at h1
          omega
        · obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq (fun hu => hi (by rw [hu]) : i ≠ b)
          have h1 := hT t
          simp only [if_neg hi] at h1
          rwa [hcnt _ hi hi'] at h1
      · rintro ⟨h1, h2⟩ t
        by_cases ht : cl (b.succAbove t) = cl b
        · simp only [if_pos ht]
          omega
        · simp only [if_neg ht]
          by_cases ht' : cl (b.succAbove t) = cl (b.succAbove a)
          · rw [ht']
            omega
          · rw [hcnt _ ht ht']
            exact h2 _ ht ht'
    have hold : ∀ u, u ∉ T.map s → (cl u = cl b ∨ cl u = cl (b.succAbove a)) →
        (IsTransversal cl (insert u (T.map s)) ↔
          (Q + (if cl u = cl b then 1 else 0) = 1 ∧
            P + (if cl u = cl (b.succAbove a) then 1 else 0) = 1) ∧ Rest) := by
      intro u hu hcl
      rw [isTransversal_iff]
      simp only [s, card_filter_insert_map b T hu]
      constructor
      · intro hT
        refine ⟨⟨hT b, hT (b.succAbove a)⟩, fun i hi hi' => ?_⟩
        have h1 := hT i
        rw [if_neg fun e => ?_] at h1
        · exact h1
        · rcases hcl with hcl | hcl
          · exact hi (e.symm.trans hcl)
          · exact hi' (e.symm.trans hcl)
      · rintro ⟨⟨h1, h2⟩, h3⟩ i
        by_cases hi : cl i = cl b
        · rw [hi]; exact h1
        by_cases hi' : cl i = cl (b.succAbove a)
        · rw [hi']; exact h2
        rw [if_neg fun e => ?_, h3 i hi hi']
        rcases hcl with hcl | hcl
        · exact hi (e.symm.trans hcl)
        · exact hi' (e.symm.trans hcl)
    rw [topCoeff_eq_of_O_eq hO, map_add, map_add,
      show G.topCoeff (H (v (T.map s))) = 0 by rw [← topCoeff_eq_of_O_eq hO]; exact hHt _,
      add_zero, hnew]
    obtain ⟨hb1, hb0⟩ := hv.topCoeff_eq (insert b (T.map s))
    rw [hold b (not_mem_map_succAbove b T) (Or.inl rfl), if_pos rfl, if_neg (Ne.symm hne)]
      at hb1 hb0
    split_ifs with ha
    · have hP1 : 0 < P := Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨ha, rfl⟩⟩
      rw [map_zero, add_zero]
      exact ⟨fun ⟨h1, h2⟩ => hb1 ⟨⟨by omega, by omega⟩, h2⟩,
        fun hn => hb0 fun ⟨⟨h1, h2⟩, h3⟩ => hn ⟨by omega, h3⟩⟩
    · obtain ⟨hA1, hA0⟩ := hv.topCoeff_eq (insert (b.succAbove a) (T.map s))
      rw [hold _ (by simpa [s] using ha) (Or.inr rfl), if_neg hne, if_pos rfl] at hA1 hA0
      refine ⟨fun ⟨h1, h2⟩ => ?_, fun hn => ?_⟩
      · rcases Nat.eq_zero_or_pos Q with hQ0 | hQ0
        · rw [hb1 ⟨⟨by omega, by omega⟩, h2⟩, hA0 fun ⟨⟨e1, e2⟩, _⟩ => by omega, add_zero]
        · rw [hb0 fun ⟨⟨e1, e2⟩, _⟩ => by omega, hA1 ⟨⟨by omega, by omega⟩, h2⟩, zero_add]
      · rw [hb0 fun ⟨⟨e1, e2⟩, e3⟩ => hn ⟨by omega, e3⟩,
          hA0 fun ⟨⟨e1, e2⟩, e3⟩ => hn ⟨by omega, e3⟩, add_zero]

/-- **A saddle that joins two components of one cluster** is a map of families that keeps the
level. -/
theorem IsSwitch.exists_familyMap_merge_within (h : IsSwitch G G') {m : Fin (l + 1) → Fin n}
    {cl : Fin (l + 1) → ℕ} (a : Fin l) (b : Fin (l + 1))
    (heq : cl (b.succAbove a) = cl b) :
    ∃ Φ, IsFamilyMap G G' m (m ∘ b.succAbove) cl (cl ∘ b.succAbove) 0 Φ := by
  have himg : ∀ i, ∃ t, cl (b.succAbove t) = cl i := fun i => by
    rcases eq_or_ne i b with rfl | hi
    · exact ⟨a, heq⟩
    · obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hi
      exact ⟨t, rfl⟩
  have hclu : numClusters (cl ∘ b.succAbove) = numClusters cl := by
    unfold numClusters
    congr 1
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨t, ht⟩ => ⟨_, ht⟩, fun ⟨i, hi⟩ => ⟨_, (himg i).choose_spec.trans hi⟩⟩
  refine ⟨fun v T => v (T.map b.succAboveEmb), ⟨fun _ _ => rfl, fun v u T => ?_,
    fun v L hl T => ?_, fun v e hd T => ?_, fun v L hv T => ?_⟩⟩
  · rw [familyDiff_eq_of_O_eq h.1, familyDiff_map]
    rfl
  · rw [add_zero]
    exact h.totalLevel_le _ (by simpa using hl (T.map b.succAboveEmb))
  · rw [maslovPiece_eq_of_O_eq h.1, hclu]
    simpa using hd (T.map b.succAboveEmb)
  · have hiff : IsTransversal (cl ∘ b.succAbove) T ↔
        IsTransversal cl (T.map b.succAboveEmb) := by
      rw [isTransversal_iff, isTransversal_iff]
      simp only [Finset.filter_map, Finset.card_map]
      refine ⟨fun hT i => ?_, fun hT t => hT _⟩
      obtain ⟨t, ht⟩ := himg i
      rw [← ht]
      exact hT t
    rw [topCoeff_eq_of_O_eq h.1, hiff]
    exact hv.topCoeff_eq _

/-- **A saddle that splits a component** is a map of families that raises the level by one; the
new component joins the cluster of the old one. -/
theorem IsSwitch.exists_familyMap_split (h : IsSwitch G G') {m : Fin (l + 1) → Fin n}
    {cl : Fin l → ℕ} (a : Fin l) (b : Fin (l + 1))
    (hab : G'.comp (m (b.succAbove a)) = G'.comp (m b)) :
    ∃ Φ, IsFamilyMap G' G (m ∘ b.succAbove) m cl
      (Fin.insertNth (α := fun _ => ℕ) b (cl a) cl) 1 Φ := by
  obtain ⟨H, hH, hHl, hHd, hHt⟩ := G'.exists_totalHomotopy hab
  have hO := h.1
  set cl' := Fin.insertNth (α := fun _ => ℕ) b (cl a) cl
  have hclb : cl' b = cl a := Fin.insertNth_apply_same ..
  have hcls : ∀ t, cl' (b.succAbove t) = cl t := fun t => Fin.insertNth_apply_succAbove ..
  have hclu : numClusters cl' = numClusters cl := by
    unfold numClusters
    congr 1
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨i, hi⟩ => ?_, fun ⟨t, ht⟩ => ⟨_, (hcls t).trans ht⟩⟩
    rcases eq_or_ne i b with rfl | hb
    · exact ⟨a, hclb ▸ hi⟩
    · obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hb
      exact ⟨t, hcls t ▸ hi⟩
  set s := b.succAboveEmb
  let res : Finset (Fin (l + 1)) → Finset (Fin l) := fun U => univ.filter fun t => s t ∈ U
  let W : (Finset (Fin l) → Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) →
      Finset (Fin (l + 1)) → Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2) := fun v U =>
    if b ∈ U then contract a v (res U) + H (v (res U)) else v (res U)
  have hres : ∀ R : Finset (Fin l), res (R.map s) = R ∧ res (insert b (R.map s)) = R := fun R =>
    ⟨by ext t; simp [res], by ext t; simp [res, s, Fin.succAbove_ne]⟩
  have hw0 : ∀ v (R : Finset (Fin l)), W v (R.map s) = v R := fun v R => by
    simp only [W, (hres R).1]
    exact if_neg (not_mem_map_succAbove b R)
  have hw1 : ∀ v (R : Finset (Fin l)), W v (insert b (R.map s)) = contract a v R + H (v R) :=
    fun v R => by simp only [W, if_pos (Finset.mem_insert_self b _), (hres R).2]
  have hcases : ∀ U, (∃ R : Finset (Fin l), U = R.map s) ∨
      ∃ R : Finset (Fin l), U = insert b (R.map s) := fun U => by
    have hU : (res U).map s = U.erase b := by
      ext i
      simp only [res, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase]
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨Fin.succAbove_ne _ _, ht⟩
      · rintro ⟨hi, hiU⟩
        obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hi
        exact ⟨t, hiU, rfl⟩
    by_cases hb : b ∈ U
    · exact Or.inr ⟨res U, by rw [hU, Finset.insert_erase hb]⟩
    · exact Or.inl ⟨res U, by rw [hU, Finset.erase_eq_of_notMem hb]⟩
  refine ⟨W, ⟨fun v v' => funext fun U => ?_, fun v u U => ?_, fun v L hl U => ?_,
    fun v e hd U => ?_, fun v L hv U => ?_⟩⟩ <;>
    obtain ⟨R, rfl⟩ | ⟨R, rfl⟩ := hcases U
  · simp only [Pi.add_apply, hw0]
  · simp only [Pi.add_apply, hw1, contract, map_add]
    split_ifs <;> abel
  · rw [hw0, familyDiff_map, ← familyDiff_eq_of_O_eq hO]
    simp only [hw0, s, Fin.coe_succAboveEmb]
  · have hcH : G'.familyDiff (m ∘ s) (fun S => W v (insert b (S.map s)))
        (fun S => W u (insert b (S.map s))) R =
        contract a (G'.familyDiff (m ∘ s) v u) R + H (G'.familyDiff (m ∘ s) v u R) +
          ((MvPolynomial.X (m (b.succAbove a)) : MvPolynomial (Fin n) (ZMod 2)) • v R + u R +
            ((MvPolynomial.X (m (b.succAbove a)) : MvPolynomial (Fin n) (ZMod 2)) +
              MvPolynomial.X (m b)) • v R) := by
      rw [show (fun S => W v (insert b (S.map s))) = contract a v + fun S => H (v S) from
          funext (hw1 v),
        show (fun S => W u (insert b (S.map s))) = contract a u + fun S => H (u S) from
          funext (hw1 u), familyDiff_add, Pi.add_apply, familyDiff_contract,
        familyDiff_homotopy hH]
      simp only [s, Fin.coe_succAboveEmb, Function.comp_apply]
      abel
    rw [hw1, ← familyDiff_eq_of_O_eq hO, familyDiff,
      familySum_insert m (W v) (W u) (not_mem_map_succAbove b R), familySum_map]
    rw [familyDiff] at hcH
    rw [show familySum (m ∘ ⇑b.succAboveEmb) (fun S => W v (insert b (S.map b.succAboveEmb)))
      (fun S => W u (insert b (S.map b.succAboveEmb))) R = familySum (m ∘ s)
      (fun S => W v (insert b (S.map s))) (fun S => W u (insert b (S.map s))) R from rfl,
      show W v (R.map b.succAboveEmb) = v R from hw0 v R,
      show W u (R.map b.succAboveEmb) = u R from hw0 u R]
    simp only [s, Fin.coe_succAboveEmb, add_smul] at hcH ⊢
    linear_combination (norm := abel) hcH +
      chain_add_self ((MvPolynomial.X (m (b.succAbove a)) : MvPolynomial (Fin n) (ZMod 2)) • v R) +
      chain_add_self ((MvPolynomial.X (m b) : MvPolynomial (Fin n) (ZMod 2)) • v R) +
      chain_add_self (u R)
  · rw [hw0, Finset.card_map]
    exact G.totalLevel_mono (by omega) (h.totalLevel_le_add_one _ (hl R))
  · rw [hw1, Finset.card_insert_of_notMem (not_mem_map_succAbove b R), Finset.card_map]
    refine add_mem ?_ (G.totalLevel_mono (by push_cast; omega)
      (h.totalLevel_le_add_one _ (hHl _ _ (hl R))))
    unfold contract
    split_ifs with ha
    · exact zero_mem _
    · refine G.totalLevel_mono ?_ (h.totalLevel_le_add_one _ (hl (insert a R)))
      rw [Finset.card_insert_of_notMem ha]
      push_cast
      omega
  · rw [hw0, hclu, ← maslovPiece_eq_of_O_eq hO, Finset.card_map]
    exact hd R
  · rw [hw1, hclu, ← maslovPiece_eq_of_O_eq hO,
      Finset.card_insert_of_notMem (not_mem_map_succAbove b R), Finset.card_map]
    refine add_mem ?_ ?_
    · unfold contract
      split_ifs with ha
      · exact zero_mem _
      · simpa [Finset.card_insert_of_notMem ha] using hd (insert a R)
    · convert hHd _ _ (hd R) using 2
      push_cast
      ring
  · rw [hw0, ← topCoeff_eq_of_O_eq hO]
    have hiff : IsTransversal cl' (R.map s) ↔ IsTransversal cl R := by
      rw [isTransversal_iff, isTransversal_iff]
      simp only [Finset.filter_map, Finset.card_map, s, Function.comp_def, Fin.coe_succAboveEmb,
        hcls]
      refine ⟨fun hT t => ?_, fun hT i => ?_⟩
      · simpa [hcls] using hT (b.succAbove t)
      · rcases eq_or_ne i b with rfl | hb
        · simpa [hclb] using hT a
        · obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hb
          simpa [hcls] using hT t
    rw [hiff]
    exact hv.topCoeff_eq R
  · have hiff : IsTransversal cl' (insert b (R.map s)) ↔
        a ∉ R ∧ IsTransversal cl (insert a R) := by
      rw [isTransversal_iff, isTransversal_iff]
      simp only [s, card_filter_insert_map b R (not_mem_map_succAbove b R), hclb, hcls]
      constructor
      · intro hT
        have ha : a ∉ R := fun ha => by
          have h1 := hT b
          rw [hclb, if_pos rfl] at h1
          have h2 : 0 < (R.filter fun t => cl t = cl a).card :=
            Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨ha, rfl⟩⟩
          omega
        refine ⟨ha, fun t => ?_⟩
        have h1 := hT (b.succAbove t)
        rw [hcls] at h1
        rw [Finset.filter_insert]
        split_ifs at h1 ⊢ with he
        · rw [Finset.card_insert_of_notMem fun hm => ha (Finset.mem_of_mem_filter _ hm)]
          exact h1
        · exact h1
      · rintro ⟨ha, hT⟩ i
        obtain ⟨t, ht⟩ : ∃ t, cl' i = cl t := by
          rcases eq_or_ne i b with rfl | hb
          · exact ⟨a, hclb⟩
          · obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hb
            exact ⟨t, hcls t⟩
        have h1 := hT t
        rw [Finset.filter_insert] at h1
        rw [ht]
        split_ifs at h1 ⊢ with he
        · rwa [Finset.card_insert_of_notMem fun hm => ha (Finset.mem_of_mem_filter _ hm)] at h1
        · simpa using h1
    rw [hw1, contract, ← topCoeff_eq_of_O_eq hO, map_add, hHt, add_zero, hiff]
    split_ifs with ha
    · rw [map_zero]
      exact ⟨fun h => absurd ha h.1, fun _ => rfl⟩
    · exact ⟨fun h => (hv.topCoeff_eq _).1 h.2,
        fun h => (hv.topCoeff_eq _).2 fun h' => h ⟨ha, h'⟩⟩

/-- A saddle that joins two components of one cluster keeps the level of cluster families. -/
theorem IsSwitch.merge_within (h : IsSwitch G G') {m : Fin (l + 1) → Fin n}
    {cl : Fin (l + 1) → ℕ} {L : ℤ} (a : Fin l) (b : Fin (l + 1))
    (heq : cl (b.succAbove a) = cl b) (hF : G.HasClusterFamily m cl L) :
    G'.HasClusterFamily (m ∘ b.succAbove) (cl ∘ b.succAbove) L :=
  (h.exists_familyMap_merge_within a b heq).elim fun _ hΦ => by
    simpa using hΦ.hasClusterFamily hF

/-- A saddle that splits a component raises the level of cluster families by one. -/
theorem IsSwitch.split (h : IsSwitch G G') {m : Fin (l + 1) → Fin n} {cl : Fin l → ℕ} {L : ℤ}
    (a : Fin l) (b : Fin (l + 1)) (hab : G'.comp (m (b.succAbove a)) = G'.comp (m b))
    (hF : G'.HasClusterFamily (m ∘ b.succAbove) cl L) :
    G.HasClusterFamily m (Fin.insertNth (α := fun _ => ℕ) b (cl a) cl) (L + 1) :=
  (h.exists_familyMap_split a b hab).elim fun _ hΦ => hΦ.hasClusterFamily hF

end Diagram

end Grid
