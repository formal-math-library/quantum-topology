import Canon.Lemmas.GaussDiagram.ToLinkGauss
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Renumberings of Gauss diagrams on numbered and on unnumbered circles

A Gauss diagram on `n` numbered circles gives a Gauss diagram on unnumbered circles
(`GaussDiagramB.toLinkGauss`).  This file proves that nothing but the numbering of the circles is
lost: two diagrams that become equal up to a renumbering of the arrows differ by a renumbering of
the circles and of the arrows.

## Main results

* `Published3.GaussDiagram.iso_of_next`: a bijection between the arrows that keeps the signs and
  the steps along the circles comes from a renumbering.
* `Published3.GaussDiagram.exists_isSubdiagram`: any set of arrows can be deleted.
* `Published3.GaussDiagram.exists_toLinkGauss_eq`: the circles of a Gauss diagram can be numbered.
-/

namespace Published3.GaussDiagram

open GaussDiagramB

variable {n : ℕ} {D D' : GaussDiagramB n}

/-- A bijection of arrow ends that commutes with the steps along the circles carries the cyclic
word of a circle to the cyclic word of the circle that carries the image of one of its ends. -/
theorem map_circle_eq (f : Fin D.arrows × Bool ≃ Fin D'.arrows × Bool)
    (hf : ∀ p, D'.next (f p) = f (D.next p)) {i j : Fin n} {x : Fin D.arrows × Bool}
    (hx : x ∈ D.circle i) (hy : f x ∈ D'.circle j) : (D.circle i).map f = D'.circle j := by
  obtain ⟨t, ht⟩ := D.exists_circle_eq_cons_of_mem hx
  obtain ⟨t', ht'⟩ := D'.exists_circle_eq_cons_of_mem hy
  have hpow : ∀ k : ℕ, (D'.next ^ k) (f x) = f ((D.next ^ k) x) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, hf]
  have hnd : (x :: t).Nodup := by
    have := D.nodup i
    rw [ht] at this
    exact Cycle.nodup_coe_iff.1 this
  have hnd' : (f x :: t').Nodup := by
    have := D'.nodup j
    rw [ht'] at this
    exact Cycle.nodup_coe_iff.1 this
  have hlen : t'.length = t.length := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · -- the image of the start comes back too early
      have h1 := (D'.next_pow_of_circle_eq_cons ht' 0 (Nat.zero_le _)).2
      have h2 := (D.next_pow_of_circle_eq_cons ht (t'.length + 1) (by omega)).1
      rw [hpow] at h1
      have h3 := f.injective h1
      rw [h2] at h3
      have h4 : (x :: t)[t'.length + 1]'(by simp; omega) = (x :: t)[0]'(by simp) := h3
      have := (List.Nodup.getElem_inj_iff hnd).1 h4
      omega
    · have h1 := (D.next_pow_of_circle_eq_cons ht 0 (Nat.zero_le _)).2
      have h2 := (D'.next_pow_of_circle_eq_cons ht' (t.length + 1) (by omega)).1
      rw [hpow, h1] at h2
      have h4 : (f x :: t')[0]'(by simp) = (f x :: t')[t.length + 1]'(by simp; omega) := h2
      have := (List.Nodup.getElem_inj_iff hnd').1 h4
      omega
  rw [ht, ht', Cycle.map_coe]
  congr 1
  refine List.ext_getElem (by simp [hlen]) fun k h1 h2 => ?_
  have hk : k ≤ t.length := by simpa [Nat.lt_succ_iff] using h1
  rw [List.getElem_map, ← (D.next_pow_of_circle_eq_cons ht k hk).1,
    ← (D'.next_pow_of_circle_eq_cons ht' k (by omega)).1, hpow]

/-- A bijection between the arrows that keeps the signs and commutes with the steps along the
circles is part of a renumbering, if equally many circles carry no end. -/
theorem iso_of_next (σ : Fin D.arrows ≃ Fin D'.arrows) (hs : ∀ a, D.sign a = D'.sign (σ a))
    (hn : ∀ p, D'.next (Prod.map σ id p) = Prod.map σ id (D.next p))
    (hf : D.toLinkGauss.free = D'.toLinkGauss.free) : D.Iso D' := by
  let f : Fin D.arrows × Bool ≃ Fin D'.arrows × Bool := Equiv.prodCongr σ (Equiv.refl Bool)
  have hfn : ∀ p, D'.next (f p) = f (D.next p) := hn
  -- the circle of `D'` that carries the image of a circle with ends
  have hex : ∀ i : {i // ¬ (D.circle i).length = 0},
      ∃ j : {j // ¬ (D'.circle j).length = 0}, (D.circle i).map f = D'.circle j := by
    rintro ⟨i, hi⟩
    obtain ⟨x, hx⟩ := exists_mem_of_cycle_length_ne_zero hi
    obtain ⟨j, hj⟩ := D'.exists_mem_circle_of_end (f x)
    exact ⟨⟨j, cycle_length_ne_zero_of_mem hj⟩, map_circle_eq f hfn hx hj⟩
  choose g hg using hex
  have hbij : Function.Bijective g := by
    constructor
    · rintro ⟨i, hi⟩ ⟨i', hi'⟩ h
      have h1 := (hg ⟨i, hi⟩).trans
        ((congrArg (fun j => D'.circle j.1) h).trans (hg ⟨i', hi'⟩).symm)
      obtain ⟨x, hx⟩ := exists_mem_of_cycle_length_ne_zero hi
      have h2 : f x ∈ (D.circle i').map f := by
        rw [← h1]
        exact Cycle.mem_map.2 ⟨x, hx, rfl⟩
      obtain ⟨x', hx', hxx⟩ := Cycle.mem_map.1 h2
      rw [f.injective hxx] at hx'
      exact Subtype.ext (D.circle_eq_of_mem hx hx')
    · rintro ⟨j, hj⟩
      obtain ⟨y, hy⟩ := exists_mem_of_cycle_length_ne_zero hj
      obtain ⟨i, hi⟩ := D.exists_mem_circle_of_end (f.symm y)
      refine ⟨⟨i, cycle_length_ne_zero_of_mem hi⟩, Subtype.ext ?_⟩
      have h1 : y ∈ D'.circle (g ⟨i, cycle_length_ne_zero_of_mem hi⟩) := by
        rw [← hg]
        exact Cycle.mem_map.2 ⟨_, hi, f.apply_symm_apply y⟩
      exact D'.circle_eq_of_mem h1 hy
  have hcard : Fintype.card {i // (D.circle i).length = 0} =
      Fintype.card {i // (D'.circle i).length = 0} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact hf
  let ρ : Equiv.Perm (Fin n) :=
    Equiv.subtypeCongr (Fintype.equivOfCardEq hcard) (Equiv.ofBijective g hbij)
  refine ⟨ρ, σ, fun i => ?_, hs⟩
  by_cases hi : (D.circle i).length = 0
  · have h1 : ρ i = (Fintype.equivOfCardEq hcard ⟨i, hi⟩).1 := by
      simp [ρ, Equiv.subtypeCongr, hi]
    have h2 := (Fintype.equivOfCardEq hcard ⟨i, hi⟩).2
    have nil_of_length : ∀ {α : Type} (s : Cycle α), s.length = 0 → s = Cycle.nil := by
      intro α s hs
      induction s using Quotient.inductionOn' with
      | h l => exact congrArg _ (List.length_eq_zero_iff.1 hs)
    rw [h1, nil_of_length _ h2, nil_of_length _ hi]
    rfl
  · have h1 : ρ i = (g ⟨i, hi⟩).1 := by
      simp [ρ, Equiv.subtypeCongr, hi]
    rw [h1]
    exact hg ⟨i, hi⟩

/-- Every set of arrows can be deleted from a Gauss diagram on `n` numbered circles: there is a
diagram that it induces on the other arrows. -/
theorem exists_isSubdiagram (D : GaussDiagramB n) (S : Finset (Fin D.arrows)) :
    ∃ (E : GaussDiagramB n) (ι : Fin E.arrows → Fin D.arrows),
      (∀ x, (∃ y, ι y = x) ↔ x ∉ S) ∧ IsSubdiagram E D ι := by
  classical
  let e : {x // x ∉ S} ≃ Fin (Fintype.card {x // x ∉ S}) := Fintype.equivFin _
  let ι : Fin (Fintype.card {x // x ∉ S}) → Fin D.arrows := fun y => (e.symm y).1
  have hι : Function.Injective ι := fun y y' h => e.symm.injective (Subtype.ext h)
  have hrange : ∀ x, (∃ y, ι y = x) ↔ x ∉ S := fun x =>
    ⟨by rintro ⟨y, rfl⟩; exact (e.symm y).2, fun h => ⟨e ⟨x, h⟩, by simp [ι]⟩⟩
  let g : Fin D.arrows × Bool → Option (Fin (Fintype.card {x // x ∉ S}) × Bool) := fun p =>
    if h : p.1 ∉ S then some (e ⟨p.1, h⟩, p.2) else none
  have hg : ∀ p, (g p).map (Prod.map ι id) = if p.1 ∉ S then some p else none := by
    intro p
    by_cases h : p.1 ∉ S
    · simp [g, ι, h]
    · simp [g, h]
  let w : Fin n → List (Fin D.arrows × Bool) := fun i => Quotient.out (D.circle i)
  have hw : ∀ i, D.circle i = (w i : Cycle _) := fun i => (Quotient.out_eq (D.circle i)).symm
  have hmap : ∀ i, ((w i).filterMap g).map (Prod.map ι id) =
      (w i).filter fun p => decide (p.1 ∉ S) := by
    intro i
    rw [List.map_filterMap, ← List.filterMap_eq_filter]
    refine List.filterMap_congr fun p _ => ?_
    rw [hg]
    simp [Option.guard]
  have hinj : Function.Injective (Prod.map ι (id : Bool → Bool)) :=
    Function.Injective.prodMap hι Function.injective_id
  have hmem : ∀ p i, p ∈ (w i).filterMap g ↔ Prod.map ι id p ∈ D.circle i := by
    intro p i
    rw [hw i, Cycle.mem_coe_iff, ← List.mem_map_of_injective hinj, hmap, List.mem_filter]
    exact and_iff_left (decide_eq_true ((hrange _).1 ⟨p.1, rfl⟩))
  refine ⟨{ arrows := Fintype.card {x // x ∉ S}
            circle := fun i => (((w i).filterMap g : List _) : Cycle _)
            nodup := fun i => ?_
            mem_iff := fun p => ?_
            sign := fun a => D.sign (ι a) }, ι, hrange, hι, fun i => ?_, fun _ => rfl⟩
  · have h1 : (w i).Nodup := by
      have := D.nodup i
      rw [hw i] at this
      exact Cycle.nodup_coe_iff.1 this
    have h2 := h1.filter fun p => decide (p.1 ∉ S)
    rw [← hmap] at h2
    exact Cycle.nodup_coe_iff.2 (List.Nodup.of_map _ h2)
  · obtain ⟨i, hi⟩ := D.mem_iff (Prod.map ι id p)
    exact ⟨i, fun j => by rw [← hi j, ← hmem]; exact Cycle.mem_coe_iff⟩
  · refine (Cycle.map_coe _ _).trans ?_
    rw [hmap, hw i]
    refine congrArg _ (List.filter_congr fun p _ => ?_)
    simp only [hrange]

/-- The circles of every Gauss diagram can be numbered: a Gauss diagram with `n` unnumbered circles
is given by one with `n` numbered circles. -/
theorem exists_toLinkGauss_eq (A : LinkGaussDiagram) (hn : A.numCircles = n) :
    ∃ D : GaussDiagramB n, D.toLinkGauss = A := by
  classical
  have hper : ∀ x, x ∈ Function.periodicPts A.next := fun x =>
    Function.Injective.mem_periodicPts A.next.injective x
  have hiter : ∀ (k : ℕ) x, A.next^[k] x = (A.next ^ k) x := fun k x => by
    rw [Equiv.Perm.iterate_eq_pow]
  let Q := Quotient (Equiv.Perm.SameCycle.setoid A.next)
  have hcard : Fintype.card (Q ⊕ Fin A.free) = Fintype.card (Fin n) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, ← hn, ← Nat.card_eq_fintype_card]
    rfl
  let e : Q ⊕ Fin A.free ≃ Fin n := Fintype.equivOfCardEq hcard
  let c : Q ⊕ Fin A.free → Cycle (Fin A.m × Bool) :=
    Sum.elim (fun q => Function.periodicOrbit A.next q.out) fun _ => Cycle.nil
  have hmem : ∀ x q, x ∈ c (Sum.inl q) ↔ q = Quotient.mk _ x := by
    intro x q
    have h1 : x ∈ c (Sum.inl q) ↔ ∃ k, A.next^[k] q.out = x :=
      Function.mem_periodicOrbit_iff (hper _)
    rw [h1]
    constructor
    · rintro ⟨k, hk⟩
      rw [hiter] at hk
      rw [← q.out_eq]
      exact Quotient.sound (⟨k, by simpa using hk⟩ : A.next.SameCycle _ _)
    · rintro rfl
      have h2 : A.next.SameCycle (Quotient.mk (Equiv.Perm.SameCycle.setoid A.next) x).out x :=
        Quotient.mk_out (s := Equiv.Perm.SameCycle.setoid A.next) x
      obtain ⟨k, hk⟩ := h2.exists_nat_pow_eq
      exact ⟨k, by rw [hiter]; exact hk⟩
  let D : GaussDiagramB n :=
    { arrows := A.m
      circle := fun i => c (e.symm i)
      nodup := fun i => by
        rcases h : e.symm i with q | j
        · exact Function.nodup_periodicOrbit
        · exact Cycle.nodup_nil
      mem_iff := fun x => by
        refine ⟨e (Sum.inl (Quotient.mk _ x)), fun i => ?_⟩
        rw [← e.symm_apply_eq]
        rcases h : e.symm i with q | j
        · rw [hmem, Sum.inl.injEq]
        · exact ⟨fun h => absurd h (Cycle.notMem_nil x), fun h => by cases h⟩
      sign := A.sign }
  refine ⟨D, ?_⟩
  have hnext : D.next = A.next := by
    ext1 x
    have h1 : D.circle (e (Sum.inl (Quotient.mk _ x))) =
        (((List.range (Function.minimalPeriod A.next x)).map fun k => A.next^[k] x : List _) :
          Cycle (Fin A.m × Bool)) := by
      have h2 : D.circle (e (Sum.inl (Quotient.mk _ x))) = c (Sum.inl (Quotient.mk _ x)) :=
        congrArg c (e.symm_apply_apply _)
      obtain ⟨k, hk⟩ := (Function.mem_periodicOrbit_iff (hper _)).1 ((hmem x _).2 rfl)
      rw [h2, ← Function.periodicOrbit_def]
      refine (Function.periodicOrbit_apply_iterate_eq (hper _) k).symm.trans ?_
      rw [hk]
    have hpos := Function.minimalPeriod_pos_of_mem_periodicPts (hper x)
    have h3 := D.next_getElem_of_circle_eq h1 0 (by simpa using hpos)
    simpa [Function.iterate_mod_minimalPeriod_eq] using h3
  have hfree : D.toLinkGauss.free = A.free := by
    have h1 : ∀ i, (D.circle i).length = 0 ↔ ∃ j, e (Sum.inr j) = i := by
      intro i
      show (c (e.symm i)).length = 0 ↔ _
      rcases h : e.symm i with q | j
      · have h2 : (c (Sum.inl q)).length ≠ 0 := by
          show (Function.periodicOrbit A.next q.out).length ≠ 0
          rw [Function.periodicOrbit_length]
          exact (Function.minimalPeriod_pos_of_mem_periodicPts (hper _)).ne'
        refine iff_of_false h2 ?_
        rintro ⟨j, rfl⟩
        rw [e.symm_apply_apply] at h
        cases h
      · exact iff_of_true rfl ⟨j, by rw [← h, e.apply_symm_apply]⟩
    show (Finset.univ.filter fun i => (D.circle i).length = 0).card = A.free
    have h2 : (Finset.univ.filter fun i => (D.circle i).length = 0) =
        Finset.univ.image fun j => e (Sum.inr j) := by
      ext i
      simp [h1]
    rw [h2]
    exact (Finset.card_image_of_injective _ (e.injective.comp Sum.inr_injective)).trans
      (by rw [Finset.card_univ, Fintype.card_fin])
  show (⟨A.m, D.next, A.sign, D.toLinkGauss.free⟩ : LinkGaussDiagram) = A
  rw [hnext, hfree]

end Published3.GaussDiagram
