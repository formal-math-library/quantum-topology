import Canon.GaussDiagram.Formula.LongVirtualKnot
import Canon.GaussDiagram.VirtualMoves
import Canon.Lemmas.GaussDiagram.BasedCut
import Mathlib.Data.List.Sort

/-!
# Moves of cut-open diagrams are moves on the circle

If two based Gauss diagrams differ by a move that avoids the basepoint, the Gauss diagrams on the
circle from which they are cut differ by a virtual Reidemeister move.

## Main results

* `BasedGaussDiagram.isVirtualReidemeisterMove_of_cut`: the implication.
-/

namespace BasedGaussDiagram

variable {D D' : BasedGaussDiagram} {G G' : GaussDiagramB 1}
  {e : Fin (2 * D.arrows) ≃ Fin G.arrows × Bool}
  {e' : Fin (2 * D'.arrows) ≃ Fin G'.arrows × Bool}

/-- The arrow of the circle diagram at a point, named by its head. -/
theorem cut_headOf (h : ∀ i, (e i).2 = D.isHead i ∧ e (D.partner i) = ((e i).1, !(e i).2) ∧
      G.sign (e i).1 = D.sign i) (i : Fin (2 * D.arrows)) :
    e (D.headOf i) = ((e i).1, true) := by
  unfold headOf
  cases hi : D.isHead i
  · rw [if_neg (by simp), (h i).2.1, (h i).1, hi]
    rfl
  · rw [if_pos rfl]
    exact Prod.ext rfl ((h i).1.trans hi)

/-- The head of an arrow of the circle diagram is the point of that name. -/
theorem cut_symm_head (h : ∀ i, (e i).2 = D.isHead i ∧ e (D.partner i) = ((e i).1, !(e i).2) ∧
      G.sign (e i).1 = D.sign i) (x : Fin G.arrows) :
    D.isHead (e.symm (x, true)) = true ∧ D.headOf (e.symm (x, true)) = e.symm (x, true) := by
  have hb : D.isHead (e.symm (x, true)) = true := by rw [← (h _).1, Equiv.apply_symm_apply]
  exact ⟨hb, if_pos hb⟩

/-- Two neighbours on the line follow each other on the circle, in the same order. -/
theorem follows_of_cut (he : G.circle 0 = ↑(List.ofFn e)) {i j : Fin (2 * D.arrows)} {o : ℤˣ}
    (h : ((j : ℕ) : ℤ) - (i : ℕ) = (o : ℤ)) : G.Follows o (e i) (e j) := by
  have key : ∀ {i j : Fin (2 * D.arrows)}, (i : ℕ) + 1 = j → G.next (e i) = e j := by
    intro i j hij
    have h1 := next_pow_apply e he i 1
    rw [pow_one] at h1
    rw [h1]
    exact congrArg e (Fin.ext (by rw [Fin.val_mk, hij, Nat.mod_eq_of_lt j.2]))
  rcases Int.units_eq_one_or o with rfl | rfl
  · exact Or.inl ⟨rfl, key (by simp only [Units.val_one] at h; omega)⟩
  · exact Or.inr ⟨rfl, key (by simp only [Units.val_neg, Units.val_one] at h; omega)⟩

/-- Two neighbours on the line are adjacent on the circle. -/
theorem adjacent_of_cut (he : G.circle 0 = ↑(List.ofFn e)) {i j : Fin (2 * D.arrows)}
    (h : D.Neighbours i j) : G.Adjacent (e i) (e j) := by
  rcases h with h | h
  · rcases follows_of_cut he (i := i) (j := j) (o := 1) (by simp; omega) with ⟨-, h'⟩ | ⟨h', -⟩
    · exact Or.inl h'
    · exact absurd h' (by decide)
  · rcases follows_of_cut he (i := j) (j := i) (o := 1) (by simp; omega) with ⟨-, h'⟩ | ⟨h', -⟩
    · exact Or.inr h'
    · exact absurd h' (by decide)

/-- **A subdiagram of the line is a subdiagram of the circle.**  If `D` consists of the arrows of
`D'` with heads in `S`, then the circle diagram of `D` is the subdiagram of that of `D'` on an
injective choice of arrows, those whose heads lie in `S`. -/
theorem exists_isSubdiagram_of_cut {S : Finset (Fin (2 * D'.arrows))}
    (hD : D = D'.restrict S) (he : G.circle 0 = ↑(List.ofFn e))
    (h : ∀ i, (e i).2 = D.isHead i ∧ e (D.partner i) = ((e i).1, !(e i).2) ∧
      G.sign (e i).1 = D.sign i)
    (he' : G'.circle 0 = ↑(List.ofFn e'))
    (h' : ∀ i, (e' i).2 = D'.isHead i ∧ e' (D'.partner i) = ((e' i).1, !(e' i).2) ∧
      G'.sign (e' i).1 = D'.sign i) :
    ∃ τ : Fin G.arrows → Fin G'.arrows, GaussDiagramB.IsSubdiagram G G' τ ∧
      ∀ y, (∃ x, τ x = y) ↔ e'.symm (y, true) ∈ S := by
  subst hD
  set o := (D'.ends S).orderIsoOfFin (D'.card_ends S)
  let ι : Fin (2 * (D'.restrict S).arrows) → Fin (2 * D'.arrows) := fun j => (o j : _)
  have hι : StrictMono ι := fun a b hab => o.strictMono hab
  have hrange : ∀ i, (∃ j, ι j = i) ↔ D'.headOf i ∈ S := fun i => by
    refine ⟨?_, fun hi => ⟨o.symm ⟨i, D'.mem_ends.2 hi⟩, ?_⟩⟩
    · rintro ⟨j, rfl⟩
      exact D'.mem_ends.1 (o j).2
    · exact congrArg Subtype.val (o.apply_symm_apply _)
  have hp : ∀ j, ι ((D'.restrict S).partner j) = D'.partner (ι j) := fun j =>
    congrArg Subtype.val (o.apply_symm_apply _)
  have hb : ∀ j, (e j).2 = (e' (ι j)).2 := fun j => by
    rw [(h j).1, (h' _).1]
    rfl
  let τ : Fin G.arrows → Fin G'.arrows := fun x => (e' (ι (e.symm (x, true)))).1
  have hτ : ∀ j, τ (e j).1 = (e' (ι j)).1 := fun j => by
    change (e' (ι (e.symm ((e j).1, true)))).1 = _
    rw [← cut_headOf h j, Equiv.symm_apply_apply]
    unfold headOf
    split_ifs
    · rfl
    · rw [hp, (h' _).2.1]
  have hinj : Function.Injective τ := fun x y hxy => by
    have hx := (cut_symm_head h x).1
    have hy := (cut_symm_head h y).1
    have e1 : e' (ι (e.symm (x, true))) = e' (ι (e.symm (y, true))) :=
      Prod.ext hxy (((h' _).1.trans hx).trans ((h' _).1.trans hy).symm)
    exact congrArg Prod.fst (e.symm.injective (hι.injective (e'.injective e1)))
  have hmem : ∀ y, (∃ x, τ x = y) ↔ e'.symm (y, true) ∈ S := fun y => by
    constructor
    · rintro ⟨x, rfl⟩
      have hm := (hrange _).1 ⟨e.symm (x, true), rfl⟩
      have e1 : e'.symm (τ x, true) = D'.headOf (ι (e.symm (x, true))) :=
        (Equiv.symm_apply_eq _).2 (cut_headOf h' _).symm
      rwa [e1]
    · intro hy
      obtain ⟨j, hj⟩ := (hrange _).2 ((cut_symm_head h' y).2.symm ▸ hy)
      exact ⟨(e j).1, by rw [hτ, hj, Equiv.apply_symm_apply]⟩
  refine ⟨τ, ⟨hinj, fun i => ?_, fun x => ?_⟩, hmem⟩
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [he, he', Cycle.map_coe, List.map_ofFn]
    refine congrArg Cycle.ofList ?_
    rw [List.ofFn_eq_map (f := e'), List.filter_map]
    have hlist : List.ofFn ι =
        (List.finRange (2 * D'.arrows)).filter fun i => decide (∃ b, τ b = (e' i).1) := by
      refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) (List.pairwise_ofFn.2 fun _ _ hij => hι hij)
        ((List.pairwise_lt_finRange _).filter _) fun i => ?_
      rw [List.mem_ofFn', Set.mem_range, hrange, List.mem_filter, decide_eq_true_eq, hmem]
      simp [← cut_headOf h' i]
    change _ = List.map e' ((List.finRange (2 * D'.arrows)).filter fun i =>
      decide (∃ b, τ b = (e' i).1))
    rw [← hlist, List.map_ofFn]
    congr 1
    funext j
    exact Prod.ext (hτ j) (hb j)
  · have hx := cut_symm_head h x
    have e1 := (h (e.symm (x, true))).2.2
    rw [Equiv.apply_symm_apply] at e1
    rw [e1, show τ x = (e' (ι (e.symm (x, true)))).1 from rfl, (h' _).2.2]
    rfl

/-- **Moves of cut-open diagrams are moves on the circle.** -/
theorem isVirtualReidemeisterMove_of_cut (hm : IsReidemeisterMove D D')
    (hG : ∃ e : Fin (2 * D.arrows) → Fin G.arrows × Bool, G.circle 0 = ↑(List.ofFn e) ∧
      ∀ i, (e i).2 = D.isHead i ∧ (e (D.partner i)).1 = (e i).1 ∧ G.sign (e i).1 = D.sign i)
    (hG' : ∃ e : Fin (2 * D'.arrows) → Fin G'.arrows × Bool, G'.circle 0 = ↑(List.ofFn e) ∧
      ∀ i, (e i).2 = D'.isHead i ∧ (e (D'.partner i)).1 = (e i).1 ∧ G'.sign (e i).1 = D'.sign i) :
    G.IsVirtualReidemeisterMove G' := by
  obtain ⟨e, he, h⟩ := exists_equiv_of_cut hG
  obtain ⟨e', he', h'⟩ := exists_equiv_of_cut hG'
  left
  have htail : ∀ a, D'.isHead a = true →
      e' a = GaussDiagramB.head (e' a).1 ∧ e' (D'.partner a) = GaussDiagramB.tail (e' a).1 :=
    fun a ha => ⟨Prod.ext rfl ((h' a).1.trans ha), by rw [(h' a).2.1, (h' a).1, ha]; rfl⟩
  have hne : ∀ {a b}, D'.isHead a = true → D'.isHead b = true → a ≠ b → (e' a).1 ≠ (e' b).1 :=
    fun {a b} ha hb hab e1 => hab (e'.injective
      (Prod.ext e1 (((h' a).1.trans ha).trans ((h' b).1.trans hb).symm)))
  rcases hm with ⟨a, ha, hn, hD⟩ | ⟨a, b, ha, hb, hs, hn, hn', hD⟩ | h3
  · obtain ⟨τ, hτ, hmem⟩ := exists_isSubdiagram_of_cut hD he h he' h'
    refine Or.inl ⟨(e' a).1, τ, fun y => ?_, ?_, hτ⟩
    · rw [hmem, Finset.mem_sdiff, Finset.mem_singleton]
      refine ⟨fun hy e1 => hy.2 ?_, fun hy => ⟨?_, fun e1 => hy ?_⟩⟩
      · rw [e1, Equiv.symm_apply_eq]
        exact ((htail a ha).1).symm
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (cut_symm_head h' y).1⟩
      · rw [← e1, Equiv.apply_symm_apply]
    · have := adjacent_of_cut he' hn
      rw [(htail a ha).2, (htail a ha).1] at this
      exact this.symm
  · have hab : a ≠ b := by
      rintro rfl
      rcases hn with hn | hn <;> omega
    obtain ⟨τ, hτ, hmem⟩ := exists_isSubdiagram_of_cut hD he h he' h'
    refine Or.inr (Or.inl ⟨(e' a).1, (e' b).1, τ, hne ha hb hab, fun y => ?_, ?_, ?_, ?_, hτ⟩)
    · rw [hmem, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun hy => ⟨fun e1 => hy.2.1 ?_, fun e1 => hy.2.2 ?_⟩,
        fun hy => ⟨?_, fun e1 => hy.1 ?_, fun e1 => hy.2 ?_⟩⟩
      · rw [e1, Equiv.symm_apply_eq]
        exact ((htail a ha).1).symm
      · rw [e1, Equiv.symm_apply_eq]
        exact ((htail b hb).1).symm
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (cut_symm_head h' y).1⟩
      · rw [← e1, Equiv.apply_symm_apply]
      · rw [← e1, Equiv.apply_symm_apply]
    · rw [(h' a).2.2, (h' b).2.2]
      exact hs
    · have := adjacent_of_cut he' hn'
      rwa [(htail a ha).2, (htail b hb).2] at this
    · have := adjacent_of_cut he' hn
      rwa [(htail a ha).1, (htail b hb).1] at this
  · obtain ⟨a, b, c, o, hab, hac, hbc, ha, hb, hc, h1, h2, h3, hD⟩ := h3
    obtain ⟨π, hπ⟩ : ∃ π, π = Equiv.swap (D.partner a) (D.partner b) *
        Equiv.swap a (D.partner c) * Equiv.swap b c := ⟨_, rfl⟩
    rw [← hπ] at hD
    subst hD
    have htail0 : ∀ a, D.isHead a = true →
        e a = GaussDiagramB.head (e a).1 ∧ e (D.partner a) = GaussDiagramB.tail (e a).1 :=
      fun a ha => ⟨Prod.ext rfl ((h a).1.trans ha), by rw [(h a).2.1, (h a).1, ha]; rfl⟩
    have hne0 : ∀ {a b}, D.isHead a = true → D.isHead b = true → a ≠ b → (e a).1 ≠ (e b).1 :=
      fun {a b} ha hb hab e1 => hab (e.injective
        (Prod.ext e1 (((h a).1.trans ha).trans ((h b).1.trans hb).symm)))
    have hswap : ∀ i, GaussDiagramB.triangleSwap (e a).1 (e b).1 (e c).1 (e i) = e (π i) := by
      intro i
      rw [GaussDiagramB.triangleSwap, ← (htail0 a ha).2, ← (htail0 b hb).2, ← (htail0 a ha).1,
        ← (htail0 c hc).2, ← (htail0 b hb).1, ← (htail0 c hc).1, hπ]
      simp only [Equiv.Perm.mul_apply]
      rw [e.injective.swap_apply, e.injective.swap_apply, e.injective.swap_apply]
    let f : Fin G.arrows → Fin G'.arrows := fun x => (e' (π.symm (e.symm (x, true)))).1
    let f' : Fin G'.arrows → Fin G.arrows := fun y => (e (π (e'.symm (y, true)))).1
    have hhead : ∀ i, (D.permute π).headOf i = π.symm (D.headOf (π i)) := fun i => by
      by_cases hb : D.isHead (π i) = true
      · exact (if_pos hb).trans
          ((π.symm_apply_apply i).symm.trans (congrArg π.symm (if_pos hb).symm))
      · exact (if_neg hb).trans (congrArg π.symm (if_neg hb).symm)
    have hf : ∀ i, f (e (π i)).1 = (e' i).1 := fun i => by
      change (e' (π.symm (e.symm ((e (π i)).1, true)))).1 = _
      rw [← cut_headOf h (π i), Equiv.symm_apply_apply]
      have e1 := congrArg Prod.fst (cut_headOf h' i)
      exact (congrArg (fun z => (e' z).1) (hhead i).symm).trans e1
    have hf' : ∀ i, f' (e' i).1 = (e (π i)).1 := fun i => by
      change (e (π (e'.symm ((e' i).1, true)))).1 = _
      rw [← cut_headOf h' i, Equiv.symm_apply_apply, hhead, Equiv.apply_symm_apply, cut_headOf h]
    let σ : Fin G.arrows ≃ Fin G'.arrows :=
      { toFun := f
        invFun := f'
        left_inv := fun x => by
          have := hf' (π.symm (e.symm (x, true)))
          simpa [f] using this
        right_inv := fun y => by
          have := hf (e'.symm (y, true))
          simpa [f'] using this }
    refine Or.inr (Or.inr ⟨(e a).1, (e b).1, (e c).1, o, σ, hne0 ha hb hab, hne0 ha hc hac,
      hne0 hb hc hbc, ?_, ?_, ?_, fun i => ?_, fun x => ?_⟩)
    · rw [(h a).2.2, (h c).2.2, ← (htail0 a ha).2, ← (htail0 b hb).2]
      exact follows_of_cut he h1
    · rw [(h a).2.2, (h b).2.2, ← (htail0 a ha).1, ← (htail0 c hc).2]
      exact follows_of_cut he h2
    · rw [← (htail0 b hb).1, ← (htail0 c hc).1]
      exact follows_of_cut he h3
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      rw [he, he', Cycle.map_coe, List.map_ofFn]
      refine congrArg Cycle.ofList ?_
      refine congrArg List.ofFn (funext fun j => ?_)
      change e' j = Prod.map σ id (GaussDiagramB.triangleSwap (e a).1 (e b).1 (e c).1 (e j))
      have e1 : (Prod.map σ id (e (π j))) = e' j :=
        Prod.ext (hf j) ((h (π j)).1.trans (h' j).1.symm)
      exact e1.symm.trans (congrArg (Prod.map σ id) (hswap j).symm)
    · have e1 := (h (e.symm (x, true))).2.2
      rw [Equiv.apply_symm_apply] at e1
      change G'.sign (f x) = G.sign x
      exact (h' (π.symm (e.symm (x, true)))).2.2.trans
        ((congrArg D.sign (π.apply_symm_apply _)).trans e1.symm)

end BasedGaussDiagram
