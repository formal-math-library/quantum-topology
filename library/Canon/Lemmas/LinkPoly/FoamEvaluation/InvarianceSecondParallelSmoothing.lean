/-
The parallel bigon, smoothed.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondParallelCode
import Canon.Lemmas.LinkPoly.FoamEvaluation.CodeSmoothing

/-!
# A parallel bigon smoothed is a bigon removed

At a parallel bigon the strand that turns at both crossings goes on as the one that passes over
them, so the diagram without the bigon is the one with its two crossings smoothed.

* `GlFoam.isReturn_passOverList`: passing over points gives the first returns.
* `GlFoam.DrawnDiagram.IsParallelBigon.turnPerm_eq`: turning at the bigon is passing over it, the
  sides at the first crossing exchanged.
* `GlFoam.DrawnDiagram.SecondParallelMatch.smoothMatch`: the correspondence.
-/

namespace GlFoam

/-- Passing over the points of a list gives the first returns, and those that close up are the
cycles among them. -/
theorem isReturn_passOverList {α : Type*} [Finite α] [DecidableEq α] {p : Equiv.Perm α} :
    ∀ (l : List α) {T : Set α} {q : Equiv.Perm α}, IsReturn p q T → l.Nodup → (∀ a ∈ l, a ∉ T) →
      IsReturn p (passOverList q l) ({a | a ∈ l} ∪ T) ∧
        (cyclesWithin p ({a | a ∈ l} ∪ T)).ncard = (cyclesWithin p T).ncard + closedCount q l
  | [], T, q, h, _, _ => by simp [passOverList, closedCount, h]
  | u :: l, T, q, h, hnd, hT => by
    obtain ⟨hu, hnd⟩ := List.nodup_cons.1 hnd
    have huT := hT u (by simp)
    have hset : {a | a ∈ u :: l} ∪ T = {a | a ∈ l} ∪ insert u T := by
      ext a
      simp only [List.mem_cons, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff]
      tauto
    obtain ⟨h₁, h₂⟩ := isReturn_passOverList l (h.skip huT) hnd fun a ha h' =>
      h'.elim (fun e => hu (e ▸ ha)) (hT a (List.mem_cons_of_mem _ ha))
    rw [hset]
    refine ⟨h₁, ?_⟩
    rw [h₂, h.cyclesWithin_insert huT, closedCount, add_assoc]
    congr 1
    by_cases hq : q u = u
    · simp [passOver, hq]
    · simp [passOver, hq]

namespace DrawnDiagram

/-- The other side is at the same crossing. -/
theorem fst_turnSide (D : DrawnDiagram) (S : Set (Fin D.numCrossings))
    (y : Fin D.numCrossings × Bool) : (D.turnSide S y).1 = y.1 := by
  classical
  by_cases hy : y.1 ∈ S
  · rw [show D.turnSide S y = (y.1, !y.2) from if_pos hy]
  · rw [show D.turnSide S y = y from if_neg hy]

variable {D : DrawnDiagram} {first last : Fin D.numCrossings}

/-- **Turning is passing over.**  Smoothing both crossings of a parallel bigon is passing over
them, the sides at the first crossing exchanged. -/
theorem IsParallelBigon.turnPerm_eq (h : D.IsParallelBigon first last)
    (x : Fin D.numCrossings × Bool) :
    D.turnPerm {first, last} x = D.turnSide {first} (D.arcPerm (D.turnSide {first} x)) := by
  classical
  have hF : ∀ l, D.turnSide {first} (first, l) = (first, !l) := fun l => if_pos rfl
  have hO : ∀ z : Fin D.numCrossings × Bool, z.1 ≠ first → D.turnSide {first} z = z :=
    fun z hz => if_neg hz
  by_cases hx : x.1 = first
  · obtain ⟨c, l⟩ := x
    obtain rfl : c = first := hx
    rw [hF, show D.arcPerm (c, !l) = (last, l) from by simpa [arcPerm] using h.arc (!l),
      turnPerm_of_mem (h.arc l) (Or.inr rfl), hO _ h.ne.symm]
    simp
  · have hl : (D.arcEnd x).1 ≠ last := fun e => by
      have he : D.arcEnd (first, !(D.arcEnd x).2) = D.arcEnd x := by
        rw [h.arc, Bool.not_not]
        exact Prod.ext e.symm rfl
      exact hx (congrArg Prod.fst (D.arcEnd_injective he)).symm
    rw [hO x hx]
    by_cases hy : (D.arcEnd x).1 = first
    · rw [turnPerm_of_mem rfl (Or.inl hy)]
      exact (if_pos hy).symm
    · rw [turnPerm_of_notMem rfl (by simp [hy, hl])]
      exact (hO _ hy).symm

namespace SecondParallelMatch

variable {D' : DrawnDiagram} (m : SecondParallelMatch D D')

/-- **The bigon smoothed.**  The diagram without the bigon is the one with its crossings
smoothed. -/
noncomputable def smoothMatch : SmoothMatch D' D {m.first, m.last} where
  crossing := Equiv.ofBijective
    (fun c => ⟨m.crossing c, by
      simpa using (m.exists_crossing_iff (m.crossing c)).1 ⟨c, rfl⟩⟩)
    ⟨fun _ _ e => m.crossing_injective (congrArg Subtype.val e), fun ⟨d, hd⟩ => by
      obtain ⟨c, rfl⟩ := (m.exists_crossing_iff d).2 (by simpa using hd)
      exact ⟨c, rfl⟩⟩
  positive_iff c := m.positive_iff c
  arcEnd_map z := by
    classical
    show ∃ n, (D.turnPerm {m.first, m.last})^[n + 1] (Prod.map m.crossing id z) =
      Prod.map m.crossing id (D'.arcEnd z) ∧ ∀ j < n,
        ((D.turnPerm {m.first, m.last})^[j + 1] (Prod.map m.crossing id z)).1 ∈
          ({m.first, m.last} : Set _)
    set θ := D.turnSide ({m.first} : Set (Fin D.numCrossings)) with hθ
    obtain ⟨hret, -⟩ := isReturn_passOverList (D.bigonPassages m.first m.last)
      (isReturn_empty D.arcPerm) (by simp [bigonPassages, m.bigon.ne]) (by simp)
    have hmem : ∀ y : Fin D.numCrossings × Bool,
        y ∈ {a | a ∈ D.bigonPassages m.first m.last} ∪ ∅ ↔
          y.1 ∈ ({m.first, m.last} : Set _) := by
      rintro ⟨c, l⟩
      cases l <;> simp [bigonPassages]
    have hout : ∀ c, m.crossing c ∉ ({m.first, m.last} : Set _) := fun c => by
      simpa using (m.exists_crossing_iff (m.crossing c)).1 ⟨c, rfl⟩
    have hfix : ∀ y : Fin D.numCrossings × Bool, y.1 ∉ ({m.first, m.last} : Set _) → θ y = y :=
      fun y hy => if_neg fun e => hy (Or.inl e)
    have hfst : ∀ y, (θ y).1 = y.1 := D.fst_turnSide _
    have hit : ∀ k y, (D.turnPerm {m.first, m.last})^[k] (θ y) = θ (D.arcPerm^[k] y) := by
      intro k y
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, m.bigon.turnPerm_eq, ← hθ,
          Function.iterate_succ_apply',
          show θ (θ (D.arcPerm^[k] y)) = D.arcPerm^[k] y from θ.symm_apply_apply _]
    obtain ⟨-, n, hn, hin⟩ := hret.2 (Prod.map m.crossing id z) (by rw [hmem]; exact hout z.1)
    rw [← hfix (Prod.map m.crossing id z) (hout z.1)]
    refine ⟨n, ?_, fun j hj => ?_⟩
    · rw [hit, hn, m.arcEnd_map, hfix _ (hout _)]
    · rw [hit, hfst]
      exact (hmem _).1 (hin j hj)
  loop := (Finite.card_eq.1 (by
    classical
    rw [Nat.card_sum, Nat.card_coe_set_eq (cyclesWithin _ _)]
    refine m.card_loop.trans (congrArg _ ?_)
    obtain ⟨-, hcount⟩ := isReturn_passOverList (D.bigonPassages m.first m.last)
      (isReturn_empty D.arcPerm) (by simp [bigonPassages, m.bigon.ne]) (by simp)
    rw [show cyclesWithin D.arcPerm ∅ = ∅ from cyclesWithin_eq_empty fun y hy => hy.elim,
      Set.ncard_empty, zero_add] at hcount
    rw [← hcount]
    set θ := D.turnSide ({m.first} : Set (Fin D.numCrossings)) with hθ
    have hfst : ∀ y, (θ y).1 = y.1 := D.fst_turnSide _
    have hconj : D.turnPerm {m.first, m.last} = θ * D.arcPerm * θ⁻¹ := Equiv.ext fun y => by
      rw [m.bigon.turnPerm_eq]
      rfl
    rw [hconj, ← Set.InjOn.ncard_image (f := Set.image θ)
      (θ.injective.image_injective.injOn (s := cyclesWithin D.arcPerm _))]
    congr 1
    ext O
    constructor
    · rintro ⟨_, ⟨y, rfl, hy⟩, rfl⟩
      refine ⟨θ y, ?_, ?_⟩
      · ext w
        simp only [Set.mem_image_equiv, Set.mem_ofPred_eq, Equiv.Perm.sameCycle_conj]
        simp
      · rintro w ⟨v, hv, rfl⟩
        rw [Set.mem_ofPred_eq, hfst]
        rcases hy hv with h | h
        · obtain ⟨c, l⟩ := v
          cases l <;> simpa [bigonPassages] using h
        · exact h.elim
    · rintro ⟨y, rfl, hy⟩
      refine ⟨{w | D.arcPerm.SameCycle (θ⁻¹ y) w}, ⟨θ⁻¹ y, rfl, fun w hw => ?_⟩, ?_⟩
      · have := hy (show (θ * D.arcPerm * θ⁻¹).SameCycle y (θ w) by
          rw [Equiv.Perm.sameCycle_conj]; simpa using hw)
        rw [Set.mem_ofPred_eq, hfst] at this
        obtain ⟨c, l⟩ := w
        refine Or.inl ?_
        cases l <;> simpa [bigonPassages] using this
      · ext w
        simp only [Set.mem_image_equiv, Set.mem_ofPred_eq, Equiv.Perm.sameCycle_conj]
        rfl)).some

end SecondParallelMatch

end DrawnDiagram

end GlFoam
