/-
Stretches of arcs in a pair of turned links.
-/
import Canon.Lemmas.Diagram.MarkedReach
import Canon.Lemmas.Knot.IntervalLift
import Canon.Lemmas.Khovanov.Mutation.TurnedPairDarts

/-!
# Stretches of arcs in a turned pair

A stretch of a component that stays on one side of the wall, except perhaps at its ends, is
carried by the map of that side to a stretch of a component of the other link.  So stretches of
arcs of the two codes correspond.

## Main results

* `Knot.TurnedPair.exists_lift`: the change of parameter along a stretch on one side.
* `Knot.TurnedPair.IsTransfer.exists_reaches`: the corresponding stretch of an arc.
-/

open Set Diagram
open scoped Manifold

noncomputable section

namespace Knot

/-- Between two parameters on opposite sides of the wall there is a parameter on the wall. -/
theorem exists_norm_eq_one_of_ne {n : ℕ}
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} {i : Fin n} {t u : ℝ}
    (htu : decide (‖vertProj (L i t)‖ < 1) ≠ decide (‖vertProj (L i u)‖ < 1)) :
    ∃ s ∈ uIcc t u, ‖vertProj (L i s)‖ = 1 := by
  have hc : Continuous fun s => ‖vertProj (L i s)‖ :=
    (vertProjL.continuous.comp (L.contDiff i).continuous).norm
  refine intermediate_value_uIcc hc.continuousOn ?_
  simp only [ne_eq, decide_eq_decide] at htu
  rw [mem_uIcc]
  by_cases ht : ‖vertProj (L i t)‖ < 1
  · exact Or.inl ⟨ht.le, not_lt.1 fun hu => htu ⟨fun _ => hu, fun _ => ht⟩⟩
  · refine Or.inr ⟨le_of_not_gt fun hu => ?_, not_lt.1 ht⟩
    exact htu ⟨fun h => absurd h ht, fun h => absurd h hu.asymm⟩

/-- The closure of a stretch on one side of the wall is on this side or on the wall. -/
theorem decide_norm_eq_of_mem_Icc {n : ℕ}
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} {i : Fin n} {a b t u : ℝ}
    (hside : ∀ x ∈ Ioo a b, ‖vertProj (L i x)‖ ≠ 1) (ht : t ∈ Icc a b) (hu : u ∈ Ioo a b)
    (hne : ‖vertProj (L i t)‖ ≠ 1) :
    decide (‖vertProj (L i t)‖ < 1) = decide (‖vertProj (L i u)‖ < 1) := by
  by_contra hd
  obtain ⟨s, hs, hs1⟩ := exists_norm_eq_one_of_ne hd
  rcases mem_uIcc.1 hs with h | h
  · rcases h.1.lt_or_eq with h' | h'
    · exact hside s ⟨lt_of_le_of_lt ht.1 h', lt_of_le_of_lt h.2 hu.2⟩ hs1
    · exact hne (h' ▸ hs1)
  · rcases h.2.lt_or_eq with h' | h'
    · exact hside s ⟨lt_of_lt_of_le hu.1 h.1, lt_of_lt_of_le h' ht.2⟩ hs1
    · exact hne (h' ▸ hs1)

namespace TurnedPair

variable {n n' : ℕ} {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n'}
  (hM : TurnedPair L L') {D : PlaneDiagram n} {D' : PlaneDiagram n'}

/-- The map of a side permutes the points of the first link on the wall among themselves. -/
theorem sideTurn_wallPoint (b : Bool) (k : ZMod 4) :
    hM.sideTurn b (wallPoint k) = wallPoint (if b then axisPerm hM.axis k else k) := by
  cases b <;> simp [sideTurn, axisTurn_wallPoint]

/-- The map of a side carries the points of the stretch on this side to points of the second
link. -/
theorem sideTurn_mem_carrier {i : Fin n} {t : ℝ} {b : Bool}
    (hb : ‖vertProj (L i t)‖ ≠ 1 → decide (‖vertProj (L i t)‖ < 1) = b) :
    hM.sideTurn b (L i t) ∈ L'.carrier := by
  by_cases h1 : ‖vertProj (L i t)‖ = 1
  · obtain ⟨k, hk⟩ := exists_eq_wallPoint_of_norm_eq_one hM.width_pos.le hM.mem_wall h1
    rw [hk, sideTurn_wallPoint, hM.mem_wall' _ (by
      rw [norm_vertProj_wallPoint, sub_self, abs_zero]; exact hM.width_pos.le)]
    exact ⟨_, by rw [norm_vertProj_wallPoint, one_smul]⟩
  · rw [hM.mem_carrier_iff, move, norm_vertProj_sideTurn, hb h1, sideTurn_sideTurn]
    exact mem_iUnion.2 ⟨i, mem_range_self t⟩

/-- **The change of parameter along a stretch on one side of the wall.** -/
theorem exists_lift {i : Fin n} {a b : ℝ} (hab : a < b) {σ : Bool}
    (hside : ∀ x ∈ Ioo a b, ‖vertProj (L i x)‖ ≠ 1 ∧ decide (‖vertProj (L i x)‖ < 1) = σ) :
    ∃ (i' : Fin n') (ψ : ℝ → ℝ), Continuous ψ ∧
      (∀ t ∈ Icc a b, L' i' (ψ t) = hM.sideTurn σ (L i t)) ∧
      (if σ && hM.insideReversed then StrictAntiOn ψ (Icc a b) else StrictMonoOn ψ (Icc a b)) := by
  obtain ⟨u, hu⟩ := exists_between hab
  have hmem : ∀ t ∈ Icc a b, hM.sideTurn σ (L i t) ∈ L'.carrier := fun t ht =>
    hM.sideTurn_mem_carrier fun h1 =>
      (decide_norm_eq_of_mem_Icc (fun x hx => (hside x hx).1) ht hu h1).trans (hside u hu).2
  have hdir : ∀ t ∈ Ioo a b, ∀ j v, L' j v = hM.sideTurn σ (L i t) →
      ∃ c : ℝ, 0 < c ∧ deriv (L' j) v = (if σ && hM.insideReversed then -c else c) •
        deriv (fun t => hM.sideTurn σ (L i t)) t := by
    intro t ht j v hjv
    have hLt : L i t = hM.move (L' j v) := by
      rw [hjv, move, norm_vertProj_sideTurn, (hside t ht).2, sideTurn_sideTurn]
    obtain ⟨c, hc, hd⟩ := hM.exists_deriv_eq hLt (hside t ht).1 rfl
    refine ⟨c, hc, ?_⟩
    have hα : deriv (fun t => hM.sideTurn σ (L i t)) t = hM.sideTurn σ (deriv (L i) t) :=
      ((hM.sideTurn σ).hasFDerivAt.comp_hasDerivAt t
        ((L.contDiff i).differentiable (by simp) t).hasDerivAt).deriv
    rw [hα, hd, (hside t ht).2]
  obtain ⟨i', ψ, hψ, hval, hmono⟩ := L'.exists_monotone_lift_Icc
    (α := fun t => hM.sideTurn σ (L i t)) ((hM.sideTurn σ).contDiff.comp (L.contDiff i)) hab.le
    hmem (σ && hM.insideReversed) hdir
  exact ⟨i', ψ, hψ, fun t ht => (hval t ht).symm, hmono⟩

variable {P P' : PD} {o : P.Orientation} {o' : P'.Orientation} {comp : P.Dart → Fin n}
  {par : P.Dart → ℝ} {comp' : P'.Dart → Fin n'} {par' : P'.Dart → ℝ}

/-- **Stretches correspond.**  A stretch from a dart that stays on the side of its crossing gives
a stretch from the corresponding dart, to the image of its end under the map of the side. -/
theorem IsTransfer.exists_reaches {hM : TurnedPair L L'} {f : P.Dart → P'.Dart}
    (hf : hM.IsTransfer o o' comp par comp' par' f) (hD : D.IsProjectionOf L)
    (hD' : D'.IsProjectionOf L') (h : P.IsMarking o D comp par) {e : P.Dart} {i : Fin n} {a b : ℝ}
    (he : P.Reaches o D comp par e i a b) (hside : ∀ x ∈ uIoo a b, ‖vertProj (L i x)‖ ≠ 1) :
    ∃ i' a' b', P'.Reaches o' D' comp' par' (f e) i' a' b' ∧
      L' i' b' = hM.sideTurn (decide (‖vertProj (L (comp e) (par e))‖ < 1)) (L i b) := by
  obtain ⟨hp, hne, ho, hfree⟩ := he
  set σ := decide (‖vertProj (L (comp e) (par e))‖ < 1) with hσ
  have hlt : min a b < max a b := min_lt_max.2 hne
  have hpa : L (comp e) (par e) = L i a := PlaneDiagram.link_apply_eq_of_sameParam L hp
  have ha1 : ‖vertProj (L i a)‖ ≠ 1 := by
    rw [← hpa, ← hD.1]
    exact hM.norm_ne_one_of_mem_crossings hD (h.mem_crossings e)
  have hall : ∀ x ∈ uIoo a b, decide (‖vertProj (L i x)‖ < 1) = σ := fun x hx => by
    rw [hσ, hpa]
    exact (decide_norm_eq_of_mem_Icc hside ⟨min_le_left _ _, le_max_left _ _⟩ hx ha1).symm
  obtain ⟨i', ψ, hψ, hval, hmono⟩ :=
    hM.exists_lift hlt (fun x hx => ⟨hside x hx, hall x hx⟩)
  have hmemA : a ∈ Icc (min a b) (max a b) := ⟨min_le_left _ _, le_max_left _ _⟩
  have hmemB : b ∈ Icc (min a b) (max a b) := ⟨min_le_right _ _, le_max_right _ _⟩
  refine ⟨i', ψ a, ψ b, ⟨L'.injective ?_, ?_, ?_, ?_⟩, hval b hmemB⟩
  · rw [(hf e).1, hval a hmemA, hpa, move, ← hpa, ← hσ]
  · intro heq
    refine hne ?_
    split_ifs at hmono
    · exact hmono.injOn hmemA hmemB heq
    · exact hmono.injOn hmemA hmemB heq
  · rw [(hf e).2, ← hσ]
    rcases hne.lt_or_gt with hab | hba
    · have hoe : o.out e = true := ho.2 hab
      cases hr : σ && hM.insideReversed <;>
        simp only [hr, Bool.false_eq_true, if_false, if_true] at hmono
      · simp [hoe, hmono hmemA hmemB hab]
      · simp [hoe, (hmono hmemA hmemB hab).le]
    · have hoe : o.out e = false := by
        rw [← Bool.not_eq_true, ho]
        exact hba.asymm
      cases hr : σ && hM.insideReversed <;>
        simp only [hr, Bool.false_eq_true, if_false, if_true] at hmono
      · simp [hoe, (hmono hmemB hmemA hba).le]
      · simp [hoe, hmono hmemB hmemA hba]
  · intro t ht
    obtain ⟨x, hx, rfl⟩ :=
      intermediate_value_uIcc (a := a) (b := b) hψ.continuousOn (uIoo_subset_uIcc_self ht)
    have hx' : x ∈ uIoo a b := by
      rcases eq_or_ne x a with rfl | hxa
      · exact absurd ht (by simp only [uIoo, mem_Ioo, min_lt_iff, lt_max_iff]; grind)
      rcases eq_or_ne x b with rfl | hxb
      · exact absurd ht (by simp only [uIoo, mem_Ioo, min_lt_iff, lt_max_iff]; grind)
      exact ⟨lt_of_le_of_ne hx.1 fun hm => (min_choice a b).elim
          (fun h' => hxa (hm ▸ h'))
          (fun h' => hxb (hm ▸ h')),
        lt_of_le_of_ne hx.2 fun hm => (max_choice a b).elim
          (fun h' => hxa (hm.symm ▸ h'))
          (fun h' => hxb (hm.symm ▸ h'))⟩
    rw [hM.mem_crossings_iff hD hD' (i := i) (s := x) (i' := i') (s' := ψ x)]
    · exact hfree x hx'
    · rw [hval x hx, move, norm_vertProj_sideTurn, hall x hx', sideTurn_sideTurn]

end TurnedPair

end Knot
