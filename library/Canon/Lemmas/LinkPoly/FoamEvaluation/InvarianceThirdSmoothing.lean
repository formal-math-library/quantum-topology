/-
The two smoothings of the ambient diagram of a braid-like third move.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CodeSmoothing
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdAmbient

/-!
# The two sides of a braid-like third move in one diagram

With a bigon inserted above the triangle, the diagram before the move is what remains after
smoothing the two crossings of the bigon, and the diagram after the move what remains after
smoothing the first crossing of the triangle and the negative crossing of the bigon.

* `GlFoam.DrawnDiagram.BigonInsertion.smoothMatch_lower`: the diagram before the move.
* `GlFoam.DrawnDiagram.BigonInsertion.smoothMatch_upper`: the diagram after the move.
-/

namespace GlFoam

namespace DrawnDiagram

namespace BigonInsertion

variable {D D' Dp : DrawnDiagram}

/-- The bigon smoothed leaves the diagram. -/
noncomputable def smoothMatch_lower {x y : Fin D.numCrossings × Bool}
    (b : BigonInsertion D Dp x y) : SmoothMatch D Dp {b.near, b.far} where
  crossing := Equiv.ofBijective
    (fun c => ⟨b.crossing c, by simp [(b.crossing_ne c).1, (b.crossing_ne c).2]⟩)
    ⟨fun _ _ e => b.crossing.injective (congrArg Subtype.val e), fun ⟨d, hd⟩ => by
      rcases b.eq_or d with ⟨c, rfl⟩ | rfl | rfl
      exacts [⟨c, rfl⟩, absurd (.inl rfl) hd, absurd (.inr rfl) hd]⟩
  positive_iff c := b.positive_iff c
  arcEnd_map z := by
    show ∃ n, (Dp.turnPerm {b.near, b.far})^[n + 1] (Prod.map b.crossing id z) =
      Prod.map b.crossing id (D.arcEnd z) ∧ ∀ j < n,
        ((Dp.turnPerm {b.near, b.far})^[j + 1] (Prod.map b.crossing id z)).1 ∈
          ({b.near, b.far} : Set _)
    by_cases hx : z = x
    · subst hx
      have h₁ := turnPerm_of_mem (S := {b.near, b.far}) b.arcEnd_left (.inl rfl)
      have h₂ := turnPerm_of_mem (S := {b.near, b.far}) (b.arcEnd_near false) (.inr rfl)
      have h₃ := turnPerm_of_notMem (S := {b.near, b.far}) b.arcEnd_far_false
        (by simp [(b.crossing_ne _).1, (b.crossing_ne _).2])
      refine ⟨2, ?_, fun j hj => ?_⟩
      · simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
        rw [h₁]
        simpa [h₂] using h₃
      · interval_cases j <;> simp [h₁, h₂]
    · by_cases hy : z = y
      · subst hy
        have h₁ := turnPerm_of_mem (S := {b.near, b.far}) b.arcEnd_right (.inl rfl)
        have h₂ := turnPerm_of_mem (S := {b.near, b.far}) (b.arcEnd_near true) (.inr rfl)
        have h₃ := turnPerm_of_notMem (S := {b.near, b.far}) b.arcEnd_far_true
          (by simp [(b.crossing_ne _).1, (b.crossing_ne _).2])
        refine ⟨2, ?_, fun j hj => ?_⟩
        · simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
          rw [h₁]
          simpa [h₂] using h₃
        · interval_cases j <;> simp [h₁, h₂]
      · exact ⟨0, turnPerm_of_notMem (b.arcEnd_map z hx hy)
          (by simp [(b.crossing_ne _).1, (b.crossing_ne _).2]), fun _ hj =>
            absurd hj (Nat.not_lt_zero _)⟩
  loop := b.loop.trans <| by
    have hempty : IsEmpty (cyclesWithin (Dp.turnPerm {b.near, b.far})
        {x | x.1 ∈ ({b.near, b.far} : Set (Fin Dp.numCrossings))}) := by
      refine Set.isEmpty_coe_sort.2 (GlFoam.cyclesWithin_eq_empty ?_)
      rintro ⟨d, l⟩ (rfl | rfl)
      · refine ⟨2, ?_⟩
        have h₁ := turnPerm_of_mem (S := {b.near, b.far}) (b.arcEnd_near l) (.inr rfl)
        cases l
        · have h₂ := turnPerm_of_notMem (S := {b.near, b.far}) b.arcEnd_far_false
            (by simp [(b.crossing_ne _).1, (b.crossing_ne _).2])
          simp only [Bool.not_false, Bool.not_true] at h₁
          simp [h₁, h₂, (b.crossing_ne _).1, (b.crossing_ne _).2]
        · have h₂ := turnPerm_of_notMem (S := {b.near, b.far}) b.arcEnd_far_true
            (by simp [(b.crossing_ne _).1, (b.crossing_ne _).2])
          simp only [Bool.not_false, Bool.not_true] at h₁
          simp [h₁, h₂, (b.crossing_ne _).1, (b.crossing_ne _).2]
      · refine ⟨1, ?_⟩
        cases l
        · simp [turnPerm_of_notMem (S := {b.near, b.far}) b.arcEnd_far_false
            (by simp [(b.crossing_ne _).1, (b.crossing_ne _).2]), (b.crossing_ne _).1,
            (b.crossing_ne _).2]
        · simp [turnPerm_of_notMem (S := {b.near, b.far}) b.arcEnd_far_true
            (by simp [(b.crossing_ne _).1, (b.crossing_ne _).2]), (b.crossing_ne _).1,
            (b.crossing_ne _).2]
    exact (Equiv.sumEmpty _ _).symm

variable (m : ThirdMatch D D' true)
  (b : BigonInsertion D Dp (m.corner 2, true) (m.corner 1, true))

open Classical in
/-- The crossing of the ambient diagram that corresponds to one of the diagram after the move,
named by its crossing before the move: the passages move one crossing up along the strand from
the middle. -/
noncomputable def upperCrossing (z : Fin D.numCrossings) : Fin Dp.numCrossings :=
  if z = m.corner 0 then b.near
  else if z = m.corner 1 then b.crossing (m.corner 2)
  else if z = m.corner 2 then b.crossing (m.corner 1) else b.crossing z

/-- The values at the triangle. -/
theorem upperCrossing_apply : upperCrossing m b (m.corner 0) = b.near ∧
    upperCrossing m b (m.corner 1) = b.crossing (m.corner 2) ∧
    upperCrossing m b (m.corner 2) = b.crossing (m.corner 1) := by
  obtain ⟨h₁, h₂, h₃⟩ := m.triangle.ne
  simp [upperCrossing, h₁.symm, h₂.symm, h₃.symm]

/-- The values away from the triangle. -/
theorem upperCrossing_of_ne {z : Fin D.numCrossings} (h : ∀ i, z ≠ m.corner i) :
    upperCrossing m b z = b.crossing z := by
  simp [upperCrossing, h]

/-- It does not meet the crossings to smooth. -/
theorem upperCrossing_notMem (z : Fin D.numCrossings) :
    upperCrossing m b z ∉ ({b.crossing (m.corner 0), b.far} : Set (Fin Dp.numCrossings)) := by
  obtain ⟨a₀, a₁, a₂⟩ := upperCrossing_apply m b
  obtain ⟨h₁, h₂, h₃⟩ := m.triangle.ne
  by_cases hz : ∀ i, z ≠ m.corner i
  · rw [upperCrossing_of_ne m b hz]
    simp [(b.crossing_ne z).2, hz 0]
  · simp only [not_forall, not_not] at hz
    obtain ⟨i, rfl⟩ := hz
    fin_cases i <;>
      simp [a₀, a₁, a₂, (b.crossing_ne (m.corner 0)).1.symm, b.near_ne_far,
        (b.crossing_ne (m.corner 1)).2, (b.crossing_ne (m.corner 2)).2, h₁.symm, h₂.symm]

/-- The passage of the ambient diagram that corresponds to a passage after the move, named by
that before the move. -/
noncomputable def upperPassage (z : Fin D.numCrossings × Bool) : Fin Dp.numCrossings × Bool :=
  (upperCrossing m b (D.passageSwap true m.corner z).1, (D.passageSwap true m.corner z).2)

/-- A row of arcs after the move. -/
theorem arcEnd_map_upper (z : Fin D.numCrossings × Bool) : ∃ n,
    (Dp.turnPerm {b.crossing (m.corner 0), b.far})^[n + 1] (upperPassage m b z) =
        upperPassage m b (D.arcEnd z) ∧
      ∀ j < n, ((Dp.turnPerm {b.crossing (m.corner 0), b.far})^[j + 1]
        (upperPassage m b z)).1 ∈ ({b.crossing (m.corner 0), b.far} : Set _) := by
  set T := Dp.turnPerm {b.crossing (m.corner 0), b.far}
  have hS := upperCrossing_notMem m b
  obtain ⟨a₀, a₁, a₂⟩ := upperCrossing_apply m b
  obtain ⟨s₁, s₂, s₃, s₄, s₅, s₆⟩ := m.triangle.passageSwap_apply
  obtain ⟨h₁, h₂, h₃⟩ := m.triangle.ne
  have hr := hS (m.corner 1)
  have hq := hS (m.corner 2)
  rw [a₁] at hr
  rw [a₂] at hq
  simp only [Bool.not_true] at s₁ s₂ s₃ s₄ s₅ s₆
  -- an arc that comes to the triangle from outside
  have entry : ∀ P w, Dp.arcEnd P = Prod.map b.crossing id w → w ≠ (m.corner 1, true) →
      w ≠ (m.corner 2, true) → w ≠ (m.corner 2, false) →
      T P = upperPassage m b w ∨ (T P).1 ∈ ({b.crossing (m.corner 0), b.far} : Set _) ∧
        T (T P) = upperPassage m b w := by
    rintro P ⟨d, l⟩ hP hw₁ hw₂ hw₃
    by_cases hd₀ : d = m.corner 0
    · subst hd₀
      refine .inr ?_
      have e := turnPerm_of_mem (S := {b.crossing (m.corner 0), b.far}) hP (.inl rfl)
      refine ⟨by simp [T, e], ?_⟩
      simp only [T, e]
      have hnx : ∀ k, ((m.corner 0, k) : _ × Bool) ≠ (m.corner 2, true) ∧
          ((m.corner 0, k) : _ × Bool) ≠ (m.corner 1, true) := fun k => by simp [h₁, h₂]
      have e' := b.arcEnd_map (m.corner 0, !l) (hnx _).1 (hnx _).2
      cases l
      · rw [Bool.not_false, m.triangle.arc₀₁] at e'
        simpa [upperPassage, s₃, a₂] using turnPerm_of_notMem e' hq
      · have h02 := m.triangle.arc₀₂
        rw [Bool.not_true] at h02
        rw [Bool.not_true, h02] at e'
        simpa [upperPassage, s₁, a₁] using turnPerm_of_notMem e' hr
    · refine .inl ?_
      have e : Prod.map b.crossing id (d, l) = upperPassage m b (d, l) := by
        by_cases hd₁ : d = m.corner 1
        · subst hd₁
          cases l
          · simp [upperPassage, s₅, a₂]
          · simp at hw₁
        · have hd₂ : d ≠ m.corner 2 := by
            rintro rfl
            cases l <;> simp at hw₂ hw₃
          have hd : ∀ i, d ≠ m.corner i := fun i => by fin_cases i <;> assumption
          simp [upperPassage, IsBraidTriangle.passageSwap_of_ne (x := (d, l)) hd,
            upperCrossing_of_ne m b hd]
      rw [← e]
      exact turnPerm_of_notMem hP (by rw [e]; exact hS _)
  -- one step more at the front of a row
  have done₀ : ∀ {P w}, T P = w → ∃ n, T^[n + 1] P = w ∧
      ∀ j < n, (T^[j + 1] P).1 ∈ ({b.crossing (m.corner 0), b.far} : Set _) :=
    fun h => ⟨0, h, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  have cons : ∀ {P w}, (T P).1 ∈ ({b.crossing (m.corner 0), b.far} : Set _) →
      (∃ n, T^[n + 1] (T P) = w ∧
        ∀ j < n, (T^[j + 1] (T P)).1 ∈ ({b.crossing (m.corner 0), b.far} : Set _)) →
      ∃ n, T^[n + 1] P = w ∧
        ∀ j < n, (T^[j + 1] P).1 ∈ ({b.crossing (m.corner 0), b.far} : Set _) := by
    rintro P w hT ⟨n, hn, hj⟩
    refine ⟨n + 1, hn, fun j hjn => ?_⟩
    cases j with
    | zero => exact hT
    | succ j => exact hj j (by omega)
  have fin : ∀ {P w}, Dp.arcEnd P = Prod.map b.crossing id w → w ≠ (m.corner 1, true) →
      w ≠ (m.corner 2, true) → w ≠ (m.corner 2, false) → ∃ n, T^[n + 1] P = upperPassage m b w ∧
        ∀ j < n, (T^[j + 1] P).1 ∈ ({b.crossing (m.corner 0), b.far} : Set _) :=
    fun {P w} hP w₁ w₂ w₃ =>
      (entry P w hP w₁ w₂ w₃).elim done₀ fun h => cons h.1 (done₀ h.2)
  obtain ⟨d, l⟩ := z
  have harc : (d, l) ≠ (m.corner 0, true) → (d, l) ≠ (m.corner 0, false) →
      (d, l) ≠ (m.corner 1, false) → D.arcEnd (d, l) ≠ (m.corner 1, true) ∧
        D.arcEnd (d, l) ≠ (m.corner 2, true) ∧ D.arcEnd (d, l) ≠ (m.corner 2, false) :=
    fun n₁ n₂ n₃ => ⟨fun e => n₁ (D.arcEnd_injective (e.trans m.triangle.arc₀₁.symm)),
      fun e => n₂ (D.arcEnd_injective (e.trans m.triangle.arc₀₂.symm)),
      fun e => n₃ (D.arcEnd_injective (e.trans m.triangle.arc₁₂.symm))⟩
  have hfar : b.far ∈ ({b.crossing (m.corner 0), b.far} : Set _) := .inr rfl
  by_cases hd₀ : d = m.corner 0
  · subst hd₀
    refine done₀ ?_
    cases l
    · have h02 := m.triangle.arc₀₂
      rw [Bool.not_true] at h02
      rw [h02]
      simpa [T, upperPassage, s₃, s₄, a₀, a₂] using
        turnPerm_of_notMem (S := {b.crossing (m.corner 0), b.far}) b.arcEnd_right
          (show b.near ∉ _ from a₀ ▸ hS (m.corner 0))
    · rw [m.triangle.arc₀₁]
      simpa [T, upperPassage, s₁, s₂, a₁, a₀] using
        turnPerm_of_notMem (S := {b.crossing (m.corner 0), b.far}) b.arcEnd_left
          (show b.near ∉ _ from a₀ ▸ hS (m.corner 0))
  by_cases hd₁ : d = m.corner 1
  · subst hd₁
    cases l
    · refine done₀ ?_
      have h12 := m.triangle.arc₁₂
      rw [Bool.not_true] at h12
      rw [h12]
      have e' := b.arcEnd_map (m.corner 1, false) (by simp) (by simp)
      rw [h12] at e'
      simpa [T, upperPassage, s₅, s₆, a₂, a₁] using
        turnPerm_of_notMem (S := {b.crossing (m.corner 0), b.far}) e' hr
    · obtain ⟨w₁, w₂, w₃⟩ := harc (by simp [h₁.symm]) (by simp [h₁.symm]) (by simp)
      have e := turnPerm_of_mem (S := {b.crossing (m.corner 0), b.far}) (b.arcEnd_near true) hfar
      rw [show upperPassage m b (m.corner 1, true) = (b.near, true) by
        simp [upperPassage, s₂, a₀]]
      refine cons ?_ ?_
      · simp [T, e]
      · simp only [T, e]
        exact fin b.arcEnd_far_true w₁ w₂ w₃
  by_cases hd₂ : d = m.corner 2
  · subst hd₂
    obtain ⟨w₁, w₂, w₃⟩ := harc (by simp [hd₀]) (by simp [hd₀]) (by simp [hd₁])
    cases l
    · rw [show upperPassage m b (m.corner 2, false) = Prod.map b.crossing id (m.corner 2, false) by
        simp [upperPassage, s₆, a₁]]
      exact fin (b.arcEnd_map _ (by simp) (by simp [hd₁])) w₁ w₂ w₃
    · have e := turnPerm_of_mem (S := {b.crossing (m.corner 0), b.far}) (b.arcEnd_near false) hfar
      rw [show upperPassage m b (m.corner 2, true) = (b.near, false) by
        simp [upperPassage, s₄, a₀]]
      refine cons ?_ ?_
      · simp [T, e]
      · simp only [T, e]
        exact fin b.arcEnd_far_false w₁ w₂ w₃
  have hd : ∀ i, d ≠ m.corner i := fun i => by fin_cases i <;> assumption
  obtain ⟨w₁, w₂, w₃⟩ := harc (by simp [hd₀]) (by simp [hd₀]) (by simp [hd₁])
  rw [show upperPassage m b (d, l) = Prod.map b.crossing id (d, l) by
    simp [upperPassage, IsBraidTriangle.passageSwap_of_ne (x := (d, l)) hd,
      upperCrossing_of_ne m b hd]]
  exact fin (b.arcEnd_map _ (by simp [hd₂]) (by simp [hd₁])) w₁ w₂ w₃

/-- Every row of arcs leaves the smoothed crossings. -/
theorem exists_iterate_notMem_upper :
    ∀ u ∈ {u : Fin Dp.numCrossings × Bool |
        u.1 ∈ ({b.crossing (m.corner 0), b.far} : Set _)},
      ∃ n : ℕ, ((Dp.turnPerm {b.crossing (m.corner 0), b.far})^[n] u) ∉
        {u : Fin Dp.numCrossings × Bool | u.1 ∈ ({b.crossing (m.corner 0), b.far} : Set _)} := by
  set T := Dp.turnPerm {b.crossing (m.corner 0), b.far}
  obtain ⟨h₁, h₂, h₃⟩ := m.triangle.ne
  have hp : ∀ l : Bool, (T (b.crossing (m.corner 0), l)).1 ∉
      ({b.crossing (m.corner 0), b.far} : Set _) := by
    intro l
    have e := b.arcEnd_map (m.corner 0, l) (by simp [h₂]) (by simp [h₁])
    have e₁ := m.triangle.arc₀₁
    have e₂ := m.triangle.arc₀₂
    rw [Bool.not_true] at e₂
    cases l
    · rw [e₂] at e
      simp [T, turnPerm_of_notMem (S := {b.crossing (m.corner 0), b.far})
        (x := (b.crossing (m.corner 0), false)) e (by simp [h₂.symm, (b.crossing_ne _).2]),
        h₂.symm, (b.crossing_ne _).2]
    · rw [e₁] at e
      simp [T, turnPerm_of_notMem (S := {b.crossing (m.corner 0), b.far})
        (x := (b.crossing (m.corner 0), true)) e (by simp [h₁.symm, (b.crossing_ne _).2]),
        h₁.symm, (b.crossing_ne _).2]
  rintro ⟨d, l⟩ (rfl | rfl)
  · exact ⟨1, hp l⟩
  · obtain ⟨w, hw⟩ : ∃ w, Dp.arcEnd (b.far, l) = Prod.map b.crossing id w := by
      cases l
      exacts [⟨_, b.arcEnd_far_false⟩, ⟨_, b.arcEnd_far_true⟩]
    by_cases hw₀ : w.1 = m.corner 0
    · refine ⟨2, ?_⟩
      have e := turnPerm_of_mem (S := {b.crossing (m.corner 0), b.far}) hw (.inl (by simp [hw₀]))
      simpa [T, e, hw₀] using hp (!w.2)
    · refine ⟨1, ?_⟩
      have hn : (Prod.map b.crossing id w).1 ∉ ({b.crossing (m.corner 0), b.far} : Set _) := by
        simp [hw₀, (b.crossing_ne _).2]
      simpa [T, turnPerm_of_notMem hw hn] using hn

/-- The diagram after the move is left by smoothing the first crossing of the triangle and the
negative crossing of the bigon, when the crossings of the triangle are positive. -/
noncomputable def smoothMatch_upper (hpos : ∀ i, D.IsPositive (m.corner i)) :
    SmoothMatch D' Dp {b.crossing (m.corner 0), b.far} where
  crossing := m.crossing.symm.trans <| Equiv.ofBijective
    (fun z => ⟨upperCrossing m b z, upperCrossing_notMem m b z⟩) (by
      obtain ⟨h₁, h₂, h₃⟩ := m.triangle.ne
      refine ⟨fun z w e => ?_, fun ⟨d, hd⟩ => ?_⟩
      · have e' : upperCrossing m b z = upperCrossing m b w := congrArg Subtype.val e
        simp only [upperCrossing] at e'
        have := fun u => (b.crossing_ne u).1
        split_ifs at e' <;> simp_all [eq_comm]
      · obtain ⟨a₀, a₁, a₂⟩ := upperCrossing_apply m b
        rcases b.eq_or d with ⟨z, rfl⟩ | rfl | rfl
        · by_cases hz : ∀ i, z ≠ m.corner i
          · exact ⟨z, Subtype.ext (upperCrossing_of_ne m b hz)⟩
          · simp only [not_forall, not_not] at hz
            obtain ⟨i, rfl⟩ := hz
            fin_cases i
            exacts [absurd (.inl rfl) hd, ⟨m.corner 2, Subtype.ext a₂⟩,
              ⟨m.corner 1, Subtype.ext a₁⟩]
        · exact ⟨m.corner 0, Subtype.ext a₀⟩
        · exact absurd (.inr rfl) hd)
  positive_iff c := by
    obtain ⟨z, rfl⟩ := m.crossing.surjective c
    obtain ⟨a₀, a₁, a₂⟩ := upperCrossing_apply m b
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.ofBijective_apply, m.positive_iff]
    by_cases hz : ∀ i, z ≠ m.corner i
    · rw [upperCrossing_of_ne m b hz, b.positive_iff]
    · simp only [not_forall, not_not] at hz
      obtain ⟨i, rfl⟩ := hz
      refine iff_of_true ?_ (hpos i)
      fin_cases i <;> simp [a₀, a₁, a₂, b.near_positive, b.positive_iff, hpos]
  arcEnd_map u := by
    obtain ⟨u', rfl⟩ : ∃ v, Prod.map m.crossing id v = u :=
      ⟨Prod.map m.crossing.symm id u, by simp [Prod.map]⟩
    obtain ⟨z, rfl⟩ : ∃ z, D.passageSwap true m.corner z = u' :=
      ⟨_, m.triangle.passageSwap_passageSwap u'⟩
    rw [m.arcEnd_map z]
    obtain ⟨n, hn, hj⟩ := arcEnd_map_upper m b z
    refine ⟨n, ?_, fun j hjn => ?_⟩
    · simpa [upperPassage] using hn
    · simpa [upperPassage] using hj j hjn
  loop := (m.loop.symm.trans b.loop).trans <| by
    have hempty : IsEmpty (cyclesWithin (Dp.turnPerm {b.crossing (m.corner 0), b.far})
        {x | x.1 ∈ ({b.crossing (m.corner 0), b.far} : Set (Fin Dp.numCrossings))}) := by
      refine Set.isEmpty_coe_sort.2 (GlFoam.cyclesWithin_eq_empty ?_)
      exact exists_iterate_notMem_upper m b
    exact (Equiv.sumEmpty _ _).symm

end BigonInsertion

end DrawnDiagram

end GlFoam
