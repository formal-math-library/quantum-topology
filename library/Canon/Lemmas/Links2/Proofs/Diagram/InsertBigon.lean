import Canon.Lemmas.Diagram.InsertBigon
import Canon.Lemmas.Links2.Proofs.Diagram.Relabelling

/-!
# A strand pushed across another one inside a face

The proofs have a function for the second Reidemeister move that adds two crossings inside a face:
`Diagram.PD.insertBigon D x y ov` is the code `D` with the strand of the dart `x` pushed across the
strand of `y`.  The official move `Diagram.PD.IsOmega2` is a relation: `D` is the larger code with a
bigon removed.  The function gives exactly the codes in this relation whose bigon lies between the
strands of `x` and `y`.  The orientation that the proofs put on the larger code is the one with
which the two codes differ by an official oriented move.

## Main results

* `Published2.Links.Diagram.insertBigon_iso_iff`: the codes with such a bigon.
* `Published2.Links.Diagram.isOmega2_insertBigon`: they differ from `D` by a second move.
* `Published2.Links.Diagram.eq_insertBigonOrientation_iff`: the directions after the move.
* `Published2.Links.Diagram.isOrientedReidemeisterMove_insertBigon`: the oriented move.
-/

namespace Published2.Links.Diagram

open _root_.Diagram PD

section Bigon

variable {D E : PD} {a b : E.Dart} {f : D.Crossing → E.Crossing} {r : D.Crossing → ZMod 4}
  {x y : D.Dart}

/-- The darts of the larger code: those of the smaller one and the eight ones at the bigon. -/
private theorem dart_cases (hE : E.ErasesVia [a.1, b.1] D f r) (z : E.Dart) :
    (∃ v, z = relabelDart f r v) ∨
      (z = a ∨ z = E.rot a ∨ z = E.opp a ∨ z = E.opp (E.rot a)) ∨
      (z = b ∨ z = E.rot b ∨ z = E.opp b ∨ z = E.opp (E.rot b)) := by
  have h4 : ∀ i j : ZMod 4, j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 1 + 2 := by decide
  have h : ∀ c : E.Dart, z.1 = c.1 → z = c ∨ z = E.rot c ∨ z = E.opp c ∨ z = E.opp (E.rot c) :=
    fun c hc => (h4 c.2 z.2).imp (Prod.ext hc)
      (.imp (Prod.ext hc) (.imp (Prod.ext hc) (Prod.ext hc)))
  by_cases hz : z.1 ∈ [a.1, b.1]
  · rcases List.mem_pair.1 hz with hz | hz
    exacts [.inr (.inl (h a hz)), .inr (.inr (h b hz))]
  · obtain ⟨v, hv⟩ := not_forall_not.1 fun h => hz ((hE.2.2.1 _).2 h)
    exact .inl ⟨(v, z.2 - r v), Prod.ext hv.symm (sub_add_cancel _ _).symm⟩

variable (hab : a.1 ≠ b.1) (h₁ : E.edge (E.rot a) = b) (h₂ : E.edge (E.rot b) = a)
  (hE : E.ErasesVia [a.1, b.1] D f r) (hx : E.edge (E.opp a) = relabelDart f r x)
  (hy : E.edge (E.opp (E.rot a)) = relabelDart f r y)

include hab hE in
/-- If straight on from the dart `v` of the smaller code one comes to its dart `w`, the two are
joined there. -/
private theorem edge_eq_of_exits {v w : D.Dart}
    (h : E.Exits [a.1, b.1] (E.edge (relabelDart f r v)) (relabelDart f r w)) : D.edge v = w := by
  have hcs : [a.1, b.1].Nodup := by simpa using hab
  have hv : (relabelDart f r v).1 ∉ [a.1, b.1] := fun h => (hE.2.2.1 _).1 h v.1 rfl
  refine relabelDart_injective hE.2.1 r ?_
  exact (hE.2.2.2.1 v.1 v.2).symm.trans (straightened_eq_of_exits hcs hv h)

include hE in
/-- The darts of the smaller code are not at the bigon. -/
private theorem relabelDart_fst_ne (v : D.Dart) :
    (relabelDart f r v).1 ≠ a.1 ∧ (relabelDart f r v).1 ≠ b.1 := by
  have h : (relabelDart f r v).1 ∉ [a.1, b.1] := fun h => (hE.2.2.1 _).1 h v.1 rfl
  simpa using h

/-- The darts at one crossing are different. -/
private theorem dart_ne (c : E.Dart) : c ≠ E.rot c ∧ c ≠ E.opp c ∧ c ≠ E.opp (E.rot c) ∧
    E.rot c ≠ E.opp c ∧ E.rot c ≠ E.opp (E.rot c) ∧ E.opp c ≠ E.opp (E.rot c) := by
  have h : ∀ i : ZMod 4, i ≠ i + 1 ∧ i ≠ i + 2 ∧ i ≠ i + 1 + 2 ∧ i + 1 ≠ i + 2 ∧
    i + 1 ≠ i + 1 + 2 ∧ i + 2 ≠ i + 1 + 2 := by decide
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h c.2
  exact ⟨fun h => h1 (congrArg Prod.snd h), fun h => h2 (congrArg Prod.snd h),
    fun h => h3 (congrArg Prod.snd h), fun h => h4 (congrArg Prod.snd h),
    fun h => h5 (congrArg Prod.snd h), fun h => h6 (congrArg Prod.snd h)⟩

/-- The opposite of the opposite dart. -/
private theorem opp_opp (c : E.Dart) : E.opp (E.opp c) = c :=
  Prod.ext rfl ((add_assoc _ _ _).trans (add_eq_left.2 (by decide)))

/-- The other end of an arc. -/
private theorem edge_symm {z w : E.Dart} (h : E.edge z = w) : E.edge w = z := by
  rw [← h, E.edge_edge]

include hab h₁ h₂ hE hx hy in
/-- Where the strand of `x` leaves the bigon. -/
private theorem edge_opp_rot : E.edge (E.opp (E.rot b)) =
    if D.edge x = y then E.opp b else relabelDart f r (D.edge x) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart_ne b
  have hmem : a.1 ∈ [a.1, b.1] ∧ b.1 ∈ [a.1, b.1] := by simp
  have hF := fun v => relabelDart_fst_ne hE v
  have start : ∀ w, E.Exits [a.1, b.1] (E.edge (E.opp (E.rot b))) (relabelDart f r w) →
      D.edge x = w := fun w h => by
    refine edge_eq_of_exits hab hE ?_
    rw [edge_symm hx]
    refine .step hmem.1 ?_
    rw [opp_opp, edge_symm h₂]
    exact .step hmem.2 h
  have done : ∀ w, E.Exits [a.1, b.1] (relabelDart f r w) (relabelDart f r w) := fun w =>
    .done fun h => (hE.2.2.1 _).1 h w.1 rfl
  rcases dart_cases hE (E.edge (E.opp (E.rot b))) with ⟨v, hv⟩ | (h | h | h | h) | (h | h | h | h)
  · have hxv : D.edge x = v := start v (hv ▸ done v)
    rw [hv, hxv, if_neg]
    rintro rfl
    have h := congrArg Prod.fst ((edge_symm hy).symm.trans (edge_symm hv))
    exact hab h
  · exact absurd ((edge_symm h₂).symm.trans (edge_symm h)) b5
  · exact absurd (h₁.symm.trans (edge_symm h)) b3
  · exact absurd (congrArg Prod.fst (hx.symm.trans (edge_symm h))) (hF x).2
  · exact absurd (congrArg Prod.fst (hy.symm.trans (edge_symm h))) (hF y).2
  · exact absurd (congrArg Prod.fst ((edge_symm h₁).symm.trans (edge_symm h))) hab
  · exact absurd (congrArg Prod.fst (h₂.symm.trans (edge_symm h))) hab
  · have hxy : D.edge x = y := start y (by
      rw [h]
      refine .step hmem.2 ?_
      rw [opp_opp, edge_symm h₁]
      refine .step hmem.1 ?_
      rw [hy]
      exact done y)
    rw [h, if_pos hxy]
  · exact absurd h (E.edge_ne _)

include hab h₁ h₂ hE hx hy in
/-- Where the strand of `y` leaves the bigon. -/
private theorem edge_opp : E.edge (E.opp b) =
    if D.edge y = x then E.opp (E.rot b) else relabelDart f r (D.edge y) := by
  have h3 := edge_opp_rot hab h₁ h₂ hE hx hy
  have hinv : D.edge x = y ↔ D.edge y = x := ⟨edge_symm, edge_symm⟩
  by_cases hxy : D.edge x = y
  · rw [if_pos hxy] at h3
    rw [if_pos (hinv.1 hxy), edge_symm h3]
  rw [if_neg hxy] at h3
  rw [if_neg fun h => hxy (hinv.2 h)]
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dart_ne b
  have hmem : a.1 ∈ [a.1, b.1] ∧ b.1 ∈ [a.1, b.1] := by simp
  have hF := fun v => relabelDart_fst_ne hE v
  rcases dart_cases hE (E.edge (E.opp b)) with ⟨v, hv⟩ | (h | h | h | h) | (h | h | h | h)
  · have hyv : D.edge y = v := by
      refine edge_eq_of_exits hab hE ?_
      rw [edge_symm hy]
      refine .step hmem.1 ?_
      rw [opp_opp, h₁]
      refine .step hmem.2 ?_
      rw [hv]
      exact .done fun h => (hE.2.2.1 _).1 h v.1 rfl
    rw [hv, hyv]
  · exact absurd ((edge_symm h₂).symm.trans (edge_symm h)) b4
  · exact absurd (h₁.symm.trans (edge_symm h)) b2
  · exact absurd (congrArg Prod.fst (hx.symm.trans (edge_symm h))) (hF x).2
  · exact absurd (congrArg Prod.fst (hy.symm.trans (edge_symm h))) (hF y).2
  · exact absurd (congrArg Prod.fst ((edge_symm h₁).symm.trans (edge_symm h))) hab
  · exact absurd (congrArg Prod.fst (h₂.symm.trans (edge_symm h))) hab
  · exact absurd h (E.edge_ne _)
  · exact absurd (congrArg Prod.fst (h3.symm.trans (edge_symm h))) (hF _).2

include hab h₁ h₂ hE hx hy in
/-- The arcs at the other darts of the smaller code. -/
private theorem edge_relabelDart {d : D.Dart} (hdx : d ≠ x) (hdy : d ≠ y) :
    E.edge (relabelDart f r d) = if D.edge d = x then E.opp (E.rot b)
      else if D.edge d = y then E.opp b else relabelDart f r (D.edge d) := by
  have h3 := edge_opp_rot hab h₁ h₂ hE hx hy
  have h4 := edge_opp hab h₁ h₂ hE hx hy
  have hinj := relabelDart_injective hE.2.1 r
  have hF := fun v => relabelDart_fst_ne hE v
  by_cases h5 : D.edge d = x
  · rw [edge_symm h5, if_neg hdy] at h3
    rw [if_pos h5, edge_symm h3]
  by_cases h6 : D.edge d = y
  · rw [edge_symm h6, if_neg hdx] at h4
    rw [if_neg h5, if_pos h6, edge_symm h4]
  rw [if_neg h5, if_neg h6]
  rcases dart_cases hE (E.edge (relabelDart f r d)) with
    ⟨v, hv⟩ | (h | h | h | h) | (h | h | h | h)
  · have hdv : D.edge d = v := by
      refine edge_eq_of_exits hab hE ?_
      rw [hv]
      exact .done fun h => (hE.2.2.1 _).1 h v.1 rfl
    rw [hv, hdv]
  · exact absurd (congrArg Prod.fst ((edge_symm h).symm.trans (edge_symm h₂))) (hF d).2
  · exact absurd (congrArg Prod.fst ((edge_symm h).symm.trans h₁)) (hF d).2
  · exact absurd (hinj ((edge_symm h).symm.trans hx)) hdx
  · exact absurd (hinj ((edge_symm h).symm.trans hy)) hdy
  · exact absurd (congrArg Prod.fst ((edge_symm h).symm.trans (edge_symm h₁))) (hF d).1
  · exact absurd (congrArg Prod.fst ((edge_symm h).symm.trans h₂)) (hF d).1
  · rw [edge_symm h] at h4
    split at h4
    · exact absurd (congrArg Prod.fst h4) (hF d).2
    · exact absurd (edge_symm (hinj h4).symm) h6
  · rw [edge_symm h] at h3
    split at h3
    · exact absurd (congrArg Prod.fst h3) (hF d).2
    · exact absurd (edge_symm (hinj h3).symm) h5

/-- The crossings of the code of the proofs in the larger code. -/
private def crossingMap (D : PD) (a b : E.Dart) (f : D.Crossing → E.Crossing) :
    Fin (D.numCrossings + 1 + 1) → E.Crossing :=
  Fin.lastCases a.1 (Fin.lastCases b.1 f)

/-- The rotations at the crossings of the code of the proofs. -/
private def crossingTurn (D : PD) (a b : E.Dart) (r : D.Crossing → ZMod 4) :
    Fin (D.numCrossings + 1 + 1) → ZMod 4 :=
  Fin.lastCases (a.2 + 2) (Fin.lastCases b.2 r)

private theorem crossingMap_last : crossingMap D a b f (Fin.last _) = a.1 ∧
    crossingMap D a b f (Fin.last _).castSucc = b.1 ∧
      ∀ c : D.Crossing, crossingMap D a b f c.castSucc.castSucc = f c := by
  simp [crossingMap]

private theorem crossingTurn_last : crossingTurn D a b r (Fin.last _) = a.2 + 2 ∧
    crossingTurn D a b r (Fin.last _).castSucc = b.2 ∧
      ∀ c : D.Crossing, crossingTurn D a b r c.castSucc.castSucc = r c := by
  simp [crossingTurn]

private theorem crossingMap_bijective (hab : a.1 ≠ b.1) (hE : E.ErasesVia [a.1, b.1] D f r) :
    Function.Bijective (crossingMap D a b f) := by
  obtain ⟨h1, h2, h3⟩ := crossingMap_last (a := a) (b := b) (f := f)
  have hmem : ∀ c, c = a.1 ∨ c = b.1 ↔ ∀ v, f v ≠ c := fun c => by
    rw [← hE.2.2.1 c]; simp
  have ha : ∀ v, f v ≠ a.1 := (hmem _).1 (.inl rfl)
  have hb : ∀ v, f v ≠ b.1 := (hmem _).1 (.inr rfl)
  refine ⟨fun c c' h => ?_, fun c => ?_⟩
  · induction c using Fin.lastCases with
    | last =>
      induction c' using Fin.lastCases with
      | last => rfl
      | cast c' =>
        induction c' using Fin.lastCases with
        | last => exact absurd (h1.symm.trans (h.trans h2)) hab
        | cast v => exact absurd ((h3 v).symm.trans (h.symm.trans h1)) (ha v)
    | cast c =>
      induction c using Fin.lastCases with
      | last =>
        induction c' using Fin.lastCases with
        | last => exact absurd (h1.symm.trans (h.symm.trans h2)) hab
        | cast c' =>
          induction c' using Fin.lastCases with
          | last => rfl
          | cast v => exact absurd ((h3 v).symm.trans (h.symm.trans h2)) (hb v)
      | cast w =>
        induction c' using Fin.lastCases with
        | last => exact absurd ((h3 w).symm.trans (h.trans h1)) (ha w)
        | cast c' =>
          induction c' using Fin.lastCases with
          | last => exact absurd ((h3 w).symm.trans (h.trans h2)) (hb w)
          | cast v => rw [hE.2.1 ((h3 w).symm.trans (h.trans (h3 v)))]
  · by_cases hc : c = a.1 ∨ c = b.1
    · rcases hc with rfl | rfl
      exacts [⟨_, h1⟩, ⟨_, h2⟩]
    · obtain ⟨v, hv⟩ := not_forall_not.1 (mt (hmem c).2 hc)
      exact ⟨_, (h3 v).trans hv⟩

end Bigon

variable {D E : PD} {x y : D.Dart} {ov : Bool} {hxy : x ≠ y}
  {hface : ∀ g : D.Dart → ℚ, (∀ d, g (D.rot (D.edge d)) = g d) → g x = g (D.edge y)}

/-- The pushed code has the bigon. -/
private theorem exists_bigon_of_isIsoVia
    {e : (D.insertBigon x y ov hxy hface).Crossing ≃ E.Crossing}
    {q : (D.insertBigon x y ov hxy hface).Crossing → ZMod 4}
    (h : (D.insertBigon x y ov hxy hface).IsIsoVia E e q) :
    ∃ (a b : E.Dart) (f : D.Crossing → E.Crossing) (r : D.Crossing → ZMod 4),
        a.1 ≠ b.1 ∧ E.edge (E.rot a) = b ∧ E.edge (E.rot b) = a ∧ E.isOver a = ov ∧
          E.isOver b = !ov ∧ E.ErasesVia [a.1, b.1] D f r ∧
          E.edge (E.opp a) = relabelDart f r x ∧ E.edge (E.opp (E.rot a)) = relabelDart f r y := by
  have hE := ErasesVia.of_isIsoVia (insertBigon_erasesVia (D := D) (x := x) (y := y) (ov := ov)
    (hxy := hxy) (hface := hface) (.inr rfl)) h
  have hL : ∀ d : D.Dart, h.dartEquiv (liftDart (liftDart d)) =
      relabelDart (e ∘ fun c : D.Crossing => c.castSucc.castSucc)
        (fun c => 0 + q c.castSucc.castSucc) d := fun d => by
    rw [h.dartEquiv_apply, relabelDart, zero_add]
    rfl
  refine ⟨h.dartEquiv (Fin.last _, 2), h.dartEquiv (liftDart (Fin.last _, 0)), _, _, ?_, ?_, ?_,
    ?_, ?_, hE, ?_, ?_⟩
  · exact e.injective.ne (Fin.castSucc_ne_last _).symm
  · rw [h.rot_dartEquiv, h.edge_dartEquiv]
    exact congrArg h.dartEquiv (insertBigon_edge_last_three D x y ov hxy hface)
  · rw [h.rot_dartEquiv, h.edge_dartEquiv]
    exact congrArg h.dartEquiv (insertBigon_edge_inner_one D x y ov hxy hface)
  · rw [h.isOver_dartEquiv, insertBigon_isOver_last]
    cases ov <;> decide
  · rw [h.isOver_dartEquiv, insertBigon_isOver_inner]
    cases ov <;> decide
  · have h0 : (D.insertBigon x y ov hxy hface).opp (Fin.last _, 2) = (Fin.last _, 0) :=
      Prod.ext rfl (show (2 : ZMod 4) + 2 = 0 by decide)
    rw [h.opp_dartEquiv, h.edge_dartEquiv, h0, insertBigon_edge_last_zero, hL]
  · have h0 : (D.insertBigon x y ov hxy hface).opp ((D.insertBigon x y ov hxy hface).rot
        (Fin.last _, 2)) = (Fin.last _, 1) :=
      Prod.ext rfl (show (2 : ZMod 4) + 1 + 2 = 1 by decide)
    rw [h.rot_dartEquiv, h.opp_dartEquiv, h.edge_dartEquiv, h0, insertBigon_edge_last_one, hL]

/-- The darts of the pushed code, in a code with such a bigon. -/
private theorem relabelDart_crossingMap {a b : E.Dart} {f : D.Crossing → E.Crossing}
    {r : D.Crossing → ZMod 4} {m : (D.insertBigon x y ov hxy hface).Crossing → E.Crossing}
    {q : (D.insertBigon x y ov hxy hface).Crossing → ZMod 4} (hm : m = crossingMap D a b f)
    (hq : q = crossingTurn D a b r) :
    (relabelDart m q (Fin.last _, 0) = E.opp a ∧ relabelDart m q (Fin.last _, 1) = E.opp (E.rot a) ∧
        relabelDart m q (Fin.last _, 2) = a ∧ relabelDart m q (Fin.last _, 3) = E.rot a) ∧
      (relabelDart m q (liftDart (Fin.last _, 0)) = b ∧
        relabelDart m q (liftDart (Fin.last _, 1)) = E.rot b ∧
        relabelDart m q (liftDart (Fin.last _, 2)) = E.opp b ∧
        relabelDart m q (liftDart (Fin.last _, 3)) = E.opp (E.rot b)) ∧
      ∀ d : D.Dart, relabelDart m q (liftDart (liftDart d)) = relabelDart f r d := by
  subst hm hq
  obtain ⟨m1, m2, m3⟩ := crossingMap_last (a := a) (b := b) (f := f)
  obtain ⟨q1, q2, q3⟩ := crossingTurn_last (a := a) (b := b) (r := r)
  have h1 : ∀ i, relabelDart (D := D.insertBigon x y ov hxy hface) (crossingMap D a b f)
      (crossingTurn D a b r) (Fin.last _, i) = (a.1, i + (a.2 + 2)) := fun i =>
    Prod.ext m1 (congrArg (i + ·) q1)
  have h2 : ∀ i, relabelDart (D := D.insertBigon x y ov hxy hface) (crossingMap D a b f)
      (crossingTurn D a b r) (liftDart (Fin.last _, i)) = (b.1, i + b.2) := fun i =>
    Prod.ext m2 (congrArg (i + ·) q2)
  have h3 : ∀ i : ZMod 4, 0 + (i + 2) = i + 2 ∧ 1 + (i + 2) = i + 1 + 2 ∧ 2 + (i + 2) = i ∧
      3 + (i + 2) = i + 1 := by decide
  have h4 : ∀ i : ZMod 4, 0 + i = i ∧ 1 + i = i + 1 ∧ 2 + i = i + 2 ∧ 3 + i = i + 1 + 2 := by decide
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, fun d => ?_⟩
  · exact (h1 0).trans (Prod.ext rfl (h3 a.2).1)
  · exact (h1 1).trans (Prod.ext rfl (h3 a.2).2.1)
  · exact (h1 2).trans (Prod.ext rfl (h3 a.2).2.2.1)
  · exact (h1 3).trans (Prod.ext rfl (h3 a.2).2.2.2)
  · exact (h2 0).trans (Prod.ext rfl (h4 b.2).1)
  · exact (h2 1).trans (Prod.ext rfl (h4 b.2).2.1)
  · exact (h2 2).trans (Prod.ext rfl (h4 b.2).2.2.1)
  · exact (h2 3).trans (Prod.ext rfl (h4 b.2).2.2.2)
  · exact Prod.ext (m3 d.1) (congrArg (d.2 + ·) (q3 d.1))

/-- A code with such a bigon is the pushed code up to names. -/
private theorem exists_isIsoVia_of_bigon {a b : E.Dart} {f : D.Crossing → E.Crossing}
    {r : D.Crossing → ZMod 4} (hab : a.1 ≠ b.1) (h₁ : E.edge (E.rot a) = b)
    (h₂ : E.edge (E.rot b) = a) (oa : E.isOver a = ov) (ob : E.isOver b = !ov)
    (hE : E.ErasesVia [a.1, b.1] D f r) (hx : E.edge (E.opp a) = relabelDart f r x)
    (hy : E.edge (E.opp (E.rot a)) = relabelDart f r y) :
    ∃ e q, (D.insertBigon x y ov hxy hface).IsIsoVia E e q := by
  let e : (D.insertBigon x y ov hxy hface).Crossing ≃ E.Crossing :=
    Equiv.ofBijective _ (crossingMap_bijective hab hE)
  obtain ⟨⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩, hL⟩ := relabelDart_crossingMap (a := a) (b := b)
    (hxy := hxy) (hface := hface) (ov := ov) (f := f) (r := r) (m := e) rfl rfl
  have h4 : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have hedge : ∀ d, E.edge (relabelDart e (crossingTurn D a b r) d) =
      relabelDart e (crossingTurn D a b r) ((D.insertBigon x y ov hxy hface).edge d) := fun d => by
    rcases exists_liftDart_or_last d with ⟨d, rfl⟩ | ⟨i, rfl⟩
    · rcases exists_liftDart_or_last d with ⟨d, rfl⟩ | ⟨i, rfl⟩
      · by_cases hdx : d = x
        · rw [hdx, insertBigon_edge_left, hL, a0, edge_symm hx]
        by_cases hdy : d = y
        · rw [hdy, insertBigon_edge_right, hL, a1, edge_symm hy]
        rw [insertBigon_edge_liftDart D x y ov hxy hface hdx hdy, hL,
          edge_relabelDart hab h₁ h₂ hE hx hy hdx hdy]
        split_ifs
        exacts [b3.symm, b2.symm, (hL _).symm]
      · rcases h4 i with rfl | rfl | rfl | rfl
        · rw [insertBigon_edge_inner_zero, b0, a3, edge_symm h₁]
        · rw [insertBigon_edge_inner_one, b1, a2, h₂]
        · rw [insertBigon_edge_inner_two, b2, edge_opp hab h₁ h₂ hE hx hy]
          split_ifs
          exacts [b3.symm, (hL _).symm]
        · rw [insertBigon_edge_inner_three, b3, edge_opp_rot hab h₁ h₂ hE hx hy]
          split_ifs
          exacts [b2.symm, (hL _).symm]
    · rcases h4 i with rfl | rfl | rfl | rfl
      · rw [insertBigon_edge_last_zero, hL, a0, hx]
      · rw [insertBigon_edge_last_one, hL, a1, hy]
      · rw [insertBigon_edge_last_two, a2, b1, edge_symm h₂]
      · rw [insertBigon_edge_last_three, a3, b0, h₁]
  have hover : ∀ d, E.isOver (relabelDart e (crossingTurn D a b r) d) =
      (D.insertBigon x y ov hxy hface).isOver d := fun d => by
    have hr : ∀ c : E.Dart, E.isOver (E.rot c) = !E.isOver c := fun c => E.isOver_rot c.1 c.2
    have ho : ∀ c : E.Dart, E.isOver (E.opp c) = E.isOver c := fun c => by
      have h : E.opp c = E.rot (E.rot c) := Prod.ext rfl (by
        show c.2 + 2 = c.2 + 1 + 1
        rw [add_assoc]
        rfl)
      rw [h, hr, hr, Bool.not_not]
    rcases exists_liftDart_or_last d with ⟨d, rfl⟩ | ⟨i, rfl⟩
    · rcases exists_liftDart_or_last d with ⟨d, rfl⟩ | ⟨i, rfl⟩
      · rw [hL, insertBigon_isOver_liftDart]
        exact hE.2.2.2.2 d.1 d.2
      · rw [insertBigon_isOver_inner]
        rcases h4 i with rfl | rfl | rfl | rfl
        · rw [b0, ob]; cases ov <;> decide
        · rw [b1, hr, ob]; cases ov <;> decide
        · rw [b2, ho, ob]; cases ov <;> decide
        · rw [b3, ho, hr, ob]; cases ov <;> decide
    · rw [insertBigon_isOver_last]
      rcases h4 i with rfl | rfl | rfl | rfl
      · rw [a0, ho, oa]; cases ov <;> decide
      · rw [a1, ho, hr, oa]; cases ov <;> decide
      · rw [a2, oa]; cases ov <;> decide
      · rw [a3, hr, oa]; cases ov <;> decide
  have key : (D.insertBigon x y ov hxy hface).IsIsoVia { E with loops := D.loops } e
      (crossingTurn D a b r) := ⟨rfl, fun c i => hedge (c, i), fun c i => hover (c, i)⟩
  have hl : D.loops = E.loops := by
    have h := (closedStrands_map key [Fin.last _, (Fin.last _).castSucc]).trans
      insertBigon_closedStrands_last_inner
    have h' : [Fin.last _, (Fin.last _).castSucc].map e = [a.1, b.1] :=
      congrArg₂ (fun c c' => [c, c']) (congrArg Prod.fst a0) (congrArg Prod.fst b0)
    rw [h'] at h
    exact hE.1.trans ((congrArg (E.loops + ·) h).trans (Nat.add_zero _))
  exact ⟨e, _, hl, key.2⟩

/-- **A strand pushed across another one inside a face.**  Up to the names of crossings and darts
the code `E` is `Diagram.PD.insertBigon D x y ov` exactly when `D` is `E` with a bigon removed, as
in the official second Reidemeister move, where the two strands come to the bigon from the darts `x`
and `y` of `D` and that of `x` passes over that of `y` exactly if `ov` is true. -/
theorem insertBigon_iso_iff :
    (D.insertBigon x y ov hxy hface).Iso E ↔
      ∃ (a b : E.Dart) (f : D.Crossing → E.Crossing) (r : D.Crossing → ZMod 4),
        a.1 ≠ b.1 ∧ E.edge (E.rot a) = b ∧ E.edge (E.rot b) = a ∧ E.isOver a = ov ∧
          E.isOver b = !ov ∧ E.ErasesVia [a.1, b.1] D f r ∧
          E.edge (E.opp a) = relabelDart f r x ∧ E.edge (E.opp (E.rot a)) = relabelDart f r y := by
  rw [iso_iff]
  exact ⟨fun ⟨_, _, h⟩ => exists_bigon_of_isIsoVia h,
    fun ⟨_, _, _, _, hab, h₁, h₂, oa, ob, hE, hx, hy⟩ =>
      exists_isIsoVia_of_bigon hab h₁ h₂ oa ob hE hx hy⟩

/-- The code with the strand pushed across differs from `D` by an official second Reidemeister
move. -/
theorem isOmega2_insertBigon : D.IsOmega2 (D.insertBigon x y ov hxy hface) := by
  obtain ⟨a, b, f, r, hab, h₁, h₂, oa, ob, hE, -, -⟩ :=
    insertBigon_iso_iff.1 (Iso.refl (D.insertBigon x y ov hxy hface))
  exact ⟨.inl ⟨a, b, hab, h₁, h₂, by rw [oa, ob]; cases ov <;> decide, f, r, hE⟩, sameGenus _ _⟩

/-- **Directions after the move.**  The orientation `Diagram.PD.insertBigonOrientation` of the
pushed code is the only one in which the darts of `D` and the components without crossings keep
their directions. -/
theorem eq_insertBigonOrientation_iff (o : D.Orientation)
    (o' : (D.insertBigon x y ov hxy hface).Orientation) :
    o' = D.insertBigonOrientation x y ov hxy hface o ↔
      (∀ d, o'.out (liftDart (liftDart d)) = o.out d) ∧ o'.loopDir = o.loopDir := by
  refine ⟨fun h => h ▸ ⟨insertBigonOrientation_out o, rfl⟩, fun ⟨hd, hl⟩ => ?_⟩
  have edge : ∀ d w, (D.insertBigon x y ov hxy hface).edge d = w →
      o'.out w = (D.insertBigonOrientation x y ov hxy hface o).out w →
      o'.out d = (D.insertBigonOrientation x y ov hxy hface o).out d := fun d w h hw => by
    rw [← h, o'.out_edge, Orientation.out_edge] at hw
    exact Bool.not_inj hw
  have opp : ∀ c (i j : ZMod 4), j = i + 2 →
      o'.out (c, i) = (D.insertBigonOrientation x y ov hxy hface o).out (c, i) →
      o'.out (c, j) = (D.insertBigonOrientation x y ov hxy hface o).out (c, j) :=
    fun c i j h hc => by
    have h1 := o'.out_opp (c, i)
    have h2 := (D.insertBigonOrientation x y ov hxy hface o).out_opp (c, i)
    rw [h]
    exact h1.trans ((congrArg _ hc).trans h2.symm)
  have old : ∀ d, o'.out (liftDart (liftDart d)) =
      (D.insertBigonOrientation x y ov hxy hface o).out (liftDart (liftDart d)) := fun d =>
    (hd d).trans (insertBigonOrientation_out o d).symm
  have l0 := edge _ _ (insertBigon_edge_last_zero D x y ov hxy hface) (old x)
  have l1 := edge _ _ (insertBigon_edge_last_one D x y ov hxy hface) (old y)
  have l2 := opp _ 0 2 (by decide) l0
  have l3 := opp _ 1 3 (by decide) l1
  have i0 := edge _ _ (insertBigon_edge_inner_zero D x y ov hxy hface) l3
  have i1 := edge _ _ (insertBigon_edge_inner_one D x y ov hxy hface) l2
  have i2 := opp _ 0 2 (by decide) i0
  have i3 := opp _ 1 3 (by decide) i1
  have h4 : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have hout : o'.out = (D.insertBigonOrientation x y ov hxy hface o).out := funext fun d => by
    rcases exists_liftDart_or_last d with ⟨d, rfl⟩ | ⟨i, rfl⟩
    · rcases exists_liftDart_or_last d with ⟨d, rfl⟩ | ⟨i, rfl⟩
      · exact old d
      · rcases h4 i with rfl | rfl | rfl | rfl
        exacts [i0, i1, i2, i3]
    · rcases h4 i with rfl | rfl | rfl | rfl
      exacts [l0, l1, l2, l3]
  cases o'
  exact Orientation.mk.congr_simp _ _ hout _ _ _ _ hl

/-- With these directions the two codes differ by an official oriented second move. -/
theorem isOrientedReidemeisterMove_insertBigon (o : D.Orientation) :
    ∃ parallel firstPositive, IsOrientedReidemeisterMove (.inr (.inl (parallel, firstPositive)))
      ⟨D, o⟩ ⟨_, D.insertBigonOrientation x y ov hxy hface o⟩ := by
  obtain ⟨p, q, h⟩ := exists_addsOrientedBigon_insertBigon (D := D) (x := x) (y := y) (ov := ov)
    (hxy := hxy) (hface := hface) o
  exact ⟨p, q, .inl ⟨⟨h, sameGenus _ _⟩, fun _ => le_rfl⟩⟩

end Published2.Links.Diagram
