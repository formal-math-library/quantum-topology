import Canon.KhovanovRozansky.CobordismMap

/-!
# The matching of a second Reidemeister move

Two disjoint circles, each with two marks, and the two circles crossing one another twice, one
over the other, agree outside a disc: before the move it contains two arcs, after it a face with
two corners.

## Main results

* `KhovanovRozansky.BigonMove.isMadeBy_bigonStep`: this matching is that of the move.
-/

noncomputable section

namespace KhovanovRozansky.BigonMove

/-- Two circles without crossings. -/
abbrev twoCircles : Σ P : Diagram.PD, P.Orientation :=
  ⟨⟨0, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
      Diagram.PD.overOfOdd (fun c => c.elim0), Diagram.PD.overOfOdd_rot _, 2⟩,
    ⟨fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0, fun _ => true⟩⟩

/-- The edges of the two circles that cross twice. -/
def bigonEdge (d : Fin 2 × ZMod 4) : Fin 2 × ZMod 4 :=
  (1 - d.1, ![0, 3, 2, 1] d.2)

/-- Two circles that cross one another twice, one over the other at both crossings. -/
abbrev bigon : Σ P : Diagram.PD, P.Orientation :=
  ⟨@Diagram.PD.mk 2 bigonEdge (by decide) (by decide)
      (Diagram.PD.overOfOdd (fun _ => true)) (Diagram.PD.overOfOdd_rot _) 0 ⟨by decide⟩,
    ⟨fun d => d.2 == 3 || (d.1 == (0 : Fin 2) && d.2 == 0) || (d.1 == (1 : Fin 2) && d.2 == 2),
      by decide, by decide, fun i => i.elim0⟩⟩

/-- The circles with two marks each. -/
abbrev circleMarks : LinkMarking twoCircles :=
  { Marking.minimal (TangleB.PD.ofLinkCode twoCircles.1) with loopMarks := fun _ => 2 }

/-- The crossing circles with two marks on the sides outside and one on the sides of the face. -/
def bigonMarks : LinkMarking bigon where
  marks := Sum.elim
    (fun x => if x.2 = 2 ∨ x = ((1 : Fin 2), (3 : ZMod 4)) ∨ x = ((0 : Fin 2), (1 : ZMod 4))
      then 2 else 1) fun _ => 0
  marks_edge := by decide +kernel
  marks_pos := by decide +kernel
  loopMarks l := l.elim0

/-- A mark of the circle `i`. -/
def circleMark (x : Fin 2 × Fin 2) : circleMarks.MarkVar := .inr (.inr ⟨x.1, x.2⟩)

/-- The dart at which the side outside of the circle `i` starts. -/
def outerDart (i : Fin 2) : Fin 2 × ZMod 4 := ((1 : Fin 2), ![2, 3] i)

/-- A mark on the side outside of a circle. -/
def outerMark (x : Fin 2 × Fin 2) : bigonMarks.MarkVar :=
  bigonMarks.arcMark _ ⟨.inl (outerDart x.1), by revert x; decide +kernel⟩
    (Fin.cast (by revert x; decide +kernel) x.2)

/-- The circle and the number of a mark. -/
def circleNumber : circleMarks.MarkVar → ℕ × ℕ
  | .inr (.inr ⟨l, r⟩) => (l.val, r)
  | _ => (0, 0)

/-- The crossing and the place of the dart at which the side of a mark starts, and its number. -/
def bigonNumber : bigonMarks.MarkVar → ℕ × ℕ × ℕ
  | .inr (.inl ⟨⟨.inl d, _⟩, r⟩) => (d.1.val, d.2.val, r)
  | _ => (0, 0, 0)

theorem circleMark_injective : Function.Injective circleMark := fun x y h => by
  have h' := congrArg circleNumber h
  exact Prod.ext (Fin.ext (congrArg Prod.fst h' :)) (Fin.ext (congrArg Prod.snd h' :))

theorem outerMark_injective : Function.Injective outerMark := fun x y h => by
  have key : ∀ x y : Fin 2 × Fin 2,
      bigonNumber (outerMark x) = bigonNumber (outerMark y) → x = y := by decide +kernel
  exact key x y (congrArg bigonNumber h)

theorem circleMark_surjective : Function.Surjective circleMark := fun x => by
  rcases x with p | e | ⟨l, r⟩
  · exact isEmptyElim p
  · exact e.1.1.elim (fun d => d.1.elim0) isEmptyElim
  · exact ⟨(l, r), rfl⟩

theorem bigonNumber_injective : Function.Injective bigonNumber := by
  intro x y h
  rcases x with p | ⟨⟨d | p, hd⟩, r⟩ | ⟨l, r⟩
  · exact isEmptyElim p
  · rcases y with p | ⟨⟨d' | p, hd'⟩, r'⟩ | ⟨l, r'⟩
    · exact isEmptyElim p
    · obtain rfl : d = d' :=
        Prod.ext (Fin.ext (congrArg Prod.fst h :))
          (Fin.ext (congrArg (fun z : ℕ × ℕ × ℕ => z.2.1) h :))
      obtain rfl : r = r' := Fin.ext (congrArg (fun z : ℕ × ℕ × ℕ => z.2.2) h :)
      rfl
    · exact isEmptyElim p
    · exact l.elim0
  · exact isEmptyElim p
  · exact l.elim0

/-- The marks of the crossing circles, apart from those outside, are the two on the face. -/
theorem bigonNumber_cases (x : bigonMarks.MarkVar) :
    (∃ y, x = outerMark y) ∨ bigonNumber x = (0, 0, 0) ∨ bigonNumber x = (0, 3, 0) := by
  rcases x with p | ⟨⟨d | p, hd⟩, r⟩ | ⟨l, r⟩
  · exact isEmptyElim p
  · have key : ∀ d : Fin 2 × ZMod 4, ∀ r : Fin 2,
        (linkOrientation bigon.1 bigon.2).out (.inl d) = true →
        r.val < bigonMarks.marks (.inl d) →
        (∃ y, bigonNumber (outerMark y) = (d.1.val, d.2.val, r.val)) ∨
          (d.1.val, d.2.val, r.val) = (0, 0, 0) ∨ (d.1.val, d.2.val, r.val) = (0, 3, 0) := by
      decide +kernel
    have h2 : ∀ d : Fin 2 × ZMod 4, bigonMarks.marks (.inl d) ≤ 2 := by decide +kernel
    rcases key d ⟨r, r.isLt.trans_le (h2 d)⟩ hd r.isLt with ⟨y, hy⟩ | h
    · exact .inl ⟨y, (bigonNumber_injective hy).symm⟩
    · exact .inr h
  · exact isEmptyElim p
  · exact l.elim0

/-- The pairs of values of two injective families, as a partial bijection. -/
def pairing {ι A B : Type} (f : ι → A) (g : ι → B) (hf : f.Injective) (hg : g.Injective) :
    A ≃. B where
  toFun a := open Classical in if h : ∃ i, f i = a then some (g h.choose) else none
  invFun b := open Classical in if h : ∃ i, g i = b then some (f h.choose) else none
  inv a b := by
    classical
    constructor <;> intro h <;> split_ifs at h with h₁ <;>
      simp only [Option.some.injEq] at h ⊢ <;> subst h
    · rw [dif_pos ⟨h₁.choose, rfl⟩]
      exact congrArg some ((congrArg g (hf (Exists.choose_spec (p := fun i => f i = f h₁.choose)
        ⟨h₁.choose, rfl⟩))).trans h₁.choose_spec)
    · rw [dif_pos ⟨h₁.choose, rfl⟩]
      exact congrArg some ((congrArg f (hg (Exists.choose_spec (p := fun i => g i = g h₁.choose)
        ⟨h₁.choose, rfl⟩))).trans h₁.choose_spec)

theorem mem_pairing_iff {ι A B : Type} {f : ι → A} {g : ι → B} {hf : f.Injective}
    {hg : g.Injective} {a : A} {b : B} :
    b ∈ pairing f g hf hg a ↔ ∃ i, f i = a ∧ g i = b := by
  classical
  show (dite _ _ _ : Option B) = some b ↔ _
  refine ⟨fun h => ?_, fun ⟨i, hi, hi'⟩ => ?_⟩
  · split_ifs at h with h₁
    exact ⟨h₁.choose, h₁.choose_spec, Option.some.inj h⟩
  · rw [dif_pos ⟨i, hi⟩, ← hi']
    exact congrArg (some ∘ g) (hf ((Exists.choose_spec (p := fun j => f j = a) ⟨i, hi⟩).trans
      hi.symm))

theorem pairing_eq_none_iff {ι A B : Type} {f : ι → A} {g : ι → B} {hf : f.Injective}
    {hg : g.Injective} {a : A} : pairing f g hf hg a = none ↔ ∀ i, f i ≠ a := by
  classical
  show (dite _ _ _ : Option B) = none ↔ _
  rw [dite_eq_right_iff]
  simp

/-- The arc outside of the circle `i`. -/
def circleArc (i : Fin 2) : circleMarks.Position :=
  .inr (.inl ⟨2 * i.val, by revert i; decide +kernel⟩)

/-- The arc on the side outside of the crossing circle `i`. -/
def outerArc (i : Fin 2) : bigonMarks.Position :=
  .inr (.inl ⟨i.val, by revert i; decide +kernel⟩)

theorem circleArc_injective : Function.Injective circleArc := fun _ _ h => by
  have := congrArg Fin.val (Sum.inl_injective (Sum.inr_injective h))
  simp only at this
  exact Fin.ext (by omega)

theorem outerArc_injective : Function.Injective outerArc := fun _ _ h =>
  Fin.ext (congrArg Fin.val (Sum.inl_injective (Sum.inr_injective h)) :)

/-- The two pairs of circles with their matching. -/
abbrev matching : DiscMatching twoCircles bigon :=
  ⟨circleMarks, bigonMarks, pairing circleArc outerArc circleArc_injective outerArc_injective,
    pairing circleMark outerMark circleMark_injective outerMark_injective⟩

/-- The second Reidemeister move that pushes one circle over the other: each circle follows its
side outside. -/
abbrev bigonStep : Knot.MovieStep twoCircles bigon :=
  (Knot.MoveKind.reidemeister, fun _ _ => False, fun _ _ => False,
    fun j d => d = outerDart j, fun _ _ => False)

/-- The matching is that of the move: two arcs inside before, a face with two corners after. -/
theorem isMadeBy_bigonStep : matching.IsMadeBy bigonStep := by
  have hlen : circleMarks.linkArcs.length = 4 ∧ bigonMarks.linkArcs.length = 2 := by
    decide +kernel
  have hc : ∀ i : Fin 2,
      circleMarks.ends (circleArc i) = [circleMark (i, 0), circleMark (i, 1)] := by
    intro i; fin_cases i <;> rfl
  have ho : ∀ i : Fin 2, bigonMarks.ends (outerArc i) = [outerMark (i, 0), outerMark (i, 1)] := by
    intro i; fin_cases i <;> rfl
  have hX : ∀ r : circleMarks.Position, ∃ a, r = .inr (.inl a) := by
    rintro (c | a | q)
    · exact c.elim0
    · exact ⟨a, rfl⟩
    · exact Fin.elim0 (α := _) (Fin.cast (by decide +kernel) q)
  have hY : ∀ r : bigonMarks.Position, (∃ c, r = .inl c) ∨ ∃ i, r = outerArc i := by
    rintro (c | a | q)
    · exact .inl ⟨c, rfl⟩
    · exact .inr ⟨⟨a, a.isLt.trans_le hlen.2.le⟩, rfl⟩
    · exact Fin.elim0 (α := _) (Fin.cast (by decide +kernel) q)
  have hxin : ∀ a, matching.positions (.inr (.inl a)) = none ↔ (a : ℕ) % 2 = 1 := by
    intro a
    refine (pairing_eq_none_iff (hf := circleArc_injective) (hg := outerArc_injective)).trans
      ⟨fun h => ?_, fun h i e => ?_⟩
    · by_contra h'
      have : (a : ℕ) < 4 := a.isLt.trans_le hlen.1.le
      exact h ⟨a / 2, by omega⟩ (congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (by simp; omega)))
    · have := congrArg Fin.val (Sum.inl_injective (Sum.inr_injective e))
      simp only at this
      omega
  have hyin : ∀ r : bigonMarks.Position,
      matching.positions.symm r = none ↔ ∃ c, r = .inl c := by
    intro r
    refine (pairing_eq_none_iff (hf := outerArc_injective) (hg := circleArc_injective)).trans ?_
    rcases hY r with ⟨c, rfl⟩ | ⟨i, rfl⟩
    · exact iff_of_true (fun i => nofun) ⟨c, rfl⟩
    · exact iff_of_false (fun h => h i rfl) nofun
  have hymark : ∀ x : bigonMarks.MarkVar, matching.marks.symm x = none ↔
      bigonNumber x = (0, 0, 0) ∨ bigonNumber x = (0, 3, 0) := by
    intro x
    refine (pairing_eq_none_iff (hf := outerMark_injective) (hg := circleMark_injective)).trans ?_
    refine ⟨fun h => (bigonNumber_cases x).resolve_left fun ⟨y, hy⟩ => h y hy.symm, ?_⟩
    rintro h i rfl
    have key : ∀ i, ¬(bigonNumber (outerMark i) = (0, 0, 0) ∨
        bigonNumber (outerMark i) = (0, 3, 0)) := by decide +kernel
    exact key i h
  refine ⟨fun l => Nat.succ_pos _, fun l => l.elim0, fun r r' h => ?_,
    fun x _ u v hu hv a b ha hb => ?_,
    fun x hx u v hu hv a b ha hb => ?_, fun x x' h => ?_, fun d => d.1.elim0, ?_⟩
  · obtain ⟨i, rfl, rfl⟩ :=
      (mem_pairing_iff (hf := circleArc_injective) (hg := outerArc_injective)).1 h
    refine ⟨rfl, ?_, fun c => c.elim0⟩
    rw [show matching.marking.ends (circleArc i) = _ from hc i,
      show matching.marking'.ends (outerArc i) = _ from ho i]
    exact .cons ((mem_pairing_iff (hf := circleMark_injective) (hg := outerMark_injective)).2
        ⟨(i, 0), rfl, rfl⟩)
      (.cons ((mem_pairing_iff (hf := circleMark_injective) (hg := outerMark_injective)).2
        ⟨(i, 1), rfl, rfl⟩) .nil)
  · obtain ⟨j, rfl⟩ := hX u
    obtain ⟨k, rfl⟩ := hX v
    have key : ∀ (j k : Fin 4) (a b : Fin 2), j.val % 2 = 1 → k.val % 2 = 1 →
        ((circleMarks.ends (.inr (.inl (Fin.cast (by decide +kernel) j)))).map
            circleNumber)[(a : ℕ)]? =
          ((circleMarks.ends (.inr (.inl (Fin.cast (by decide +kernel) k)))).map
              circleNumber)[(b : ℕ)]? →
        j = k ∧ a = b := by decide +kernel
    have h2 : ∀ (j : Fin circleMarks.linkArcs.length) e,
        (circleMarks.ends (.inr (.inl j)))[e]? = some x → e < 2 := fun j e he =>
      (List.getElem?_eq_some_iff.1 he).1
    obtain ⟨hjk, hab⟩ := key (Fin.cast hlen.1 j) (Fin.cast hlen.1 k) ⟨a, h2 j a ha⟩
      ⟨b, h2 k b hb⟩
      ((hxin j).1 hu) ((hxin k).1 hv) (by
        simp only [List.getElem?_map, Fin.cast_cast, Fin.cast_eq_self]
        exact congrArg _ (ha.trans hb.symm))
    obtain rfl : j = k := Fin.ext (congrArg Fin.val hjk :)
    exact ⟨rfl, congrArg Fin.val hab⟩
  · obtain ⟨c, rfl⟩ := (hyin u).1 hu
    obtain ⟨c', rfl⟩ := (hyin v).1 hv
    have key : ∀ (c c' : Fin 2) (a b : Fin 4),
        ((bigonMarks.ends (.inl c)).map bigonNumber)[(a : ℕ)]? =
          ((bigonMarks.ends (.inl c')).map bigonNumber)[(b : ℕ)]? →
        ((bigonMarks.ends (.inl c)).map bigonNumber)[(a : ℕ)]? ≠ some (0, 0, 0) →
        ((bigonMarks.ends (.inl c)).map bigonNumber)[(a : ℕ)]? ≠ some (0, 3, 0) →
          c = c' ∧ a = b := by decide +kernel
    have h4 : ∀ (c : Fin 2) e, (bigonMarks.ends (.inl c))[e]? = some x → e < 4 := fun c e he =>
      (List.getElem?_eq_some_iff.1 he).1
    replace ha : (bigonMarks.ends (.inl c))[a]? = some x := ha
    replace hb : (bigonMarks.ends (.inl c'))[b]? = some x := hb
    have hne := mt (hymark x).2 hx
    push Not at hne
    obtain ⟨hcc, hab⟩ := key c c' ⟨a, h4 c a ha⟩ ⟨b, h4 c' b hb⟩
      (by rw [List.getElem?_map, List.getElem?_map, ha, hb])
      (by rw [List.getElem?_map, ha]; exact fun e => hne.1 (Option.some.inj e))
      (by rw [List.getElem?_map, ha]; exact fun e => hne.2 (Option.some.inj e))
    exact ⟨congrArg Sum.inl hcc, congrArg Fin.val hab⟩
  · obtain ⟨i, rfl, rfl⟩ :=
      (mem_pairing_iff (hf := circleMark_injective) (hg := outerMark_injective)).1 h
    exact Or.inl rfl
  · refine .inr ⟨2, by simp, .inl ⟨⟨Nat.card_eq_zero.2 (.inl ⟨fun x => x.1.elim0⟩),
      ?_, ?_⟩,
      ⟨?_, ?_, ?_⟩, ((0 : Fin 2), 0), by decide +kernel, fun i hi => ?_, ?_⟩⟩
    · refine (Nat.card_congr (Equiv.subtypeEquiv (finCongr hlen.1) (q := fun j => j.val % 2 = 1)
        fun a => hxin a)).trans ?_
      rw [Nat.card_eq_fintype_card]; rfl
    · refine Nat.card_eq_zero.2 (.inl ⟨fun x => ?_⟩)
      obtain ⟨y, hy⟩ := circleMark_surjective x.1
      exact (pairing_eq_none_iff (hf := circleMark_injective) (hg := outerMark_injective)).1
        x.2 y hy
    · refine (Nat.card_congr
        (Equiv.subtypeUnivEquiv fun c : Fin 2 => (hyin (.inl c)).2 ⟨c, rfl⟩)).trans
        ?_
      exact Nat.card_fin 2
    · refine Nat.card_eq_zero.2 (.inl ⟨fun x => ?_⟩)
      obtain ⟨c, hc⟩ := (hyin _).1 x.2
      exact nomatch hc
    · have e : ∀ p : ℕ × ℕ × ℕ, p = (0, 0, 0) ∨ p = (0, 3, 0) →
          ∃ x, bigonNumber x = p := by
        rintro p (rfl | rfl)
        · exact ⟨bigonMarks.markAt ((0 : Fin 2), 0), by decide +kernel⟩
        · exact ⟨bigonMarks.markAt ((0 : Fin 2), 3), by decide +kernel⟩
      refine (Nat.card_congr (Equiv.ofBijective
        (fun x : {x // matching.symm.marks x = none} =>
          (⟨bigonNumber x.1, (hymark x.1).1 x.2⟩ :
            {p : ℕ × ℕ × ℕ // p = (0, 0, 0) ∨ p = (0, 3, 0)}))
        ⟨fun x y h => Subtype.ext (bigonNumber_injective (congrArg Subtype.val h)),
          fun p => ?_⟩)).trans
          ?_
      · obtain ⟨x, hx⟩ := e p.1 p.2
        exact ⟨⟨x, (hymark x).2 (hx ▸ p.2)⟩, Subtype.ext hx⟩
      · show Nat.card ({(0, 0, 0), (0, 3, 0)} : Set (ℕ × ℕ × ℕ)) = 2
        rw [Nat.card_coe_set_eq]
        exact Set.ncard_pair (by decide)
    · refine ⟨(hyin _).2 ⟨_, rfl⟩, (hymark _).2 ?_⟩
      interval_cases i <;> decide +kernel
    · intro p hp q hq h
      simp only [Set.mem_Iio] at hp hq
      interval_cases p <;> interval_cases q <;> first | rfl | exact absurd h (by decide +kernel)

end KhovanovRozansky.BigonMove
