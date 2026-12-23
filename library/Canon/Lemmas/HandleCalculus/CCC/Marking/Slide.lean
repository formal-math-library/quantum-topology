/-
A slide in a marking keeps the value.
-/
import Canon.Lemmas.HandleCalculus.CCC.Marking.Code
import Canon.Lemmas.HandleCalculus.CCC.TripleCode.Slide

/-!
# Slides in markings

A curve is slid over another one of its colour: it gets, in one block, a crossing beside each
crossing of that curve, in the same order and with the same sign.  On the curves of the other
colours the new crossing is next to the old one, before or after it according to the sign and to
the side of the copy.

## Main definitions and results

* `HandleCalculus.Marking.IsSlide`.
* `HandleCalculus.Marking.IsSlide.value_eq`.
-/

open Function

noncomputable section

namespace HandleCalculus

namespace Marking

variable {I : Type*} {col : I → Fin 3} {X Y : Type}

/-- The marking `N` is `M` with the curve `c` slid over the curve `j`: `old x` is the crossing
`x`, and `mate q` is beside the crossing `q` of `j`. -/
structure IsSlide (M : Marking col X) (N : Marking col Y) (c j : I) (left : Bool)
    (old mate : X → Y) : Prop where
  /-- The curves are different. -/
  ne : c ≠ j
  /-- They have one colour. -/
  col_eq : col c = col j
  /-- The crossings are the old ones and the copies. -/
  bijective : Bijective (Sum.elim old fun q : {q // M.On q j} => mate q.1)
  /-- The old crossings miss their colours. -/
  miss_old : ∀ x, N.miss (old x) = M.miss x
  /-- The copies miss the same colours. -/
  miss_mate : ∀ q, M.On q j → N.miss (mate q) = M.miss q
  /-- The old crossings keep their signs. -/
  sign_old : ∀ x, N.sign (old x) = M.sign x
  /-- The copies have the same signs. -/
  sign_mate : ∀ q, M.On q j → N.sign (mate q) = M.sign q
  /-- The old crossings keep their curves. -/
  curve_old : ∀ x d, d ≠ M.miss x → N.curve (old x) d = M.curve x d
  /-- The copies are on the slid curve. -/
  curve_mate_self : ∀ q, M.On q j → N.curve (mate q) (col c) = c
  /-- The copies are on the crossing curves. -/
  curve_mate : ∀ q d, M.On q j → d ≠ M.miss q → d ≠ col c → N.curve (mate q) d = M.curve q d
  /-- The old crossings keep their orders. -/
  pos_old : ∀ i x y, M.On x i → M.On y i → M.pos x i < M.pos y i →
    N.pos (old x) i < N.pos (old y) i
  /-- The copies follow one another as the originals do. -/
  pos_mate : ∀ p q, M.On p j → M.On q j → M.pos p j < M.pos q j →
    N.pos (mate p) c < N.pos (mate q) c
  /-- They form one block on the slid curve. -/
  block : ∀ x p q, M.On x c → M.On p j → M.On q j →
    ¬(N.pos (mate p) c < N.pos (old x) c ∧ N.pos (old x) c < N.pos (mate q) c)
  /-- A copy is next to its original. -/
  adjacent : ∀ q d, M.On q j → d ≠ M.miss q → d ≠ col c →
    N.Adjacent (old q) (mate q) (M.curve q d)
  /-- The side of the copy. -/
  side : ∀ q d, M.On q j → d ≠ M.miss q → d ≠ col c →
    (N.time (old q) d < N.time (mate q) d ↔
      ((left = decide (M.sign q = 1)) ↔ col c = M.miss q + 1))

namespace IsSlide

variable {M : Marking col X} {N : Marking col Y} {c j : I} {left : Bool} {old mate : X → Y}

/-- The incidences of the old crossings. -/
theorem on_old (h : M.IsSlide N c j left old mate) {x : X} {i : I} :
    N.On (old x) i ↔ M.On x i := by
  simp only [On, h.miss_old]
  exact and_congr_right fun hc => by rw [h.curve_old x _ hc]

/-- The incidences of the copies. -/
theorem on_mate (h : M.IsSlide N c j left old mate) {q : X} {i : I} (hq : M.On q j) :
    N.On (mate q) i ↔ i = c ∨ (M.On q i ∧ col i ≠ col c) := by
  simp only [On, h.miss_mate q hq]
  constructor
  · rintro ⟨h₁, h₂⟩
    by_cases e : col i = col c
    · rw [e, h.curve_mate_self q hq] at h₂
      exact .inl h₂.symm
    · rw [h.curve_mate q _ hq h₁ e] at h₂
      exact .inr ⟨⟨h₁, h₂⟩, e⟩
  · rintro (rfl | ⟨⟨h₁, h₂⟩, e⟩)
    · exact ⟨h.col_eq ▸ hq.1, h.curve_mate_self q hq⟩
    · exact ⟨h₁, (h.curve_mate q _ hq h₁ e).trans h₂⟩

/-- A shift keeps slides. -/
theorem shift (h : M.IsSlide N c j left old mate) : M.shift.IsSlide N.shift c j left old mate where
  ne := h.ne
  col_eq := congrArg (· - 1) h.col_eq
  bijective := by
    let e : {q // M.shift.On q j} ≃ {q // M.On q j} := Equiv.subtypeEquivRight fun _ => on_shift
    have he : (Sum.elim old fun q : {q // M.shift.On q j} => mate q.1) =
        Sum.elim old (fun q : {q // M.On q j} => mate q.1) ∘ Equiv.sumCongr (Equiv.refl X) e :=
      funext fun x => by cases x <;> rfl
    rw [he]
    exact h.bijective.comp (Equiv.bijective _)
  miss_old x := congrArg (· - 1) (h.miss_old x)
  miss_mate q hq := congrArg (· - 1) (h.miss_mate q (on_shift.1 hq))
  sign_old := h.sign_old
  sign_mate q hq := h.sign_mate q (on_shift.1 hq)
  curve_old x d hd := h.curve_old x (d + 1) fun e => hd (eq_sub_of_add_eq e)
  curve_mate_self q hq := by
    simpa [Marking.shift] using h.curve_mate_self q (on_shift.1 hq)
  curve_mate q d hq hd hdc := h.curve_mate q (d + 1) (on_shift.1 hq)
    (fun e => hd (eq_sub_of_add_eq e)) fun e => hdc (eq_sub_of_add_eq e)
  pos_old i x y hx hy hxy := by
    rw [pos_shift, pos_shift] at hxy ⊢
    exact h.pos_old i x y (on_shift.1 hx) (on_shift.1 hy) hxy
  pos_mate p q hp hq hpq := by
    rw [pos_shift, pos_shift] at hpq ⊢
    exact h.pos_mate p q (on_shift.1 hp) (on_shift.1 hq) hpq
  block x p q hx hp hq := by
    simp only [pos_shift]
    exact h.block x p q (on_shift.1 hx) (on_shift.1 hp) (on_shift.1 hq)
  adjacent q d hq hd hdc z hz := by
    simp only [pos_shift]
    exact h.adjacent q (d + 1) (on_shift.1 hq) (fun e => hd (eq_sub_of_add_eq e))
      (fun e => hdc (eq_sub_of_add_eq e)) z (on_shift.1 hz)
  side q d hq hd hdc := by
    have e := h.side q (d + 1) (on_shift.1 hq) (fun e => hd (eq_sub_of_add_eq e))
      fun e => hdc (eq_sub_of_add_eq e)
    have key : col c - 1 = M.miss q - 1 + 1 ↔ col c = M.miss q + 1 := by
      rw [sub_add_cancel, sub_eq_iff_eq_add]
    exact e.trans (iff_congr Iff.rfl key.symm)

open Classical in
/-- The old crossing, with its copy beside it if it lies on `j`. -/
def pieces (_h : M.IsSlide N c j left old mate) (x : X) : List Y :=
  if M.On x j then
    (if (left = decide (M.sign x = 1) ↔ col c = M.miss x + 1) then [old x, mate x]
      else [mate x, old x])
  else [old x]

variable [Finite X] [Finite Y]

/-- The list of a curve of another colour. -/
theorem curveList_eq_flatMap (h : M.IsSlide N c j left old mate) {i : I} (hi : col i ≠ col c) :
    N.curveList i = (M.curveList i).flatMap h.pieces := by
  classical
  have hord : ∀ x, M.On x i → ∀ y ∈ h.pieces x, N.On y i ∧
      (y = old x ∨ M.On x j ∧ y = mate x) := by
    intro x hx y hy
    unfold pieces at hy
    split_ifs at hy with h₁ h₂ <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    · rcases hy with rfl | rfl
      · exact ⟨h.on_old.2 hx, .inl rfl⟩
      · exact ⟨(h.on_mate h₁).2 (.inr ⟨hx, hi⟩), .inr ⟨h₁, rfl⟩⟩
    · rcases hy with rfl | rfl
      · exact ⟨(h.on_mate h₁).2 (.inr ⟨hx, hi⟩), .inr ⟨h₁, rfl⟩⟩
      · exact ⟨h.on_old.2 hx, .inl rfl⟩
    · subst hy
      exact ⟨h.on_old.2 hx, .inl rfl⟩
  have hinj := h.bijective.injective
  have hne : ∀ x q, M.On q j → old x ≠ mate q := fun x q hq e =>
    Sum.inl_ne_inr (hinj (a₁ := .inl x) (a₂ := .inr ⟨q, hq⟩) e)
  have hadj : ∀ q, M.On q i → M.On q j → ∀ z, N.On z i →
      ¬(N.pos (old q) i < N.pos z i ∧ N.pos z i < N.pos (mate q) i) ∧
        ¬(N.pos (mate q) i < N.pos z i ∧ N.pos z i < N.pos (old q) i) := by
    intro q hqi hq z hz
    have := h.adjacent q (col i) hq hqi.1 hi
    rw [hqi.2] at this
    exact this z hz
  have hside : ∀ q, M.On q i → M.On q j → (N.pos (old q) i < N.pos (mate q) i ↔
      ((left = decide (M.sign q = 1)) ↔ col c = M.miss q + 1)) := fun q hqi hq =>
    h.side q (col i) hq hqi.1 hi
  -- a copy stays between the neighbours of its original
  have hbefore : ∀ q y, M.On q i → M.On q j → M.On y i → M.pos q i < M.pos y i →
      N.pos (mate q) i < N.pos (old y) i := by
    intro q y hqi hq hy hlt
    have h₁ := h.pos_old i q y hqi hy hlt
    by_contra hle
    rcases (not_lt.1 hle).lt_or_eq with hlt' | heq
    · exact (hadj q hqi hq (old y) (h.on_old.2 hy)).1 ⟨h₁, hlt'⟩
    · exact hne y q hq ((h.on_old.2 hy).pos_inj ((h.on_mate hq).2 (.inr ⟨hqi, hi⟩)) heq)
  have hafter : ∀ q y, M.On q i → M.On q j → M.On y i → M.pos y i < M.pos q i →
      N.pos (old y) i < N.pos (mate q) i := by
    intro q y hqi hq hy hlt
    have h₁ := h.pos_old i y q hy hqi hlt
    by_contra hle
    rcases (not_lt.1 hle).lt_or_eq with hlt' | heq
    · exact (hadj q hqi hq (old y) (h.on_old.2 hy)).2 ⟨hlt', h₁⟩
    · exact hne y q hq ((h.on_mate hq).2 (.inr ⟨hqi, hi⟩) |>.pos_inj (h.on_old.2 hy) heq).symm
  refine (eq_curveList (List.pairwise_flatMap.2 ⟨fun x hx => ?_, ?_⟩) fun y => ?_).symm
  · have hxi := mem_curveList.1 hx
    unfold pieces
    split_ifs with h₁ h₂ <;>
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
        List.Pairwise.nil, false_imp_iff, implies_true, and_true]
    · exact (hside x hxi h₁).2 h₂
    · refine (lt_or_gt_of_ne fun e => hne x x h₁ ?_).resolve_right fun e => h₂ ((hside x hxi h₁).1 e)
      exact (((h.on_mate h₁).2 (.inr ⟨hxi, hi⟩)).pos_inj (h.on_old.2 hxi) e).symm
  · refine pairwise_curveList.imp_of_mem fun {x y} hx hy hxy a ha b hb => ?_
    have hxi := mem_curveList.1 hx
    have hyi := mem_curveList.1 hy
    rcases (hord x hxi a ha).2 with rfl | ⟨hxj, rfl⟩ <;>
      rcases (hord y hyi b hb).2 with rfl | ⟨hyj, rfl⟩
    · exact h.pos_old i x y hxi hyi hxy
    · exact hafter y x hyi hyj hxi hxy
    · exact hbefore x y hxi hxj hyi hxy
    · by_contra hle
      have h₁ := hbefore x y hxi hxj hyi hxy
      have h₂ := hafter y x hyi hyj hxi hxy
      rcases (not_lt.1 hle).lt_or_eq with hlt | heq
      · exact (hadj x hxi hxj (mate y) ((h.on_mate hyj).2 (.inr ⟨hyi, hi⟩))).1 ⟨h₂, hlt⟩
      · have e := ((h.on_mate hyj).2 (.inr ⟨hyi, hi⟩)).pos_inj
          ((h.on_mate hxj).2 (.inr ⟨hxi, hi⟩)) heq
        have e' := hinj (a₁ := .inr ⟨y, hyj⟩) (a₂ := .inr ⟨x, hxj⟩) e
        exact (congrArg (fun z => M.pos z i)
          (congrArg Subtype.val (Sum.inr.inj e'))).not_gt hxy
  · rw [List.mem_flatMap]
    constructor
    · rintro ⟨x, hx, hy⟩
      exact (hord x (mem_curveList.1 hx) y hy).1
    · intro hy
      obtain ⟨x | ⟨q, hq⟩, rfl⟩ := h.bijective.surjective y
      · refine ⟨x, mem_curveList.2 (h.on_old.1 hy), ?_⟩
        unfold pieces
        split_ifs <;> simp
      · rcases (h.on_mate hq).1 hy with rfl | ⟨hqi, -⟩
        · exact absurd rfl hi
        · refine ⟨q, mem_curveList.2 hqi, ?_⟩
          unfold pieces
          rw [if_pos hq]
          split_ifs <;> simp

/-- The list of the slid curve. -/
theorem exists_curveList_slid (h : M.IsSlide N c j left old mate) :
    ∃ u v, M.curveList c = u ++ v ∧
      N.curveList c = u.map old ++ ((M.curveList j).map mate ++ v.map old) := by
  classical
  let b : X → Bool := fun x => decide (∀ q, M.On q j → N.pos (old x) c < N.pos (mate q) c)
  have hne : ∀ x q, M.On q j → old x ≠ mate q := fun x q hq e =>
    Sum.inl_ne_inr (h.bijective.injective (a₁ := .inl x) (a₂ := .inr ⟨q, hq⟩) e)
  have hlate : ∀ x, M.On x c → b x = false → ∀ q, M.On q j →
      N.pos (mate q) c < N.pos (old x) c := by
    intro x hx hb q hq
    obtain ⟨p, hp, hpx⟩ : ∃ p, M.On p j ∧ N.pos (mate p) c ≤ N.pos (old x) c := by
      simpa [b] using hb
    have hpx' : N.pos (mate p) c < N.pos (old x) c := hpx.lt_of_ne fun e => hne x p hp
      (((h.on_mate hp).2 (.inl rfl)).pos_inj (h.on_old.2 hx) e).symm
    refine (lt_or_gt_of_ne fun e => hne x q hq ?_).resolve_right fun e => h.block x p q hx hp hq
      ⟨hpx', e⟩
    exact (((h.on_mate hq).2 (.inl rfl)).pos_inj (h.on_old.2 hx) e).symm
  have hearly : ∀ x, b x = true → ∀ q, M.On q j → N.pos (old x) c < N.pos (mate q) c :=
    fun x hx => of_decide_eq_true hx
  refine ⟨(M.curveList c).filter b, (M.curveList c).filter fun x => !b x, ?_, ?_⟩
  · rcases isEmpty_or_nonempty {q // M.On q j} with he | ⟨⟨q₀, hq₀⟩⟩
    · have hb : ∀ x, b x = true := fun x => decide_eq_true fun q hq => (he.false ⟨q, hq⟩).elim
      simp [List.filter_eq_self.2 fun x _ => hb x, hb]
    refine (eq_curveList ?_ fun x => ?_).symm
    · refine List.pairwise_append.2 ⟨pairwise_curveList.filter _, pairwise_curveList.filter _,
        fun x hx y hy => ?_⟩
      simp only [List.mem_filter, mem_curveList] at hx hy
      have hxy := (hearly x hx.2 q₀ hq₀).trans (hlate y hy.1 (by simpa using hy.2) q₀ hq₀)
      rcases lt_trichotomy (M.pos x c) (M.pos y c) with hlt | heq | hgt
      · exact hlt
      · rw [hx.1.pos_inj hy.1 heq] at hxy
        exact absurd hxy (lt_irrefl _)
      · exact absurd hxy (h.pos_old c y x hy.1 hx.1 hgt).asymm
    · simp only [List.mem_append, List.mem_filter, mem_curveList]
      cases b x <;> simp
  · refine (eq_curveList ?_ fun y => ?_).symm
    · refine List.pairwise_append.2 ⟨?_, List.pairwise_append.2 ⟨?_, ?_, ?_⟩, ?_⟩
      · refine List.pairwise_map.2 ((pairwise_curveList.filter _).imp_of_mem fun hx hy hxy => ?_)
        exact h.pos_old c _ _ (mem_curveList.1 (List.mem_filter.1 hx).1)
          (mem_curveList.1 (List.mem_filter.1 hy).1) hxy
      · refine List.pairwise_map.2 (pairwise_curveList.imp_of_mem fun hx hy hxy => ?_)
        exact h.pos_mate _ _ (mem_curveList.1 hx) (mem_curveList.1 hy) hxy
      · refine List.pairwise_map.2 ((pairwise_curveList.filter _).imp_of_mem fun hx hy hxy => ?_)
        exact h.pos_old c _ _ (mem_curveList.1 (List.mem_filter.1 hx).1)
          (mem_curveList.1 (List.mem_filter.1 hy).1) hxy
      · simp only [List.mem_map, List.mem_filter, mem_curveList]
        rintro _ ⟨q, hq, rfl⟩ _ ⟨y, ⟨hy, hyb⟩, rfl⟩
        exact hlate y hy (by simpa using hyb) q hq
      · simp only [List.mem_append, List.mem_map, List.mem_filter, mem_curveList]
        rintro _ ⟨x, ⟨hx, hxb⟩, rfl⟩ _ (⟨q, hq, rfl⟩ | ⟨y, ⟨hy, hyb⟩, rfl⟩)
        · exact hearly x hxb q hq
        · obtain ⟨q, hq, -⟩ : ∃ q, M.On q j ∧ N.pos (mate q) c ≤ N.pos (old y) c := by
            simpa [b] using hyb
          exact (hearly x hxb q hq).trans (hlate y hy (by simpa using hyb) q hq)
    · simp only [List.mem_append, List.mem_map, List.mem_filter, mem_curveList]
      constructor
      · rintro (⟨x, ⟨hx, -⟩, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨x, ⟨hx, -⟩, rfl⟩)
        · exact h.on_old.2 hx
        · exact (h.on_mate hq).2 (.inl rfl)
        · exact h.on_old.2 hx
      · intro hy
        obtain ⟨x | ⟨q, hq⟩, rfl⟩ := h.bijective.surjective y
        · cases hb : b x
          · exact .inr (.inr ⟨x, ⟨h.on_old.1 hy, by simp [hb]⟩, rfl⟩)
          · exact .inl ⟨x, ⟨h.on_old.1 hy, hb⟩, rfl⟩
        · exact .inr (.inl ⟨q, hq, rfl⟩)

/-- A curve of the colour that is not slid. -/
theorem curveList_other (h : M.IsSlide N c j left old mate) {i : I} (hi : col i = col c)
    (hne : i ≠ c) : N.curveList i = (M.curveList i).map old := by
  refine (eq_curveList (List.pairwise_map.2 (pairwise_curveList.imp_of_mem fun hx hy hxy =>
    h.pos_old i _ _ (mem_curveList.1 hx) (mem_curveList.1 hy) hxy)) fun y => ?_).symm
  simp only [List.mem_map, mem_curveList]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact h.on_old.2 hx
  · intro hy
    obtain ⟨x | ⟨q, hq⟩, rfl⟩ := h.bijective.surjective y
    · exact ⟨x, h.on_old.1 hy, rfl⟩
    · rcases (h.on_mate hq).1 hy with e | ⟨-, e⟩
      · exact absurd e hne
      · exact absurd hi e

omit [Finite X] [Finite Y] in
/-- The old crossing as a crossing that misses a given colour. -/
def oldSub (h : M.IsSlide N c j left old mate) (d : Fin 3) (x : {x // M.miss x = d}) :
    {y // N.miss y = d} :=
  ⟨old x.1, (h.miss_old x.1).trans x.2⟩

open Classical in
/-- The copy as a crossing that misses a given colour, and the old crossing off `j`. -/
def mateSub (h : M.IsSlide N c j left old mate) (d : Fin 3) (x : {x // M.miss x = d}) :
    {y // N.miss y = d} :=
  if hx : M.On x.1 j then ⟨mate x.1, (h.miss_mate x.1 hx).trans x.2⟩ else h.oldSub d x

omit [Finite X] [Finite Y] in
/-- The copy of a crossing of `j`. -/
theorem mateSub_val (h : M.IsSlide N c j left old mate) {d : Fin 3} {x : {x // M.miss x = d}}
    (hx : M.On x.1 j) : (h.mateSub d x).1 = mate x.1 := by
  simp [mateSub, hx]

omit [Finite X] [Finite Y] in
/-- A renamed old crossing of either set. -/
theorem forget_map_oldSub (h : M.IsSlide N c j left old mate) {a b : Fin 3}
    (s : {x // M.miss x = a} ⊕ {x // M.miss x = b}) :
    forget (Sum.map (h.oldSub a) (h.oldSub b) s) = old (forget s) := by
  cases s <;> rfl

omit [Finite X] [Finite Y] in
/-- A renamed copy of either set. -/
theorem forget_map_mateSub (h : M.IsSlide N c j left old mate) {a b : Fin 3}
    {s : {x // M.miss x = a} ⊕ {x // M.miss x = b}} (hs : M.On (forget s) j) :
    forget (Sum.map (h.mateSub a) (h.mateSub b) s) = mate (forget s) := by
  cases s <;> exact h.mateSub_val hs

omit [Finite X] [Finite Y] in
/-- The old crossings and the copies give all crossings of the slid colour. -/
theorem bijective_sub (h : M.IsSlide N c j left old mate)
    (p : {x // M.miss x = 2} ⊕ {x // M.miss x = 1} → Prop)
    (hp : ∀ s, p s ↔ M.On (forget s) j) :
    Bijective (Sum.elim (Sum.map (h.oldSub 2) (h.oldSub 1))
      fun x : {x // p x} => Sum.map (h.mateSub 2) (h.mateSub 1) x.1) := by
  have hinj := h.bijective.injective
  constructor
  · rintro (a | ⟨a, ha⟩) (b | ⟨b, hb⟩) hab <;> have hab' := congrArg forget hab
    · simp only [Sum.elim_inl, forget_map_oldSub] at hab'
      exact congrArg Sum.inl (forget_injective (by decide)
        (Sum.inl.inj (hinj (a₁ := .inl _) (a₂ := .inl _) hab')))
    · simp only [Sum.elim_inl, Sum.elim_inr, forget_map_oldSub,
        h.forget_map_mateSub ((hp b).1 hb)] at hab'
      exact (Sum.inl_ne_inr (hinj (a₁ := .inl _) (a₂ := .inr ⟨_, (hp b).1 hb⟩) hab')).elim
    · simp only [Sum.elim_inl, Sum.elim_inr, forget_map_oldSub,
        h.forget_map_mateSub ((hp a).1 ha)] at hab'
      exact (Sum.inr_ne_inl (hinj (a₁ := .inr ⟨_, (hp a).1 ha⟩) (a₂ := .inl _) hab')).elim
    · simp only [Sum.elim_inr, h.forget_map_mateSub ((hp a).1 ha),
        h.forget_map_mateSub ((hp b).1 hb)] at hab'
      have e := congrArg Subtype.val (Sum.inr.inj
        (hinj (a₁ := .inr ⟨_, (hp a).1 ha⟩) (a₂ := .inr ⟨_, (hp b).1 hb⟩) hab'))
      exact congrArg Sum.inr (Subtype.ext (forget_injective (by decide) e))
  · intro t
    have hsurj : ∀ x, M.miss x = 2 ∨ M.miss x = 1 →
        ∃ s : {x // M.miss x = 2} ⊕ {x // M.miss x = 1}, forget s = x := by
      rintro x (hx | hx)
      · exact ⟨.inl ⟨x, hx⟩, rfl⟩
      · exact ⟨.inr ⟨x, hx⟩, rfl⟩
    have ht : N.miss (forget t) = 2 ∨ N.miss (forget t) = 1 := by
      cases t with
      | inl y => exact .inl y.2
      | inr y => exact .inr y.2
    obtain ⟨x | ⟨q, hq⟩, hxt⟩ := h.bijective.surjective (forget t)
    · have hxt : old x = forget t := hxt
      rw [← hxt, h.miss_old] at ht
      obtain ⟨s, rfl⟩ := hsurj x ht
      exact ⟨.inl s, forget_injective (by decide) ((h.forget_map_oldSub s).trans hxt)⟩
    · have hxt : mate q = forget t := hxt
      rw [← hxt, h.miss_mate q hq] at ht
      obtain ⟨s, rfl⟩ := hsurj q ht
      exact ⟨.inr ⟨s, (hp s).2 hq⟩,
        forget_injective (by decide) ((h.forget_map_mateSub hq).trans hxt)⟩

omit [Finite X] [Finite Y] in
/-- The crossings of the other two colours are kept. -/
theorem bijective_oldSub (h : M.IsSlide N c j left old mate) :
    Bijective (h.oldSub (col c)) := by
  refine ⟨fun a b e => Subtype.ext (Sum.inl.inj (h.bijective.injective (a₁ := .inl _) (a₂ := .inl _)
    (congrArg Subtype.val e))), fun y => ?_⟩
  obtain ⟨x | ⟨q, hq⟩, hx⟩ := h.bijective.surjective y.1
  · have hx : old x = y.1 := hx
    exact ⟨⟨x, (h.miss_old x).symm.trans ((congrArg N.miss hx).trans y.2)⟩, Subtype.ext hx⟩
  · have hx : mate q = y.1 := hx
    exact (hq.1 (h.col_eq.symm.trans
      (((h.miss_mate q hq).symm.trans ((congrArg N.miss hx).trans y.2)).symm))).elim

/-- The word of the slid curve. -/
theorem exists_word_slid (h : M.IsSlide N c j left old mate) (hc : col c = 0) :
    ∃ u v, M.curveWord 2 1 c = u ++ v ∧ N.curveWord 2 1 c = u.map (Sum.map (h.oldSub 2) (h.oldSub 1)) ++
      ((M.curveWord 2 1 j).map (Sum.map (h.mateSub 2) (h.mateSub 1)) ++
        v.map (Sum.map (h.oldSub 2) (h.oldSub 1))) := by
  obtain ⟨u, v, huv, hlist⟩ := h.exists_curveList_slid
  have hj : col j = 0 := h.col_eq ▸ hc
  have hMc : (M.curveWord 2 1 c).map forget = M.curveList c :=
    map_forget_curveWord (by decide) (by rw [hc]; decide) (by rw [hc]; decide)
  have hMj : (M.curveWord 2 1 j).map forget = M.curveList j :=
    map_forget_curveWord (by decide) (by rw [hj]; decide) (by rw [hj]; decide)
  rw [huv] at hMc
  obtain ⟨u', v', h', rfl, rfl⟩ := List.map_eq_append_iff.1 hMc
  refine ⟨u', v', h', List.map_injective_iff.2 (forget_injective (by decide)) ?_⟩
  rw [map_forget_curveWord (show (2 : Fin 3) ≠ 1 by decide) (by rw [hc]; decide)
    (by rw [hc]; decide), hlist, ← hMj]
  simp only [List.map_append, List.map_map]
  refine congrArg₂ (· ++ ·) (List.map_congr_left fun s _ => (h.forget_map_oldSub s).symm)
    (congrArg₂ (· ++ ·) (List.map_congr_left fun s hs => ?_)
      (List.map_congr_left fun s _ => (h.forget_map_oldSub s).symm))
  exact (h.forget_map_mateSub ((mem_curveWord (by decide) (by rw [hj]; decide)
    (by rw [hj]; decide)).1 hs)).symm

open Classical in
/-- The doubled crossings on a curve of the second colour. -/
def pairsSnd (h : M.IsSlide N c j left old mate) (x : {x // M.miss x = 2}) :
    List {y // N.miss y = 2} :=
  if M.On x.1 j then
    (if left = decide (M.sign x.1 = 1) then [h.oldSub 2 x, h.mateSub 2 x]
      else [h.mateSub 2 x, h.oldSub 2 x])
  else [h.oldSub 2 x]

open Classical in
/-- The doubled crossings on a curve of the third colour. -/
def pairsTrd (h : M.IsSlide N c j left old mate) (x : {x // M.miss x = 1}) :
    List {y // N.miss y = 1} :=
  if M.On x.1 j then
    (if left = decide (M.sign x.1 = 1) then [h.mateSub 1 x, h.oldSub 1 x]
      else [h.oldSub 1 x, h.mateSub 1 x])
  else [h.oldSub 1 x]

/-- The word of a curve of the second colour. -/
theorem word_snd (h : M.IsSlide N c j left old mate) (hc : col c = 0) {i : I} (hi : col i = 1) :
    N.curveWord 2 0 i = (M.curveWord 2 0 i).flatMap
      (Sum.elim (fun x => (h.pairsSnd x).map Sum.inl) fun x => [Sum.inr (h.oldSub 0 x)]) := by
  refine List.map_injective_iff.2 (forget_injective (show (2 : Fin 3) ≠ 0 by decide)) ?_
  refine (map_forget_curveWord (show (2 : Fin 3) ≠ 0 by decide) (by rw [hi]; decide)
    (by rw [hi]; decide)).trans ?_
  rw [h.curveList_eq_flatMap (by rw [hi, hc]; decide),
    ← map_forget_curveWord (show (2 : Fin 3) ≠ 0 by decide) (i := i) (by rw [hi]; decide)
      (by rw [hi]; decide), List.flatMap_map, List.map_flatMap]
  refine List.flatMap_congr fun s _ => ?_
  rcases s with ⟨x, hx⟩ | ⟨x, hx⟩
  · by_cases hxj : M.On x j
    · have e : col c = M.miss x + 1 := by rw [hc, hx]; decide
      have hp : h.pieces (forget (Sum.inl (β := {y // M.miss y = 0}) ⟨x, hx⟩)) =
          if left = decide (M.sign x = 1) then [old x, mate x] else [mate x, old x] := by
        rcases left <;> by_cases hl : M.sign x = 1 <;> simp [forget, pieces, hxj, e, hl]
      have hq : h.pairsSnd ⟨x, hx⟩ = if left = decide (M.sign x = 1) then
          [h.oldSub 2 ⟨x, hx⟩, h.mateSub 2 ⟨x, hx⟩]
            else [h.mateSub 2 ⟨x, hx⟩, h.oldSub 2 ⟨x, hx⟩] := by
        simp [pairsSnd, hxj]
      rw [hp, Sum.elim_inl, hq]
      by_cases hl : left = decide (M.sign x = 1)
      · rw [if_pos hl, if_pos hl]; simp [forget, mateSub, oldSub, hxj]
      · rw [if_neg hl, if_neg hl]; simp [forget, mateSub, oldSub, hxj]
    · simp [pieces, pairsSnd, forget, hxj, oldSub]
  · have hxj : ¬M.On x j := fun e => e.1 ((h.col_eq ▸ hc).trans hx.symm)
    simp [pieces, forget, hxj, oldSub]

/-- The word of a curve of the third colour. -/
theorem word_trd (h : M.IsSlide N c j left old mate) (hc : col c = 0) {i : I} (hi : col i = 2) :
    N.curveWord 0 1 i = (M.curveWord 0 1 i).flatMap
      (Sum.elim (fun x => [Sum.inl (h.oldSub 0 x)]) fun x => (h.pairsTrd x).map Sum.inr) := by
  refine List.map_injective_iff.2 (forget_injective (show (0 : Fin 3) ≠ 1 by decide)) ?_
  refine (map_forget_curveWord (show (0 : Fin 3) ≠ 1 by decide) (by rw [hi]; decide)
    (by rw [hi]; decide)).trans ?_
  rw [h.curveList_eq_flatMap (by rw [hi, hc]; decide),
    ← map_forget_curveWord (show (0 : Fin 3) ≠ 1 by decide) (i := i) (by rw [hi]; decide)
      (by rw [hi]; decide), List.flatMap_map, List.map_flatMap]
  refine List.flatMap_congr fun s _ => ?_
  rcases s with ⟨x, hx⟩ | ⟨x, hx⟩
  · have hxj : ¬M.On x j := fun e => e.1 ((h.col_eq ▸ hc).trans hx.symm)
    simp [pieces, forget, hxj, oldSub]
  · by_cases hxj : M.On x j
    · have e : ¬col c = M.miss x + 1 := by rw [hc, hx]; decide
      have hp : h.pieces (forget (Sum.inr (α := {y // M.miss y = 0}) ⟨x, hx⟩)) =
          if left = decide (M.sign x = 1) then [mate x, old x] else [old x, mate x] := by
        rcases left <;> by_cases hl : M.sign x = 1 <;> simp [forget, pieces, hxj, e, hl]
      have hq : h.pairsTrd ⟨x, hx⟩ = if left = decide (M.sign x = 1) then
          [h.mateSub 1 ⟨x, hx⟩, h.oldSub 1 ⟨x, hx⟩]
            else [h.oldSub 1 ⟨x, hx⟩, h.mateSub 1 ⟨x, hx⟩] := by
        simp [pairsTrd, hxj]
      rw [hp, Sum.elim_inr, hq]
      by_cases hl : left = decide (M.sign x = 1)
      · rw [if_pos hl, if_pos hl]; simp [forget, mateSub, oldSub, hxj]
      · rw [if_neg hl, if_neg hl]; simp [forget, mateSub, oldSub, hxj]
    · simp [pieces, pairsTrd, forget, hxj, oldSub]

variable [Finite I] {k A B C : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  [Ring B] [HopfAlgebra k B] [FiniteDimensional k B]
  [Ring C] [HopfAlgebra k C] [FiniteDimensional k C]
  (P : A →ₗ[k] B →ₗ[k] k) (Q : B →ₗ[k] C →ₗ[k] k) (R : C →ₗ[k] A →ₗ[k] k)
  (ΛA : A) (ΛB : B) (ΛC : C)

/-- A slide of a curve of the first colour keeps the value. -/
theorem value_eq_zero (hP : Hopf.IsDoubletPairing P) (hR : Hopf.IsDoubletPairing R)
    (hA : IsCotrace k ΛA) (h : M.IsSlide N c j left old mate) (hc : col c = 0) :
    N.value P Q R ΛA ΛB ΛC = M.value P Q R ΛA ΛB ΛC := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  let _ := Fintype.ofFinite I
  let e : ∀ d, Fin (Fintype.card {i // col i = d}) ≃ {i // col i = d} := fun d =>
    (Fintype.equivFin _).symm
  let e₀ : {x // M.miss x = 0} ≃ {y // N.miss y = 0} :=
    Equiv.ofBijective (h.oldSub 0) (hc ▸ h.bijective_oldSub)
  let L₁ : TripleCode (Fintype.card {i // col i = 0}) (Fintype.card {i // col i = 1})
      (Fintype.card {i // col i = 2}) {y // N.miss y = 2} {x // M.miss x = 0} {y // N.miss y = 1} :=
    ⟨(N.toCode e).curveA, fun i => ((N.toCode e).curveB i).map (Sum.map id e₀.symm),
      fun i => ((N.toCode e).curveC i).map (Sum.map e₀.symm id), fun y => N.sign y.1,
      fun x => M.sign x.1, fun y => N.sign y.1⟩
  have hL₁ : L₁.value P Q R ΛA ΛB ΛC = N.value P Q R ΛA ΛB ΛC := by
    rw [value_eq_toCode P Q R ΛA ΛB ΛC N e]
    refine TripleCode.value_equiv P Q R ΛA ΛB ΛC (N.toCode e) L₁ (Equiv.refl _) (Equiv.refl _)
      (Equiv.refl _) (Equiv.refl _) e₀.symm (Equiv.refl _) (fun i => ?_) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun y => ?_) fun _ => rfl
    · simp [L₁, Sum.map_id_id]
    · obtain ⟨x, rfl⟩ := e₀.surjective y
      change M.sign (e₀.symm (e₀ x)).1 = N.sign (old x.1)
      rw [Equiv.symm_apply_apply, h.sign_old]
  have hs₁ : L₁.IsSimple := by
    have map_once : ∀ {g : ℕ} {S T : Type} (f : S → T) (L : Fin g → List S), Bijective f →
        (List.ofFn L).flatten.Nodup ∧ (∀ x, x ∈ (List.ofFn L).flatten) →
          (List.ofFn fun i => (L i).map f).flatten.Nodup ∧
            ∀ x, x ∈ (List.ofFn fun i => (L i).map f).flatten := by
      intro g S T f L hf hL
      have e : (List.ofFn fun i => (L i).map f).flatten = (List.ofFn L).flatten.map f := by
        rw [List.map_flatten, List.map_ofFn]; rfl
      rw [e]
      exact ⟨hL.1.map hf.injective, fun x => List.mem_map.2
        ⟨_, hL.2 _, (hf.surjective x).choose_spec⟩⟩
    exact ⟨(N.isSimple_toCode e).curveA_once,
      map_once _ _ (bijective_id.sumMap e₀.symm.bijective) (N.isSimple_toCode e).curveB_once,
      map_once _ _ (e₀.symm.bijective.sumMap bijective_id) (N.isSimple_toCode e).curveC_once⟩
  rw [← hL₁, value_eq_toCode P Q R ΛA ΛB ΛC M e]
  let r := (e 0).symm ⟨c, hc⟩
  let j' := (e 0).symm ⟨j, h.col_eq ▸ hc⟩
  have hr : (e 0 r).1 = c := by simp [r]
  have hj' : (e 0 j').1 = j := by simp [j']
  have hrj : r ≠ j' := fun e' => h.ne (by rw [← hr, ← hj', e'])
  have hmem : ∀ s, s ∈ (M.toCode e).curveA j' ↔ M.On (forget s) j := fun s =>
    (mem_curveWord (show (2 : Fin 3) ≠ 1 by decide) (by rw [(e 0 j').2]; decide)
      (by rw [(e 0 j').2]; decide)).trans (by rw [hj'])
  obtain ⟨u, v, huv, hlist⟩ := h.exists_word_slid hc
  refine TripleCode.value_slide P Q R ΛA ΛB ΛC hP hR hA (M.toCode e) L₁
    (M.isSimple_toCode e) hs₁ hrj left (h.oldSub 2) (h.mateSub 2) (h.oldSub 1) (h.mateSub 1)
    (h.bijective_sub _ hmem) (u := u) (v := v) (by simp only [toCode, hr, huv])
    (by simp only [L₁, toCode, hr, hj', hlist]) (fun i hi => ?_)
    h.pairsSnd (fun x hx => if_pos ((hmem _).1 hx)) (fun x hx => if_neg fun e' => hx ((hmem _).2 e'))
    (fun i => ?_) h.pairsTrd (fun x hx => if_pos ((hmem _).1 hx))
    (fun x hx => if_neg fun e' => hx ((hmem _).2 e')) (fun i => ?_) rfl
    (fun x => h.sign_old x.1) (fun x hx => ?_) (fun x => h.sign_old x.1) (fun x hx => ?_)
  · have hci : col (e 0 i).1 = 0 := (e 0 i).2
    refine List.map_injective_iff.2 (forget_injective (show (2 : Fin 3) ≠ 1 by decide)) ?_
    refine (map_forget_curveWord (show (2 : Fin 3) ≠ 1 by decide) (by rw [hci]; decide)
      (by rw [hci]; decide)).trans ?_
    rw [h.curveList_other (hci.trans hc.symm)
        (fun e' => hi ((e 0).eq_symm_apply.2 (Subtype.ext e'))),
      ← map_forget_curveWord (show (2 : Fin 3) ≠ 1 by decide) (i := (e 0 i).1)
        (by rw [hci]; decide) (by rw [hci]; decide), List.map_map, List.map_map]
    exact List.map_congr_left fun s _ => (h.forget_map_oldSub s).symm
  · simp only [L₁, toCode, h.word_snd hc (e 1 i).2, List.map_flatMap]
    refine List.flatMap_congr fun s _ => ?_
    cases s with
    | inl x => simp [List.map_map, Function.comp_def]
    | inr x => simp [e₀]
  · simp only [L₁, toCode, h.word_trd hc (e 2 i).2, List.map_flatMap]
    refine List.flatMap_congr fun s _ => ?_
    cases s with
    | inl x => simp [e₀]
    | inr x => simp [List.map_map, Function.comp_def]
  · exact (congrArg N.sign (h.mateSub_val ((hmem _).1 hx))).trans (h.sign_mate x.1 ((hmem _).1 hx))
  · exact (congrArg N.sign (h.mateSub_val ((hmem _).1 hx))).trans (h.sign_mate x.1 ((hmem _).1 hx))

/-- A slide keeps the value. -/
theorem value_eq (h : M.IsSlide N c j left old mate) (ht : Hopf.IsTriplet P Q R)
    (hA : IsCotrace k ΛA) (hB : IsCotrace k ΛB) (hC : IsCotrace k ΛC) :
    N.value P Q R ΛA ΛB ΛC = M.value P Q R ΛA ΛB ΛC := by
  rcases (by decide : ∀ m : Fin 3, m = 0 ∨ m = 1 ∨ m = 2) (col c) with hc | hc | hc
  · exact h.value_eq_zero P Q R ΛA ΛB ΛC ht.isDoubletPairing_fst ht.isDoubletPairing_trd hA hc
  · rw [← value_shift P Q R ΛA ΛB ΛC N, ← value_shift P Q R ΛA ΛB ΛC M]
    exact h.shift.value_eq_zero Q R P ΛB ΛC ΛA ht.isDoubletPairing_snd ht.isDoubletPairing_fst hB
      (by simp [hc])
  · rw [← value_shift P Q R ΛA ΛB ΛC N, ← value_shift P Q R ΛA ΛB ΛC M,
      ← value_shift Q R P ΛB ΛC ΛA N.shift, ← value_shift Q R P ΛB ΛC ΛA M.shift]
    exact h.shift.shift.value_eq_zero R P Q ΛC ΛA ΛB ht.isDoubletPairing_trd
      ht.isDoubletPairing_snd hC (by simp [hc])

end IsSlide

end Marking

end HandleCalculus

end
