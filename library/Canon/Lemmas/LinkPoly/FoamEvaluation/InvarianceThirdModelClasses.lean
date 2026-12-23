/-
What the computation in the local model of two braid-like triangles says.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdModel
import Canon.Lemmas.LinkPoly.FoamEvaluation.LevelArcs

/-!
# The computation in the local model

The classes computed from a list of arcs are the classes of the relation it spans, so two chains
with the same data have arcs that lead out and pair the places in the planes alike.  The list of
colourings contains every conserved assignment of masks.

* `GlFoam.BraidModel.classes_iff`: the classes.
* `GlFoam.BraidModel.pairing_of_sameData`: what the same data say on arcs.
* `GlFoam.BraidModel.mem_colourings`: the colourings are complete.
-/

namespace GlFoam.BraidModel

open SlabFoam

/-- Two places are in one class. -/
def InClass (cs : List ℕ) (x y : ℕ) : Prop :=
  ∃ c ∈ cs, c.testBit x ∧ c.testBit y

/-- The bits of a union of classes. -/
theorem testBit_foldl_or (l : List ℕ) (a x : ℕ) :
    (l.foldl (· ||| ·) a).testBit x ↔ a.testBit x ∨ ∃ c ∈ l, c.testBit x := by
  induction l generalizing a with
  | nil => simp
  | cons c l ih => simp [ih, Nat.testBit_or, or_assoc]

/-- The bit of a place. -/
theorem testBit_shiftLeft_one (a x : ℕ) : (1 <<< a).testBit x ↔ a = x := by
  simp [Nat.shiftLeft_eq, Nat.testBit_two_pow]

/-- A class meets an arc when it contains one of its ends. -/
theorem meets_iff (c a b : ℕ) :
    (c &&& (1 <<< a ||| 1 <<< b) != 0) = true ↔ c.testBit a ∨ c.testBit b := by
  rw [bne_iff_ne]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero h
    rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_or, Bool.or_eq_true,
      testBit_shiftLeft_one, testBit_shiftLeft_one] at hi
    rcases hi with ⟨hc, rfl | rfl⟩
    exacts [Or.inl hc, Or.inr hc]
  · intro h e
    rcases h with h | h
    · have := congrArg (fun n => Nat.testBit n a) e
      simp [h, Nat.testBit_and, Nat.testBit_or, Nat.shiftLeft_eq] at this
    · have := congrArg (fun n => Nat.testBit n b) e
      simp [h, Nat.testBit_and, Nat.testBit_or, Nat.shiftLeft_eq] at this

/-- **Joining.**  The class of a joined pair is the union of those of the classes that meet it. -/
theorem inClass_join (cs : List ℕ) (e : ℕ × ℕ) (x y : ℕ) :
    InClass (join cs e) x y ↔
      ((x = e.1 ∨ x = e.2 ∨ ∃ c ∈ cs, (c.testBit e.1 ∨ c.testBit e.2) ∧ c.testBit x) ∧
        (y = e.1 ∨ y = e.2 ∨ ∃ c ∈ cs, (c.testBit e.1 ∨ c.testBit e.2) ∧ c.testBit y)) ∨
      ∃ c ∈ cs, ¬(c.testBit e.1 ∨ c.testBit e.2) ∧ c.testBit x ∧ c.testBit y := by
  simp only [InClass, join, List.partition_eq_filter_filter, List.mem_cons, exists_eq_or_imp,
    testBit_foldl_or, Nat.testBit_or, Bool.or_eq_true, testBit_shiftLeft_one, List.mem_filter,
    meets_iff, Function.comp_apply, Bool.not_eq_true', ← Bool.not_eq_true, or_assoc, and_assoc,
    eq_comm (a := e.1), eq_comm (a := e.2)]

/-- The classes of some arcs say what the arcs join. -/
theorem classes_iff (E : List (ℕ × ℕ)) :
    (∀ x y, InClass (classes E) x y → Relation.EqvGen (fun a b => (a, b) ∈ E) x y) ∧
      (∀ x y z, InClass (classes E) x y → InClass (classes E) y z → InClass (classes E) x z) ∧
      ∀ x y, (x, y) ∈ E → InClass (classes E) x y := by
  induction E using List.reverseRecOn with
  | nil => simp [classes, InClass]
  | append_singleton E e ih =>
    obtain ⟨sound, htrans, hcover⟩ := ih
    rw [classes, List.foldl_append, List.foldl_cons, List.foldl_nil, ← classes]
    set cs := classes E
    let T : ℕ → Prop := fun x =>
      x = e.1 ∨ x = e.2 ∨ ∃ c ∈ cs, (c.testBit e.1 ∨ c.testBit e.2) ∧ c.testBit x
    have hmono : ∀ {x y}, Relation.EqvGen (fun a b => (a, b) ∈ E) x y →
        Relation.EqvGen (fun a b => (a, b) ∈ E ++ [e]) x y := fun h =>
      Relation.EqvGen.mono (fun a b hab => List.mem_append_left [e] hab) _ _ h
    have hends : Relation.EqvGen (fun a b => (a, b) ∈ E ++ [e]) e.1 e.2 := .rel _ _ (by simp)
    have hT : ∀ x, T x → Relation.EqvGen (fun a b => (a, b) ∈ E ++ [e]) e.1 x := by
      rintro x (rfl | rfl | ⟨c, hc, h | h, hx⟩)
      · exact .refl _
      · exact hends
      · exact hmono (sound _ _ ⟨c, hc, h, hx⟩)
      · exact hends.trans _ _ _ (hmono (sound _ _ ⟨c, hc, h, hx⟩))
    have hclosed : ∀ {x y}, T x → InClass cs x y → T y := by
      rintro x y (rfl | rfl | ⟨c, hc, h, hx⟩) hxy
      · obtain ⟨d, hd, h₁, h₂⟩ := hxy
        exact Or.inr (Or.inr ⟨d, hd, Or.inl h₁, h₂⟩)
      · obtain ⟨d, hd, h₁, h₂⟩ := hxy
        exact Or.inr (Or.inr ⟨d, hd, Or.inr h₁, h₂⟩)
      · rcases h with h | h <;>
          obtain ⟨d, hd, h₁, h₂⟩ := htrans _ _ _ ⟨c, hc, h, hx⟩ hxy
        exacts [Or.inr (Or.inr ⟨d, hd, Or.inl h₁, h₂⟩), Or.inr (Or.inr ⟨d, hd, Or.inr h₁, h₂⟩)]
    have hiff : ∀ x y, InClass (join cs e) x y ↔ (T x ∧ T y) ∨ InClass cs x y := by
      intro x y
      rw [inClass_join]
      refine ⟨Or.imp_right fun ⟨c, hc, _, hx, hy⟩ => ⟨c, hc, hx, hy⟩, ?_⟩
      rintro (h | ⟨c, hc, hx, hy⟩)
      · exact Or.inl h
      · by_cases h : c.testBit e.1 ∨ c.testBit e.2
        · exact Or.inl ⟨Or.inr (Or.inr ⟨c, hc, h, hx⟩), Or.inr (Or.inr ⟨c, hc, h, hy⟩)⟩
        · exact Or.inr ⟨c, hc, h, hx, hy⟩
    refine ⟨fun x y h => ?_, fun x y z hxy hyz => ?_, fun x y h => ?_⟩
    · rcases (hiff x y).1 h with ⟨hx, hy⟩ | h
      · exact ((hT x hx).symm _ _).trans _ _ _ (hT y hy)
      · exact hmono (sound x y h)
    · rw [hiff] at hxy hyz ⊢
      have symm : ∀ {a b}, InClass cs a b → InClass cs b a :=
        fun ⟨c, hc, ha, hb⟩ => ⟨c, hc, hb, ha⟩
      rcases hxy with ⟨hx, hy⟩ | hxy <;> rcases hyz with ⟨hy', hz⟩ | hyz
      exacts [Or.inl ⟨hx, hz⟩, Or.inl ⟨hx, hclosed hy hyz⟩,
        Or.inl ⟨hclosed hy' (symm hxy), hz⟩, Or.inr (htrans _ _ _ hxy hyz)]
    · rw [hiff]
      rcases List.mem_append.1 h with h | h
      · exact Or.inr (hcover x y h)
      · obtain rfl : (x, y) = e := List.mem_singleton.1 h
        exact Or.inl ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩

/-- Joined places are equal or in one class. -/
theorem inClass_of_eqvGen {E : List (ℕ × ℕ)} {x y : ℕ}
    (h : Relation.EqvGen (fun a b => (a, b) ∈ E) x y) : x = y ∨ InClass (classes E) x y := by
  induction h with
  | rel x y h => exact Or.inr ((classes_iff E).2.2 x y h)
  | refl x => exact Or.inl rfl
  | symm x y _ ih => exact ih.imp Eq.symm fun ⟨c, hc, a, b⟩ => ⟨c, hc, b, a⟩
  | trans x y z _ _ ih ih' =>
    rcases ih with rfl | h
    · exact ih'
    · rcases ih' with rfl | h'
      exacts [Or.inr h, Or.inr ((classes_iff E).2.1 x y z h h')]

/-- The colourings at the levels of a coloured chain. -/
def coloursAtLevel (μ : List ℕ) (h : List (ℕ × List ℕ)) : ℕ → List ℕ
  | 0 => μ
  | l + 1 => (h.getD l (0, [])).2

/-- The membranes of a coloured chain. -/
def membraneAt (h : List (ℕ × List ℕ)) (l : ℕ) : ℕ :=
  (h.getD l (0, [])).1

/-- The walk of a step of a chain. -/
def walkAt (P : List Step) (l : ℕ) : List (ℕ × Bool) :=
  (P.map Step.walk).getD l []

/-- The parted nodes at the levels. -/
def partedNode (μ : List ℕ) (h : List (ℕ × List ℕ)) (a b l : ℕ) (v : Fin 16) : Prop :=
  partedAt (coloursAtLevel μ h l) v a b = true

/-- The parted edges of the walks. -/
def partedEdge (P : List Step) (μ : List ℕ) (h : List (ℕ × List ℕ)) (a b l : ℕ) (v w : Fin 16) :
    Prop :=
  ∃ x ∈ walkAt P l, parted [(coloursAtLevel μ h l).getD x.1 0,
      (coloursAtLevel μ h (l + 1)).getD x.1 0, membraneAt h l] a b = true ∧
    source x.1 = v ∧ target x.1 = w

/-- The place of a node on a level. -/
def place (v : Fin 16 × ℕ) : ℕ :=
  16 * v.2 + v.1

/-- The places are told apart. -/
theorem place_injective : Function.Injective place := by
  rintro ⟨v, k⟩ ⟨w, l⟩ h
  simp only [place] at h
  have := v.isLt
  have := w.isLt
  exact Prod.ext (Fin.ext (show v.val = w.val by omega)) (show k = l by omega)

/-- Where an edge inside the model starts and ends. -/
theorem ends_lt : ∀ k < 21, source k < 16 ∧ target k < 16 := by
  decide

/-- The listed arcs are the arcs on the levels. -/
theorem mem_arcs (a b : ℕ) : ∀ (P : List Step) (μ : List ℕ) (h : List (ℕ × List ℕ)) (n : ℕ)
    (z : ℕ × ℕ), (∀ s ∈ P, ∀ x ∈ s.walk, x.1 < 21) → h.length = P.length →
    (z ∈ arcs a b P μ h n ↔ ∃ v w, LevelArc (partedNode μ h a b) (partedEdge P μ h a b) P.length
      v w ∧ z = (16 * n + place v, 16 * n + place w)) := by
  intro P
  induction P with
  | nil =>
    intro μ h n z _ hl
    simp only [List.length_nil, List.length_eq_zero_iff] at hl
    subst hl
    refine iff_of_false List.not_mem_nil ?_
    simp only [List.length_nil]
    rintro ⟨v, w, h, -⟩
    cases h <;> omega
  | cons s P ih =>
    rintro μ (_ | ⟨⟨S, μ'⟩, h⟩) n z hw hl
    · simp at hl
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    have ih' := ih μ' h (n + 2) z (fun t ht => hw t (List.mem_cons_of_mem s ht)) hl
    have hA : ∀ l, partedNode μ' h a b l = partedNode μ ((S, μ') :: h) a b (l + 1) := by
      intro l
      cases l <;> rfl
    have hB : ∀ l, partedEdge P μ' h a b l = partedEdge (s :: P) μ ((S, μ') :: h) a b (l + 1) := by
      intro l
      cases l <;> rfl
    change z ∈ _ ++ _ ++ _ ++ arcs a b P μ' h (n + 2) ↔ _
    simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_range, ih']
    constructor
    · rintro (((⟨v, ⟨hv, hp⟩, rfl⟩ | ⟨v, ⟨hv, hp⟩, rfl⟩) | ⟨x, ⟨hx, hp⟩, rfl⟩) |
        ⟨v, w, hvw, rfl⟩)
      · exact ⟨(⟨v, hv⟩, 0), (⟨v, hv⟩, 1), .lower 0 (⟨v, hv⟩ : Fin 16) (Nat.succ_pos _) hp,
          by simp [place]; omega⟩
      · exact ⟨(⟨v, hv⟩, 1), (⟨v, hv⟩, 2), .upper 0 (⟨v, hv⟩ : Fin 16) (Nat.succ_pos _) hp,
          by simp [place]; omega⟩
      · obtain ⟨h₁, h₂⟩ := ends_lt x.1 (hw s List.mem_cons_self x hx)
        exact ⟨(⟨source x.1, h₁⟩, 1), (⟨target x.1, h₂⟩, 1),
          .side 0 (⟨source x.1, h₁⟩ : Fin 16) (⟨target x.1, h₂⟩ : Fin 16) (Nat.succ_pos _)
            ⟨x, hx, hp, rfl, rfl⟩,
          by simp [place]; omega⟩
      · cases hvw with
        | lower l p hl h' =>
          exact ⟨_, _, .lower (l + 1) p (by simp; omega) (hA l ▸ h'), by simp [place]; omega⟩
        | upper l p hl h' =>
          exact ⟨_, _, .upper (l + 1) p (by simp; omega) (hA (l + 1) ▸ h'),
            by simp [place]; omega⟩
        | side l p q hl h' =>
          exact ⟨_, _, .side (l + 1) p q (by simp; omega) (hB l ▸ h'), by simp [place]; omega⟩
    · rintro ⟨v, w, hvw, rfl⟩
      cases hvw with
      | lower l p hl h' =>
        cases l with
        | zero => exact Or.inl (Or.inl (Or.inl ⟨p.val, ⟨p.2, h'⟩, by simp [place]; omega⟩))
        | succ l => exact Or.inr ⟨_, _, .lower l p (by simp at hl; omega) ((hA l).symm ▸ h'),
            by simp [place]; omega⟩
      | upper l p hl h' =>
        cases l with
        | zero => exact Or.inl (Or.inl (Or.inr ⟨p.val, ⟨p.2, h'⟩, by simp [place]; omega⟩))
        | succ l => exact Or.inr ⟨_, _,
            .upper l p (by simp at hl; omega) ((hA (l + 1)).symm ▸ h'), by simp [place]; omega⟩
      | side l p q hl h' =>
        cases l with
        | zero =>
          obtain ⟨x, hx, hp, h₁, h₂⟩ := h'
          exact Or.inl (Or.inr ⟨x, ⟨hx, hp⟩, by simp [place, h₁, h₂]; omega⟩)
        | succ l => exact Or.inr ⟨_, _, .side l p q (by simp at hl; omega) ((hB l).symm ▸ h'),
            by simp [place]; omega⟩

variable {P P' : List Step} {μ : List ℕ} {h h' : List (ℕ × List ℕ)} {a b : ℕ}

/-- Joined places of the list are joined on the levels and conversely. -/
theorem eqvGen_arcs (hw : ∀ s ∈ P, ∀ x ∈ s.walk, x.1 < 21) (hl : h.length = P.length)
    (v w : Fin 16 × ℕ) :
    Relation.EqvGen (fun x y => (x, y) ∈ arcs a b P μ h 0) (place v) (place w) ↔
      Relation.EqvGen (LevelArc (partedNode μ h a b) (partedEdge P μ h a b) P.length) v w := by
  have e : (fun x y => (x, y) ∈ arcs a b P μ h 0) =
      Relation.Map (LevelArc (partedNode μ h a b) (partedEdge P μ h a b) P.length) place place := by
    funext x y
    refine propext ((mem_arcs a b P μ h 0 (x, y) hw hl).trans ?_)
    simp only [Relation.Map, Prod.mk.injEq, Nat.mul_zero, Nat.zero_add,
      eq_comm (a := x), eq_comm (a := y)]
  rw [e]
  refine ⟨fun hvw => ?_, eqvGen_image place⟩
  rcases eqvGen_map (s := Set.univ) (fun _ _ _ => ⟨trivial, trivial⟩) place_injective.injOn hvw
    with h | ⟨x, -, y, -, hx, hy, hxy⟩
  · rw [place_injective h]
    exact .refl _
  · rwa [place_injective hx, place_injective hy]

/-- A bit of the part of a class in the planes. -/
theorem testBit_outsidePart (L c : ℕ) (v : Fin 16) (s : Bool) :
    (outsidePart L c).testBit (16 * (if s then 1 else 0) + v) =
      c.testBit (place (v, if s then 2 * L else 0)) := by
  have := v.isLt
  have hlow : (65535 : ℕ).testBit v = true := by
    rw [show (65535 : ℕ) = 2 ^ 16 - 1 from rfl, Nat.testBit_two_pow_sub_one]
    simp
  cases s
  · simp [outsidePart, place, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, hlow]
  · have hhigh : (65535 : ℕ).testBit (16 + v) = false := by
      rw [show (65535 : ℕ) = 2 ^ 16 - 1 from rfl, Nat.testBit_two_pow_sub_one]
      simp
    simp [outsidePart, place, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft,
      Nat.testBit_shiftRight, hhigh, show 16 * (2 * L) = 32 * L by omega]

/-- A nonzero part in the planes contains a place there. -/
theorem exists_place_of_outsidePart (L c : ℕ) (hc : outsidePart L c ≠ 0)
    (hbound : ∀ x, c.testBit x → x < 16 * (2 * L + 1)) :
    ∃ (v : Fin 16) (s : Bool), c.testBit (place (v, if s then 2 * L else 0)) := by
  obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hc
  rw [outsidePart, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_and, Bool.and_eq_true,
    Nat.testBit_shiftLeft, Bool.and_eq_true, Nat.testBit_shiftRight] at hi
  rcases hi with ⟨hci, hi⟩ | ⟨hi, hci⟩
  · rw [show (65535 : ℕ) = 2 ^ 16 - 1 from rfl, Nat.testBit_two_pow_sub_one] at hi
    refine ⟨⟨i, by simpa using hi⟩, false, ?_⟩
    simpa [place] using hci
  · have := hbound _ hci
    simp only [decide_eq_true_eq] at hi
    refine ⟨⟨i - 16, by omega⟩, true, ?_⟩
    simp only [place, if_true]
    rwa [show 16 * (2 * L) + (i - 16) = 32 * L + (i - 16) by omega]

/-- What a class of the arcs contains lies on the levels. -/
theorem bound_of_mem_classes (hw : ∀ s ∈ P, ∀ x ∈ s.walk, x.1 < 21) (hl : h.length = P.length)
    {c x : ℕ} (hc : c ∈ classes (arcs a b P μ h 0)) (hx : c.testBit x) :
    x < 16 * (2 * P.length + 1) := by
  suffices key : ∀ (E : List (ℕ × ℕ)) (B : ℕ), (∀ z ∈ E, z.1 < B ∧ z.2 < B) →
      ∀ c ∈ classes E, ∀ x, c.testBit x → x < B by
    refine key _ _ (fun z hz => ?_) c hc x hx
    obtain ⟨v, w, hvw, rfl⟩ := (mem_arcs a b P μ h 0 z hw hl).1 hz
    have := hvw.level_le
    have := v.1.isLt
    have := w.1.isLt
    simp [place]
    omega
  intro E B hE c hc x hx
  induction E using List.reverseRecOn generalizing c x with
  | nil => simp [classes] at hc
  | append_singleton E e ih =>
    rw [classes, List.foldl_append, List.foldl_cons, List.foldl_nil, ← classes] at hc
    have ihE := ih (fun z hz => hE z (List.mem_append_left _ hz))
    rcases (inClass_join (classes E) e x x).1 ⟨c, hc, hx, hx⟩ with
      ⟨rfl | rfl | ⟨d, hd, -, hdx⟩, -⟩ | ⟨d, hd, -, hdx, -⟩
    exacts [(hE e (by simp)).1, (hE e (by simp)).2, ihE d hd x hdx, ihE d hd x hdx]

/-- The two data agree on a pair of pigments. -/
theorem sameData_pair (hsame : sameData P P' μ h h' = true) (ha : a < 4) (hb : b < 4) :
    euler (separates a b) P μ h = euler (separates a b) P' μ h' ∧
      (∀ c ∈ classes (arcs a b P μ h 0), outsidePart P.length c ≠ 0 ∧
        ∃ c' ∈ classes (arcs a b P' μ h' 0), outsidePart P'.length c' = outsidePart P.length c) ∧
      ∀ c' ∈ classes (arcs a b P' μ h' 0), outsidePart P'.length c' ≠ 0 ∧
        ∃ c ∈ classes (arcs a b P μ h 0), outsidePart P.length c = outsidePart P'.length c' := by
  simp only [sameData, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    List.mem_map, bne_iff_ne, List.contains_iff_mem, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂] at hsame
  obtain ⟨he, hC, hC'⟩ := (hsame a ha).2 b hb
  exact ⟨he, hC, hC'⟩

/-- The data agree on a pigment. -/
theorem sameData_mono (hsame : sameData P P' μ h h' = true) (ha : a < 4) :
    euler (hasBit · a) P μ h = euler (hasBit · a) P' μ h' := by
  simp only [sameData, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at hsame
  exact (hsame a ha).1

/-- With classes that reach the planes all paths lead out. -/
theorem leadsOut_of_classes {L : ℕ} (hw : ∀ s ∈ P, ∀ x ∈ s.walk, x.1 < 21)
    (hl : h.length = P.length) (hL : P.length = L + 1)
    (hout : ∀ c ∈ classes (arcs a b P μ h 0), outsidePart P.length c ≠ 0) :
    LeadsOut (partedNode μ h a b) (partedEdge P μ h a b) L := by
  intro x y hxy
  rw [← hL] at hxy
  have hm : (place x, place y) ∈ arcs a b P μ h 0 :=
    (mem_arcs a b P μ h 0 _ hw hl).2 ⟨x, y, hxy, by simp⟩
  obtain ⟨c, hc, hcx, -⟩ := (classes_iff _).2.2 _ _ hm
  obtain ⟨v, s, hv⟩ := exists_place_of_outsidePart _ _ (hout c hc)
    fun i hi => bound_of_mem_classes hw hl hc hi
  refine ⟨v, s, ?_⟩
  rw [← hL, endLevel, ← hL]
  exact (eqvGen_arcs hw hl _ _).1 ((classes_iff _).1 _ _ ⟨c, hc, hcx, hv⟩)

/-- Joined places of the planes are joined in a chain with the same parts of classes there. -/
theorem eqvGen_of_classes {L L' : ℕ} (hw : ∀ s ∈ P, ∀ x ∈ s.walk, x.1 < 21)
    (hl : h.length = P.length) (hL : P.length = L + 1)
    (hw' : ∀ s ∈ P', ∀ x ∈ s.walk, x.1 < 21) (hl' : h'.length = P'.length)
    (hL' : P'.length = L' + 1)
    (hC : ∀ c ∈ classes (arcs a b P μ h 0),
      ∃ c' ∈ classes (arcs a b P' μ h' 0), outsidePart P'.length c' = outsidePart P.length c)
    {v w : Fin 16} {s t : Bool}
    (hvw : Relation.EqvGen (LevelArc (partedNode μ h a b) (partedEdge P μ h a b) (L + 1))
      (v, endLevel L s) (w, endLevel L t)) :
    Relation.EqvGen (LevelArc (partedNode μ h' a b) (partedEdge P' μ h' a b) (L' + 1))
      (v, endLevel L' s) (w, endLevel L' t) := by
  rw [← hL] at hvw
  rw [← hL']
  rcases inClass_of_eqvGen ((eqvGen_arcs hw hl _ _).2 hvw) with e | ⟨c, hc, hcv, hcw⟩
  · have e' := place_injective e
    simp only [Prod.mk.injEq] at e'
    obtain ⟨rfl, e'⟩ := e'
    obtain rfl : s = t := by cases s <;> cases t <;> simp [endLevel] at e' ⊢
    exact .refl _
  · obtain ⟨c', hc', e⟩ := hC c hc
    refine (eqvGen_arcs hw' hl' _ _).1 ((classes_iff _).1 _ _ ⟨c', hc', ?_, ?_⟩)
    · have := testBit_outsidePart P.length c v s
      rw [← e, testBit_outsidePart] at this
      simp only [endLevel, ← hL, ← hL'] at hcv ⊢
      exact this.trans hcv
    · have := testBit_outsidePart P.length c w t
      rw [← e, testBit_outsidePart] at this
      simp only [endLevel, ← hL, ← hL'] at hcw ⊢
      exact this.trans hcw

/-- **The same data.**  The arcs lead out on both sides and pair the places in the planes alike. -/
theorem pairing_of_sameData {L L' : ℕ} (hw : ∀ s ∈ P, ∀ x ∈ s.walk, x.1 < 21)
    (hl : h.length = P.length) (hL : P.length = L + 1)
    (hw' : ∀ s ∈ P', ∀ x ∈ s.walk, x.1 < 21) (hl' : h'.length = P'.length)
    (hL' : P'.length = L' + 1) (hsame : sameData P P' μ h h' = true) (ha : a < 4) (hb : b < 4) :
    LeadsOut (partedNode μ h a b) (partedEdge P μ h a b) L ∧
      LeadsOut (partedNode μ h' a b) (partedEdge P' μ h' a b) L' ∧
      ∀ v w s t, Relation.EqvGen
          (LevelArc (partedNode μ h a b) (partedEdge P μ h a b) (L + 1))
          (v, endLevel L s) (w, endLevel L t) ↔
        Relation.EqvGen (LevelArc (partedNode μ h' a b) (partedEdge P' μ h' a b) (L' + 1))
          (v, endLevel L' s) (w, endLevel L' t) := by
  obtain ⟨-, hC, hC'⟩ := sameData_pair hsame ha hb
  exact ⟨leadsOut_of_classes hw hl hL fun c hc => (hC c hc).1,
    leadsOut_of_classes hw' hl' hL' fun c hc => (hC' c hc).1,
    fun v w s t => ⟨eqvGen_of_classes hw hl hL hw' hl' hL' fun c hc => (hC c hc).2,
      eqvGen_of_classes hw' hl' hL' hw hl hL fun c hc => (hC' c hc).2⟩⟩

/-- The assignment cut down to some edges. -/
def cutDown (μ : List ℕ) (A : List ℕ) : List ℕ :=
  (List.range 27).map fun k => if k ∈ A then μ.getD k 0 else 0

/-- A node is checked when all its edges have come. -/
theorem order_spec : ∀ i < order.length, ∀ v ∈ (order.getD i (0, [])).2, ∀ k ∈ edgesAt v,
    k ∈ (order.map Prod.fst).take (i + 1) := by
  decide

/-- All edges come, within the table. -/
theorem order_edges : ∀ k < 27, k ∈ order.map Prod.fst := by
  decide

/-- **Completeness.**  Every assignment of allowed masks that is conserved at the nodes is
listed. -/
theorem mem_colourings {g μ : List ℕ} (hlen : μ.length = 27)
    (hmask : ∀ k < 27, μ.getD k 0 ∈ choices k (g.getD k 0))
    (hflow : ∀ v < 16, conserved μ v = true) : μ ∈ colourings g := by
  suffices key : ∀ i ≤ order.length,
      cutDown μ ((order.map Prod.fst).take i) ∈
        (order.take i).foldl (fun ps x => extendBy g x ps) [List.replicate 27 0] by
    have := key order.length le_rfl
    rw [List.take_length, List.take_of_length_le (by simp)] at this
    suffices e : cutDown μ (order.map Prod.fst) = μ by rwa [e] at this
    refine List.ext_getElem (by simp [cutDown, hlen]) fun k hk hk' => ?_
    simp only [cutDown, List.getElem_map, List.getElem_range, if_pos (order_edges k (hlen ▸ hk'))]
    exact List.getD_eq_getElem _ 0 hk'
  intro i
  induction i with
  | zero =>
    intro _
    simp only [List.take_zero, List.foldl_nil, List.mem_singleton]
    exact List.ext_getElem (by simp [cutDown]) fun k h₁ h₂ => by simp [cutDown]
  | succ i ih =>
    intro hi
    have hi' : i < order.length := hi
    rw [List.take_succ_eq_append_getElem hi', List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨k, vs, hx⟩ : ∃ k vs, order[i] = (k, vs) := ⟨_, _, rfl⟩
    have hk : k < 27 := by
      have : ∀ x ∈ order, x.1 < 27 := by decide
      simpa [hx] using this _ (List.getElem_mem hi')
    have htake : (order.map Prod.fst).take (i + 1) = (order.map Prod.fst).take i ++ [k] := by
      rw [List.take_succ_eq_append_getElem (by simpa using hi')]
      simp [hx]
    rw [hx]
    refine List.mem_flatMap.2 ⟨_, ih hi'.le, List.mem_filterMap.2 ⟨μ.getD k 0, hmask k hk, ?_⟩⟩
    have hset : (cutDown μ ((order.map Prod.fst).take i)).set k (μ.getD k 0) =
        cutDown μ ((order.map Prod.fst).take (i + 1)) := by
      refine List.ext_getElem (by simp [cutDown]) fun j h₁ h₂ => ?_
      simp only [htake, cutDown, List.getElem_set, List.getElem_map, List.getElem_range,
        List.mem_append, List.mem_singleton]
      by_cases hjk : k = j
      · subst hjk; simp
      · simp [hjk, Ne.symm hjk]
    rw [if_pos, hset]
    refine List.all_eq_true.2 fun v hv => ?_
    have hin : ∀ j ∈ edgesAt v, j ∈ (order.map Prod.fst).take (i + 1) :=
      order_spec i hi' v (by rw [List.getD_eq_getElem _ _ hi', hx]; exact hv)
    have hv16 : v < 16 := by
      have : ∀ x ∈ order, ∀ v ∈ x.2, v < 16 := by decide
      exact this _ (List.getElem_mem hi') v (by simpa [hx] using hv)
    rw [← hflow v hv16, hset]
    have hget : ∀ j ∈ edgesAt v,
        (cutDown μ ((order.map Prod.fst).take (i + 1))).getD j 0 = μ.getD j 0 := by
      intro j hj
      by_cases hj27 : j < 27
      · rw [List.getD_eq_getElem _ _ (by simpa [cutDown] using hj27)]
        simp [cutDown, hin j hj]
      · rw [List.getD_eq_default _ _ (by simp [cutDown]; exact not_lt.1 hj27),
          List.getD_eq_default _ _ (hlen.trans_le (not_lt.1 hj27))]
    refine congrArg (List.all (List.range 3)) (funext fun a => ?_)
    congr 2 <;> refine List.filter_congr fun j hj => ?_ <;> rw [hget j hj]

end GlFoam.BraidModel
