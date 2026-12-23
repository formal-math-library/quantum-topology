import Canon.Lemmas.WKnot.GaussDiagram
import Canon.Other.Proofs.FiniteType.WKnot.GaussDiagram

/-!
# Gauss diagrams on a long line: the two versions agree

The Gauss diagrams `Canon.FiniteType.WKnot.GaussDiagram` of the proofs name their arrows by
arbitrary natural numbers; the official `WKnot.LongGaussDiagram` numbers them by the order of
their tails. Reading the signed word of a diagram and numbering its arrows is onto, and two
diagrams have the same image exactly when a renaming of the arrows carries one to the other.

## Main definitions and results

* `Published2.Links.WKnot.toLong`: the official diagram of a diagram of the proofs.
* `Published2.Links.WKnot.toLong_eq_iff`: when two diagrams have the same image.
* `Published2.Links.WKnot.diagramEquiv`: diagrams up to the names of their arrows are the
  official diagrams.
-/

namespace Published2.Links.WKnot

open List
open Canon.FiniteType.WKnot (GaussDiagram ArrowEnd EndPoint rename)
open _root_.WKnot (LongGaussDiagram Valid)

/-! ### The signed word of a diagram -/

/-- The letter of an end point whose arrow carries the sign `s`. -/
def letter (s : ℕ → ℤˣ) (e : EndPoint ℕ) : (ℕ × ℤˣ) ⊕ (ℕ × ℤˣ) :=
  match e.2 with
  | .tail => .inl (e.1, s e.1)
  | .head => .inr (e.1, s e.1)

/-- The end point of a letter. -/
def endPoint (x : (ℕ × ℤˣ) ⊕ (ℕ × ℤˣ)) : EndPoint ℕ :=
  x.elim (fun a => (a.1, .tail)) fun a => (a.1, .head)

/-- The signed word that one reads along the line of a Gauss diagram. -/
def signedWord (D : GaussDiagram) : List ((ℕ × ℤˣ) ⊕ (ℕ × ℤˣ)) :=
  D.ends.map (letter D.sign)

theorem endPoint_letter (s : ℕ → ℤˣ) (e : EndPoint ℕ) : endPoint (letter s e) = e := by
  rcases e with ⟨a, _ | _⟩ <;> rfl

theorem letter_injective (s : ℕ → ℤˣ) : Function.Injective (letter s) :=
  Function.LeftInverse.injective (endPoint_letter s)

/-- The tails of the signed word are the tails of the diagram with their signs. -/
theorem tails_map_letter (s : ℕ → ℤˣ) (w : List (EndPoint ℕ)) :
    _root_.WKnot.tails (w.map (letter s)) =
      (Canon.FiniteType.WKnot.tails w).map fun a => (a, s a) := by
  induction w with
  | nil => rfl
  | cons e w ih => rcases e with ⟨a, _ | _⟩ <;> simp_all [letter, Canon.FiniteType.WKnot.tails]

theorem tails_signedWord (D : GaussDiagram) :
    _root_.WKnot.tails (signedWord D) =
      (Canon.FiniteType.WKnot.tails D.ends).map fun a => (a, D.sign a) :=
  tails_map_letter _ _

/-- The signed word of a diagram is valid: every arrow has one tail and one head. -/
theorem valid_signedWord (D : GaussDiagram) : Valid (signedWord D) := by
  have hnd : (signedWord D).Nodup := D.isArrowWord.nodup.map (letter_injective _)
  have ht : (_root_.WKnot.tails (signedWord D)).Nodup := by
    rw [tails_signedWord]
    exact D.isArrowWord.nodup_tails.map fun a b h => congrArg Prod.fst h
  refine ⟨ht, (perm_ext_iff_of_nodup (hnd.filterMap ?_) ht).2 ?_⟩
  · rintro (a | a) (b | b) c hc hc' <;> simp_all
  · rintro ⟨a, s⟩
    change _ ∈ _root_.WKnot.heads _ ↔ _
    rw [_root_.WKnot.mem_heads, _root_.WKnot.mem_tails, signedWord, mem_map, mem_map]
    constructor
    · rintro ⟨⟨b, _ | _⟩, hb, h⟩
      · simp [letter] at h
      · exact ⟨(b, .tail), (D.isArrowWord.tail_mem_iff b).2 hb, by simpa [letter] using h⟩
    · rintro ⟨⟨b, _ | _⟩, hb, h⟩
      · exact ⟨(b, .head), (D.isArrowWord.tail_mem_iff b).1 hb, by simpa [letter] using h⟩
      · simp [letter] at h

theorem mem_arrows {D : GaussDiagram} {a : ℕ} :
    a ∈ D.arrows ↔ a ∈ Canon.FiniteType.WKnot.tails D.ends := by
  simp [GaussDiagram.arrows]

theorem fst_mem_arrows {D : GaussDiagram} {e : EndPoint ℕ} (he : e ∈ D.ends) :
    e.1 ∈ D.arrows :=
  mem_arrows.2 (D.isArrowWord.mem_tails_fst he)

/-! ### The official diagram -/

/-- The official Gauss diagram of a Gauss diagram: its arrows are numbered by the order of their
tails. -/
def toLong (D : GaussDiagram) : LongGaussDiagram :=
  LongGaussDiagram.ofWord (signedWord D)

/-- The rank of a signed tail is the rank of the tail. -/
theorem idxOf_tails_signedWord (D : GaussDiagram) (a : ℕ) :
    (_root_.WKnot.tails (signedWord D)).idxOf (a, D.sign a) =
      (Canon.FiniteType.WKnot.tails D.ends).idxOf a := by
  rw [tails_signedWord]
  exact _root_.WKnot.idxOf_map_of_injOn (f := fun a => (a, D.sign a))
    fun b _ h => congrArg Prod.fst h

/-- The word of the official diagram. -/
theorem word_toLong (D : GaussDiagram) :
    (toLong D).word = D.ends.map fun e => Sum.map
      (fun a : ℕ × ℤˣ => ((Canon.FiniteType.WKnot.tails D.ends).idxOf a.1, a.2))
      (fun a : ℕ × ℤˣ => ((Canon.FiniteType.WKnot.tails D.ends).idxOf a.1, a.2))
      (letter D.sign e) := by
  rw [toLong, LongGaussDiagram.word_ofWord_eq_map (valid_signedWord D)]
  conv_lhs => enter [2]; rw [signedWord]
  rw [map_map]
  refine map_congr_left fun e _ => ?_
  rcases e with ⟨a, _ | _⟩ <;> simp [letter, idxOf_tails_signedWord]

/-- The end points of a valid signed word whose arrows have different names form an arrow word. -/
theorem isArrowWord_map_endPoint {w : List ((ℕ × ℤˣ) ⊕ (ℕ × ℤˣ))} (hv : Valid w)
    (hw : Set.InjOn Prod.fst (_root_.WKnot.arrows w)) :
    Canon.FiniteType.WKnot.IsArrowWord (w.map endPoint) := by
  refine ⟨hv.nodup.map_on ?_, fun a => ?_⟩
  · rintro (a | a) ha (b | b) hb h
    · exact congrArg _ (hw (Or.inl ha) (Or.inl hb) (congrArg (fun e => e.1) h))
    · simp [endPoint] at h
    · simp [endPoint] at h
    · exact congrArg _ (hw (Or.inr ha) (Or.inr hb) (congrArg (fun e => e.1) h))
  · rw [mem_map, mem_map]
    constructor
    · rintro ⟨b | b, hb, h⟩
      · exact ⟨.inr b, hv.inr_mem_iff.2 hb, by simpa [endPoint] using h⟩
      · simp [endPoint] at h
    · rintro ⟨b | b, hb, h⟩
      · simp [endPoint] at h
      · exact ⟨.inl b, hv.inr_mem_iff.1 hb, by simpa [endPoint] using h⟩

theorem injOn_fst_arrows (G : LongGaussDiagram) :
    Set.InjOn Prod.fst (_root_.WKnot.arrows G.word) := fun a ha b hb =>
  G.fst_injOn_tails_word a (G.valid_word.mem_arrows_iff.1 ha) b
    (G.valid_word.mem_arrows_iff.1 hb)

/-- The diagram of the proofs that an official diagram gives. -/
def ofLong (G : LongGaussDiagram) : GaussDiagram where
  ends := G.word.map endPoint
  sign i := (G.arrowAt i).2
  isArrowWord := isArrowWord_map_endPoint G.valid_word (injOn_fst_arrows G)

theorem letter_endPoint (G : LongGaussDiagram) {x : (ℕ × ℤˣ) ⊕ (ℕ × ℤˣ)} (hx : x ∈ G.word) :
    letter (ofLong G).sign (endPoint x) = x := by
  have h := G.arrowAt_fst (G.valid_word.mem_arrows_iff.1 (_root_.WKnot.arrowOf_mem_arrows hx))
  rcases x with a | a <;> exact congrArg _ h

theorem signedWord_ofLong (G : LongGaussDiagram) : signedWord (ofLong G) = G.word := by
  rw [signedWord, ofLong, map_map]
  conv_rhs => rw [← List.map_id G.word]
  exact map_congr_left fun x hx => letter_endPoint G hx

/-- Every official diagram is the diagram of a diagram of the proofs. -/
theorem toLong_ofLong (G : LongGaussDiagram) : toLong (ofLong G) = G := by
  rw [toLong, signedWord_ofLong, G.ofWord_word]

theorem toLong_surjective : Function.Surjective toLong :=
  fun G => ⟨ofLong G, toLong_ofLong G⟩

/-! ### Renaming the arrows -/

/-- A renaming of the arrows carries the first diagram to the second, with the signs. -/
def IsRenaming (D D' : GaussDiagram) : Prop :=
  ∃ f : ℕ → ℕ, Set.InjOn f ↑D.arrows ∧ D'.ends = rename f D.ends ∧
    ∀ a ∈ D.arrows, D'.sign (f a) = D.sign a

theorem arrows_of_ends_eq {D D' : GaussDiagram} {f : ℕ → ℕ} (h : D'.ends = rename f D.ends) :
    D'.arrows = D.arrows.image f := by
  ext a
  rw [mem_arrows, h, Canon.FiniteType.WKnot.tails_rename, mem_map, Finset.mem_image]
  simp only [mem_arrows]

theorem IsRenaming.symm {D D' : GaussDiagram} (h : IsRenaming D D') : IsRenaming D' D := by
  obtain ⟨f, hf, hends, hsign⟩ := h
  have hg := hf.leftInvOn_invFunOn
  have ha := arrows_of_ends_eq hends
  refine ⟨Function.invFunOn f ↑D.arrows, ?_, ?_, ?_⟩
  · rw [ha, Finset.coe_image]
    exact Function.invFunOn_injOn_image f _
  · rw [hends, rename, rename, map_map]
    conv_lhs => rw [← List.map_id D.ends]
    exact map_congr_left fun e he => Prod.ext (hg (fst_mem_arrows he)).symm rfl
  · intro b hb
    rw [ha, Finset.mem_image] at hb
    obtain ⟨a, haD, rfl⟩ := hb
    rw [hg haD, hsign a haD]

theorem IsRenaming.trans {D D' D'' : GaussDiagram} (h : IsRenaming D D')
    (h' : IsRenaming D' D'') : IsRenaming D D'' := by
  obtain ⟨f, hf, hends, hsign⟩ := h
  obtain ⟨g, hg, hends', hsign'⟩ := h'
  have ha := arrows_of_ends_eq hends
  have hmem : ∀ a ∈ D.arrows, f a ∈ D'.arrows := fun a h => by
    rw [ha]; exact Finset.mem_image_of_mem f h
  refine ⟨g ∘ f, hg.comp hf fun a h => hmem a h, ?_, fun a h => ?_⟩
  · rw [hends', hends, rename, rename, map_map]
    rfl
  · rw [Function.comp_apply, hsign' _ (hmem a h), hsign a h]

/-- Numbering the arrows by the order of their tails is a renaming. -/
theorem isRenaming_ofLong_toLong (D : GaussDiagram) : IsRenaming D (ofLong (toLong D)) := by
  refine ⟨fun a => (Canon.FiniteType.WKnot.tails D.ends).idxOf a, ?_, ?_, ?_⟩
  · intro a ha b _ h
    exact (idxOf_inj (mem_arrows.1 ha)).1 h
  · change (toLong D).word.map endPoint = _
    rw [word_toLong, map_map]
    refine map_congr_left fun e _ => ?_
    rcases e with ⟨a, _ | _⟩ <;> rfl
  · intro a ha
    have h : ((Canon.FiniteType.WKnot.tails D.ends).idxOf a, D.sign a) ∈
        _root_.WKnot.tails (toLong D).word := by
      rw [_root_.WKnot.mem_tails, word_toLong, mem_map]
      exact ⟨(a, .tail), Canon.FiniteType.WKnot.mem_tails.1 (mem_arrows.1 ha), rfl⟩
    exact congrArg Prod.snd ((toLong D).arrowAt_fst h)

/-- **Two diagrams of the proofs have the same official diagram exactly when a renaming of the
arrows carries one to the other.** -/
theorem toLong_eq_iff {D D' : GaussDiagram} : toLong D = toLong D' ↔ IsRenaming D D' := by
  constructor
  · intro h
    have h' := isRenaming_ofLong_toLong D'
    rw [← h] at h'
    exact (isRenaming_ofLong_toLong D).trans h'.symm
  · rintro ⟨f, hf, hends, hsign⟩
    have e : signedWord D' = (signedWord D).map
        (Sum.map (fun a : ℕ × ℤˣ => (f a.1, a.2)) fun a : ℕ × ℤˣ => (f a.1, a.2)) := by
      rw [signedWord, signedWord, hends, rename, map_map, map_map]
      refine map_congr_left fun e he => ?_
      have := hsign e.1 (fst_mem_arrows he)
      rcases e with ⟨a, _ | _⟩ <;> simpa [letter] using this
    rw [toLong, toLong, e]
    refine (LongGaussDiagram.ofWord_map (fun a : ℕ × ℤˣ => (f a.1, a.2)) (fun _ => rfl) _ ?_).symm
    intro a ha b hb h
    rw [(valid_signedWord D).mem_arrows_iff, tails_signedWord, mem_map] at ha hb
    obtain ⟨a, ha, rfl⟩ := ha
    obtain ⟨b, hb, rfl⟩ := hb
    obtain rfl := hf (mem_arrows.2 ha) (mem_arrows.2 hb) (congrArg Prod.fst h)
    rfl

/-- Diagrams that differ by a renaming of their arrows are equivalent. -/
def renamingSetoid : Setoid GaussDiagram where
  r := IsRenaming
  iseqv :=
    { refl := fun _ => toLong_eq_iff.1 rfl
      symm := IsRenaming.symm
      trans := IsRenaming.trans }

/-- **The Gauss diagrams of the proofs, up to the names of their arrows, are the official long
Gauss diagrams.** -/
def diagramEquiv : Quotient renamingSetoid ≃ LongGaussDiagram where
  toFun := Quotient.lift toLong fun _ _ h => toLong_eq_iff.2 h
  invFun G := Quotient.mk _ (ofLong G)
  left_inv := by
    rintro ⟨D⟩
    exact Quotient.sound (isRenaming_ofLong_toLong D).symm
  right_inv := toLong_ofLong

@[simp]
theorem diagramEquiv_mk (D : GaussDiagram) :
    diagramEquiv (Quotient.mk renamingSetoid D) = toLong D := rfl

end Published2.Links.WKnot
