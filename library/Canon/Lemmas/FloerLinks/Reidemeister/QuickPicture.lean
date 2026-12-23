/-
The criterion for pictures on the lattice, computed with natural numbers.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.LatticePicture
import Canon.Lemmas.FloerLinks.Reidemeister.PointCodes
import Canon.Lemmas.Logic.Numerals
import Canon.Lemmas.Logic.QuickDecide

/-!
# Pictures checked with natural numbers

Most segments of a picture are parted by one of four linear forms.  The spans of these forms and
the codes of the ends are computed once for each segment, and only the others are compared by the
criterion itself.

* `FloerLinks.Lattice.isPicture_of_quickPicture`: the faster check suffices.
-/

open GlFoam.Witness Numerals QuickDecide

namespace FloerLinks.Lattice

/-- The least and the greatest value of a linear form at some points, as natural numbers. -/
def span (t z : ℤ × ℤ) (K : List (ℤ × ℤ)) : ℕ × ℕ :=
  let f := fun w : ℤ × ℤ => (t.1 * w.1 + t.2 * w.2 + 256).toNat
  (K.foldr (fun w m => min (f w) m) (f z), K.foldr (fun w m => max (f w) m) (f z))

/-- The spans of four linear forms. -/
abbrev Spans : Type := (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × ℕ × ℕ

/-- The spans of four linear forms at some points. -/
def spans (z : ℤ × ℤ) (K : List (ℤ × ℤ)) : Spans :=
  (span (1, 0) z K, span (0, 1) z K, span (1, 1) z K, span (1, -1) z K)

/-- One of the forms parts the points. -/
def isParted (V W : Spans) : Bool :=
  Nat.blt V.1.2 W.1.1 || (Nat.blt W.1.2 V.1.1 || (Nat.blt V.2.1.2 W.2.1.1 ||
    (Nat.blt W.2.1.2 V.2.1.1 || (Nat.blt V.2.2.1.2 W.2.2.1.1 || (Nat.blt W.2.2.1.2 V.2.2.1.1 ||
      (Nat.blt V.2.2.2.2 W.2.2.2.1 || Nat.blt W.2.2.2.2 V.2.2.2.1))))))

/-- Then it is one of those that the criterion tries. -/
theorem exists_form_of_isParted {z z' : ℤ × ℤ} {K K' : List (ℤ × ℤ)}
    (h : isParted (spans z K) (spans z' K') = true) :
    ∃ t ∈ forms, ∀ w ∈ z :: K, ∀ w' ∈ z' :: K',
      t.1 * w.1 + t.2 * w.2 < t.1 * w'.1 + t.2 * w'.2 := by
  have mem : ∀ (t z : ℤ × ℤ) (K : List (ℤ × ℤ)), ∀ w ∈ z :: K,
      (span t z K).1 ≤ (t.1 * w.1 + t.2 * w.2 + 256).toNat ∧
        (t.1 * w.1 + t.2 * w.2 + 256).toNat ≤ (span t z K).2 := by
    intro t z K
    induction K with
    | nil => simp [span]
    | cons v K ih =>
      simp only [List.forall_mem_cons] at ih ⊢
      simp only [span, List.foldr_cons] at ih ⊢
      exact ⟨⟨(min_le_right _ _).trans ih.1.1, ih.1.2.trans (le_max_right _ _)⟩,
        ⟨min_le_left _ _, le_max_left _ _⟩, fun w hw =>
          ⟨(min_le_right _ _).trans (ih.2 w hw).1, (ih.2 w hw).2.trans (le_max_right _ _)⟩⟩
  have lt : ∀ t ∈ forms, (span t z K).2 < (span t z' K').1 → ∃ t ∈ forms, ∀ w ∈ z :: K,
      ∀ w' ∈ z' :: K', t.1 * w.1 + t.2 * w.2 < t.1 * w'.1 + t.2 * w'.2 := fun t ht h =>
    ⟨t, ht, fun w hw w' hw' => by
      have h₁ := (mem t z K w hw).2
      have h₂ := (mem t z' K' w' hw').1
      omega⟩
  have gt : ∀ t ∈ forms, (span t z' K').2 < (span t z K).1 → ∃ t ∈ forms, ∀ w ∈ z :: K,
      ∀ w' ∈ z' :: K', t.1 * w.1 + t.2 * w.2 < t.1 * w'.1 + t.2 * w'.2 := fun t ht h =>
    ⟨-t, (by decide : ∀ t ∈ forms, -t ∈ forms) t ht, fun w hw w' hw' => by
      have h₁ := (mem t z K w hw).1
      have h₂ := (mem t z' K' w' hw').2
      simp only [Prod.fst_neg, Prod.snd_neg, neg_mul]
      omega⟩
  simp only [isParted, spans, Bool.or_eq_true, Nat.blt_eq] at h
  rcases h with h | h | h | h | h | h | h | h
  exacts [lt _ (by decide) h, gt _ (by decide) h, lt _ (by decide) h, gt _ (by decide) h,
    lt _ (by decide) h, gt _ (by decide) h, lt _ (by decide) h, gt _ (by decide) h]

/-- The greatest value of a form is one of its values. -/
theorem top_spec (t z : ℤ × ℤ) (K : List (ℤ × ℤ)) :
    (∀ w ∈ z :: K, t.1 * w.1 + t.2 * w.2 ≤ top t z K) ∧
      ∃ w ∈ z :: K, top t z K = t.1 * w.1 + t.2 * w.2 := by
  induction K with
  | nil => simp [top]
  | cons v K ih =>
    have e : top t z (v :: K) = max (t.1 * v.1 + t.2 * v.2) (top t z K) := rfl
    obtain ⟨h, w, hw, ew⟩ := ih
    simp only [List.forall_mem_cons] at h ⊢
    refine ⟨⟨h.1.trans (le_max_right _ _), le_max_left _ _,
      fun w hw => (h.2 w hw).trans (le_max_right _ _)⟩, ?_⟩
    rcases le_total (t.1 * v.1 + t.2 * v.2) (top t z K) with hle | hle
    · exact ⟨w, by simp at hw ⊢; tauto, by rw [e, max_eq_right hle, ew]⟩
    · exact ⟨v, by simp, by rw [e, max_eq_left hle]⟩

/-- Points that a form parts from the ends of a segment pass the criterion. -/
theorem parted_of_isParted {z P Q : ℤ × ℤ} {K : List (ℤ × ℤ)}
    (h : isParted (spans z K) (spans P [Q]) = true) : Parted z K P Q := by
  obtain ⟨t, ht, hlt⟩ := exists_form_of_isParted h
  obtain ⟨hle, w, hw, ew⟩ := top_spec t z K
  have hP := ew ▸ hlt w hw P (by simp)
  have hQ := ew ▸ hlt w hw Q (by simp)
  exact ⟨t, ht, hle, hP.le, hQ.le, .inl ⟨hP, fun e => absurd e hQ.ne⟩⟩

/-- A span handed on with numerals. -/
def spanThen {α : Type} (V : ℕ × ℕ) (k : ℕ × ℕ → α) : α :=
  match V with
  | (a, b) => numeralThen a fun a => numeralThen b fun b => k (a, b)

/-- Spans handed on with numerals. -/
def spansThen {α : Type} (V : Spans) (k : Spans → α) : α :=
  spanThen V.1 fun a => spanThen V.2.1 fun b => spanThen V.2.2.1 fun c => spanThen V.2.2.2 fun d =>
    k (a, b, c, d)

/-- Segments handed on with the codes of their ends and their spans. -/
def segmentsThen {α : Type} : List ((ℤ × ℤ) × ℤ × ℤ) →
    (List (ℕ × ℕ × Spans × (ℤ × ℤ) × ℤ × ℤ) → α) → α
  | [], k => k []
  | s :: S, k => numeralThen (pointCode s.1) fun a => numeralThen (pointCode s.2) fun b =>
      spansThen (spans s.1 [s.2]) fun V => segmentsThen S fun R => k ((a, b, V, s) :: R)

/-- Squares handed on with the codes of their lower corners and their spans. -/
def squaresThen {α : Type} : List (ℤ × ℤ) → (List (ℕ × ℕ × Spans × ℤ × ℤ) → α) → α
  | [], k => k []
  | o :: B, k => numeralThen (pointCode o) fun a => numeralThen (pointCode (o.1 + 4, o.2)) fun b =>
      spansThen (spans o (square o)) fun V => squaresThen B fun Q => k ((a, b, V, o) :: Q)

theorem spansThen_eq {α : Type} (V : Spans) (k : Spans → α) : spansThen V k = k V := by
  simp only [spansThen, spanThen, numeralThen_eq]

theorem segmentsThen_eq {α : Type} : ∀ (S : List ((ℤ × ℤ) × ℤ × ℤ))
    (k : List (ℕ × ℕ × Spans × (ℤ × ℤ) × ℤ × ℤ) → α), segmentsThen S k =
      k (S.map fun s => (pointCode s.1, pointCode s.2, spans s.1 [s.2], s))
  | [], _ => rfl
  | s :: S, k => by
    simp only [segmentsThen, numeralThen_eq, spansThen_eq, segmentsThen_eq S, List.map_cons]

theorem squaresThen_eq {α : Type} : ∀ (B : List (ℤ × ℤ))
    (k : List (ℕ × ℕ × Spans × ℤ × ℤ) → α), squaresThen B k =
      k (B.map fun o => (pointCode o, pointCode (o.1 + 4, o.2), spans o (square o), o))
  | [], _ => rfl
  | o :: B, k => by
    simp only [squaresThen, numeralThen_eq, spansThen_eq, squaresThen_eq B, List.map_cons]

/-- A check of all pairs on a list. -/
def allPairs {β : Type} (f : β → β → Bool) (L : List β) : Bool :=
  List.rec true (fun b L h => Bool.rec false h (allOf L (f b))) L

theorem allPairs_iff {β : Type} {f : β → β → Bool} :
    ∀ {L : List β}, allPairs f L = true ↔ L.Pairwise fun b c => f b c = true
  | [] => by simp [allPairs]
  | b :: L => by
    have : allPairs f (b :: L) = (allOf L (f b) && allPairs f L) := by
      cases h : allOf L (f b) <;> simp [allPairs, h]
    rw [this, Bool.and_eq_true, allOf_iff, allPairs_iff, List.pairwise_cons]

/-- Two segments that do not cross meet as they may. -/
def Meets (s s' : (ℤ × ℤ) × ℤ × ℤ) : Prop :=
  Apart s.1 s.2 s'.1 s'.2 ∨ Parted s.1 [s.2] s'.1 s'.2 ∨ Parted s'.1 [s'.2] s.1 s.2

instance (s s' : (ℤ × ℤ) × ℤ × ℤ) : Decidable (Meets s s') := by unfold Meets; infer_instance

/-- The criterion, computed with the codes and spans, the squares being apart. -/
def quickPicture (B : List (ℤ × ℤ)) (L : List ((ℤ × ℤ) × ℤ × ℤ)) : Bool :=
  segmentsThen (segments B L) fun R => squaresThen B fun Q =>
    allOf R (fun r => !Nat.beq r.1 r.2.1 && (!allOf R (fun r' => !Nat.beq r'.1 r.2.1) &&
      !allOf R fun r' => !Nat.beq r'.2.1 r.1)) &&
    (allPairs (fun r r' => !Nat.beq r.1 r'.1 && (!Nat.beq r.2.1 r'.2.1 &&
      (isParted r.2.2.1 r'.2.2.1 || (!allOf Q (fun q => !(Nat.beq q.1 r.1 && Nat.beq q.2.1 r'.1)) ||
        decide (Meets r.2.2.2 r'.2.2.2))))) R &&
    (allPairs (fun q q' => isParted q.2.2.1 q'.2.2.1) Q &&
    allOf Q fun q => allOf R fun r => Nat.beq r.1 q.1 || (Nat.beq r.1 q.2.1 ||
      (isParted q.2.2.1 r.2.2.1 ||
        decide (Parted q.2.2.2 (square q.2.2.2) r.2.2.2.1 r.2.2.2.2)))))

/-- The diagonals come first, two for each square. -/
theorem seg_strandIndex (B : List (ℤ × ℤ)) (L : List ((ℤ × ℤ) × ℤ × ℤ))
    (x : Fin B.length × Bool) : seg B L (strandIndex B L x) =
      bif x.2 then (B.get x.1, ((B.get x.1).1 + 4, (B.get x.1).2 + 4))
      else (((B.get x.1).1 + 4, (B.get x.1).2), ((B.get x.1).1, (B.get x.1).2 + 4)) := by
  have key : ∀ (B : List (ℤ × ℤ)) (c : ℕ) (hc : c < B.length) (b : Bool),
      (segments B L)[2 * c + (bif b then 0 else 1)]? =
        some (bif b then (B[c], (B[c].1 + 4, B[c].2 + 4))
          else ((B[c].1 + 4, B[c].2), (B[c].1, B[c].2 + 4))) := by
    intro B
    induction B with
    | nil => simp
    | cons o B ih =>
      rintro (_ | c) hc b
      · cases b <;> rfl
      · have := ih c (by simpa using hc) b
        cases b <;> simpa [segments, diagonals, Nat.mul_add] using this
  refine Option.some_injective _ ((List.getElem?_eq_getElem _).symm.trans (key B x.1 x.1.2 x.2))

/-- **The faster check suffices.** -/
theorem isPicture_of_quickPicture {B : List (ℤ × ℤ)} {L : List ((ℤ × ℤ) × ℤ × ℤ)}
    (h : quickPicture B L = true) : IsPicture B L := by
  simp only [quickPicture, segmentsThen_eq, squaresThen_eq, Bool.and_eq_true, allOf_iff,
    allPairs_iff, List.pairwise_map, List.forall_mem_map, Bool.or_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, Nat.beq_eq, pointCode_injective.eq_iff, decide_eq_true_eq,
    not_forall, not_not, exists_prop] at h
  obtain ⟨hends, hpairs, hsq, hquad⟩ := h
  have pair := fun (e e' : Fin (segments B L).length) (h : e < e') =>
    List.pairwise_iff_getElem.1 hpairs e e' e.2 e'.2 h
  have inj : ∀ e e', (seg B L e).1 = (seg B L e').1 → e = e' := fun e e' h => by
    rcases lt_trichotomy e e' with k | k | k
    exacts [absurd h (pair e e' k).1, k, absurd h.symm (pair e' e k).1]
  have mem : ∀ e, seg B L e ∈ segments B L := List.get_mem _
  refine ⟨inj, fun e e' h => ?_, fun e => ?_, fun e => ?_, fun e => (hends _ (mem e)).1,
    seg_strandIndex B L, fun e e' hlt => ?_, fun c e h₁ h₂ => ?_, fun c c' hne => ?_⟩
  · rcases lt_trichotomy e e' with k | k | k
    exacts [absurd h (pair e e' k).2.1, k, absurd h.symm (pair e' e k).2.1]
  · obtain ⟨s, hs, h⟩ := (hends _ (mem e)).2.1
    obtain ⟨e', rfl⟩ := List.get_of_mem hs
    exact ⟨e', h⟩
  · obtain ⟨s, hs, h⟩ := (hends _ (mem e)).2.2
    obtain ⟨e', rfl⟩ := List.get_of_mem hs
    exact ⟨e', h⟩
  · rcases (pair e e' hlt).2.2 with h | ⟨o, ho, h₁, h₂⟩ | h
    · exact .inr (.inr (.inl (parted_of_isParted h)))
    · obtain ⟨c, rfl⟩ := List.get_of_mem ho
      exact .inl ⟨c, inj _ _ (by rw [seg_strandIndex]; exact h₁.symm),
        inj _ _ (by rw [seg_strandIndex]; exact h₂.symm)⟩
    · exact .inr h
  · rcases hquad _ (List.get_mem B c) _ (mem e) with h | h | h | h
    · exact absurd (inj _ _ (by rw [seg_strandIndex]; exact h)) h₁
    · exact absurd (inj _ _ (by rw [seg_strandIndex]; exact h)) h₂
    · exact parted_of_isParted h
    · exact h
  · obtain ⟨t, ht, hlt⟩ : ∃ t ∈ forms, ∀ w ∈ B.get c :: square (B.get c),
        ∀ w' ∈ B.get c' :: square (B.get c'), t.1 * w.1 + t.2 * w.2 < t.1 * w'.1 + t.2 * w'.2 := by
      have sq := List.pairwise_iff_getElem.1 hsq
      rcases lt_or_gt_of_ne hne with k | k
      · exact exists_form_of_isParted (sq c c' c.2 c'.2 k)
      · obtain ⟨t, ht, hlt⟩ := exists_form_of_isParted (sq c' c c'.2 c.2 k)
        refine ⟨-t, (by decide : ∀ t ∈ forms, -t ∈ forms) t ht, fun w hw w' hw' => ?_⟩
        have := hlt w' hw' w hw
        simp only [Prod.fst_neg, Prod.snd_neg, neg_mul]
        omega
    obtain ⟨hle, w, hw, ew⟩ := top_spec t (B.get c) (square (B.get c))
    have above : ∀ z ∈ square (B.get c'), top t (B.get c) (square (B.get c)) <
        t.1 * z.1 + t.2 * z.2 := fun z hz => ew ▸ hlt w hw z (List.mem_cons_of_mem _ hz)
    exact ⟨t, ht, fun z hz => hle z (List.mem_cons_of_mem _ hz), fun z hz => (above z hz).le,
      fun z hz e => absurd e (above z hz).ne'⟩

end FloerLinks.Lattice
