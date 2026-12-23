import Canon.Lemmas.GaussDiagram.Goussarov.Renaming
import Mathlib.Algebra.Module.Basic
import Mathlib.Data.Finset.Max

/-!
# The extension of a finite type invariant to all long Gauss diagrams with chords

A finite type invariant is known on the long Gauss diagrams with chords that come from singular
long knots.  The descending algorithm extends it to all of them, so that the Vassiliev skein
relation holds at the first leftward arrow and the slide over a double point at the first
prohibited pair keeps the value.

## Main definitions

* `GaussWord.Theory`: what the algorithm needs to know about the invariant.
* `GaussWord.Theory.ext`: the extension.
-/

namespace GaussWord

/-- The values of an invariant of order at most `n` on the realizations of words, with the facts
about singular long knots that the descending algorithm uses.  A word may have many realizations;
that they all have one value is a consequence. -/
structure Theory (A : Type*) [AddCommGroup A] where
  /-- The order. -/
  n : ℕ
  /-- The diagrams of singular long knots. -/
  Realization : Type
  /-- The word of a diagram. -/
  word : Realization → List Pt
  /-- The value of the invariant on the singular knot of a diagram. -/
  value : Realization → A
  /-- The Vassiliev skein relation at a leftward arrow: the crossing can be changed, and it can
  be made a double point. -/
  exists_skein : ∀ r pre x post, word r = pre ++ x :: post → IsValid (word r) →
    x.kind = some true → x.name ∉ names pre →
    ∃ r' r'', word r' = flip x.name (word r) ∧ word r'' = toChord x.name (word r) ∧
      value r = value r' + (x.sign : ℤ) • value r''
  /-- In a diagram without leftward arrows the end at the first prohibited pair can be slid past
  the double point, and this keeps the value. -/
  exists_finger : ∀ r pre x y post b₁ b₂, IsValid (word r) → AllRight (word r) →
    FirstPair (word r) (pre, x, y, post) → b₁ ∉ names (word r) → b₂ ∉ names (word r) → b₁ ≠ b₂ →
    ∃ r', word r' = finger b₁ b₂ (pre, x, y, post) ∧ value r' = value r
  /-- Descending diagrams with the same chord diagram have one value. -/
  value_descending : ∀ r r', IsValid (word r) → IsValid (word r') → IsDescending (word r) →
    IsDescending (word r') → Renamed (skel (word r)) (skel (word r')) → value r = value r'
  /-- The invariant vanishes on more than `n` double points. -/
  value_eq_zero : ∀ r, IsValid (word r) → n < (chd (word r)).card → value r = 0

/-- The number of leftward arrows. -/
def lefts (w : List Pt) : ℕ :=
  ((arr w).filter fun a => (w.find? fun p => p.name = a).map Pt.kind = some (some true)).card

/-- A name that is not used. -/
def fresh (w : List Pt) : ℕ := (names w).sup id + 1

/-- The fresh names are not used. -/
theorem fresh_add_not_mem (w : List Pt) (k : ℕ) : fresh w + k ∉ names w := fun h => by
  have : fresh w + k ≤ (names w).sup id := Finset.le_sup (f := id) h
  simp only [fresh] at this
  omega

/-- The first point of a name, read off a splitting of the word. -/
theorem find?_name_of_split {pre post : List Pt} {x : Pt} (h : x.name ∉ names pre) :
    (pre ++ x :: post).find? (fun p => p.name = x.name) = some x := by
  have h' : pre.find? (fun p => p.name = x.name) = none :=
    List.find?_eq_none.2 fun p hp hd => h (mem_names.2 ⟨p, hp, of_decide_eq_true hd⟩)
  simp [List.find?_append, h']

/-- Turning the first leftward arrow round lowers the number of leftward arrows. -/
theorem lefts_flip_lt {w : List Pt} {x : Pt} (h : FirstLeft w x) :
    lefts (flip x.name w) < lefts w := by
  have hfind : w.find? (fun p => p.name = x.name) = some x := by
    obtain ⟨pre, post, rfl, -, hn, -⟩ := h
    exact find?_name_of_split hn
  obtain ⟨pre, post, rfl, hk, hn, -⟩ := h
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun a ha => ?_, fun e => ?_⟩)
  · rw [Finset.mem_filter, arr_flip] at ha
    refine Finset.mem_filter.2 ⟨ha.1, ?_⟩
    have h' := ha.2
    simp only [flip, List.find?_map, Function.comp_def, flipPt_name, Option.map_map] at h'
    by_cases hax : a = x.name
    · subst hax
      simp [hfind, hk]
    · revert h'
      cases hp : (pre ++ x :: post).find? fun p => p.name = a with
      | none => simp
      | some p =>
        have : p.name = a := by simpa using List.find?_some hp
        simp [flipPt_of_ne (this ▸ hax : p.name ≠ x.name)]
  · have hx : x.name ∈ (arr (pre ++ x :: post)).filter fun a =>
        ((pre ++ x :: post).find? fun p => p.name = a).map Pt.kind = some (some true) :=
      Finset.mem_filter.2 ⟨mem_arr.2 ⟨x, by simp, by simp [hk], rfl⟩, by simp [hfind, hk]⟩
    rw [← e, Finset.mem_filter] at hx
    have h' := hx.2
    simp only [flip, List.find?_map, Function.comp_def, flipPt_name, hfind] at h'
    simp [flipPt, hk] at h'

namespace Theory

variable {A : Type*} [AddCommGroup A] (θ : Theory A)

/-- The measure of the recursion. -/
def measure (w : List Pt) : ℕ × List (ℕ × ℕ) × ℕ :=
  (θ.n + 1 - (chd w).card, profile w, lefts w)

/-- The order on the measures. -/
def Smaller : ℕ × List (ℕ × ℕ) × ℕ → ℕ × List (ℕ × ℕ) × ℕ → Prop :=
  Prod.Lex (· < ·) (Prod.Lex ProfileLT (· < ·))

/-- The order of the recursion is well founded. -/
theorem smaller_wf : WellFounded Smaller :=
  WellFounded.prod_lex wellFounded_lt (WellFounded.prod_lex profileLT_wf wellFounded_lt)

/-- The value of a descending word: that of some realizable descending word with the same chord
diagram, and zero if there is none. -/
noncomputable def base (w : List Pt) : A :=
  open Classical in
  if h : ∃ r, IsValid (θ.word r) ∧ IsDescending (θ.word r) ∧
      Renamed (skel (θ.word r)) (skel w) then
    θ.value h.choose
  else 0

/-- One step of the algorithm. -/
noncomputable def extStep (w : List Pt)
    (rec : (z : List Pt) → Smaller (θ.measure z) (θ.measure w) → A) : A :=
  open Classical in
  let rec' : List Pt → A := fun z =>
    if h : Smaller (θ.measure z) (θ.measure w) then rec z h else 0
  if θ.n < (chd w).card then 0
  else if h : ∃ x, FirstLeft w x then
    rec' (flip h.choose.name w) + (h.choose.sign : ℤ) • rec' (toChord h.choose.name w)
  else if h : ∃ q, FirstPair w q then
    rec' (finger (fresh w) (fresh w + 1) h.choose)
  else θ.base w

/-- The extension of the invariant to all long Gauss diagrams with chords. -/
noncomputable def ext : List Pt → A :=
  WellFounded.fix (InvImage.wf θ.measure smaller_wf) θ.extStep

/-- The equation of the recursion. -/
theorem ext_eq_step (w : List Pt) : θ.ext w = θ.extStep w fun z _ => θ.ext z :=
  WellFounded.fix_eq _ _ w

/-- Above `n` chords the extension vanishes. -/
theorem ext_of_lt {w : List Pt} (h : θ.n < (chd w).card) : θ.ext w = 0 := by
  rw [ext_eq_step, extStep, if_pos h]

/-- Turning the first leftward arrow round decreases the measure. -/
theorem smaller_flip {w : List Pt} {x : Pt} (h : FirstLeft w x) :
    Smaller (θ.measure (flip x.name w)) (θ.measure w) := by
  refine Prod.lex_iff.2 (.inr ⟨by simp [measure, chd_flip], ?_⟩)
  exact Prod.lex_iff.2 (.inr ⟨profile_flip _ _, lefts_flip_lt h⟩)

/-- Making a chord adds one chord. -/
theorem card_chd_toChord {w : List Pt} (hw : IsValid w) {x : Pt} (h : FirstLeft w x) :
    (chd (toChord x.name w)).card = (chd w).card + 1 := by
  obtain ⟨pre, post, rfl, hk, -, -⟩ := h
  rw [chd_toChord (name_mem_names (by simp)), Finset.card_insert_of_notMem]
  exact fun hc => Finset.disjoint_left.1 hw.disjoint_arr_chd
    (mem_arr.2 ⟨x, by simp, by simp [hk], rfl⟩) hc

/-- Making a chord decreases the measure, up to the order. -/
theorem smaller_toChord {w : List Pt} (hw : IsValid w) (hn : (chd w).card ≤ θ.n) {x : Pt}
    (h : FirstLeft w x) : Smaller (θ.measure (toChord x.name w)) (θ.measure w) :=
  Prod.lex_iff.2 (.inl (by simp only [measure, card_chd_toChord hw h]; omega))

/-- The slide decreases the measure, also after deleting any of its three arrows. -/
theorem smaller_drop_finger {w pre post : List Pt} {x y : Pt} {b₁ b₂ : ℕ} {U : Finset ℕ}
    (hw : IsValid w) (hR : AllRight w) (hq : FirstPair w (pre, x, y, post))
    (h₁ : b₁ ∉ names w) (h₂ : b₂ ∉ names w) (hb : b₁ ≠ b₂) (hU : U ⊆ {x.name, b₁, b₂}) :
    Smaller (θ.measure (drop (finger b₁ b₂ (pre, x, y, post)) U)) (θ.measure w) := by
  obtain rfl : w = pre ++ x :: y :: post := hq.1
  have hchd : chd (drop (finger b₁ b₂ (pre, x, y, post)) U) = chd (pre ++ x :: y :: post) := by
    rw [chd_drop, chd_finger hq.2.1, Finset.sdiff_eq_self_iff_disjoint, Finset.disjoint_left]
    intro a ha haU
    have := hU haU
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    have hn : a ∈ names (pre ++ x :: y :: post) := by
      rw [names_eq_arr_union_chd]; exact Finset.mem_union_right _ ha
    rcases this with rfl | rfl | rfl
    · exact Finset.disjoint_left.1 hw.disjoint_arr_chd
        (mem_arr.2 ⟨x, by simp, hq.2.1, rfl⟩) ha
    · exact h₁ hn
    · exact h₂ hn
  exact Prod.lex_iff.2 (.inr ⟨by simp [measure, hchd],
    Prod.lex_iff.2 (.inl (profile_drop_finger hw hR hq h₁ h₂ hb hU))⟩)

/-- The skein relation at the first leftward arrow. -/
theorem ext_of_firstLeft {w : List Pt} (hw : IsValid w) (hn : (chd w).card ≤ θ.n) {x : Pt}
    (h : FirstLeft w x) :
    θ.ext w = θ.ext (flip x.name w) + (x.sign : ℤ) • θ.ext (toChord x.name w) := by
  have he : ∃ x, FirstLeft w x := ⟨x, h⟩
  rw [ext_eq_step, extStep, if_neg (not_lt.2 hn), dif_pos he, he.choose_spec.unique h]
  dsimp only
  rw [dif_pos (θ.smaller_flip h), dif_pos (θ.smaller_toChord hw hn h)]

/-- The first prohibited pair is slid away. -/
theorem ext_of_firstPair {w pre post : List Pt} {x y : Pt} (hw : IsValid w)
    (hn : (chd w).card ≤ θ.n) (hR : AllRight w) (hq : FirstPair w (pre, x, y, post)) :
    θ.ext w = θ.ext (finger (fresh w) (fresh w + 1) (pre, x, y, post)) := by
  have hno : ¬ ∃ x, FirstLeft w x := fun ⟨z, hz⟩ => hz.not_allRight hR
  have he : ∃ q, FirstPair w q := ⟨_, hq⟩
  have hs := θ.smaller_drop_finger hw hR hq (fresh_add_not_mem w 0) (fresh_add_not_mem w 1)
    (by omega) (Finset.empty_subset _)
  rw [drop_empty] at hs
  rw [ext_eq_step, extStep, if_neg (not_lt.2 hn), dif_neg hno, dif_pos he,
    he.choose_spec.unique hq]
  exact dif_pos hs

/-- A descending word has the value of the realizable descending words with its chord diagram. -/
theorem ext_of_descending {w : List Pt} (hn : (chd w).card ≤ θ.n) (h : IsDescending w) :
    θ.ext w = θ.base w := by
  rw [ext_eq_step, extStep, if_neg (not_lt.2 hn), dif_neg fun ⟨_, hz⟩ => hz.not_allRight h.1,
    dif_neg fun ⟨_, hq⟩ => h.2 hq.pair]

/-- The value of a descending word depends only on its chord diagram. -/
theorem base_congr {w w' : List Pt} (h : Renamed (skel w) (skel w')) :
    θ.base w = θ.base w' := by
  have key : ∀ P Q : θ.Realization → Prop, P = Q →
      (open Classical in if h : ∃ r, P r then θ.value h.choose else 0) =
        (open Classical in if h : ∃ r, Q r then θ.value h.choose else 0) := by
    rintro P Q rfl
    rfl
  exact key _ _ (funext fun r => propext ⟨fun ⟨a, b, d⟩ => ⟨a, b, d.trans h⟩,
    fun ⟨a, b, d⟩ => ⟨a, b, d.trans h.symm⟩⟩)

/-- Cases of the algorithm. -/
theorem cases_of_le {w : List Pt} :
    (∃ x, FirstLeft w x) ∨
      (AllRight w ∧ ∃ pre x y post, FirstPair w (pre, x, y, post)) ∨ IsDescending w := by
  by_cases hR : AllRight w
  · by_cases hP : Pair w
    · obtain ⟨⟨pre, x, y, post⟩, hq⟩ := exists_firstPair hP
      exact .inr (.inl ⟨hR, pre, x, y, post, hq⟩)
    · exact .inr (.inr ⟨hR, hP⟩)
  · exact .inl (exists_firstLeft hR)

/-- The extension depends only on the diagram, not on the names. -/
theorem ext_map_rename (w : List Pt) (hw : IsValid w) (σ : Equiv.Perm ℕ) :
    θ.ext (w.map (rename σ)) = θ.ext w := by
  induction w using (InvImage.wf θ.measure smaller_wf).induction generalizing σ with
  | h w ih =>
    have hcard : (chd (w.map (rename σ))).card = (chd w).card := by
      rw [chd_map_rename, Finset.card_image_of_injective _ σ.injective]
    by_cases hn : θ.n < (chd w).card
    · rw [θ.ext_of_lt hn, θ.ext_of_lt (hcard.symm ▸ hn)]
    push Not at hn
    have hw' := hw.map_rename σ
    rcases cases_of_le (w := w) with ⟨x, hx⟩ | ⟨hR, pre, x, y, post, hq⟩ | hd
    · rw [θ.ext_of_firstLeft hw hn hx,
        θ.ext_of_firstLeft hw' (hcard.trans_le hn) (hx.map_rename σ)]
      change θ.ext (flip (σ x.name) _) + (x.sign : ℤ) • θ.ext (toChord (σ x.name) _) = _
      rw [flip_map_rename, toChord_map_rename, ih _ (θ.smaller_flip hx) (hw.flip _) σ,
        ih _ (θ.smaller_toChord hw hn hx) (hw.toChord _) σ]
    · have hq' := hq.map_rename σ
      rw [θ.ext_of_firstPair hw hn hR hq,
        θ.ext_of_firstPair hw' (hcard.trans_le hn) (hR.map_rename σ) hq']
      have h₁ := fresh_add_not_mem w 0
      have h₂ := fresh_add_not_mem w 1
      have h₁' := fresh_add_not_mem (w.map (rename σ)) 0
      have h₂' := fresh_add_not_mem (w.map (rename σ)) 1
      rw [names_map_rename] at h₁' h₂'
      obtain ⟨τ, hτ⟩ := finger_renamed hq.1 σ h₁ h₂ (by omega) h₁' h₂' (by omega)
      simp only [Nat.add_zero] at hτ h₁ h₁'
      have hs := θ.smaller_drop_finger hw hR hq h₁ h₂ (by omega) (Finset.empty_subset _)
      rw [drop_empty] at hs
      rw [hτ]
      refine ih _ hs ?_ τ
      obtain rfl : w = pre ++ x :: y :: post := hq.1
      exact hw.finger hq.2.1 hq.2.2.1 h₁ h₂ (by omega)
    · have hd' : IsDescending (w.map (rename σ)) :=
        ⟨hd.1.map_rename σ, (pair_map_rename_iff w).not.2 hd.2⟩
      rw [θ.ext_of_descending hn hd, θ.ext_of_descending (hcard.trans_le hn) hd']
      refine θ.base_congr (Renamed.symm ⟨σ, ?_⟩)
      rw [skel_map_rename]

/-- The first prohibited pair can be slid away with any fresh names. -/
theorem ext_finger {w pre post : List Pt} {x y : Pt} {b₁ b₂ : ℕ} (hw : IsValid w)
    (hn : (chd w).card ≤ θ.n) (hR : AllRight w) (hq : FirstPair w (pre, x, y, post))
    (h₁ : b₁ ∉ names w) (h₂ : b₂ ∉ names w) (hb : b₁ ≠ b₂) :
    θ.ext w = θ.ext (finger b₁ b₂ (pre, x, y, post)) := by
  rw [θ.ext_of_firstPair hw hn hR hq]
  have hid : rename (Equiv.refl ℕ) = id := rfl
  obtain ⟨τ, hτ⟩ := finger_renamed hq.1 (Equiv.refl ℕ) (c₁ := fresh w) (c₂ := fresh w + 1)
    h₁ h₂ hb (by simpa using fresh_add_not_mem w 0) (by simpa using fresh_add_not_mem w 1)
    (by omega)
  simp only [hid, List.map_id, id] at hτ
  rw [hτ]
  refine θ.ext_map_rename _ ?_ τ
  obtain rfl : w = pre ++ x :: y :: post := hq.1
  exact hw.finger hq.2.1 hq.2.2.1 h₁ h₂ hb

/-- On the word of a realization the extension is the value of the invariant. -/
theorem ext_eq_value (r : θ.Realization) (hw : IsValid (θ.word r)) :
    θ.ext (θ.word r) = θ.value r := by
  obtain ⟨w, hwr⟩ : ∃ w, θ.word r = w := ⟨_, rfl⟩
  induction w using (InvImage.wf θ.measure smaller_wf).induction generalizing r with
  | h w ih =>
    subst hwr
    by_cases hn : θ.n < (chd (θ.word r)).card
    · rw [θ.ext_of_lt hn, θ.value_eq_zero r hw hn]
    push Not at hn
    rcases cases_of_le (w := θ.word r) with ⟨x, hx⟩ | ⟨hR, pre, x, y, post, hq⟩ | hd
    · obtain ⟨pre, post, e, hk, hxn, hp⟩ := id hx
      obtain ⟨r', r'', h', h'', hv⟩ := θ.exists_skein r pre x post e hw hk hxn
      rw [θ.ext_of_firstLeft hw hn hx, ← h', ← h'',
        ih _ (θ.smaller_flip hx) r' (h' ▸ hw.flip _) h',
        ih _ (θ.smaller_toChord hw hn hx) r'' (h'' ▸ hw.toChord _) h'', hv]
    · have h₁ := fresh_add_not_mem (θ.word r) 0
      have h₂ := fresh_add_not_mem (θ.word r) 1
      obtain ⟨r', h', hv⟩ := θ.exists_finger r pre x y post _ _ hw hR hq h₁ h₂ (by omega)
      have hs := θ.smaller_drop_finger hw hR hq h₁ h₂ (by omega) (Finset.empty_subset _)
      rw [drop_empty] at hs
      have hv' : IsValid (θ.word r') := by
        rw [h']
        have hw' := hw
        rw [hq.1] at hw' h₁ h₂
        exact hw'.finger hq.2.1 hq.2.2.1 (by simpa [hq.1] using h₁) (by simpa [hq.1] using h₂)
          (by omega)
      rw [θ.ext_finger hw hn hR hq h₁ h₂ (by omega), ← h', ih _ hs r' hv' h', hv]
    · rw [θ.ext_of_descending hn hd, base]
      have he : ∃ r', IsValid (θ.word r') ∧ IsDescending (θ.word r') ∧
          Renamed (skel (θ.word r')) (skel (θ.word r)) :=
        ⟨r, hw, hd, Equiv.refl ℕ, by simp [show rename (Equiv.refl ℕ) = id from rfl]⟩
      rw [dif_pos he]
      obtain ⟨a, c, d⟩ := he.choose_spec
      exact θ.value_descending _ _ a hw c hd d

end Theory

end GaussWord
