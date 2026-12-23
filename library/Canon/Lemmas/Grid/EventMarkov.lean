/-
Coloured lists of events with labelled Markov equivalent braids are joined by labelled grid
moves.
-/
import Canon.Lemmas.Grid.EventFar
import Canon.Lemmas.Grid.EventBraid
import Canon.Lemmas.Grid.EventFree
import Canon.Lemmas.Grid.EventConj
import Canon.Lemmas.Grid.EventStab
import Canon.Lemmas.Grid.EventLabelPerm
import Canon.Lemmas.Braid.LabelledMarkov
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Labelled Markov equivalent braids

If the braids of two valid coloured lists of real events, on their numbers of strands and with
the colours of their strands as labels, are labelled Markov equivalent, then the lists are
joined by labelled grid moves.  Two words of the same braid are related by insertions and
deletions of a crossing followed by its inverse and by the relations of Artin's presentation,
and none of these changes the colours of the strands; a conjugation is a sequence of rotations
of the word, each of which carries the colours along one crossing, and of such insertions; a
stabilisation adds one strand, of the colour of the strand next to it, and one crossing.
-/

namespace Grid

namespace Events

variable {l : ℕ} {χ : ℝ → Fin l}

/-- The positions of the letters of a word in the generators of the braid group on `s` strands
are smaller than `s - 1`. -/
private theorem forall_mem_map_val {s : ℕ} (L : List (Fin (s - 1) × Bool)) :
    ∀ l ∈ L.map (Prod.map Fin.val id), l.1 + 1 < s := by
  intro l hl
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hl
  have := x.1.isLt
  simp only [Prod.map_fst]
  omega

/-- A word of crossings at positions smaller than `s - 1` is recovered from the list of its
letters as generators of the braid group on `s` strands. -/
private theorem map_val_finWord {s : ℕ} {w : List (ℕ × Bool)} (hw : ∀ l ∈ w, l.1 + 1 < s) :
    (finWord s w).map (Prod.map Fin.val id) = w := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    have hl : l.1 < s - 1 := by
      have := hw l List.mem_cons_self
      omega
    have ih' := ih fun l' hl' => hw l' (List.mem_cons_of_mem _ hl')
    unfold finWord at ih' ⊢
    rw [List.filterMap_cons, dif_pos hl, List.map_cons, ih']
    rfl

/-- The transitivity of `Joined` through a word of generators of the braid of the first word,
the colours being the same: the crossings of the middle word return the colours to themselves
as soon as those of the first word do. -/
private theorem Joined.trans_map (hc : DenseColours χ) {d'' : ℕ × List (ℕ × Bool)}
    {X'' : List (Fin l)} {s : ℕ} {lab : Fin s → Fin l} {L M : List (Fin (s - 1) × Bool)}
    (hLM : Braid.BraidGroup.mk s (FreeGroup.mk L) = Braid.BraidGroup.mk s (FreeGroup.mk M))
    (h : Joined χ (s, L.map (Prod.map Fin.val id)) (List.ofFn lab)
      (s, M.map (Prod.map Fin.val id)) (List.ofFn lab))
    (h' : Joined χ (s, M.map (Prod.map Fin.val id)) (List.ofFn lab) d'' X'') :
    Joined χ (s, L.map (Prod.map Fin.val id)) (List.ofFn lab) d'' X'' := by
  refine Joined.of_forall fun _ hinv => ?_
  refine Joined.trans hc (forall_mem_map_val M) (List.length_ofFn) ?_ h h'
  rw [labelsAfter_ofFn_map_unitJump] at hinv ⊢
  rw [Braid.strandPerm_eq_toPerm_inv, ← hLM, ← Braid.strandPerm_eq_toPerm_inv]
  exact hinv

/-- Coloured lists of events whose braid words differ by the deletion of a generator followed
by its inverse, or of the inverse of a generator followed by the generator, and whose strands
have the same colours, are joined by labelled grid moves. -/
private theorem joined_of_red_step (hc : DenseColours χ) {s : ℕ} (lab : Fin s → Fin l)
    {L L' : List (Fin (s - 1) × Bool)} (h : FreeGroup.Red.Step L L') :
    Joined χ (s, L.map (Prod.map Fin.val id)) (List.ofFn lab)
      (s, L'.map (Prod.map Fin.val id)) (List.ofFn lab) := by
  cases h with
  | @not L₁ L₂ x b =>
    have hx := x.isLt
    have key := joined_free hc (s := s) (u := L₁.map (Prod.map Fin.val id))
      (v := L₂.map (Prod.map Fin.val id)) (i := x.val) b (by omega) (forall_mem_map_val L₁)
      (forall_mem_map_val L₂) (List.ofFn lab)
    simpa using key.symm

/-- Coloured lists of events whose braid words are related by free reduction, and whose strands
have the same colours, are joined by labelled grid moves. -/
private theorem joined_of_red (hc : DenseColours χ) {s : ℕ} (lab : Fin s → Fin l)
    {L L' : List (Fin (s - 1) × Bool)} (h : FreeGroup.Red L L') :
    Joined χ (s, L.map (Prod.map Fin.val id)) (List.ofFn lab)
      (s, L'.map (Prod.map Fin.val id)) (List.ofFn lab) := by
  induction h with
  | refl => exact Joined.refl hc _ _
  | tail hred hstep ih =>
    exact Joined.trans_map hc
      (congrArg _ (FreeGroup.Red.exact.2 ⟨_, hred, Relation.ReflTransGen.refl⟩)) ih
      (joined_of_red_step hc lab hstep)

/-- Coloured lists of events whose braid words are two words of one element of the free group,
and whose strands have the same colours, are joined by labelled grid moves. -/
private theorem joined_of_mk_eq (hc : DenseColours χ) {s : ℕ} (lab : Fin s → Fin l)
    {L L' : List (Fin (s - 1) × Bool)} (h : FreeGroup.mk L = FreeGroup.mk L') :
    Joined χ (s, L.map (Prod.map Fin.val id)) (List.ofFn lab)
      (s, L'.map (Prod.map Fin.val id)) (List.ofFn lab) := by
  obtain ⟨c, h₁, h₂⟩ := FreeGroup.Red.exact.1 h
  exact Joined.trans_map hc
    (congrArg _ (FreeGroup.Red.exact.2 ⟨_, h₁, Relation.ReflTransGen.refl⟩))
    (joined_of_red hc lab h₁) (joined_of_red hc lab h₂).symm

/-- If coloured lists of events with two given words of one braid are joined by labelled grid
moves, then so are lists with the reduced words of the same two elements of the free group, the
colours of the strands being the same throughout. -/
private theorem joined_toWord (hc : DenseColours χ) {s : ℕ} (lab : Fin s → Fin l)
    {a b : FreeGroup (Fin (s - 1))} {L L' : List (Fin (s - 1) × Bool)}
    (ha : FreeGroup.mk L = a) (hb : FreeGroup.mk L' = b)
    (hab : Braid.BraidGroup.mk s a = Braid.BraidGroup.mk s b)
    (h : Joined χ (s, L.map (Prod.map Fin.val id)) (List.ofFn lab)
      (s, L'.map (Prod.map Fin.val id)) (List.ofFn lab)) :
    Joined χ (s, a.toWord.map (Prod.map Fin.val id)) (List.ofFn lab)
      (s, b.toWord.map (Prod.map Fin.val id)) (List.ofFn lab) := by
  have h₁ : FreeGroup.mk a.toWord = FreeGroup.mk L := FreeGroup.mk_toWord.trans ha.symm
  refine Joined.trans_map hc (congrArg _ h₁) (joined_of_mk_eq hc lab h₁) ?_
  refine Joined.trans_map hc ?_ h (joined_of_mk_eq hc lab (hb.trans FreeGroup.mk_toWord.symm))
  rw [ha, hb, hab]

/-- The two sides of a commutation relation of Artin's presentation, between any two elements
of the free group, give coloured lists of events that are joined by labelled grid moves, the
colours of the strands being the same. -/
private theorem joined_toWord_far (hc : DenseColours χ) {s : ℕ} (lab : Fin s → Fin l)
    {i j : Fin (s - 1)} (hij : i.val + 2 ≤ j.val) (u v : FreeGroup (Fin (s - 1))) :
    Joined χ
      (s, (u * (FreeGroup.of i * FreeGroup.of j) * v).toWord.map (Prod.map Fin.val id))
      (List.ofFn lab)
      (s, (u * (FreeGroup.of j * FreeGroup.of i) * v).toWord.map (Prod.map Fin.val id))
      (List.ofFn lab) := by
  have e : ∀ a b : Fin (s - 1), FreeGroup.mk (u.toWord ++ (a, true) :: (b, true) :: v.toWord) =
      u * (FreeGroup.of a * FreeGroup.of b) * v := by
    intro a b
    conv_rhs => rw [← FreeGroup.mk_toWord (x := u), ← FreeGroup.mk_toWord (x := v)]
    simp [FreeGroup.of]
  have hj := j.isLt
  have key := joined_far hc (s := s) (u := u.toWord.map (Prod.map Fin.val id))
    (v := v.toWord.map (Prod.map Fin.val id)) (i := i.val) (j := j.val) true true hij
    (by omega) (forall_mem_map_val _) (forall_mem_map_val _) (List.ofFn lab)
  refine joined_toWord hc lab (e i j) (e j i) ?_ (by simpa using key)
  simp only [map_mul, Braid.BraidGroup.mk_of, Braid.BraidGroup.σ_comm hij]

/-- The two sides of a braid relation of Artin's presentation, between any two elements of the
free group, give coloured lists of events that are joined by labelled grid moves, the colours
of the strands being the same. -/
private theorem joined_toWord_braid (hc : DenseColours χ) {s : ℕ} (lab : Fin s → Fin l)
    {i j : Fin (s - 1)} (hij : i.val + 1 = j.val) (u v : FreeGroup (Fin (s - 1))) :
    Joined χ
      (s, (u * (FreeGroup.of i * FreeGroup.of j * FreeGroup.of i) * v).toWord.map
        (Prod.map Fin.val id))
      (List.ofFn lab)
      (s, (u * (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j) * v).toWord.map
        (Prod.map Fin.val id))
      (List.ofFn lab) := by
  have e : ∀ a b : Fin (s - 1),
      FreeGroup.mk (u.toWord ++ (a, true) :: (b, true) :: (a, true) :: v.toWord) =
        u * (FreeGroup.of a * FreeGroup.of b * FreeGroup.of a) * v := by
    intro a b
    conv_rhs => rw [← FreeGroup.mk_toWord (x := u), ← FreeGroup.mk_toWord (x := v)]
    simp [FreeGroup.of]
  have hj := j.isLt
  have key := joined_braid hc (s := s) (u := u.toWord.map (Prod.map Fin.val id))
    (v := v.toWord.map (Prod.map Fin.val id)) (i := i.val) (by omega) (forall_mem_map_val _)
    (forall_mem_map_val _) (List.ofFn lab)
  rw [hij] at key
  refine joined_toWord hc lab (e i j) (e j i) ?_ (by simpa using key)
  simp only [map_mul, Braid.BraidGroup.mk_of, Braid.BraidGroup.σ_braid hij]

/-- A word of the trivial braid may be deleted between any two elements of the free group:
the coloured lists of events with the two reduced words and the same colours of the strands are
joined by labelled grid moves.  The elements with this property form a normal subgroup, which
contains the relators of Artin's presentation. -/
private theorem joined_toWord_of_mk_eq_one (hc : DenseColours χ) {s : ℕ} (lab : Fin s → Fin l)
    {g : FreeGroup (Fin (s - 1))} (hg : Braid.BraidGroup.mk s g = 1)
    (u v : FreeGroup (Fin (s - 1))) :
    Joined χ (s, (u * g * v).toWord.map (Prod.map Fin.val id)) (List.ofFn lab)
      (s, (u * v).toWord.map (Prod.map Fin.val id)) (List.ofFn lab) := by
  have hmem : g ∈ Subgroup.closure (Group.conjugatesOfSet (Braid.artinRelators s)) :=
    (PresentedGroup.mk_eq_one_iff (rels := Braid.artinRelators s)).1 hg
  clear hg
  revert u v
  induction hmem using Subgroup.closure_induction with
  | mem x hx =>
    intro u v
    obtain ⟨r, hr, hconj⟩ := Group.mem_conjugatesOfSet_iff.1 hx
    obtain ⟨c, rfl⟩ := isConj_iff.1 hconj
    rcases hr with ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩
    · have key := joined_toWord_far hc lab hij (u * c)
        ((FreeGroup.of j * FreeGroup.of i)⁻¹ * c⁻¹ * v)
      have e₁ : u * c * (FreeGroup.of i * FreeGroup.of j) *
          ((FreeGroup.of j * FreeGroup.of i)⁻¹ * c⁻¹ * v) =
          u * (c * (FreeGroup.of i * FreeGroup.of j * (FreeGroup.of j * FreeGroup.of i)⁻¹) *
            c⁻¹) * v := by group
      have e₂ : u * c * (FreeGroup.of j * FreeGroup.of i) *
          ((FreeGroup.of j * FreeGroup.of i)⁻¹ * c⁻¹ * v) = u * v := by group
      rwa [e₁, e₂] at key
    · have key := joined_toWord_braid hc lab hij (u * c)
        ((FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹ * c⁻¹ * v)
      have e₁ : u * c * (FreeGroup.of i * FreeGroup.of j * FreeGroup.of i) *
          ((FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹ * c⁻¹ * v) =
          u * (c * (FreeGroup.of i * FreeGroup.of j * FreeGroup.of i *
            (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹) * c⁻¹) * v := by group
      have e₂ : u * c * (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j) *
          ((FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹ * c⁻¹ * v) = u * v := by group
      rwa [e₁, e₂] at key
  | one =>
    intro u v
    rw [mul_one]
    exact Joined.refl hc _ _
  | mul x y hx _ ihx ihy =>
    intro u v
    have h₁ := ihx u (y * v)
    have e₁ : u * x * (y * v) = u * (x * y) * v := by group
    have e₂ : u * (y * v) = u * y * v := by group
    rw [e₁, e₂] at h₁
    have hx1 : Braid.BraidGroup.mk s x = 1 :=
      (PresentedGroup.mk_eq_one_iff (rels := Braid.artinRelators s)).2 hx
    refine Joined.trans_map hc ?_ h₁ (ihy u v)
    rw [FreeGroup.mk_toWord, FreeGroup.mk_toWord]
    simp only [map_mul, hx1, one_mul]
  | inv x _ ih =>
    intro u v
    have h₁ := ih (u * x⁻¹) v
    have e₁ : u * x⁻¹ * x * v = u * v := by group
    rw [e₁] at h₁
    exact h₁.symm

/-- Coloured lists of events whose braid words are two words of one braid, and whose strands
have the same colours, are joined by labelled grid moves. -/
private theorem joined_of_braid_eq (hc : DenseColours χ) {s : ℕ} (lab : Fin s → Fin l)
    {L L' : List (Fin (s - 1) × Bool)}
    (h : Braid.BraidGroup.mk s (FreeGroup.mk L) = Braid.BraidGroup.mk s (FreeGroup.mk L')) :
    Joined χ (s, L.map (Prod.map Fin.val id)) (List.ofFn lab)
      (s, L'.map (Prod.map Fin.val id)) (List.ofFn lab) := by
  have hg : Braid.BraidGroup.mk s (FreeGroup.mk L * (FreeGroup.mk L')⁻¹) = 1 := by
    rw [map_mul, map_inv, h, mul_inv_cancel]
  have key := joined_toWord_of_mk_eq_one hc lab hg 1 (FreeGroup.mk L')
  have e₁ : (1 : FreeGroup (Fin (s - 1))) * (FreeGroup.mk L * (FreeGroup.mk L')⁻¹) *
      FreeGroup.mk L' = FreeGroup.mk L := by group
  rw [e₁, one_mul] at key
  have h₁ : FreeGroup.mk L = FreeGroup.mk (FreeGroup.mk L).toWord := FreeGroup.mk_toWord.symm
  refine Joined.trans_map hc (congrArg _ h₁) (joined_of_mk_eq hc lab h₁) ?_
  refine Joined.trans_map hc ?_ key (joined_of_mk_eq hc lab FreeGroup.mk_toWord)
  rw [FreeGroup.mk_toWord, FreeGroup.mk_toWord, h]

/-- Coloured lists of events whose braid words are the products of two words in the two orders
are joined by labelled grid moves, if the colours of the strands of the second list are those
of the first carried along the crossings of the first word: the letters of the first word are
moved to the end one by one. -/
private theorem joined_append_comm (hc : DenseColours χ) {s : ℕ}
    (L₁ L₂ : List (Fin (s - 1) × Bool)) (X : List (Fin l)) :
    Joined χ (s, (L₁ ++ L₂).map (Prod.map Fin.val id)) X
      (s, (L₂ ++ L₁).map (Prod.map Fin.val id))
      (labelsAfter X ((L₁.map (Prod.map Fin.val id)).map unitJump)) := by
  induction L₁ generalizing L₂ X with
  | nil =>
    rw [List.nil_append, List.append_nil]
    exact Joined.refl hc _ _
  | cons a L₁ ih =>
    refine Joined.of_forall fun hX hinv => ?_
    have ha := a.1.isLt
    have h₁ := joined_rotate hc (s := s) (l₀ := Prod.map Fin.val id a)
      (w := (L₁ ++ L₂).map (Prod.map Fin.val id)) (by simp only [Prod.map_fst]; omega)
      (forall_mem_map_val _) X
    have h₂ := ih (L₂ ++ [a]) (labelStep X (unitJump (Prod.map Fin.val id a)))
    have e₁ : (L₁ ++ (L₂ ++ [a])).map (Prod.map Fin.val id) =
        (L₁ ++ L₂).map (Prod.map Fin.val id) ++ [Prod.map Fin.val id a] := by simp
    have e₂ : ((L₂ ++ [a]) ++ L₁).map (Prod.map Fin.val id) =
        (L₂ ++ a :: L₁).map (Prod.map Fin.val id) := by simp
    rw [e₁, e₂] at h₂
    have hX' : (labelStep X (unitJump (Prod.map Fin.val id a))).length = s := by
      rw [length_labelStep, hX]
      rw [hX]
      rcases a with ⟨i, b⟩
      cases b <;> simp [unitJump] <;> omega
    refine Joined.trans hc (d' := (s, (L₁ ++ L₂).map (Prod.map Fin.val id) ++
      [Prod.map Fin.val id a])) ?_ hX' ?_ h₁ h₂
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact forall_mem_map_val _ x hx
      · rw [List.mem_singleton.1 hx]
        simp only [Prod.map_fst]
        omega
    · rw [List.map_append, List.map_singleton]
      exact labelsAfter_rotate hinv

/-- A coloured list of events with `n + 1` strands whose braid word is a crossing at the
position `n - 1` followed by a word on `n ≥ 1` strands is joined by labelled grid moves to any
coloured list with `n` strands and that word, if the colours of the strands of the first list
are those of the second followed by the colour of the highest strand once more; and the
crossings of the longer word return these colours to themselves if those of the word do. -/
private theorem joined_stab_cons (hc : DenseColours χ) {n : ℕ} (hn : 0 < n)
    (w : List (Fin (n - 1) × Bool)) (e : Bool) {X : List (Fin l)} (hX : X.length = n)
    (hinvX : labelsAfter X ((w.map (Prod.map Fin.val id)).map unitJump) = X) :
    labelsAfter (X ++ X.drop (n - 1)) (((((⟨n - 1, by omega⟩ : Fin (n + 1 - 1)), e) ::
        w.map fun x => ((⟨x.1.val, by omega⟩ : Fin (n + 1 - 1)), x.2)).map
          (Prod.map Fin.val id)).map unitJump) = X ++ X.drop (n - 1) ∧
    Joined χ
      (n + 1, ((((⟨n - 1, by omega⟩ : Fin (n + 1 - 1)), e) ::
        w.map fun x => ((⟨x.1.val, by omega⟩ : Fin (n + 1 - 1)), x.2))).map
          (Prod.map Fin.val id))
      (X ++ X.drop (n - 1)) (n, w.map (Prod.map Fin.val id)) X := by
  have hw := forall_mem_map_val w
  have e₁ : ((((⟨n - 1, by omega⟩ : Fin (n + 1 - 1)), e) ::
      w.map fun x => ((⟨x.1.val, by omega⟩ : Fin (n + 1 - 1)), x.2))).map
        (Prod.map Fin.val id) = (n - 1, e) :: w.map (Prod.map Fin.val id) := by
    rw [List.map_cons, List.map_map]
    rfl
  rw [e₁]
  have hstep := labelStep_unitJump_append_drop (L := X) e hn hX
  have hJ : ∀ j ∈ (w.map (Prod.map Fin.val id)).map unitJump,
      j.1 < X.length ∧ j.2.1 < X.length := by
    intro j hj
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hj
    have := hw x hx
    rw [hX]
    rcases x with ⟨i, b⟩
    cases b <;> simp [unitJump] <;> omega
  have hinv' : labelsAfter (X ++ X.drop (n - 1))
      (((n - 1, e) :: w.map (Prod.map Fin.val id)).map unitJump) = X ++ X.drop (n - 1) := by
    rw [List.map_cons, labelsAfter_cons, hstep, labelsAfter_append_of_lt hJ, hinvX]
  refine ⟨hinv', ?_⟩
  have h₁ := joined_stab hc (s := n) (w := w.map (Prod.map Fin.val id)) e hn hw X
  have h₂ := joined_rotate hc (s := n + 1) (l₀ := (n - 1, e))
    (w := w.map (Prod.map Fin.val id)) (by simp only; omega)
    (fun l hl => by have := hw l hl; omega) (X ++ X.drop (n - 1))
  rw [hstep] at h₂
  refine Joined.trans hc (d' := (n + 1, w.map (Prod.map Fin.val id) ++ [(n - 1, e)])) ?_ ?_ ?_
    h₂ h₁.symm
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · have := hw x hx
      omega
    · rw [List.mem_singleton.1 hx]
      simp only
      omega
  · rw [List.length_append, List.length_drop, hX]
    simp only
    omega
  · have h := labelsAfter_rotate hinv'
    rwa [hstep, ← List.map_singleton, ← List.map_append] at h

/-- Two valid coloured lists of real events whose braids, with the colours of the strands as
labels, are labelled Markov equivalent are joined by labelled grid moves.  The strands of a
list are numbered from the lowest to the highest on the left of its first column. -/
theorem moveEquiv_of_lMarkovEquiv (hc : DenseColours χ) {E E' : List (ℝ × ℝ)} (hE : Valid E)
    (hE' : Valid E') (hcol : Coloured χ E) (hcol' : Coloured χ E')
    (h : Braid.LMarkovEquiv
      (⟨strands E, Braid.BraidGroup.mk (strands E) (FreeGroup.mk (finWord (strands E) (word E))),
        fun a => χ ((init E).orderEmbOfFin rfl a)⟩ :
          (n : ℕ) × Braid.BraidGroup n × (Fin n → Fin l))
      ⟨strands E',
        Braid.BraidGroup.mk (strands E') (FreeGroup.mk (finWord (strands E') (word E'))),
        fun a => χ ((init E').orderEmbOfFin rfl a)⟩) :
    MoveEquiv χ E E' := by
  have hw := map_val_finWord fun x hx => hE.lt_of_mem_word hx
  have hw' := map_val_finWord fun x hx => hE'.lt_of_mem_word hx
  have hlab : ∀ k, χ ((init E).orderEmbOfFin rfl (Braid.strandPerm
      (finWord (strands E) (word E)) k)) = χ ((init E).orderEmbOfFin rfl k) := by
    refine (labelsAfter_ofFn_eq_self_iff (n := strands E)
      (fun a => χ ((init E).orderEmbOfFin rfl a)) (finWord (strands E) (word E))).1 ?_
    rw [hw]
    exact (labels_eq_ofFn χ (init E)) ▸ hE.labelsAfter_word hcol
  have key := Braid.rel_of_lMarkovEquiv
    (fun a b : (n : ℕ) × List (Fin (n - 1) × Bool) × (Fin n → Fin l) =>
      (labelsAfter (List.ofFn a.2.2) ((a.2.1.map (Prod.map Fin.val id)).map unitJump) =
          List.ofFn a.2.2 ↔
        labelsAfter (List.ofFn b.2.2) ((b.2.1.map (Prod.map Fin.val id)).map unitJump) =
          List.ofFn b.2.2) ∧
      Joined χ (a.1, a.2.1.map (Prod.map Fin.val id)) (List.ofFn a.2.2)
        (b.1, b.2.1.map (Prod.map Fin.val id)) (List.ofFn b.2.2))
    ⟨fun a => ⟨Iff.rfl, Joined.refl hc _ _⟩, fun hab => ⟨hab.1.symm, hab.2.symm⟩,
      fun hab hbc => ⟨hab.1.trans hbc.1, Joined.of_forall fun _ hinv =>
        Joined.trans hc (forall_mem_map_val _) (List.length_ofFn) (hab.1.1 hinv) hab.2 hbc.2⟩⟩
    ?_ ?_ ?_ _ _ _ _ hlab h
  · simp only at key
    rw [hw, hw'] at key
    exact key.2 E E' hE hE' hcol hcol' rfl rfl (labels_eq_ofFn χ _) rfl rfl (labels_eq_ofFn χ _)
  · -- two words of one braid
    intro n w w' lab _ hww'
    refine ⟨?_, joined_of_braid_eq hc lab hww'⟩
    rw [labelsAfter_ofFn_map_unitJump, labelsAfter_ofFn_map_unitJump,
      Braid.strandPerm_eq_toPerm_inv, Braid.strandPerm_eq_toPerm_inv, hww']
  · -- the two products of two words
    intro n w₁ w₂ lab lab' hinv hlab'
    have e : labelsAfter (List.ofFn lab) ((w₁.map (Prod.map Fin.val id)).map unitJump) =
        List.ofFn lab' := by
      rw [labelsAfter_ofFn_map_unitJump]
      congr 1
      funext k
      have := hlab' ((Braid.strandPerm w₁)⁻¹ k)
      rw [show Braid.strandPerm w₁ ((Braid.strandPerm w₁)⁻¹ k) = k from
        (Braid.strandPerm w₁).apply_symm_apply k] at this
      exact this.symm
    have hinv₁ := (labelsAfter_ofFn_eq_self_iff lab (w₁ ++ w₂)).2 hinv
    have key := joined_append_comm hc w₁ w₂ (List.ofFn lab)
    rw [e] at key
    refine ⟨iff_of_true hinv₁ ?_, key⟩
    have h12 : labelsAfter (labelsAfter (List.ofFn lab)
        ((w₁.map (Prod.map Fin.val id)).map unitJump))
        ((w₂.map (Prod.map Fin.val id)).map unitJump) = List.ofFn lab := by
      rw [← labelsAfter_append, ← List.map_append, ← List.map_append]
      exact hinv₁
    rw [← e, List.map_append, List.map_append, labelsAfter_append, h12]
  · -- a stabilisation
    intro n hn w b lab lab' hinv hold hnew
    have hlt : n - 1 < (List.ofFn lab).length := by rw [List.length_ofFn]; omega
    have e : List.ofFn lab' = List.ofFn lab ++ (List.ofFn lab).drop (n - 1) := by
      rw [List.ofFn_succ', List.concat_eq_append, List.drop_eq_getElem_cons hlt,
        List.drop_of_length_le (by rw [List.length_ofFn]; omega), List.getElem_ofFn, ← hnew]
      congr 2
      funext k
      exact hold k
    have hinv₁ := (labelsAfter_ofFn_eq_self_iff lab w).2 hinv
    have key := joined_stab_cons hc hn w b (List.length_ofFn (f := lab)) hinv₁
    rw [← e] at key
    exact ⟨iff_of_true key.1 hinv₁, key.2⟩

end Events

end Grid
