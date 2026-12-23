/-
Chord diagrams on a line and on a circle, and the closure of the line, in the proofs and officially.
-/
import Canon.Bridge.Proofs.ChordDiagram.Circles
import Canon.Lemmas.SharedLemmasB.ChordCodes
import Canon.Other.Proofs.FiniteType.ChordClosure
import Canon.Topology.Knot.FiniteType.ChordDiagram.Long

/-!
# Closing a chord diagram on the line into the circle

In the proofs a chord diagram with `n` chords on the line is a word up to the names of its letters,
and `Canon.FiniteType.ChordDiagram.closeUp` reads that word on a circle.  Officially it is a
`LinearChordDiagram`, a matching of `2 n` numbers, and `LinearChordDiagram.closeUp` is the linear
map that closing the line gives on the chord diagrams modulo the four-term relations.  Here the
diagrams on the line, those on the circle and the spaces that they span are identified, and closing
the line is the same map.

## Main definitions and results

* `Published2.Links.LongChord.lineEquiv`, `Published2.Links.LongChord.circleEquiv`: the chord
  diagrams with `n` chords on the line and on the circle.
* `Published2.Links.LongChord.circleEquiv_closeUp`: closing a diagram up.
* `Published2.Links.LongChord.lineModuleEquiv`, `Published2.Links.LongChord.circleModuleEquiv`: the
  spaces of chord diagrams modulo the four-term relations.
* `Published2.Links.LongChord.closeUp_lineModuleEquiv`: the closure maps agree.
-/

noncomputable section

open SharedLemmasB.ChordCodes (Reads exists_reads ofCode ofCode_mk reads_namedWord isFourTerm_iff)
open Canon.FiniteType (Skeleton ChordWord)

namespace Published2.Links.LongChord

open _root_.ChordDiagram (OnCircles IsCode otherWords isCode_otherWords)

variable {n : ℕ}

/-- Whether a word reads a linear chord diagram does not depend on the names of its letters. -/
theorem reads_map_iff {α : Type*} {l : List α} {f : α → ℕ} (hf : Function.Injective f)
    {D : LinearChordDiagram} :
    Reads (fun _ => l.map f) D ↔ l.length = 2 * D.degree ∧
      ∀ i < 2 * D.degree, ∀ j < 2 * D.degree, (l[i]? = l[j]? ↔ j = i ∨ j = D.pair i) := by
  simp only [Reads, List.length_map, List.getElem?_map, (Option.map_injective hf).eq_iff]

/-- The word of a chord word on the line, with the names of the chords read as natural numbers. -/
def lineWords (v : ChordWord Skeleton.interval (Fin n)) : Fin 1 → List ℕ :=
  fun _ => (v.word (.inr 0)).map Fin.val

/-- The word on the line is the word of the closed chord word. -/
theorem otherWords_closeUp (v : ChordWord Skeleton.interval (Fin n)) :
    otherWords v.closeUp = lineWords v := rfl

/-- The word of a chord word on the line is a Gauss code. -/
theorem isCode_lineWords (v : ChordWord Skeleton.interval (Fin n)) : IsCode (lineWords v) :=
  isCode_otherWords v.closeUp

/-- The linear chord diagram that the word of a chord word on the line reads. -/
def ofWord (v : ChordWord Skeleton.interval (Fin n)) : LinearChordDiagram :=
  (exists_reads (isCode_lineWords v)).choose

/-- The word of a chord word on the line reads its linear chord diagram. -/
theorem reads_ofWord (v : ChordWord Skeleton.interval (Fin n)) : Reads (lineWords v) (ofWord v) :=
  (exists_reads (isCode_lineWords v)).choose_spec

/-- The linear chord diagram of a chord word has as many chords. -/
theorem degree_ofWord (v : ChordWord Skeleton.interval (Fin n)) : (ofWord v).degree = n := by
  have h := _root_.ChordDiagram.order_otherWords v.closeUp
  rw [OnCircles.order_mk, Fin.sum_univ_one, otherWords_closeUp, (reads_ofWord v).1] at h
  omega

/-- Two chord words on the line have one linear chord diagram exactly if they draw one diagram. -/
theorem ofWord_eq_iff {v v' : ChordWord Skeleton.interval (Fin n)} :
    ofWord v = ofWord v' ↔ v.Equivalent v' := by
  have h := (reads_map_iff Fin.val_injective).1 (reads_ofWord v)
  have h' := (reads_map_iff Fin.val_injective).1 (reads_ofWord v')
  constructor
  · intro hv
    rw [← hv] at h'
    have hmem : ∀ a, a ∈ v.word (.inr 0) := fun a =>
      List.count_pos_iff.1 (by have := v.count_eq_two a; simp at this; omega)
    have hlt : ∀ a, (v.word (.inr 0)).idxOf a < (v'.word (.inr 0)).length := fun a => by
      rw [h'.1, ← h.1]
      exact List.idxOf_lt_length_of_mem (hmem a)
    have key : ∀ i (hi : i < (v.word (.inr 0)).length) j (hj : j < (v.word (.inr 0)).length),
        ((v.word (.inr 0))[i] = (v.word (.inr 0))[j] ↔
          (v'.word (.inr 0))[i]'(by omega) = (v'.word (.inr 0))[j]'(by omega)) := by
      intro i hi j hj
      have h1 := h.2 i (by omega) j (by omega)
      have h2 := h'.2 i (by omega) j (by omega)
      rw [← h2] at h1
      simpa [hi, hj, show i < (v'.word (.inr 0)).length by omega,
        show j < (v'.word (.inr 0)).length by omega] using h1
    let g : Fin n → Fin n := fun a => (v'.word (.inr 0))[(v.word (.inr 0)).idxOf a]'(hlt a)
    have hg : Function.Injective g := fun a b hab => by
      have := (key _ (List.idxOf_lt_length_of_mem (hmem a)) _
        (List.idxOf_lt_length_of_mem (hmem b))).2 hab
      simpa using this
    refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.1 hg), ?_⟩
    rintro (c | c)
    · exact c.elim0
    · obtain rfl : c = 0 := Subsingleton.elim c 0
      refine List.ext_getElem (by simp; omega) fun i hi hi' => ?_
      rw [List.length_map] at hi
      rw [List.getElem_map]
      exact (key _ (List.idxOf_lt_length_of_mem (List.getElem_mem hi)) i hi).1
        (List.getElem_idxOf _)
  · rintro ⟨e, he⟩
    have h0 : (v.word (.inr 0)).map e = v'.word (.inr 0) := he (.inr 0)
    have h1 : Reads (lineWords v') (ofWord v) := by
      have : lineWords v' = fun _ => (v.word (.inr 0)).map (Fin.val ∘ e) := by
        funext c
        rw [lineWords, ← h0, List.map_map]
      rw [this]
      exact (reads_map_iff (Fin.val_injective.comp e.injective)).2 h
    exact h1.eq (reads_ofWord v')

/-- Every linear chord diagram with `n` chords is read by a chord word on the line. -/
theorem exists_ofWord_eq (D : LinearChordDiagram) (hD : D.degree = n) :
    ∃ v : ChordWord Skeleton.interval (Fin n), ofWord v = D := by
  have hw := LinearChordDiagram.isCode_namedWord D.isNaming_min
  have hr := reads_namedWord D.isNaming_min
  generalize (D.namedWord fun j => min j (D.pair j)) = w at hw hr
  have hS : (_root_.ChordDiagram.flat w).toFinset.card = n := by
    rw [List.card_toFinset]
    have := hw.length_flat
    rw [_root_.ChordDiagram.length_flat, Fin.sum_univ_one, hr.1] at this
    omega
  obtain ⟨_, f, hf, hfS, hsurj⟩ := _root_.ChordDiagram.exists_naming hS
  obtain ⟨u, hu⟩ := _root_.ChordDiagram.exists_words
    (fun a ha => (hsurj a ha).imp fun _ h => h.2) w fun a ha => List.mem_toFinset.2 ha
  have hwu : w = fun _ => (u (.inl 0)).map f := funext fun c => by
    rw [← hu 0, Subsingleton.elim c 0]
  have hc : ∀ a, ∑ _c : Skeleton.interval.Component, (u (.inl 0)).count a = 2 := fun a => by
    rw [Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty, zero_add, Fin.sum_univ_one,
      ← List.count_map_of_injective _ _ hf, ← hu 0]
    have := _root_.ChordDiagram.isCode_iff_flat.1 hw (f a) (List.mem_toFinset.1 (hfS a).1)
    rwa [_root_.ChordDiagram.count_flat, Fin.sum_univ_one] at this
  refine ⟨⟨fun _ => u (.inl 0), hc⟩, Reads.eq (w := w) ?_ hr⟩
  rw [hwu]
  exact (reads_map_iff hf).2
    ((reads_map_iff Fin.val_injective).1 (reads_ofWord ⟨fun _ => u (.inl 0), hc⟩))

variable (n) in
/-- **Chord diagrams on the line agree**: the chord diagrams with `n` chords on the line of the
proofs are the linear chord diagrams with `n` chords. A diagram corresponds to the linear chord
diagram that its word reads. -/
def lineEquiv : Canon.FiniteType.ChordDiagram Skeleton.interval n ≃
    {D : LinearChordDiagram // D.degree = n} :=
  Equiv.ofBijective
    (Quotient.lift (fun v => ⟨ofWord v, degree_ofWord v⟩) fun _ _ h =>
      Subtype.ext (ofWord_eq_iff.2 h))
    ⟨fun D D' h => by
      obtain ⟨v, rfl⟩ := Canon.FiniteType.ChordDiagram.mk_surjective D
      obtain ⟨v', rfl⟩ := Canon.FiniteType.ChordDiagram.mk_surjective D'
      exact Canon.FiniteType.ChordDiagram.mk_eq_mk.2 (ofWord_eq_iff.1 (congrArg Subtype.val h)),
    fun D => (exists_ofWord_eq D.1 D.2).elim fun v hv => ⟨.mk v, Subtype.ext hv⟩⟩

/-- A chord word on the line reads the linear chord diagram of its diagram. -/
theorem reads_lineEquiv (v : ChordWord Skeleton.interval (Fin n)) :
    Reads (lineWords v) (lineEquiv n (.mk v)).1 :=
  reads_ofWord v

/-- All words that read one linear chord diagram have one diagram on the circle. -/
theorem mk_eq_mk_of_reads {D : LinearChordDiagram} {w w' : Fin 1 → List ℕ} (h : Reads w D)
    (h' : Reads w' D) : OnCircles.mk w' h'.isCode = OnCircles.mk w h.isCode := by
  have key : ∀ i (hi : i < (w 0).length) j (hj : j < (w 0).length), ((w 0)[i] = (w 0)[j] ↔
      (w' 0).getD i 0 = (w' 0).getD j 0) := fun i hi j hj => by
    have h1 := (h.2 i (h.1 ▸ hi) j (h.1 ▸ hj)).trans (h'.2 i (h.1 ▸ hi) j (h.1 ▸ hj)).symm
    have e : (w' 0).length = (w 0).length := h'.1.trans h.1.symm
    simpa [hi, hj, e, List.getD_eq_getElem?_getD] using h1
  refine (OnCircles.mk_eq_mk_iff _ _).2 ⟨0, fun a => (w' 0).getD ((w 0).idxOf a) 0, ?_, ?_⟩
  · intro a ha b hb hab
    rw [_root_.ChordDiagram.flat_fin_one] at ha hb
    simpa using (key _ (List.idxOf_lt_length_of_mem ha) _ (List.idxOf_lt_length_of_mem hb)).2 hab
  · intro c
    obtain rfl : c = 0 := Subsingleton.elim c 0
    refine List.ext_getElem (by simp [h.1, h'.1]) fun i hi hi' => ?_
    have hi'' : i < (w 0).length := h.1 ▸ h'.1 ▸ hi
    have := (key _ (List.idxOf_lt_length_of_mem (List.getElem_mem hi'')) i hi'').1
      (List.getElem_idxOf _)
    simpa [hi] using this.symm

/-- The diagram on a circle of a linear chord diagram, as the diagram of a Gauss code. -/
def toCode : _root_.ChordDiagram → OnCircles 1 :=
  Quot.lift (fun D => OnCircles.mk (D.namedWord fun j => min j (D.pair j))
    (LinearChordDiagram.isCode_namedWord D.isNaming_min)) fun D E h => by
  have hD := reads_namedWord D.isNaming_min
  exact (OnCircles.mk_eq_of_isRotated hD.isCode _ fun _ => ⟨1, rfl⟩).symm.trans
    (mk_eq_mk_of_reads (reads_namedWord E.isNaming_min) (hD.isCutShift_iff.1 h))

/-- The Gauss code of a closed linear chord diagram is that of every word that reads it. -/
theorem toCode_mk {D : LinearChordDiagram} {w : Fin 1 → List ℕ} (h : Reads w D) :
    toCode (.mk D) = OnCircles.mk w h.isCode :=
  mk_eq_mk_of_reads h (reads_namedWord D.isNaming_min)

/-- Linear chord diagrams up to the place of the cut are the same as Gauss codes on one circle up to
rotation and the names of the letters. -/
def codeEquiv : _root_.ChordDiagram ≃ OnCircles 1 where
  toFun := toCode
  invFun := ofCode
  left_inv C := by
    induction C using Quot.ind with | _ D =>
    have h := reads_namedWord D.isNaming_min
    exact (congrArg ofCode (toCode_mk h)).trans (ofCode_mk h h.isCode)
  right_inv C := by
    obtain ⟨w, hw, rfl⟩ := C.exists_mk
    obtain ⟨D, hD⟩ := exists_reads hw
    rw [ofCode_mk hD hw, toCode_mk hD]

/-- The two forms of a chord diagram on the circle have as many chords. -/
theorem order_codeEquiv (C : _root_.ChordDiagram) : (codeEquiv C).order = C.degree := by
  induction C using Quot.ind with | _ D =>
  have h := reads_namedWord D.isNaming_min
  refine (congrArg OnCircles.order (toCode_mk h)).trans ?_
  rw [OnCircles.order_mk, Fin.sum_univ_one, h.1]
  exact Nat.mul_div_cancel_left _ two_pos

variable (n) in
/-- **Chord diagrams on the circle agree**: the chord diagrams with `n` chords on the circle of the
proofs are the official ones with `n` chords. -/
def circleEquiv : Canon.FiniteType.ChordDiagram Skeleton.circle n ≃
    {C : _root_.ChordDiagram // C.degree = n} :=
  (_root_.ChordDiagram.otherEquiv 1 n).trans
    (codeEquiv.subtypeEquiv fun C => by rw [order_codeEquiv]).symm

/-- **Closing a diagram agrees**: the official diagram on the circle of `D.closeUp` is the closure
of the linear chord diagram of `D`, for every chord diagram `D` on the line. -/
theorem circleEquiv_closeUp (D : Canon.FiniteType.ChordDiagram Skeleton.interval n) :
    circleEquiv n D.closeUp = ⟨.mk (lineEquiv n D), (lineEquiv n D).2⟩ := by
  obtain ⟨v, rfl⟩ := Canon.FiniteType.ChordDiagram.mk_surjective D
  exact Subtype.ext (ofCode_mk (reads_lineEquiv v) (isCode_lineWords v))

section FourTerm

open Canon.FiniteType (FourTermData)
open LinearChordDiagram (IsFourTerm)
open _root_.ChordDiagram (insertAt)

variable (T : FourTermData Skeleton.interval n)

/-- The word with the travelling end at the place `i` reads the linear chord diagram of the word on
the line. -/
theorem reads_insertWord (i : ℕ) (hi : i ≤ (T.word (.inr 0)).length) :
    Reads (insertAt (fun _ : Fin 1 => (T.word (.inr 0)).map Fin.val) 0 i T.movingChord)
      (ofWord (T.insertWord (.inr 0) i hi)) := by
  convert reads_ofWord (T.insertWord (.inr 0) i hi) using 1
  funext c
  obtain rfl : c = 0 := Subsingleton.elim c 0
  simp [insertAt, lineWords, FourTermData.insertWord, List.map_insertIdx]

/-- Putting the travelling end at another place moves an end of the linear chord diagram. -/
theorem ofWord_insertWord_eq_moveFoot {i t : ℕ} (hi : i ≤ (T.word (.inr 0)).length)
    (ht : t ≤ (T.word (.inr 0)).length) :
    ofWord (T.insertWord (.inr 0) t ht) = (ofWord (T.insertWord (.inr 0) i hi)).moveFoot i t := by
  have hl : (T.word (.inr 0)).length + 1 = 2 * (ofWord (T.insertWord (.inr 0) i hi)).degree := by
    rw [← (reads_insertWord T i hi).1]
    simp [insertAt, List.length_insertIdx_of_le_length, hi]
  exact (reads_insertWord T t ht).eq ((reads_insertWord T i hi).moveFoot (by omega) (by omega))

/-- The travelling end just before and just after the two ends of the fixed chord gives an official
four-term quadruple. -/
theorem isFourTerm_insert {i₁ i₂ : Fin (T.word (.inr 0)).length} (h : i₁ < i₂)
    (h₁ : (T.word (.inr 0))[i₁] = (T.word (.inr 0))[i₂]) :
    IsFourTerm (ofWord (T.insertWord (.inr 0) i₁ i₁.isLt.le))
      (ofWord (T.insertWord (.inr 0) (i₁ + 1) i₁.isLt))
      (ofWord (T.insertWord (.inr 0) i₂ i₂.isLt.le))
      (ofWord (T.insertWord (.inr 0) (i₂ + 1) i₂.isLt)) := by
  have hD := reads_insertWord T i₁ i₁.isLt.le
  have hl : (T.word (.inr 0)).length + 1 =
      2 * (ofWord (T.insertWord (.inr 0) i₁ i₁.isLt.le)).degree := by
    rw [← hD.1]
    simp [insertAt, List.length_insertIdx_of_le_length, i₁.isLt.le]
  refine isFourTerm_iff.2 ⟨i₁, i₂ + 1, by omega, by omega, ?_,
    ofWord_insertWord_eq_moveFoot T _ _, ofWord_insertWord_eq_moveFoot T _ _,
    ofWord_insertWord_eq_moveFoot T _ _⟩
  refine (((hD.2 (i₁ + 1) (by omega) (i₂ + 1) (by omega)).1 ?_).resolve_left (by omega)).symm
  simp only [insertAt, Function.update_self]
  rw [List.getElem?_insertIdx_of_gt (by omega), List.getElem?_insertIdx_of_gt (by omega)]
  simpa using congrArg Fin.val h₁

/-- The fixed ends are any two different ends of the fixed chord. -/
theorem fixedEnds_eq_pair {X : Skeleton} (T : FourTermData X n) {p q : Σ c, Fin (T.word c).length}
    (hpq : p ≠ q) (hp : p ∈ T.fixedEnds) (hq : q ∈ T.fixedEnds) : T.fixedEnds = {p, q} :=
  (Finset.eq_of_subset_of_card_le (Finset.insert_subset hp (Finset.singleton_subset_iff.2 hq))
    (by rw [T.card_fixedEnds, Finset.card_pair hpq])).symm

/-- On the line the ends of the fixed chord are two places, one after the other. -/
theorem exists_fixedEnds_eq : ∃ i₁ i₂ : Fin (T.word (.inr 0)).length, i₁ < i₂ ∧
    (T.word (.inr 0))[i₁] = T.fixedChord ∧ (T.word (.inr 0))[i₂] = T.fixedChord ∧
      T.fixedEnds = {⟨.inr 0, i₁⟩, ⟨.inr 0, i₂⟩} := by
  obtain ⟨⟨c₁, i₁⟩, ⟨c₂, i₂⟩, hpq, hends⟩ := Finset.card_eq_two.1 T.card_fixedEnds
  rcases c₁ with c₁ | c₁
  · exact c₁.elim0
  rcases c₂ with c₂ | c₂
  · exact c₂.elim0
  obtain rfl : c₁ = 0 := Subsingleton.elim _ _
  obtain rfl : c₂ = 0 := Subsingleton.elim _ _
  have mem : ∀ i, (⟨.inr 0, i⟩ : Σ c, Fin (T.word c).length) ∈ T.fixedEnds →
    (T.word (.inr 0))[i] = T.fixedChord := fun i hi => (Finset.mem_filter.1 hi).2
  have h₁ := mem i₁ (by simp [hends])
  have h₂ := mem i₂ (by simp [hends])
  rcases lt_trichotomy i₁ i₂ with h | h | h
  · exact ⟨i₁, i₂, h, h₁, h₂, hends⟩
  · exact absurd (by rw [h]) hpq
  · exact ⟨i₂, i₁, h, h₂, h₁, by rw [hends, Finset.pair_comm]⟩

omit T in
/-- A sum over the only component of the line. -/
theorem sum_interval (f : Skeleton.interval.Component → ℕ) : ∑ c, f c = f (.inr 0) := by
  rw [Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty, zero_add, Fin.sum_univ_one]

omit T in
/-- Every four-term quadruple of linear chord diagrams comes from four-term data. -/
theorem exists_ofWord_of_isFourTerm {D₁ D₂ D₃ D₄ : LinearChordDiagram}
    (h : IsFourTerm D₁ D₂ D₃ D₄) (hD : D₁.degree = n) :
    ∃ (T : FourTermData Skeleton.interval n) (i₁ i₂ : Fin (T.word (.inr 0)).length), i₁ < i₂ ∧
      T.fixedEnds = {⟨.inr 0, i₁⟩, ⟨.inr 0, i₂⟩} ∧
      ofWord (T.insertWord (.inr 0) i₁ i₁.isLt.le) = D₁ ∧
      ofWord (T.insertWord (.inr 0) (i₁ + 1) i₁.isLt) = D₂ ∧
      ofWord (T.insertWord (.inr 0) i₂ i₂.isLt.le) = D₃ ∧
      ofWord (T.insertWord (.inr 0) (i₂ + 1) i₂.isLt) = D₄ := by
  obtain ⟨i, p, hip, hp, e, rfl, rfl, rfl⟩ := isFourTerm_iff.1 h
  obtain ⟨v, rfl⟩ := exists_ofWord_eq D₁ hD
  obtain ⟨hl, hr⟩ := (reads_map_iff Fin.val_injective).1 (reads_ofWord v)
  have hi : i < (v.word (.inr 0)).length := by omega
  have hi' : i + 1 < (v.word (.inr 0)).length := by omega
  have hp' : p < (v.word (.inr 0)).length := by omega
  have hne : (v.word (.inr 0))[i + 1] ≠ (v.word (.inr 0))[i] := fun h => by
    have := (hr (i + 1) (by omega) i (by omega)).1 (by
      rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi', h])
    omega
  have heq : (v.word (.inr 0))[p] = (v.word (.inr 0))[i + 1] := by
    have := (hr (i + 1) (by omega) p (by omega)).2 (.inr e.symm)
    rw [List.getElem?_eq_getElem hp', List.getElem?_eq_getElem hi', Option.some.injEq] at this
    exact this.symm
  have hlen : ((v.word (.inr 0)).eraseIdx i).length + 1 = (v.word (.inr 0)).length := by
    rw [List.length_eraseIdx_of_lt hi]
    omega
  let T : FourTermData Skeleton.interval n :=
    { word := fun _ => (v.word (.inr 0)).eraseIdx i
      fixedChord := (v.word (.inr 0))[i + 1]
      movingChord := (v.word (.inr 0))[i]
      fixedChord_ne_movingChord := hne
      count_eq := fun b => by
        have h1 := v.count_eq_two b
        have h2 := (List.getElem_cons_eraseIdx_perm hi).count_eq b
        rw [sum_interval] at h1 ⊢
        rw [List.count_cons, h1] at h2
        simp only [beq_iff_eq, @eq_comm _ _ b] at h2
        split_ifs at h2 ⊢ <;> omega }
  have hTi : i ≤ (T.word (.inr 0)).length := by
    show i ≤ ((v.word (.inr 0)).eraseIdx i).length
    omega
  have hT : T.insertWord (.inr 0) i hTi = v := by
    refine ChordWord.ext (funext fun c => ?_)
    rcases c with c | c
    · exact c.elim0
    · obtain rfl : c = 0 := Subsingleton.elim c 0
      simp [FourTermData.insertWord, T, List.insertIdx_eraseIdx_getElem]
  refine ⟨T, ⟨i, by show i < ((v.word (.inr 0)).eraseIdx i).length; omega⟩,
    ⟨p - 1, by show p - 1 < ((v.word (.inr 0)).eraseIdx i).length; omega⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show i < p - 1
    omega
  · refine fixedEnds_eq_pair T ?_ ?_ ?_
    · simp
      omega
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      show ((v.word (.inr 0)).eraseIdx i)[i] = _
      rw [List.getElem_eraseIdx_of_ge _ le_rfl]
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      show ((v.word (.inr 0)).eraseIdx i)[p - 1] = _
      rw [List.getElem_eraseIdx_of_ge _ (by omega)]
      simp only [show p - 1 + 1 = p by omega]
      exact heq
  · exact congrArg ofWord hT
  · rw [ofWord_insertWord_eq_moveFoot T hTi, hT]
  · rw [ofWord_insertWord_eq_moveFoot T hTi, hT]
  · rw [ofWord_insertWord_eq_moveFoot T hTi, hT]
    simp only [show p - 1 + 1 = p by omega]

variable (R : Type*) [CommRing R]

open Canon.FiniteType (fourTerm fourTermSubmodule FramedChordSpace)
open Finsupp (single)

/-- The four-term combinations of chord diagrams on the line span the official ones. -/
theorem map_fourTermSubmodule_interval :
    (fourTermSubmodule R Skeleton.interval n).map (Finsupp.domLCongr (lineEquiv n)).toLinearMap =
      LinearChordDiagram.fourTermRelators R n := by
  rw [fourTermSubmodule, Submodule.map_span, LinearChordDiagram.fourTermRelators]
  congr 1
  have key : ∀ (T : FourTermData Skeleton.interval n) (i₁ i₂ : Fin (T.word (.inr 0)).length),
      i₁ < i₂ → T.fixedEnds = {⟨.inr 0, i₁⟩, ⟨.inr 0, i₂⟩} →
      Finsupp.domLCongr (M := R) (R := R) (lineEquiv n) (fourTerm R T) =
        single ⟨ofWord (T.insertWord (.inr 0) (i₁ + 1) i₁.isLt), degree_ofWord _⟩ 1 -
        single ⟨ofWord (T.insertWord (.inr 0) i₁ i₁.isLt.le), degree_ofWord _⟩ 1 +
        single ⟨ofWord (T.insertWord (.inr 0) (i₂ + 1) i₂.isLt), degree_ofWord _⟩ 1 -
        single ⟨ofWord (T.insertWord (.inr 0) i₂ i₂.isLt.le), degree_ofWord _⟩ 1 := by
    intro T i₁ i₂ h hT
    have hne : (⟨.inr 0, i₁⟩ : Σ c, Fin (T.word c).length) ≠ ⟨.inr 0, i₂⟩ := by
      simpa using h.ne
    rw [fourTerm, hT, Finset.sum_pair hne, map_add, map_sub, map_sub, add_sub_assoc]
    simp only [Finsupp.domLCongr_single]
    rfl
  ext x
  constructor
  · rintro ⟨_, ⟨T, rfl⟩, rfl⟩
    obtain ⟨i₁, i₂, h, h₁, h₂, hT⟩ := exists_fixedEnds_eq T
    refine ⟨![_, _, _, _], fun i => ?_, isFourTerm_insert T h (h₁.trans h₂.symm), key T i₁ i₂ h hT⟩
    fin_cases i <;> exact degree_ofWord _
  · rintro ⟨D, hD, h4, rfl⟩
    obtain ⟨T, i₁, i₂, h, hT, e₁, e₂, e₃, e₄⟩ := exists_ofWord_of_isFourTerm h4 (hD 0)
    refine ⟨_, ⟨T, rfl⟩, (key T i₁ i₂ h hT).trans ?_⟩
    simp only [e₁, e₂, e₃, e₄]

/-- Four-term data on the line, closed up to a circle. -/
def closeData (T : FourTermData Skeleton.interval n) : FourTermData Skeleton.circle n where
  word _ := T.word (.inr 0)
  fixedChord := T.fixedChord
  movingChord := T.movingChord
  fixedChord_ne_movingChord := T.fixedChord_ne_movingChord
  count_eq b := by simpa using T.count_eq b

omit T in
/-- All four-term data on the circle are data on the line closed up. -/
theorem exists_closeData_eq (S : FourTermData Skeleton.circle n) : ∃ T, closeData T = S := by
  refine ⟨⟨fun _ => S.word (.inl 0), S.fixedChord, S.movingChord, S.fixedChord_ne_movingChord,
    fun b => by simpa using S.count_eq b⟩, ?_⟩
  obtain ⟨w, a, b, h, hw⟩ := S
  simp only [closeData, FourTermData.mk.injEq, and_true]
  funext c
  rcases c with c | c
  · rw [Subsingleton.elim c 0]
  · exact c.elim0

/-- Putting in the travelling end commutes with closing the line. -/
theorem closeUp_insertWord (i : ℕ) (hi : i ≤ (T.word (.inr 0)).length) :
    (T.insertWord (.inr 0) i hi).closeUp = (closeData T).insertWord (.inl 0) i hi := by
  refine ChordWord.ext (funext fun c => ?_)
  rcases c with c | c
  · obtain rfl : c = 0 := Subsingleton.elim c 0
    simp [ChordWord.closeUp, FourTermData.insertWord, closeData]
  · exact c.elim0

/-- The four-term combination of closed data is the combination of the closed diagrams. -/
theorem fourTerm_closeData :
    fourTerm R (closeData T) =
      (fourTerm R T).mapDomain Canon.FiniteType.ChordDiagram.closeUp := by
  obtain ⟨i₁, i₂, h, h₁, h₂, hT⟩ := exists_fixedEnds_eq T
  have hne : (⟨.inr 0, i₁⟩ : Σ c, Fin (T.word c).length) ≠ ⟨.inr 0, i₂⟩ := by simpa using h.ne
  have hne' : (⟨.inl 0, i₁⟩ : Σ c, Fin ((closeData T).word c).length) ≠ ⟨.inl 0, i₂⟩ :=
    fun e => h.ne (eq_of_heq (Sigma.mk.inj_iff.1 e).2)
  rw [fourTerm, fourTerm, hT, fixedEnds_eq_pair (closeData T) hne'
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, h₁⟩) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h₂⟩),
    Finset.sum_pair hne, Finset.sum_pair hne', ← Finsupp.lmapDomain_apply R R, map_add, map_sub,
    map_sub]
  have key : ∀ i hi, single (.mk ((closeData T).insertWord (.inl 0) i hi)) (1 : R) =
      Finsupp.lmapDomain R R Canon.FiniteType.ChordDiagram.closeUp
        (single (.mk (T.insertWord (.inr 0) i hi)) 1) := fun i hi => by
    rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      Canon.FiniteType.ChordDiagram.closeUp_mk, closeUp_insertWord]
  exact congrArg₂ _ (congrArg₂ _ (key _ _) (key _ _)) (congrArg₂ _ (key _ _) (key _ _))

/-- The four-term combinations of chord diagrams on the circle span the official ones. -/
theorem map_fourTermSubmodule_circle :
    (fourTermSubmodule R Skeleton.circle n).map (Finsupp.domLCongr (circleEquiv n)).toLinearMap =
      _root_.ChordDiagram.fourTermRelators R n := by
  have h : (_root_.ChordDiagram.fourTermRelators R n) =
      (LinearChordDiagram.fourTermRelators R n).map (Finsupp.lmapDomain R R
        fun D : {D : LinearChordDiagram // D.degree = n} =>
          (⟨.mk D.1, D.2⟩ : {C : _root_.ChordDiagram // C.degree = n})) := by
    rw [LinearChordDiagram.fourTermRelators, Submodule.map_span,
      _root_.ChordDiagram.fourTermRelators]
    congr 1
    ext x
    constructor
    · rintro ⟨D, hD, h4, rfl⟩
      refine ⟨_, ⟨D, hD, h4, rfl⟩, ?_⟩
      simp only [map_sub, map_add, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    · rintro ⟨_, ⟨D, hD, h4, rfl⟩, rfl⟩
      refine ⟨D, hD, h4, ?_⟩
      simp only [map_sub, map_add, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rw [h, ← map_fourTermSubmodule_interval, ← Submodule.map_comp, fourTermSubmodule,
    fourTermSubmodule, Submodule.map_span, Submodule.map_span]
  congr 1
  have hc : ∀ T : FourTermData Skeleton.interval n,
      Finsupp.domLCongr (M := R) (R := R) (circleEquiv n) (fourTerm R (closeData T)) =
        Finsupp.lmapDomain R R (fun D : {D : LinearChordDiagram // D.degree = n} =>
          (⟨.mk D.1, D.2⟩ : {C : _root_.ChordDiagram // C.degree = n}))
          (Finsupp.domLCongr (M := R) (R := R) (lineEquiv n) (fourTerm R T)) := fun T => by
    rw [fourTerm_closeData, Finsupp.domLCongr_apply, Finsupp.domLCongr_apply,
      Finsupp.domCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain,
      Finsupp.equivMapDomain_eq_mapDomain, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp,
      ← Finsupp.mapDomain_comp]
    exact congrArg (fun f => Finsupp.mapDomain f (fourTerm R T)) (funext circleEquiv_closeUp)
  ext x
  constructor
  · rintro ⟨_, ⟨S, rfl⟩, rfl⟩
    obtain ⟨T, rfl⟩ := exists_closeData_eq S
    exact ⟨_, ⟨T, rfl⟩, (hc T).symm⟩
  · rintro ⟨_, ⟨T, rfl⟩, rfl⟩
    exact ⟨_, ⟨closeData T, rfl⟩, hc T⟩

variable (n)

/-- **The spaces of chord diagrams on the line agree**: the framed chord diagrams with `n` chords on
the line of the proofs, modulo the four-term relations, are the official ones. -/
def lineModuleEquiv :
    FramedChordSpace R Skeleton.interval n ≃ₗ[R] LinearChordDiagram.FramedModule R n :=
  Submodule.Quotient.equiv _ _ (Finsupp.domLCongr (lineEquiv n)) (map_fourTermSubmodule_interval R)

/-- **The spaces of chord diagrams on the circle agree**: the framed chord diagrams with `n` chords
on the circle of the proofs, modulo the four-term relations, are the official ones. -/
def circleModuleEquiv :
    FramedChordSpace R Skeleton.circle n ≃ₗ[R] _root_.ChordDiagram.FramedModule R n :=
  Submodule.Quotient.equiv _ _ (Finsupp.domLCongr (circleEquiv n)) (map_fourTermSubmodule_circle R)

/-- The class of a diagram on the line goes to the class of its linear chord diagram. -/
theorem lineModuleEquiv_ofDiagram (D : Canon.FiniteType.ChordDiagram Skeleton.interval n) :
    lineModuleEquiv n R (FramedChordSpace.ofDiagram R D) =
      Submodule.Quotient.mk (single (lineEquiv n D) 1) :=
  congrArg Submodule.Quotient.mk (Finsupp.domLCongr_single _ _ _)

/-- The class of a diagram on the circle goes to the class of the official diagram. -/
theorem circleModuleEquiv_ofDiagram (D : Canon.FiniteType.ChordDiagram Skeleton.circle n) :
    circleModuleEquiv n R (FramedChordSpace.ofDiagram R D) =
      Submodule.Quotient.mk (single (circleEquiv n D) 1) :=
  congrArg Submodule.Quotient.mk (Finsupp.domLCongr_single _ _ _)

/-- **Closing the line into the circle agrees**: the official closure map is the linear map given by
`Canon.FiniteType.ChordDiagram.closeUp`, on every combination of framed chord diagrams on the line
and over every commutative ring. -/
theorem closeUp_lineModuleEquiv (x : FramedChordSpace R Skeleton.interval n) :
    LinearChordDiagram.closeUp R n (lineModuleEquiv n R x) =
      circleModuleEquiv n R (FramedChordSpace.closeUpEquiv x) := by
  refine LinearMap.congr_fun
    (f := LinearChordDiagram.closeUp R n ∘ₗ (lineModuleEquiv n R).toLinearMap)
    (g := (circleModuleEquiv n R).toLinearMap ∘ₗ FramedChordSpace.closeUpEquiv.toLinearMap)
    (FramedChordSpace.linearMap_ext fun D => ?_) x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, lineModuleEquiv_ofDiagram,
    FramedChordSpace.closeUpEquiv_ofDiagram, circleModuleEquiv_ofDiagram, circleEquiv_closeUp]
  refine congrArg Submodule.Quotient.mk ?_
  rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

end FourTerm

end Published2.Links.LongChord

end
