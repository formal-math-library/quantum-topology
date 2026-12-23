import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.Diagram.PlaneDet
import Canon.Lemmas.GaussDiagram.Goussarov.Drawing
import Canon.Lemmas.Links.Proofs.GaussDiagram.GaussWordValid
import Canon.Published.LongKnot.SingularDiagram

/-!
# Drawings of singular long knots

A drawing `GaussWord.Drawing` of a singular long knot is a plane curve with the list of the
parameters of its double points, each with its letter.  In
`Published.LongKnot.SingularDiagram.HasGaussWord` the curve comes with the choice of the upper
branches, and the word is read off from both.  We show that these are the same data.

## Main definitions

* `Published.Links.LongKnotDrawing.toDiagram`: the diagram of a drawing.
* `Published.Links.LongKnotDrawing.drawingEquiv`: the drawings are the diagrams with a Gauss word.
-/

namespace Published.Links.LongKnotDrawing

open Published.GaussDiagram (Letter IsGaussWord)
open Published.Links.GaussWord (letterEquiv isValid_iff name_letterEquiv name_letterEquiv_symm)
open Published.LongKnot (SingularDiagram)
open Published.LongKnot.SingularDiagram (turn)
open _root_.Diagram (planeDet planeDet_swap planeDet_ne_zero_of_linearIndependent
  linearIndependent_of_planeDet_ne_zero)
open _root_.GaussWord (Pt Drawing firstSign)

/-! ### The sign of two directions -/

/-- The sign of two directions is the one whose product with their determinant is positive. -/
theorem turn_eq {u v : EuclideanSpace ℝ (Fin 2)} {s : ℤˣ} (h : 0 < ((s : ℤ) : ℝ) * planeDet u v) :
    turn u v = s := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · exact if_pos (by simpa using h)
  · exact if_neg (by simpa using h.le)

/-- The product of the determinant and the sign of two independent directions is positive. -/
theorem turn_mul_planeDet_pos {u v : EuclideanSpace ℝ (Fin 2)} (h : planeDet u v ≠ 0) :
    0 < ((turn u v : ℤ) : ℝ) * planeDet u v := by
  rcases lt_or_gt_of_ne h with h | h
  · simpa [turn, h.not_gt] using h
  · simp [turn, h]

/-! ### The diagram and the word of a drawing -/

section Drawing

variable (d : Drawing) {p q : ℝ × Pt}

/-- Every double point of a drawing is listed twice, with one sign and opposite kinds. -/
theorem exists_pair (hp : p ∈ d.pts) :
    ∃ a b : ℝ × Pt, (∀ z, z ∈ d.pts ∧ z.2.name = p.2.name ↔ z = a ∨ z = b) ∧ a.1 < b.1 ∧
      a.2.sign = b.2.sign ∧ a.2.kind = b.2.kind.map (!·) := by
  obtain ⟨u, v, huv, hs, hk⟩ := d.isValid p.2 (List.mem_map_of_mem hp)
  rw [List.filter_map] at huv
  obtain ⟨a, b, hab, rfl, rfl⟩ : ∃ a b : ℝ × Pt,
      d.pts.filter (fun z => z.2.name = p.2.name) = [a, b] ∧ a.2 = u ∧ b.2 = v := by
    obtain ⟨a, l, hl, ha, h⟩ := List.map_eq_cons_iff.1 huv
    obtain ⟨b, l', rfl, hb, h'⟩ := List.map_eq_cons_iff.1 h
    obtain rfl := List.map_eq_nil_iff.1 h'
    exact ⟨a, b, hl, ha, hb⟩
  refine ⟨a, b, fun z => ?_, ?_, hs, hk⟩
  · simpa using congrArg (z ∈ ·) hab
  · have h := d.sorted.sublist ((List.filter_sublist (p := fun z : ℝ × Pt =>
      z.2.name = p.2.name)).map Prod.fst)
    rw [hab] at h
    simpa using h

/-- Every double point of a drawing is met twice. -/
theorem exists_partner (hp : p ∈ d.pts) :
    ∃ q ∈ d.pts, p.1 ≠ q.1 ∧ p.2.name = q.2.name := by
  obtain ⟨a, b, hab, hlt, -⟩ := exists_pair d hp
  have ha := (hab a).2 (.inl rfl)
  have hb := (hab b).2 (.inr rfl)
  rcases (hab p).1 ⟨hp, rfl⟩ with rfl | rfl
  · exact ⟨b, hb.1, hlt.ne, hb.2.symm⟩
  · exact ⟨a, ha.1, hlt.ne', ha.2.symm⟩

/-- The listed parameters are those of the double points. -/
theorem mem_map_fst_iff (s : ℝ) :
    s ∈ d.pts.map Prod.fst ↔ ∃ t, s ≠ t ∧ d.curve s = d.curve t := by
  rw [List.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨q, hq, hne, hn⟩ := exists_partner d hp
    exact ⟨q.1, hne, (d.meet _ _ hne).2 ⟨p, hp, q, hq, rfl, rfl, hn⟩⟩
  · rintro ⟨t, hst, h⟩
    obtain ⟨p, hp, -, -, hs, -⟩ := (d.meet s t hst).1 h
    exact ⟨p, hp, hs⟩

variable {d}

/-- The two letters of a double point have one sign and opposite kinds. -/
theorem sign_eq_and_kind_eq (hp : p ∈ d.pts) (hq : q ∈ d.pts) (hpq : p.1 ≠ q.1)
    (h : p.2.name = q.2.name) : p.2.sign = q.2.sign ∧ p.2.kind = q.2.kind.map (!·) := by
  obtain ⟨a, b, hab, -, hs, hk⟩ := exists_pair d hp
  have hk' : b.2.kind = a.2.kind.map (!·) := by
    rw [hk]
    cases b.2.kind <;> simp
  rcases (hab p).1 ⟨hp, rfl⟩ with rfl | rfl <;> rcases (hab q).1 ⟨hq, h.symm⟩ with rfl | rfl
  · exact absurd rfl hpq
  · exact ⟨hs, hk⟩
  · exact ⟨hs.symm, hk'⟩
  · exact absurd rfl hpq

variable (d)

/-- The diagram of a drawing: at an arrow, the branch through the tail passes over the branch
through the head. -/
def toDiagram : SingularDiagram where
  toFun := d.curve
  IsOver s t := ∃ p ∈ d.pts, ∃ q ∈ d.pts, p.1 = s ∧ q.1 = t ∧ p.2.name = q.2.name ∧
    p.2.kind = some false ∧ q.2.kind = some true
  contDiff' := d.contDiff
  deriv_ne_zero' := d.deriv_ne_zero
  transversal' s t hst h := by
    obtain ⟨p, hp, q, hq, rfl, rfl, hn⟩ := (d.meet s t hst).1 h
    refine linearIndependent_of_planeDet_ne_zero fun h0 => ?_
    rcases lt_or_gt_of_ne hst with h | h
    · simpa [h0] using d.sign_det p hp q hq hn h
    · simpa [planeDet_swap (deriv d.curve p.1), h0] using d.sign_det q hq p hp hn.symm h
  no_triple' s t u h h' := by
    by_contra! hne
    obtain ⟨p, hp, q, hq, rfl, rfl, hn⟩ := (d.meet s t hne.1).1 h
    obtain ⟨q', hq', r, hr, hqq', rfl, hn'⟩ := (d.meet q.1 u hne.2.1).1 h'
    obtain rfl := Drawing.eq_of_fst_eq hq' hq hqq'
    rcases Drawing.eq_of_name hp hq hr hne.1 hn (hn.trans hn') with rfl | rfl
    exacts [hne.2.2 rfl, hne.2.1 rfl]
  eq_line' := d.eq_line
  eq_of_isOver' := by
    rintro _ _ ⟨p, hp, q, hq, rfl, rfl, hn, hk, hk'⟩
    refine (d.meet _ _ fun h => ?_).2 ⟨p, hp, q, hq, rfl, rfl, hn⟩
    obtain rfl := Drawing.eq_of_fst_eq hp hq h
    simp [hk] at hk'
  isOver_asymm' := by
    rintro _ _ ⟨p, hp, q, hq, rfl, rfl, -, hk, -⟩ ⟨q', hq', p', hp', e, e', -, -, hk'⟩
    obtain rfl := Drawing.eq_of_fst_eq hp' hp e'
    simp [hk] at hk'

variable {d}

/-- The branch through a tail is the upper one. -/
theorem isOver_toDiagram_iff (hp : p ∈ d.pts) (hq : q ∈ d.pts) (hpq : p.1 ≠ q.1)
    (h : p.2.name = q.2.name) : (toDiagram d).IsOver p.1 q.1 ↔ p.2.kind = some false := by
  constructor
  · rintro ⟨p', hp', q', hq', e, -, -, hk, -⟩
    rwa [← Drawing.eq_of_fst_eq hp' hp e]
  · intro hk
    refine ⟨p, hp, q, hq, rfl, rfl, h, hk, ?_⟩
    rw [(sign_eq_and_kind_eq hq hp hpq.symm h.symm).2, hk]
    rfl

/-- The letter of a diagram at a point of a drawing is the listed one. -/
theorem letter_toDiagram (hp : p ∈ d.pts) (hq : q ∈ d.pts) (hpq : p.1 ≠ q.1)
    (h : p.2.name = q.2.name) :
    (toDiagram d).letter p.2.name p.1 q.1 = letterEquiv.symm p.2 := by
  have h₁ := isOver_toDiagram_iff hp hq hpq h
  have h₂ := isOver_toDiagram_iff hq hp hpq.symm h.symm
  obtain ⟨hs, hk⟩ := sign_eq_and_kind_eq hp hq hpq h
  have h₃ := d.sign_det p hp q hq h
  have h₄ := d.sign_det q hq p hp h.symm
  obtain ⟨x, a, k, s⟩ := p
  obtain ⟨y, b, l, s'⟩ := q
  obtain rfl : a = b := h
  obtain rfl : s = s' := hs
  obtain rfl : k = l.map (!·) := hk
  have hc : (toDiagram d).toFun = d.curve := rfl
  rw [SingularDiagram.letter, hc]
  rcases l with _ | _ | _
  · rw [if_neg (by simp [h₁]), if_neg (by simp [h₂])]
    refine congrArg (Letter.chordEnd a) (turn_eq ?_)
    rcases lt_or_gt_of_ne hpq with hlt | hlt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le]
      simpa [firstSign] using h₃ hlt
    · rw [min_eq_right hlt.le, max_eq_left hlt.le]
      simpa [firstSign] using h₄ hlt
  · rw [if_neg (by simp [h₁]), if_pos (by simp [h₂])]
    refine congrArg (Letter.head a) (turn_eq ?_)
    rcases lt_or_gt_of_ne hpq with hlt | hlt
    · rw [planeDet_swap, mul_neg, ← neg_mul]
      simpa [firstSign] using h₃ hlt
    · simpa [firstSign] using h₄ hlt
  · rw [if_pos (by simp [h₁])]
    refine congrArg (Letter.tail a) (turn_eq ?_)
    rcases lt_or_gt_of_ne hpq with hlt | hlt
    · simpa [firstSign] using h₃ hlt
    · rw [planeDet_swap, mul_neg, ← neg_mul]
      simpa [firstSign] using h₄ hlt

/-- The word of a drawing is the Gauss word of its diagram. -/
theorem hasGaussWord_toDiagram (d : Drawing) :
    (toDiagram d).HasGaussWord (d.word.map letterEquiv.symm) := by
  have hlen : (d.word.map letterEquiv.symm).length = d.pts.length := by simp [Drawing.word]
  let p (i : Fin (d.word.map letterEquiv.symm).length) : ℝ × Pt := d.pts[i.cast hlen]
  have hp (i) : p i ∈ d.pts := List.getElem_mem _
  have hw (i : Fin (d.word.map letterEquiv.symm).length) :
      (d.word.map letterEquiv.symm)[i] = letterEquiv.symm (p i).2 :=
    (List.getElem_map _).trans (congrArg _ (List.getElem_map _))
  have hmono : StrictMono fun i => (p i).1 := fun i j hij =>
    List.pairwise_iff_getElem.1 (List.pairwise_map.1 d.sorted) _ _ (i.cast hlen).2
      (j.cast hlen).2 hij
  refine ⟨fun i => (p i).1, hmono, fun s => ?_, fun i j hij => ?_⟩
  · refine Iff.trans ⟨?_, fun h => ?_⟩ (mem_map_fst_iff d s)
    · rintro ⟨i, rfl⟩
      exact List.mem_map_of_mem (hp i)
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
      exact ⟨⟨i, by rwa [hlen]⟩, rfl⟩
  · have hne : (p i).1 ≠ (p j).1 := fun h => hij (hmono.injective h)
    have h : (p i).2.name = (p j).2.name ↔ d.curve (p i).1 = d.curve (p j).1 := by
      rw [d.meet _ _ hne]
      constructor
      · exact fun h => ⟨_, hp i, _, hp j, rfl, rfl, h⟩
      · rintro ⟨q, hq, r, hr, hqi, hrj, hn⟩
        rwa [← Drawing.eq_of_fst_eq hq (hp i) hqi, ← Drawing.eq_of_fst_eq hr (hp j) hrj]
    rw [hw, hw, name_letterEquiv_symm, name_letterEquiv_symm]
    exact ⟨h, fun e => (letter_toDiagram (hp i) (hp j) hne (h.2 e)).symm⟩

/-- A drawing is determined by its diagram and its word. -/
theorem eq_of_toDiagram_eq {d d' : Drawing} (h : toDiagram d = toDiagram d')
    (hw : d.word = d'.word) : d = d' := by
  have hc : d.curve = d'.curve := congrArg SingularDiagram.toFun h
  have hfst : d.pts.map Prod.fst = d'.pts.map Prod.fst :=
    d.sorted.eq_of_mem_iff d'.sorted fun s => by rw [mem_map_fst_iff, mem_map_fst_iff, hc]
  have hpts : d.pts = d'.pts := (List.zip_of_prod hfst hw).trans (List.zip_of_prod rfl rfl).symm
  cases d
  cases d'
  obtain rfl := hc
  obtain rfl := hpts
  rfl

end Drawing

/-! ### The drawing of a diagram with a Gauss word -/

section Diagram

variable {D : SingularDiagram} {s t : ℝ} {w : List (Letter ℕ)}

/-- The tails are the letters of the upper branches. -/
theorem kind_letter_eq_false_iff (a : ℕ) :
    (letterEquiv (D.letter a s t)).kind = some false ↔ D.IsOver s t := by
  unfold SingularDiagram.letter
  split_ifs <;> simp_all [letterEquiv]

/-- The letters at the two parameters of a double point are opposite. -/
theorem letter_swap (a : ℕ) : D.letter a t s = (D.letter a s t).opposite := by
  have h := D.isOver_asymm' s t
  unfold SingularDiagram.letter
  split_ifs <;> simp_all [Letter.opposite, min_comm, max_comm]

/-- The sign of the first letter at a double point is that of the two directions. -/
theorem firstSign_letter_mul_pos (hst : s < t) (h : D s = D t) (a : ℕ) :
    0 < ((firstSign (letterEquiv (D.letter a s t)) : ℤ) : ℝ) *
      planeDet (deriv D s) (deriv D t) := by
  have h0 := planeDet_ne_zero_of_linearIndependent (D.transversal' s t hst.ne h)
  have h1 := planeDet_ne_zero_of_linearIndependent (D.transversal' t s hst.ne' h.symm)
  unfold SingularDiagram.letter
  split_ifs
  · simpa [firstSign] using turn_mul_planeDet_pos h0
  · rw [planeDet_swap, mul_neg, ← neg_mul]
    simpa [firstSign] using turn_mul_planeDet_pos h1
  · rw [min_eq_left hst.le, max_eq_right hst.le]
    simpa [firstSign] using turn_mul_planeDet_pos h0

/-- The word of a diagram is a Gauss word. -/
theorem isGaussWord (h : D.HasGaussWord w) : IsGaussWord w := by
  obtain ⟨θ, hθ, hr, hw⟩ := h
  intro x hx
  obtain ⟨i, rfl⟩ := List.get_of_mem hx
  obtain ⟨t, ht, e⟩ := (hr (θ i)).1 ⟨i, rfl⟩
  obtain ⟨j, rfl⟩ := (hr t).2 ⟨θ i, ht.symm, e.symm⟩
  have hij : i ≠ j := fun h => ht (congrArg θ h)
  have hname (k : Fin w.length) : w[k].name = w[i].name ↔ k = i ∨ k = j := by
    refine ⟨fun hk => or_iff_not_imp_left.2 fun hki => ?_, ?_⟩
    · rcases D.no_triple' _ _ _ ((hw k i hki).1.1 hk) e with h | h | h
      exacts [absurd (hθ.injective h) hki, absurd h ht, hθ.injective h]
    · rintro (rfl | rfl)
      exacts [rfl, (hw _ _ hij.symm).1.2 e.symm]
  have hopp : w[i].opposite = w[j] := by
    rw [(hw i j hij).2 e, ← letter_swap, (hw i j hij).1.2 e]
    exact ((hw j i hij.symm).2 e.symm).symm
  have hfilter (P : Letter ℕ → Bool) :
      w.filter P = ((List.finRange w.length).filter fun k => P w[k]).map w.get := by
    conv_lhs => rw [← List.map_get_finRange w, List.filter_map]
    rfl
  change (w.filter fun q => q.name = w[i].name).Perm [w[i], w[i].opposite]
  rw [hfilter, hopp]
  refine List.Perm.map w.get (l₂ := [i, j]) ?_
  refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (by simpa using hij)).2
    fun k => ?_
  simpa using hname k

/-- Every diagram with a Gauss word comes from a drawing. -/
theorem exists_toDiagram_eq (h : D.HasGaussWord w) :
    ∃ d : Drawing, toDiagram d = D ∧ d.word = w.map letterEquiv := by
  have hg := isGaussWord h
  obtain ⟨θ, hθ, hr, hw⟩ := h
  have hname {i j : Fin w.length} (hij : i ≠ j) :
      (letterEquiv w[i]).name = (letterEquiv w[j]).name ↔ D (θ i) = D (θ j) := by
    rw [name_letterEquiv, name_letterEquiv]
    exact (hw i j hij).1
  let f (i : Fin w.length) : ℝ × Pt := (θ i, letterEquiv w[i])
  have hf (i) : f i ∈ List.ofFn f := List.mem_ofFn.2 ⟨i, rfl⟩
  have hsnd : (List.ofFn f).map Prod.snd = w.map letterEquiv :=
    List.map_ofFn.trans (List.ofFn_getElem_eq_map w letterEquiv)
  let d : Drawing :=
    { curve := D
      pts := List.ofFn f
      contDiff := D.contDiff'
      deriv_ne_zero := D.deriv_ne_zero'
      eq_line := D.eq_line'
      sorted := by
        rw [List.map_ofFn]
        exact List.pairwise_ofFn.2 fun i j hij => hθ hij
      isValid := by
        rw [hsnd, isValid_iff]
        simpa using hg
      meet s t hst := by
        constructor
        · intro h
          obtain ⟨i, rfl⟩ := (hr s).2 ⟨t, hst, h⟩
          obtain ⟨j, rfl⟩ := (hr t).2 ⟨_, hst.symm, h.symm⟩
          exact ⟨_, hf i, _, hf j, rfl, rfl, (hname fun e => hst (congrArg θ e)).2 h⟩
        · rintro ⟨p, hp, q, hq, rfl, rfl, hn⟩
          obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
          obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hq
          exact (hname fun e => hst (congrArg θ e)).1 hn
      sign_det p hp q hq hn hlt := by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
        obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hq
        have hij : i ≠ j := fun e => hlt.ne (congrArg θ e)
        have e := (hname hij).1 hn
        change 0 < ((firstSign (letterEquiv w[i]) : ℤ) : ℝ) * _
        rw [(hw i j hij).2 e]
        exact firstSign_letter_mul_pos hlt e _ }
  refine ⟨d, SingularDiagram.ext (fun _ => rfl) fun s t => ?_, hsnd⟩
  have hover {i j : Fin w.length} (hij : i ≠ j) (e : D (θ i) = D (θ j)) :
      (toDiagram d).IsOver (θ i) (θ j) ↔ D.IsOver (θ i) (θ j) := by
    refine (isOver_toDiagram_iff (p := f i) (q := f j) (hf i) (hf j)
      (fun h => hij (hθ.injective h)) ((hname hij).2 e)).trans ?_
    change (letterEquiv w[i]).kind = some false ↔ _
    rw [(hw i j hij).2 e, kind_letter_eq_false_iff]
  by_cases h : s ≠ t ∧ D s = D t
  · obtain ⟨i, rfl⟩ := (hr s).2 ⟨t, h⟩
    obtain ⟨j, rfl⟩ := (hr t).2 ⟨_, h.1.symm, h.2.symm⟩
    exact hover (fun e => h.1 (congrArg θ e)) h.2
  · have key (D' : SingularDiagram) (h' : D'.IsOver s t) : s ≠ t ∧ D' s = D' t := by
      refine ⟨?_, D'.eq_of_isOver' s t h'⟩
      rintro rfl
      exact D'.isOver_asymm' s s h' h'
    exact iff_of_false (fun h' => h (key (toDiagram d) h')) fun h' => h (key D h')

end Diagram

/-- **`GaussWord.Drawing` agrees with `Published.LongKnot.SingularDiagram.HasGaussWord`.** A drawing
is the same as a diagram of a singular long knot with a Gauss word of it. The curve, the crossings
and the word are those of the drawing. -/
noncomputable def drawingEquiv :
    Drawing ≃ {x : SingularDiagram × List (Letter ℕ) // x.1.HasGaussWord x.2} :=
  .ofBijective (fun d => ⟨(toDiagram d, d.word.map letterEquiv.symm), hasGaussWord_toDiagram d⟩)
    ⟨fun d d' h => by
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj (Subtype.mk.inj h)
      exact eq_of_toDiagram_eq h₁ (letterEquiv.symm.injective.list_map h₂),
    fun ⟨⟨D, w⟩, h⟩ => by
      obtain ⟨d, rfl, hd⟩ := exists_toDiagram_eq h
      exact ⟨d, by simp [hd]⟩⟩

/-- The equivalence takes the diagram and the word of a drawing. -/
@[simp]
theorem coe_drawingEquiv (d : Drawing) :
    (drawingEquiv d : SingularDiagram × List (Letter ℕ)) =
      (toDiagram d, d.word.map letterEquiv.symm) :=
  rfl

end Published.Links.LongKnotDrawing
