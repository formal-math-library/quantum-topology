import Canon.ChordDiagram.FourTermLaw
import Canon.Lemmas.SharedLemmasB.ChordCodes
import Canon.Lemmas.FiniteTypeBound.RegularSpanning

/-!
# The four-term relations on linear chord diagrams and on Gauss codes

`LinearChordDiagram.SatisfiesFourTerm` is stated for functions of chord diagrams on a line, the
official `ChordDiagram.SatisfiesFourTermRelations` for functions of the chord diagrams with `n`
chords on a circle, given by Gauss codes.  A function on the circle satisfies the official relations
exactly when the function of the closures of linear diagrams satisfies those on the line.
-/

noncomputable section

namespace Published3.Links.FourTerm

open ChordDiagram SharedLemmasB.ChordCodes
open LinearChordDiagram (posWithout)

/-- The chord diagram on the circle obtained by closing a linear chord diagram up. -/
def closure (D : LinearChordDiagram) : OnCircles 1 :=
  OnCircles.mk _ (LinearChordDiagram.isCode_namedWord D.isNaming_min)

/-- Every Gauss code that reads a linear chord diagram is a code of its closure. -/
theorem mk_eq_closure {w : Fin 1 → List ℕ} {D : LinearChordDiagram} (h : Reads w D)
    (hw : IsCode w) : OnCircles.mk w hw = closure D := by
  set v := D.namedWord fun j => min j (D.pair j) with hv
  have h' : Reads v D := reads_namedWord D.isNaming_min
  have hl : (w 0).length = (v 0).length := h.1.trans h'.1.symm
  have hwv : ∀ i < (w 0).length, ∀ j < (w 0).length,
      ((w 0)[i]? = (w 0)[j]? ↔ (v 0)[i]? = (v 0)[j]?) := fun i hi j hj => by
    rw [h.1] at hi hj
    rw [h.2 i hi j hj, h'.2 i hi j hj]
  let g : ℕ → ℕ := fun a => (v 0).getD ((w 0).idxOf a) 0
  have hg : ∀ a (ha : a ∈ w 0), (v 0)[(w 0).idxOf a]? = some (g a) ∧
      (w 0)[(w 0).idxOf a]? = some a := fun a ha => by
    have hi := List.idxOf_lt_length_of_mem ha
    have hi' : (w 0).idxOf a < (v 0).length := hl ▸ hi
    exact ⟨by simp [g, List.getD_eq_getElem?_getD, hi'], by simp [hi]⟩
  have hinj : ∀ a ∈ flat w, ∀ b ∈ flat w, g a = g b → a = b := fun a ha b hb hab => by
    rw [flat_fin_one] at ha hb
    have := (hwv _ (List.idxOf_lt_length_of_mem ha) _ (List.idxOf_lt_length_of_mem hb)).2
      (by rw [(hg a ha).1, (hg b hb).1, hab])
    rw [(hg a ha).2, (hg b hb).2] at this
    exact Option.some.inj this
  have hmap : v = fun c => (w c).map g := funext fun c => by
    obtain rfl : c = 0 := Subsingleton.elim c 0
    refine List.ext_getElem (by simp [hl]) fun j h1 h2 => ?_
    have hj : j < (w 0).length := by simpa using h2
    have hm := List.getElem_mem hj
    have := (hwv _ (List.idxOf_lt_length_of_mem hm) j hj).1
      (by rw [(hg _ hm).2, List.getElem?_eq_getElem hj])
    rw [(hg _ hm).1, List.getElem?_eq_getElem h1] at this
    simpa using (Option.some.inj this).symm
  have key : ∀ (u : Fin 1 → List ℕ) (hu : IsCode u), u = (fun c => (w c).map g) →
      OnCircles.mk u hu = OnCircles.mk w hw := by
    rintro u hu rfl
    exact OnCircles.mk_map hw g hinj
  exact (key v _ hmap).symm

/-- The closure has as many chords as the linear diagram. -/
theorem order_closure (D : LinearChordDiagram) : (closure D).order = D.degree := by
  rw [closure, OnCircles.order_mk, Fin.sum_univ_one, LinearChordDiagram.namedWord, List.length_map,
    List.length_range, Nat.mul_div_cancel_left _ two_pos]

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The function of linear chord diagrams that gives a diagram with `n` chords the value of `f` at
its closure, and every other diagram the value zero. -/
def onLine (f : {D : OnCircles 1 // D.order = n} → R) (D : LinearChordDiagram) : R :=
  if h : D.degree = n then f ⟨closure D, (order_closure D).trans h⟩ else 0

/-- The value at the closure of a linear diagram whose word, and hence whose closure, is known. -/
theorem onLine_eq (f : {D : OnCircles 1 // D.order = n} → R) {w : Fin 1 → List ℕ}
    {D : LinearChordDiagram} (h : Reads w D) (E : {D : OnCircles 1 // D.order = n})
    (hw : IsCode w) (hE : E.1 = OnCircles.mk w hw) : onLine f D = f E := by
  have hc : closure D = E.1 := (mk_eq_closure h hw).symm.trans hE.symm
  have hn : D.degree = n := by rw [← order_closure, hc, E.2]
  rw [onLine, dif_pos hn]
  exact congrArg f (Subtype.ext hc)

/-- **Four-term relations.** A function of the chord diagrams with `n` chords on a circle satisfies
the official four-term relations exactly when the function of the closures of the linear chord
diagrams with `n` chords satisfies the relations of the proofs. -/
theorem satisfiesFourTerm_agreement (f : {D : OnCircles 1 // D.order = n} → R) :
    LinearChordDiagram.SatisfiesFourTerm (onLine f) ↔ SatisfiesFourTermRelations f := by
  constructor
  · rintro hf D₁ D₂ D₃ D₄ ⟨w, a, b, i₁, i₂, h₁, h₂, h₃, h₄, ha₁, ha₂, hne, e₁, e₂, e₃, e₄⟩
    obtain ⟨D, hD⟩ := exists_reads h₁
    have hi₁ : i₁ < (w 0).length := (List.getElem?_eq_some_iff.1 ha₁).1
    have hi₂ : i₂ < (w 0).length := (List.getElem?_eq_some_iff.1 ha₂).1
    have hl : (w 0).length + 1 = 2 * D.degree := by
      rw [← hD.1, insertAt, Function.update_self, List.length_insertIdx_of_le_length (by omega)]
    have hp : posWithout i₁ (D.pair (i₁ + 1)) = i₂ ∧ D.pair (i₁ + 1) ≠ i₁ := by
      have hr : D.pair (i₁ + 1) = if i₂ < i₁ then i₂ else i₂ + 1 := by
        refine (((hD.2 (i₁ + 1) (by omega) _ (by split_ifs <;> omega)).1 ?_).resolve_left
          (by split_ifs <;> omega)).symm
        simp only [insertAt, Function.update_self]
        rw [List.getElem?_insertIdx_of_gt (by omega), Nat.add_sub_cancel, ha₁]
        split_ifs with h
        · rw [List.getElem?_insertIdx_of_lt h, ha₂]
        · rw [List.getElem?_insertIdx_of_gt (by omega), Nat.add_sub_cancel, ha₂]
      rw [hr, posWithout]
      split_ifs <;> omega
    have h := hf D i₁ (i₁ + 1) (by omega) (by omega) (by omega) hp.2
    rw [hp.1, show posWithout i₁ (i₁ + 1) = i₁ by simp [posWithout]] at h
    rwa [onLine_eq f (hD.moveFoot (t := i₁) (by omega) (by omega)) D₁ h₁ e₁,
      onLine_eq f (hD.moveFoot (t := i₁ + 1) (by omega) (by omega)) D₂ h₂ e₂,
      onLine_eq f (hD.moveFoot (t := i₂) (by omega) (by omega)) D₃ h₃ e₃,
      onLine_eq f (hD.moveFoot (t := i₂ + 1) (by omega) (by omega)) D₄ h₄ e₄] at h
  · intro hf D i p hi hp hpi hqi
    by_cases hn : D.degree = n
    swap
    · simp [onLine, LinearChordDiagram.degree_moveFoot, hn]
    set g : ℕ → ℕ := fun j => min j (D.pair j) with hg
    let w : Fin 1 → List ℕ := fun _ => ((List.range (2 * D.degree)).map g).eraseIdx i
    have hget : ∀ x, x < 2 * D.degree → x ≠ i → (w 0)[posWithout i x]? = some (g x) := by
      intro x hx hxi
      simp only [w, posWithout]
      split_ifs with hlt
      · rw [List.getElem?_eraseIdx_of_lt hlt, List.getElem?_map, List.getElem?_range hx]
        rfl
      · rw [List.getElem?_eraseIdx_of_ge (by omega), List.getElem?_map,
          List.getElem?_range (by omega), Nat.sub_add_cancel (by omega)]
        rfl
    have hD : Reads (insertAt w 0 i (g i)) D := by
      convert reads_namedWord D.isNaming_min using 1
      funext c
      obtain rfl : c = 0 := Subsingleton.elim c 0
      rw [insertAt, Function.update_self]
      have h := List.insertIdx_eraseIdx_getElem (l := (List.range (2 * D.degree)).map g) (n := i)
        (by simpa using hi)
      rwa [List.getElem_map, List.getElem_range] at h
    have hq := D.pair_lt_numFeet hp
    have key : ∀ t (ht : t < 2 * D.degree), ∃ E : {D : OnCircles 1 // D.order = n},
        E.1 = OnCircles.mk _ (hD.moveFoot hi ht).isCode ∧ onLine f (D.moveFoot i t) = f E :=
      fun t ht => ⟨⟨OnCircles.mk _ (hD.moveFoot hi ht).isCode,
        (congrArg OnCircles.order (mk_eq_closure (hD.moveFoot hi ht) _)).trans
          ((order_closure _).trans hn)⟩, rfl,
        onLine_eq f (hD.moveFoot hi ht) _ (hD.moveFoot hi ht).isCode rfl⟩
    have hb : ∀ x < 2 * D.degree, x ≠ i → posWithout i x + 1 < 2 * D.degree := fun x hx hxi => by
      unfold posWithout
      split_ifs <;> omega
    obtain ⟨E₁, h₁, e₁⟩ := key _ (Nat.lt_of_succ_lt (hb p hp hpi))
    obtain ⟨E₂, h₂, e₂⟩ := key _ (hb p hp hpi)
    obtain ⟨E₃, h₃, e₃⟩ := key _ (Nat.lt_of_succ_lt (hb _ hq hqi))
    obtain ⟨E₄, h₄, e₄⟩ := key _ (hb _ hq hqi)
    rw [e₁, e₂, e₃, e₄]
    refine hf E₁ E₂ E₃ E₄ ⟨w, g p, g i, _, _, _, _, _, _, hget p hp hpi, ?_, ?_, h₁, h₂, h₃, h₄⟩
    · rw [hget _ hq hqi, hg]
      simp only [D.pair_pair, min_comm]
    · have := D.pair_ne_of_lt hp
      unfold posWithout
      split_ifs <;> omega

end Published3.Links.FourTerm
