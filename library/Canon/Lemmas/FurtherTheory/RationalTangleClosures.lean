/-
Which directions at the ends a closed rational tangle can have.
-/
import Canon.Lemmas.Diagram.RationalFraction
import Canon.Lemmas.Diagram.RationalShift
import Canon.Lemmas.FurtherTheory.RationalTangleDirections

/-!
# Directions of closed rational tangles

A closed tangle can be directed with given directions at the four ends of the tangle when the
strands of the tangle and the closing arcs both allow them.  For a rational tangle the strands are
known from the parities of its fraction `x / y`, so the possible directions are too: the closing
arcs of the denominator closure can run the same way exactly for odd `x` and opposite ways exactly
when `x` or `y` is even; for the numerator closure `x` and `y` change places.

## Main results

* `FurtherTheory.exists_orientation_closeUp_iff`: directions of a closed tangle are directions of
  the tangle that are opposite at the two ends of each closing arc.
* `FurtherTheory.exists_orientation_denominator_iff`,
  `FurtherTheory.exists_orientation_closeUp_rationalTangle_iff`: the two closures of a rational
  tangle.
-/

open Diagram Diagram.RationalJones
open Sum (inl inr)

namespace FurtherTheory

variable {T : TangleB.PD 2 2} {e₁ e₁' e₂ e₂' : Fin 2 ⊕ Fin 2} {h : [e₁, e₁', e₂, e₂'].Nodup}
  {hadj : TangleB.PD.boundaryEquiv 2 2 e₁' ≠ TangleB.PD.boundaryEquiv 2 2 e₁ + 2}
  {c : Fin 2 ⊕ Fin 2 → Fin 2 ⊕ Fin 2}

/-- When no arc of a tangle diagram joins two ends, a closure of it is read off by sending each end
to the dart joined to the end it is closed to. -/
theorem closeUp_edge (hc : c e₁ = e₁' ∧ c e₁' = e₁ ∧ c e₂ = e₂' ∧ c e₂' = e₂)
    (g : Fin 2 ⊕ Fin 2 → Fin T.numCrossings × ZMod 4) (hg : ∀ e, T.edge (inr e) = inl (g e))
    (z : (Fin T.numCrossings × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)) :
    (closeUp T e₁ e₁' e₂ e₂' h hadj).edge (Sum.elim id (fun e => g (c e)) z) =
      Sum.elim id (fun e => g (c e)) (T.edge z) := by
  obtain ⟨hc₁, hc₁', hc₂, hc₂'⟩ := hc
  have hmem := end_mem_of_nodup e₁ e₁' e₂ e₂' h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at h
  obtain ⟨⟨n₁, n₂, n₃⟩, ⟨n₄, n₅⟩, n₆⟩ := h
  set d₁ := detach T.edge (inr e₁) (inr e₁')
  let K := fun z => threadPair d₁ (inr e₂) (inr e₂') (threadPair T.edge (inr e₁) (inr e₁') z)
  have hne : ∀ x y : Fin 2 ⊕ Fin 2, T.edge (inr x) ≠ inr y := by simp [hg]
  have h₁ : ∀ e, e ≠ e₁ → e ≠ e₁' → d₁ (inr e) = inl (g e) := fun e h h' =>
    (detach_apply_of_ne_of_ne T.edge_edge (by simpa using h) (by simpa using h')
      (hne _ _) (hne _ _)).trans (hg e)
  have hK : ∀ z, K z = inl (Sum.elim id (fun e => g (c e)) z) := by
    have hstay : ∀ w, w ≠ inr e₁ → w ≠ inr e₁' →
        threadPair T.edge (inr e₁) (inr e₁') w = w := fun w h h' => threadPair_of_ne h h'
    rintro (d | e)
    · show threadPair d₁ _ _ (threadPair T.edge _ _ (inl d)) = _
      rw [hstay _ (by simp) (by simp), threadPair_of_ne (by simp) (by simp)]
      rfl
    show threadPair d₁ _ _ (threadPair T.edge _ _ (inr e)) = inl (g (c e))
    rcases hmem e with rfl | rfl | rfl | rfl
    · rw [threadPair_left (e := T.edge) (by simpa using n₁), hg,
        threadPair_of_ne (by simp) (by simp), hc₁]
    · rw [threadPair_right (e := T.edge), hg, threadPair_of_ne (by simp) (by simp), hc₁']
    · rw [hstay _ (by simpa using Ne.symm n₂) (by simpa using Ne.symm n₄),
        threadPair_left (by simpa using n₆), h₁ _ (Ne.symm n₃) (Ne.symm n₅), hc₂]
    · rw [hstay _ (by simpa using Ne.symm n₃) (by simpa using Ne.symm n₅),
        threadPair_right, h₁ _ (Ne.symm n₂) (Ne.symm n₄), hc₂']
  have h := detach_threadPair (detach_detach T.edge_edge (inr e₁) (inr e₁'))
    (detach_ne T.edge_ne _ _) (a := inr e₂) (b := inr e₂') (by simpa using n₆)
    (threadPair T.edge (inr e₁) (inr e₁') z)
  rw [detach_threadPair T.edge_edge T.edge_ne (by simpa using n₁)] at h
  have h' : detach d₁ (inr e₂) (inr e₂') (K z) = K (T.edge z) := h
  rw [hK, hK] at h'
  exact pull_eq (ι := inl) (ρ := Sum.getLeft?) (fun _ => rfl) h'

/-- When no arc of a tangle diagram joins two ends, the directions of the darts in an orientation of
a closure are the directions of the tangle that are opposite at the two ends of each closing arc. -/
theorem exists_orientation_closeUp_iff
    (hc : c e₁ = e₁' ∧ c e₁' = e₁ ∧ c e₂ = e₂' ∧ c e₂' = e₂)
    (hT : ∀ e e', T.edge (inr e) ≠ inr e') (f : Fin T.numCrossings × ZMod 4 → Bool) :
    (∃ o : (closeUp T e₁ e₁' e₂ e₂' h hadj).Orientation, o.out = f) ↔
      ∃ out, IsDirection T out ∧ (∀ d, out (inl d) = f d) ∧
        ∀ e, out (inr (c e)) = !out (inr e) := by
  have hend : ∀ e, ∃ d, T.edge (inr e) = inl d := fun e => by
    rcases h : T.edge (inr e) with d | e'
    exacts [⟨d, rfl⟩, (hT e e' h).elim]
  choose g hg using hend
  constructor
  · rintro ⟨o, rfl⟩
    let out : (Fin T.numCrossings × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → Bool := fun z =>
      o.out (Sum.elim id (fun e => g (c e)) z)
    have hout : ∀ z, out (T.edge z) = !out z := fun z =>
      (congrArg o.out (closeUp_edge hc g hg z).symm).trans (o.out_edge _)
    have hcc : ∀ e, c (c e) = e := fun e => by
      rcases end_mem_of_nodup e₁ e₁' e₂ e₂' h e with rfl | rfl | rfl | rfl <;> simp [hc]
    refine ⟨out, ⟨hout, fun i j => o.out_opp (i, j)⟩, fun d => rfl, fun e => ?_⟩
    refine Eq.trans ?_ (hout (inr e))
    rw [hg]
    exact congrArg (fun e => o.out (g e)) (hcc e)
  · rintro ⟨out, hout, hf, he⟩
    refine ⟨⟨f, fun d => ?_, fun d => ?_, fun _ => true⟩, rfl⟩
    · refine (congrArg f (closeUp_edge hc g hg (inl d))).trans ?_
      rw [← hf d, ← hout.1]
      rcases T.edge (inl d) with d' | e
      · exact (hf d').symm
      · show f (g (c e)) = out (inr e)
        rw [← hf, ← hg, hout.1, he, Bool.not_not]
    · exact (hf _).symm.trans ((hout.2 d.1 d.2).trans (congrArg (!·) (hf d)))

/-- The directions at the ends that fit a reduced fraction `x / y`: the strands join the upper two
and the lower two ends for even `x`, the left two and the right two for even `y`, and opposite ends
if `x` and `y` are odd. -/
theorem endsFit_iff {x y : ℤ} (hxy : IsCoprime x y) (nw ne sw se : Bool) :
    endsFit x y nw ne sw se = true ↔
      if Even x then ne = !nw ∧ se = !sw
      else if Even y then sw = !nw ∧ se = !ne else se = !nw ∧ sw = !ne := by
  have hx := ZMod.val_intCast (n := 12) x
  have hy := ZMod.val_intCast (n := 12) y
  have h3 : ¬ ((x : ZMod 12).val % 3 = 0 ∧ (y : ZMod 12).val % 3 = 0) := by
    obtain ⟨u, v, huv⟩ := hxy
    intro h
    have : (3 : ℤ) ∣ u * x + v * y :=
      dvd_add (Dvd.dvd.mul_left (by omega) u) (Dvd.dvd.mul_left (by omega) v)
    omega
  have h2 : ¬ (Even x ∧ Even y) := by
    obtain ⟨u, v, huv⟩ := hxy
    rintro ⟨h, h'⟩
    exact Int.not_even_one (huv ▸ (h.mul_left u).add (h'.mul_left v))
  have hx2 : (x : ZMod 12).val % 2 = 0 ↔ Even x := by rw [Int.even_iff]; omega
  have hy2 : (y : ZMod 12).val % 2 = 0 ↔ Even y := by rw [Int.even_iff]; omega
  have h3' : (!((x : ZMod 12).val % 3 == 0 && (y : ZMod 12).val % 3 == 0)) = true := by
    simpa [imp_iff_not_or] using h3
  unfold endsFit
  simp only [h3', Bool.true_and, hx2, hy2]
  split_ifs with ex ey
  · have : (y : ZMod 12).val % 2 = 1 := by
      have := mt hy2.1 fun h => h2 ⟨ex, h⟩
      omega
    simp [this]
  · simp
  · simp

/-- The directions `f` at the ends of a rational tangle come from directions of the tangle exactly
when they fit its fraction. -/
theorem exists_isDirection_rationalTangle_iff (b : List ℤ) (f : Fin 2 ⊕ Fin 2 → Bool) :
    (∃ out, IsDirection (rationalTangle b) out ∧ ∀ e, out (inr e) = f e) ↔
      endsFit (fraction b).1 (fraction b).2 (f endNW) (f endNE) (f endSW) (f endSE) = true := by
  constructor
  · rintro ⟨out, hout, hf⟩
    rw [← hf, ← hf, ← hf, ← hf]
    exact (hasClosedValue_rationalAux true b out hout).1
  · exact exists_isDirection_rationalAux true b f

/-- A closure of a rational tangle of fraction `x / y`, `x` and `y` non-zero, can be directed with
the directions `v` at the ends exactly when `v` is opposite at the two ends of each closing arc and
at the two ends of each strand. -/
theorem exists_orientation_closeUp_rationalTangle_iff
    (hc : c e₁ = e₁' ∧ c e₁' = e₁ ∧ c e₂ = e₂' ∧ c e₂' = e₂) {b : List ℤ}
    (hx : (fraction b).1 ≠ 0) (hy : (fraction b).2 ≠ 0) (v : Fin 2 ⊕ Fin 2 → Bool) :
    (∃ o : (closeUp (rationalTangle b) e₁ e₁' e₂ e₂' h hadj).Orientation,
      ∀ e d, (rationalTangle b).edge (inr e) = inl d → o.out d = v e) ↔
      (∀ e, v (c e) = !v e) ∧
        if Even (fraction b).1 then v endNE = (!v endNW) ∧ v endSE = (!v endSW)
        else if Even (fraction b).2 then v endSW = (!v endNW) ∧ v endSE = (!v endNE)
        else v endSE = (!v endNW) ∧ v endSW = (!v endNE) := by
  obtain ⟨g, hg⟩ := exists_ends_rationalTangle hx hy
  have hiff := exists_orientation_closeUp_iff (h := h) (hadj := hadj) hc
    (T := rationalTangle b) (by simp [hg])
  have hfit := (exists_isDirection_rationalTangle_iff b fun e => !v e).trans
    (endsFit_iff (isCoprime_fraction b) _ _ _ _)
  have hnot : ∀ a b : Bool, (!a) = (!!b) ↔ a = !b := by decide
  simp only [hnot] at hfit
  rw [← hfit]
  constructor
  · rintro ⟨o, ho⟩
    obtain ⟨out, hout, hf, he⟩ := (hiff _).1 ⟨o, rfl⟩
    have hv : ∀ e, out (inr e) = !v e := fun e => by
      rw [← ho e _ (hg e), ← hf, ← hg, hout.1, Bool.not_not]
    exact ⟨fun e => by simpa [hv] using he e, out, hout, hv⟩
  · rintro ⟨hv, out, hout, he⟩
    obtain ⟨o, ho⟩ := (hiff fun d => out (inl d)).2
      ⟨out, hout, fun _ => rfl, fun e => by simp [he, hv]⟩
    refine ⟨o, fun e d hd => (congrFun ho d).trans ?_⟩
    rw [← hd, hout.1, he, Bool.not_not]

/-- The denominator closure of a rational tangle of fraction `x / y`, `x` and `y` non-zero, can be
directed with the directions `v` at the ends exactly when they are opposite at the two ends of each
closing arc and, the two arcs running the same way, `x` is odd, or, running opposite ways, `x` or
`y` is even. -/
theorem exists_orientation_denominator_iff {b : List ℤ} (hx : (fraction b).1 ≠ 0)
    (hy : (fraction b).2 ≠ 0) (v : Fin 2 ⊕ Fin 2 → Bool) :
    (∃ o : (denominator (rationalTangle b)).Orientation,
      ∀ e d, (rationalTangle b).edge (inr e) = inl d → o.out d = v e) ↔
      v endSW = (!v endNW) ∧ v endSE = (!v endNE) ∧
        if v endNE = v endNW then Odd (fraction b).1
        else Even (fraction b).1 ∨ Even (fraction b).2 := by
  refine (exists_orientation_closeUp_rationalTangle_iff (c := closePair false) (by decide)
    hx hy v).trans ?_
  have hv : (∀ e, v (closePair false e) = !v e) ↔
      v endSW = (!v endNW) ∧ v endSE = (!v endNE) := by
    generalize v = v
    revert v
    decide
  rw [hv, ← Int.not_even_iff_odd]
  generalize v endNW = nw, v endNE = ne, v endSW = sw, v endSE = se
  by_cases ex : Even (fraction b).1 <;> by_cases ey : Even (fraction b).2 <;> simp only [ex, ey] <;>
    revert nw ne sw se <;> decide

end FurtherTheory
