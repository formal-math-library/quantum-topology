import Canon.Lemmas.LinkPoly.KauffmanPlanarForm
import Canon.LinkPoly.Kauffman
import Canon.Lemmas.Braid.ClosureDiagram.Letter
import Canon.Lemmas.Braid.ClosureDiagram.Stabilise
import Canon.Lemmas.Braid.ClosureDiagram.Components
import Canon.Lemmas.Braid.ClosureDiagram.Moves
import Canon.Lemmas.Diagram.ResolveCurl

/-!
# Kauffman's invariant and its Dubrovnik form on the closures of braid words

Kauffman's invariant of regular isotopy and its Dubrovnik form are functions `Λ` on link
diagrams that do not change under the second and third Reidemeister moves, are multiplied by `a`
or `a⁻¹` when a curl is added, and satisfy a relation
`Λ(D₊) - κ Λ(D₋) = z (Λ(D₀) - κ Λ(D∞))` between the four diagrams that differ at one crossing,
with `κ = -1` for Kauffman's invariant and `κ = 1` for the Dubrovnik form.  This file computes
with such a function on the closure diagrams of braid words, and on the closure diagrams in which
one crossing is replaced by a cup and a cap, and proves the relations that make it, as a function
of the word, a trace on the algebras of Birman, Murakami and Wenzl.

## Main definitions

* `LinkPoly.IsKauffmanSkein κ a z Λ`: the common properties of the two invariants.
* `Braid.cupCapClosure v i`: the closure of the braid word `v` followed by the cup–cap tangle at
  the strand positions `i` and `i + 1`.

## Main results

* `LinkPoly.IsKauffmanSkein.apply_of_edge_eq_rot`: the values of `Λ` on the two smoothings of the
  crossing of a curl.
* `LinkPoly.IsKauffmanSkein.closureDiagram_skein`: the relation at the last letter of a word.
* `LinkPoly.IsKauffmanSkein.closureDiagram_succWord_append`,
  `LinkPoly.IsKauffmanSkein.closureDiagram_succWord`: stabilisation, and one more strand.
* `LinkPoly.IsKauffmanSkein.cupCapClosure_append_self`,
  `LinkPoly.IsKauffmanSkein.cupCapClosure_skein`: the relations above a cup–cap tangle.
-/

namespace LinkPoly

open Diagram Braid

variable {R : Type*} [CommRing R] {κ : R} {a : Rˣ} {z : R} {Λ : PD → R}

/-- The common properties of Kauffman's invariant of regular isotopy (`κ = -1`) and of its
Dubrovnik form (`κ = 1`): the function `Λ` takes the same value on two planar diagrams that
differ by a relabelling or by a second or third Reidemeister move, it is multiplied by `a` when
a positive curl is added and by `a⁻¹` when a negative curl is added, and it satisfies
`Λ(D₊) - κ Λ(D₋) = z (Λ(D₀) - κ Λ(D∞))` for every four planar diagrams which differ at one
crossing as the two crossings and the two smoothings. -/
structure IsKauffmanSkein (κ : R) (a : Rˣ) (z : R) (Λ : PD → R) : Prop where
  /-- Relabellings and the second and third Reidemeister moves. -/
  moves : ∀ D D' : PD, D.IsPlanar → D'.IsPlanar → (D.Iso D' ∨ D.IsOmega2 D' ∨ D.IsOmega3 D') →
    Λ D = Λ D'
  /-- Curls. -/
  curl : ∀ (ε : Bool) (D D' : PD), D.IsPlanar → D'.IsPlanar → D.AddsCurl ε D' →
    Λ D' = (if ε then (a : R) else ((a⁻¹ : Rˣ) : R)) * Λ D
  /-- The relation between the four diagrams at a crossing. -/
  skein : ∀ Dp Dm D0 Di : PD, Dp.IsPlanar → Dm.IsPlanar → D0.IsPlanar → Di.IsPlanar →
    PD.IsKauffmanQuadruple Dp Dm D0 Di → Λ Dp - κ * Λ Dm = z * (Λ D0 - κ * Λ Di)

/-- Kauffman's invariant of regular isotopy has the common properties with the sign `-1`. -/
theorem IsKauffmanLambda.isKauffmanSkein (h : IsKauffmanLambda a z Λ) :
    IsKauffmanSkein (-1) a z Λ where
  moves := h.planarForm.1
  curl ε D D' hD hD' hc := by
    cases ε
    · exact h.planarForm.2.2.2.1 D D' hD hD' hc
    · exact h.planarForm.2.2.1 D D' hD hD' hc
  skein Dp Dm D0 Di hp hm h0 hi hq := by
    have e := h.planarForm.2.2.2.2 Dp Dm D0 Di hp hm h0 hi hq
    linear_combination e

/-- The Dubrovnik form of Kauffman's invariant has the common properties with the sign `1`. -/
theorem IsDubrovnik.isKauffmanSkein (h : IsDubrovnik a z Λ) : IsKauffmanSkein 1 a z Λ where
  moves := h.planarForm.1
  curl ε D D' hD hD' hc := by
    cases ε
    · exact h.planarForm.2.2.2.2.1 D D' hD hD' hc
    · exact h.planarForm.2.2.2.1 D D' hD hD' hc
  skein Dp Dm D0 Di hp hm h0 hi hq := by
    have e := h.planarForm.2.2.2.2.2 Dp Dm D0 Di hp hm h0 hi hq
    linear_combination e

/-- **The two smoothings of a curl.**  Let the planar code `E` have a curl of sign `b`: an arc
joins a dart `d` to the next dart counterclockwise at the same crossing, and `d` has the label
`!b`.  Then the value of `Λ` on `E` is `a` or `a⁻¹` times its value on the smoothing that erases
the curl, and the values on the two smoothings satisfy `z Λ(E') = (a - κ a⁻¹ + κ z) Λ(E'')`,
where `E'` is the smoothing that splits a circle off. -/
theorem IsKauffmanSkein.apply_of_edge_eq_rot (hΛ : IsKauffmanSkein κ a z Λ) (hκ : κ * κ = 1)
    {E : PD} (hE : E.IsPlanar) {d : E.Dart} (hd : E.edge d = E.rot d) {b : Bool}
    (ho : E.isOver d = !b) :
    Λ E = (if b then (a : R) else ((a⁻¹ : Rˣ) : R)) * Λ (E.resolve d.1 b) ∧
      z * Λ (E.resolve d.1 (!b)) =
        ((a : R) - κ * ((a⁻¹ : Rˣ) : R) + κ * z) * Λ (E.resolve d.1 b) := by
  -- the curl of `E`
  have hc : PD.AddsCurl b (E.resolve d.1 b) E := by
    have he := E.erasesVia_resolve_curl hd
    rw [ho, Bool.not_not] at he
    exact ⟨d, hd, ho, _, _, he⟩
  -- the curl of `E` with the crossing changed
  have hE' : (E.crossingChange d.1).IsPlanar := (E.crossingChange_isPlanar_iff _).2 hE
  have ho' : (E.crossingChange d.1).isOver d = !(!b) := by
    change (if d.1 = d.1 then !E.isOver d else E.isOver d) = !(!b)
    rw [if_pos rfl, ho]
  have hc' : PD.AddsCurl (!b) (E.resolve d.1 b) (E.crossingChange d.1) := by
    have he : (E.crossingChange d.1).Erases [d.1]
        ((E.crossingChange d.1).resolve d.1 (!(E.crossingChange d.1).isOver d)) :=
      ⟨_, _, (E.crossingChange d.1).erasesVia_resolve_curl (d := d) hd⟩
    have e : (E.crossingChange d.1).resolve d.1 (!(E.crossingChange d.1).isOver d) =
        E.resolve d.1 b :=
      (congrArg (fun o => (E.crossingChange d.1).resolve d.1 (!o)) ho').trans
        ((congrArg (fun o => (E.crossingChange d.1).resolve d.1 o) (Bool.not_not (!b))).trans
          ((E.resolve_crossingChange d.1 (!b)).trans (congrArg (E.resolve d.1) (Bool.not_not b))))
    rw [e] at he
    exact ⟨d, hd, ho', he⟩
  have hq := hΛ.skein E _ _ _ hE hE' (hE.resolve d.1 false) (hE.resolve d.1 true)
    ⟨d.1, rfl, rfl, rfl⟩
  have h1 := hΛ.curl b _ _ (hE.resolve d.1 b) hE hc
  have h2 := hΛ.curl (!b) _ _ (hE.resolve d.1 b) hE' hc'
  refine ⟨h1, ?_⟩
  rw [h1, h2] at hq
  cases b
  · change z * Λ (E.resolve d.1 true) = _
    change ((a⁻¹ : Rˣ) : R) * Λ (E.resolve d.1 false) - κ * ((a : R) * Λ (E.resolve d.1 false)) =
      z * (Λ (E.resolve d.1 false) - κ * Λ (E.resolve d.1 true)) at hq
    linear_combination κ * hq - (z * Λ (E.resolve d.1 true) -
      (a : R) * Λ (E.resolve d.1 false)) * hκ
  · change z * Λ (E.resolve d.1 false) = _
    change (a : R) * Λ (E.resolve d.1 true) - κ * (((a⁻¹ : Rˣ) : R) * Λ (E.resolve d.1 true)) =
      z * (Λ (E.resolve d.1 false) - κ * Λ (E.resolve d.1 true)) at hq
    linear_combination -hq

/-- The two smoothings of a curl, the crossing of the curl being named by its place `k`: an arc
joins the dart `t` of this crossing to the dart `t + 1`, and the dart `t` has the label `!b`. -/
theorem IsKauffmanSkein.apply_of_arcAt (hΛ : IsKauffmanSkein κ a z Λ) (hκ : κ * κ = 1) {E : PD}
    (hE : E.IsPlanar) {k : ℕ} {t : ZMod 4} {b : Bool} (h : E.ArcAt k t k (t + 1))
    (ho : E.OverAt k t (!b)) :
    Λ E = (if b then (a : R) else ((a⁻¹ : Rˣ) : R)) * Λ (E.resolveAt k b) ∧
      z * Λ (E.resolveAt k (!b)) =
        ((a : R) - κ * ((a⁻¹ : Rˣ) : R) + κ * z) * Λ (E.resolveAt k b) := by
  obtain ⟨hk, _, h⟩ := h
  obtain ⟨_, ho⟩ := ho
  rw [PD.resolveAt_of_lt hk, PD.resolveAt_of_lt hk]
  exact hΛ.apply_of_edge_eq_rot hκ hE (d := (⟨k, hk⟩, t)) h ho

end LinkPoly

namespace Braid

open Diagram

variable {n : ℕ}

/-- The closure of the braid word `v` followed by the cup–cap tangle at the strand positions `i`
and `i + 1`: the closure diagram of `v ++ [(i, true)]` with the crossing of the last letter
smoothed across the strands, so that the two strands are joined by a cap above and by a cup
below. -/
def cupCapClosure (v : List (Fin (n - 1) × Bool)) (i : Fin (n - 1)) : PD :=
  (closureDiagram (v ++ [(i, true)])).resolveAt v.length true

/-- The closure of `v ++ t` followed by a cup–cap tangle, as a smoothing of the closure diagram
of `v ++ (t ++ [(i, true)])`. -/
theorem cupCapClosure_append (v t : List (Fin (n - 1) × Bool)) (i : Fin (n - 1)) :
    cupCapClosure (v ++ t) i =
      (closureDiagram (v ++ (t ++ [(i, true)]))).resolveAt (v.length + t.length) true := by
  unfold cupCapClosure
  rw [List.append_assoc, List.length_append]

end Braid

namespace LinkPoly

open Diagram Braid

variable {R : Type*} [CommRing R] {κ : R} {a : Rˣ} {z : R} {Λ : PD → R} {n : ℕ}

/-- **The relation at the last letter of a braid word.** The closures of `v σ_i`, of `v σ_i⁻¹`
and of `v`, and the closure of `v` followed by the cup–cap tangle, are four diagrams that differ
at one crossing. -/
theorem IsKauffmanSkein.closureDiagram_skein (hΛ : IsKauffmanSkein κ a z Λ)
    (v : List (Fin (n - 1) × Bool)) (i : Fin (n - 1)) :
    Λ (closureDiagram (v ++ [(i, true)])) - κ * Λ (closureDiagram (v ++ [(i, false)])) =
      z * (Λ (closureDiagram v) - κ * Λ (cupCapClosure v i)) := by
  have hD := isPlanar_closureDiagram (v ++ [(i, true)])
  have hk : v.length < (closureDiagram (v ++ [(i, true)])).numCrossings := by
    change v.length < (v ++ [(i, true)]).length
    simp
  have hq := hΛ.skein _ _ _ _ hD (hD.crossingChangeAt v.length) (hD.resolveAt v.length false)
    (hD.resolveAt v.length true)
    ⟨⟨v.length, hk⟩, PD.crossingChangeAt_of_lt hk, PD.resolveAt_of_lt hk false,
      PD.resolveAt_of_lt hk true⟩
  have e1 : (closureDiagram (v ++ [(i, true)])).crossingChangeAt v.length =
      closureDiagram (v ++ [(i, false)]) := crossingChangeAt_closureDiagram v [] i true
  have e2 : (closureDiagram (v ++ [(i, true)])).resolveAt v.length false = closureDiagram v := by
    have h := resolveAt_closureDiagram v [] i true
    rwa [List.append_nil] at h
  rw [e1, e2] at hq
  exact hq

/-- **Stabilisation.** The value of `Λ` on the closure of a braid word on `n` strands followed by
the last generator on `n + 1` strands, or by its inverse, is `a` or `a⁻¹` times its value on the
closure of the word. -/
theorem IsKauffmanSkein.closureDiagram_succWord_append (hΛ : IsKauffmanSkein κ a z Λ)
    (w : List (Fin (n - 1) × Bool)) (i : Fin (n + 1 - 1)) (hi : i.val + 1 = n) (b : Bool) :
    Λ (closureDiagram (succWord w ++ [(i, b)])) =
      (if b then (a : R) else ((a⁻¹ : Rˣ) : R)) * Λ (closureDiagram w) :=
  hΛ.curl b _ _ (isPlanar_closureDiagram _) (isPlanar_closureDiagram _)
    (Stabilise.addsCurl w i b hi)

/-- **A braid word read on one more strand.** The closure of a braid word on `n` strands, read
as a word on `n + 1` strands, has one more component without crossings, and
`z Λ(D ⊔ O) = (a - κ a⁻¹ + κ z) Λ(D)`: this is the relation at the crossing of the curl of a
stabilisation. -/
theorem IsKauffmanSkein.closureDiagram_succWord (hΛ : IsKauffmanSkein κ a z Λ)
    (w : List (Fin (n - 1) × Bool)) (i : Fin (n + 1 - 1)) (hi : i.val + 1 = n) :
    z * Λ (closureDiagram (succWord w)) =
      ((a : R) - κ * ((a⁻¹ : Rˣ) : R) + κ * z) * Λ (closureDiagram w) := by
  have hD := isPlanar_closureDiagram (succWord w ++ [(i, true)])
  have hlen : (succWord w).length = w.length := length_succWord w
  have hk : w.length < (closureDiagram (succWord w ++ [(i, true)])).numCrossings := by
    change w.length < (succWord w ++ [(i, true)]).length
    simp [hlen]
  have hq := hΛ.skein _ _ _ _ hD (hD.crossingChangeAt w.length) (hD.resolveAt w.length false)
    (hD.resolveAt w.length true)
    ⟨⟨w.length, hk⟩, PD.crossingChangeAt_of_lt hk, PD.resolveAt_of_lt hk false,
      PD.resolveAt_of_lt hk true⟩
  have e1 : (closureDiagram (succWord w ++ [(i, true)])).crossingChangeAt w.length =
      closureDiagram (succWord w ++ [(i, false)]) := by
    have h := crossingChangeAt_closureDiagram (succWord w) [] i true
    rwa [hlen] at h
  have e2 : (closureDiagram (succWord w ++ [(i, true)])).resolveAt w.length false =
      closureDiagram (succWord w) := by
    have h := resolveAt_closureDiagram (succWord w) [] i true
    rwa [List.append_nil, hlen] at h
  -- the smoothing across the strands erases the curl
  have hc : PD.AddsCurl true
      ((closureDiagram (succWord w ++ [(i, true)])).resolveAt w.length true)
      (closureDiagram (succWord w ++ [(i, true)])) := by
    have he := (closureDiagram (succWord w ++ [(i, true)])).erasesVia_resolve_curl
      (d := (Stabilise.last w i true, 0)) (Stabilise.edge_last_zero (w := w) (i := i) hi)
    rw [Stabilise.isOver_last_zero w i true, Bool.not_not] at he
    rw [PD.resolveAt_of_lt hk]
    exact ⟨(Stabilise.last w i true, 0), Stabilise.edge_last_zero hi,
      Stabilise.isOver_last_zero w i true, _, _, he⟩
  have h3 : Λ (closureDiagram (succWord w ++ [(i, true)])) =
      (a : R) * Λ ((closureDiagram (succWord w ++ [(i, true)])).resolveAt w.length true) :=
    hΛ.curl true _ _ (hD.resolveAt w.length true) hD hc
  have h4 : Λ (closureDiagram (succWord w ++ [(i, true)])) = (a : R) * Λ (closureDiagram w) :=
    hΛ.closureDiagram_succWord_append w i hi true
  have h4' : Λ (closureDiagram (succWord w ++ [(i, false)])) =
      ((a⁻¹ : Rˣ) : R) * Λ (closureDiagram w) :=
    hΛ.closureDiagram_succWord_append w i hi false
  have h5 : Λ ((closureDiagram (succWord w ++ [(i, true)])).resolveAt w.length true) =
      Λ (closureDiagram w) := a.isUnit.mul_left_cancel (h3.symm.trans h4)
  rw [e1, e2, h5, h4, h4'] at hq
  linear_combination -hq

/-- The closure of `v e_i e_i`, where `e_i` is the cup–cap tangle: the closure diagram of
`v ++ [(i, true), (i, true)]` with its last crossing smoothed across the strands has a negative
curl at the crossing before, whose smoothing along the strands gives the closure of `v e_i`. -/
theorem IsKauffmanSkein.resolveAt_closureDiagram_sq (hΛ : IsKauffmanSkein κ a z Λ)
    (hκ : κ * κ = 1) (v : List (Fin (n - 1) × Bool)) (i : Fin (n - 1)) :
    Λ ((closureDiagram (v ++ [(i, true), (i, true)])).resolveAt (v.length + 1) true) =
        ((a⁻¹ : Rˣ) : R) * Λ (cupCapClosure v i) ∧
      z * Λ (((closureDiagram (v ++ [(i, true), (i, true)])).resolveAt (v.length + 1)
          true).resolveAt v.length true) =
        ((a : R) - κ * ((a⁻¹ : Rˣ) : R) + κ * z) * Λ (cupCapClosure v i) := by
  have hD := isPlanar_closureDiagram (v ++ [(i, true), (i, true)])
  have hk : v.length + 1 < (closureDiagram (v ++ [(i, true), (i, true)])).numCrossings := by
    change v.length + 1 < (v ++ [(i, true), (i, true)]).length
    simp
  -- the arcs between the two last crossings
  have A1 : (closureDiagram (v ++ [(i, true), (i, true)])).ArcAt (v.length + 0) 3
      (v.length + 1) 2 :=
    arcAt_closureDiagram_tail v [(i, true), (i, true)] (k := 0) (k' := 1) (p := i.val)
      (by omega) (by simp) false false rfl rfl (fun l _ h1 h2 => by omega)
  have A2 : (closureDiagram (v ++ [(i, true), (i, true)])).ArcAt (v.length + 0) 0
      (v.length + 1) 1 :=
    arcAt_closureDiagram_tail v [(i, true), (i, true)] (k := 0) (k' := 1) (p := i.val + 1)
      (by omega) (by simp) true true rfl rfl (fun l _ h1 h2 => by omega)
  have O1 : (closureDiagram (v ++ [(i, true), (i, true)])).OverAt (v.length + 1) 2 false :=
    overAt_closureDiagram_tail v [(i, true), (i, true)] (k := 1) (by simp) 2 rfl
  have O0 : (closureDiagram (v ++ [(i, true), (i, true)])).OverAt (v.length + 0) 3 true :=
    overAt_closureDiagram_tail v [(i, true), (i, true)] (k := 0) (by simp) 3 rfl
  -- the curl
  have C : ((closureDiagram (v ++ [(i, true), (i, true)])).resolveAt (v.length + 1)
      true).ArcAt v.length 3 v.length (3 + 1) :=
    A1.resolveAt_through O1 true rfl A2.symm (by omega) (by omega)
  have OC : ((closureDiagram (v ++ [(i, true), (i, true)])).resolveAt (v.length + 1)
      true).OverAt v.length 3 (!false) := O0.resolveAt true (by omega)
  have key := hΛ.apply_of_arcAt hκ (hD.resolveAt (v.length + 1) true) C OC
  -- the smoothing of the curl along the strands
  have e : ((closureDiagram (v ++ [(i, true), (i, true)])).resolveAt (v.length + 1)
      true).resolveAt v.length false = cupCapClosure v i := by
    rw [PD.resolveAt_resolveAt (Nat.lt_succ_self _) hk false true]
    have h := resolveAt_closureDiagram v [(i, true)] i true
    change (closureDiagram (v ++ [(i, true), (i, true)])).resolveAt v.length false =
      closureDiagram (v ++ [(i, true)]) at h
    rw [h]
    rfl
  rw [e] at key
  exact key

/-- **A crossing above a cup–cap tangle is a curl.** The value of `Λ` on the closure of
`v σ_i e_i` is `a⁻¹` times its value on the closure of `v e_i`. -/
theorem IsKauffmanSkein.cupCapClosure_append_self (hΛ : IsKauffmanSkein κ a z Λ)
    (hκ : κ * κ = 1) (v : List (Fin (n - 1) × Bool)) (i : Fin (n - 1)) :
    Λ (cupCapClosure (v ++ [(i, true)]) i) = ((a⁻¹ : Rˣ) : R) * Λ (cupCapClosure v i) := by
  rw [cupCapClosure_append]
  exact (hΛ.resolveAt_closureDiagram_sq hκ v i).1

/-- **A crossing between two cup–cap tangles at a neighbouring position is a curl.** Let `j` be
`i + 1` or `i - 1`.  In the closure diagram of `v ++ [(i, true), (j, c), (i, true)]` with the
first and the last of these three crossings smoothed across the strands, the crossing of the
letter `(j, c)` is a curl, positive if `c` is true, and the value of `Λ` on this code is `a` or
`a⁻¹` times its value on the closure of `v e_i`. -/
theorem IsKauffmanSkein.resolveAt_closureDiagram_curl (hΛ : IsKauffmanSkein κ a z Λ)
    (hκ : κ * κ = 1) (hreg : IsLeftRegular ((a : R) - κ * ((a⁻¹ : Rˣ) : R) + κ * z))
    (v : List (Fin (n - 1) × Bool)) (i j : Fin (n - 1)) (c : Bool)
    (hij : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    Λ (((closureDiagram (v ++ [(i, true), (j, c), (i, true)])).resolveAt (v.length + 2)
        true).resolveAt v.length true) =
      (if c then (a : R) else ((a⁻¹ : Rˣ) : R)) * Λ (cupCapClosure v i) := by
  have hD := isPlanar_closureDiagram (v ++ [(i, true), (j, c), (i, true)])
  have hk : v.length + 2 < (closureDiagram (v ++ [(i, true), (j, c), (i, true)])).numCrossings := by
    change v.length + 2 < (v ++ [(i, true), (j, c), (i, true)]).length
    simp
  have hHH := (hD.resolveAt (v.length + 2) true).resolveAt v.length true
  -- the labels at the two smoothed crossings
  have O2 : (closureDiagram (v ++ [(i, true), (j, c), (i, true)])).OverAt (v.length + 2) 2
      false :=
    overAt_closureDiagram_tail v [(i, true), (j, c), (i, true)] (k := 2) (by simp) 2 rfl
  have O0 : ((closureDiagram (v ++ [(i, true), (j, c), (i, true)])).resolveAt (v.length + 2)
      true).OverAt v.length 0 false :=
    (overAt_closureDiagram_tail v [(i, true), (j, c), (i, true)] (k := 0) (by simp) 0
      rfl).resolveAt true (by omega)
  -- the curl at the crossing of the letter `(j, c)`
  have key : ∃ t : ZMod 4,
      (((closureDiagram (v ++ [(i, true), (j, c), (i, true)])).resolveAt (v.length + 2)
        true).resolveAt v.length true).ArcAt v.length t v.length (t + 1) ∧
      (((closureDiagram (v ++ [(i, true), (j, c), (i, true)])).resolveAt (v.length + 2)
        true).resolveAt v.length true).OverAt v.length t (!c) := by
    rcases hij with hij | hij
    · -- `j = i + 1`: the curl is on the left of the crossing
      have B1 : (closureDiagram (v ++ [(i, true), (j, c), (i, true)])).ArcAt (v.length + 0) 0
          (v.length + 1) 2 :=
        arcAt_closureDiagram_tail v [(i, true), (j, c), (i, true)] (k := 0) (k' := 1)
          (p := i.val + 1) (by omega) (by simp) true false rfl hij.symm
          (fun l _ h1 h2 => by omega)
      have B2 : (closureDiagram (v ++ [(i, true), (j, c), (i, true)])).ArcAt (v.length + 0) 3
          (v.length + 2) 2 :=
        arcAt_closureDiagram_tail v [(i, true), (j, c), (i, true)] (k := 0) (k' := 2)
          (p := i.val) (by omega) (by simp) false false rfl rfl
          (fun l _ h1 h2 => by
            obtain rfl : l = 1 := by omega
            change i.val ≠ j.val ∧ i.val ≠ j.val + 1
            omega)
      have B3 : (closureDiagram (v ++ [(i, true), (j, c), (i, true)])).ArcAt (v.length + 1) 3
          (v.length + 2) 1 :=
        arcAt_closureDiagram_tail v [(i, true), (j, c), (i, true)] (k := 1) (k' := 2)
          (p := i.val + 1) (by omega) (by simp) false true hij.symm rfl
          (fun l _ h1 h2 => by omega)
      have C1 : ((closureDiagram (v ++ [(i, true), (j, c), (i, true)])).resolveAt (v.length + 2)
          true).ArcAt (v.length + 1) 2 v.length 0 :=
        B1.symm.resolveAt true (by omega) (by omega)
      have C2 : ((closureDiagram (v ++ [(i, true), (j, c), (i, true)])).resolveAt (v.length + 2)
          true).ArcAt v.length 3 (v.length + 1) 3 :=
        B2.resolveAt_through O2 true rfl B3.symm (by omega) (by omega)
      have C : (((closureDiagram (v ++ [(i, true), (j, c), (i, true)])).resolveAt (v.length + 2)
          true).resolveAt v.length true).ArcAt v.length 2 v.length (2 + 1) :=
        C1.resolveAt_through O0 true rfl C2 (by omega) (by omega)
      exact ⟨2, C, ((overAt_closureDiagram_tail v [(i, true), (j, c), (i, true)] (k := 1)
        (by simp) 2 (by cases c <;> rfl)).resolveAt (l := v.length + 1) true
          (by omega)).resolveAt true (by omega)⟩
    · -- `i = j + 1`: the curl is on the right of the crossing
      have B1 : (closureDiagram (v ++ [(i, true), (j, c), (i, true)])).ArcAt (v.length + 1) 0
          (v.length + 2) 2 :=
        arcAt_closureDiagram_tail v [(i, true), (j, c), (i, true)] (k := 1) (k' := 2)
          (p := i.val) (by omega) (by simp) true false hij rfl
          (fun l _ h1 h2 => by omega)
      have B2 : (closureDiagram (v ++ [(i, true), (j, c), (i, true)])).ArcAt (v.length + 0) 0
          (v.length + 2) 1 :=
        arcAt_closureDiagram_tail v [(i, true), (j, c), (i, true)] (k := 0) (k' := 2)
          (p := i.val + 1) (by omega) (by simp) true true rfl rfl
          (fun l _ h1 h2 => by
            obtain rfl : l = 1 := by omega
            change i.val + 1 ≠ j.val ∧ i.val + 1 ≠ j.val + 1
            omega)
      have B3 : (closureDiagram (v ++ [(i, true), (j, c), (i, true)])).ArcAt (v.length + 0) 3
          (v.length + 1) 1 :=
        arcAt_closureDiagram_tail v [(i, true), (j, c), (i, true)] (k := 0) (k' := 1)
          (p := i.val) (by omega) (by simp) false true rfl hij
          (fun l _ h1 h2 => by omega)
      have C1 : ((closureDiagram (v ++ [(i, true), (j, c), (i, true)])).resolveAt (v.length + 2)
          true).ArcAt (v.length + 1) 0 v.length 0 :=
        B1.resolveAt_through O2 true rfl B2.symm (by omega) (by omega)
      have C2 : ((closureDiagram (v ++ [(i, true), (j, c), (i, true)])).resolveAt (v.length + 2)
          true).ArcAt v.length 3 (v.length + 1) 1 :=
        B3.resolveAt true (by omega) (by omega)
      have C : (((closureDiagram (v ++ [(i, true), (j, c), (i, true)])).resolveAt (v.length + 2)
          true).resolveAt v.length true).ArcAt v.length 0 v.length (0 + 1) :=
        C1.resolveAt_through O0 true rfl C2 (by omega) (by omega)
      exact ⟨0, C, ((overAt_closureDiagram_tail v [(i, true), (j, c), (i, true)] (k := 1)
        (by simp) 0 (by cases c <;> rfl)).resolveAt (l := v.length + 1) true
          (by omega)).resolveAt true (by omega)⟩
  obtain ⟨t, hArc, hOver⟩ := key
  obtain ⟨h1, h2⟩ := hΛ.apply_of_arcAt hκ hHH hArc hOver
  -- the other smoothing of the curl is the closure of `v e_i e_i`
  have e : (((closureDiagram (v ++ [(i, true), (j, c), (i, true)])).resolveAt (v.length + 2)
      true).resolveAt v.length true).resolveAt v.length (!c) =
      ((closureDiagram (v ++ [(i, true), (i, true)])).resolveAt (v.length + 1)
        true).resolveAt v.length true := by
    have hk1 : v.length + 1 <
        (closureDiagram (v ++ [(i, true), (j, c), (i, true)])).numCrossings := by omega
    have hkY : v.length + 1 < ((closureDiagram (v ++ [(i, true), (j, c), (i, true)])).resolveAt
        v.length true).numCrossings := by
      rw [PD.numCrossings_resolveAt (by omega)]
      omega
    have hk2 : v.length + 1 < (closureDiagram (v ++ [(i, true), (i, true)])).numCrossings := by
      change v.length + 1 < (v ++ [(i, true), (i, true)]).length
      simp
    have h3 := resolveAt_closureDiagram (v ++ [(i, true)]) [(i, true)] j c
    rw [List.append_assoc, List.append_assoc, List.length_append] at h3
    change (closureDiagram (v ++ [(i, true), (j, c), (i, true)])).resolveAt (v.length + 1) (!c) =
      closureDiagram (v ++ [(i, true), (i, true)]) at h3
    rw [PD.resolveAt_resolveAt (show v.length < v.length + 2 by omega) hk true true]
    change ((((closureDiagram (v ++ [(i, true), (j, c), (i, true)])).resolveAt v.length
      true).resolveAt (v.length + 1) true).resolveAt v.length (!c)) = _
    rw [PD.resolveAt_resolveAt (Nat.lt_succ_self _) hkY (!c) true]
    change ((((closureDiagram (v ++ [(i, true), (j, c), (i, true)])).resolveAt v.length
      true).resolveAt (v.length + 1 - 1) (!c)).resolveAt v.length true) = _
    rw [← PD.resolveAt_resolveAt (Nat.lt_succ_self _) hk1 true (!c), h3,
      PD.resolveAt_resolveAt (Nat.lt_succ_self _) hk2 true true]
    rfl
  rw [e, (hΛ.resolveAt_closureDiagram_sq hκ v i).2] at h2
  rw [h1, hreg h2.symm]

/-- **The relation at a crossing above a cup–cap tangle.** For `j` equal to `i + 1` or `i - 1`,
the closures of `v σ_i^{±1} σ_j^c e_i`, of `v σ_j^c e_i` and of `v e_i` satisfy the relation of
the four diagrams at the crossing of `σ_i^{±1}`, the fourth diagram being the closure of
`v e_i σ_j^c e_i`, which is that of `v e_i` with a curl. -/
theorem IsKauffmanSkein.cupCapClosure_skein (hΛ : IsKauffmanSkein κ a z Λ) (hκ : κ * κ = 1)
    (hreg : IsLeftRegular ((a : R) - κ * ((a⁻¹ : Rˣ) : R) + κ * z))
    (v : List (Fin (n - 1) × Bool)) (i j : Fin (n - 1)) (c : Bool)
    (hij : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    Λ (cupCapClosure (v ++ [(i, true), (j, c)]) i) -
        κ * Λ (cupCapClosure (v ++ [(i, false), (j, c)]) i) =
      z * (Λ (cupCapClosure (v ++ [(j, c)]) i) -
        κ * ((if c then (a : R) else ((a⁻¹ : Rˣ) : R)) * Λ (cupCapClosure v i))) := by
  have hD := isPlanar_closureDiagram (v ++ [(i, true), (j, c), (i, true)])
  have hk : v.length + 2 < (closureDiagram (v ++ [(i, true), (j, c), (i, true)])).numCrossings := by
    change v.length + 2 < (v ++ [(i, true), (j, c), (i, true)]).length
    simp
  have hE := hD.resolveAt (v.length + 2) true
  have hkE : v.length < ((closureDiagram (v ++ [(i, true), (j, c), (i, true)])).resolveAt
      (v.length + 2) true).numCrossings := by
    rw [PD.numCrossings_resolveAt hk]
    omega
  have hq := hΛ.skein _ _ _ _ hE (hE.crossingChangeAt v.length) (hE.resolveAt v.length false)
    (hE.resolveAt v.length true)
    ⟨⟨v.length, hkE⟩, PD.crossingChangeAt_of_lt hkE, PD.resolveAt_of_lt hkE false,
      PD.resolveAt_of_lt hkE true⟩
  have e1 : ((closureDiagram (v ++ [(i, true), (j, c), (i, true)])).resolveAt (v.length + 2)
      true).crossingChangeAt v.length =
      (closureDiagram (v ++ [(i, false), (j, c), (i, true)])).resolveAt (v.length + 2) true := by
    rw [PD.crossingChangeAt_resolveAt (show v.length < v.length + 2 by omega) hk true]
    have h := crossingChangeAt_closureDiagram v [(j, c), (i, true)] i true
    change (closureDiagram (v ++ [(i, true), (j, c), (i, true)])).crossingChangeAt v.length =
      closureDiagram (v ++ [(i, false), (j, c), (i, true)]) at h
    rw [h]
  have e2 : ((closureDiagram (v ++ [(i, true), (j, c), (i, true)])).resolveAt (v.length + 2)
      true).resolveAt v.length false =
      (closureDiagram (v ++ [(j, c), (i, true)])).resolveAt (v.length + 1) true := by
    rw [PD.resolveAt_resolveAt (show v.length < v.length + 2 by omega) hk false true]
    have h := resolveAt_closureDiagram v [(j, c), (i, true)] i true
    change (closureDiagram (v ++ [(i, true), (j, c), (i, true)])).resolveAt v.length false =
      closureDiagram (v ++ [(j, c), (i, true)]) at h
    rw [h]
    rfl
  rw [e1, e2, hΛ.resolveAt_closureDiagram_curl hκ hreg v i j c hij] at hq
  have h1 : cupCapClosure (v ++ [(i, true), (j, c)]) i =
      (closureDiagram (v ++ [(i, true), (j, c), (i, true)])).resolveAt (v.length + 2) true :=
    cupCapClosure_append v _ i
  have h2 : cupCapClosure (v ++ [(i, false), (j, c)]) i =
      (closureDiagram (v ++ [(i, false), (j, c), (i, true)])).resolveAt (v.length + 2) true :=
    cupCapClosure_append v _ i
  have h3 : cupCapClosure (v ++ [(j, c)]) i =
      (closureDiagram (v ++ [(j, c), (i, true)])).resolveAt (v.length + 1) true :=
    cupCapClosure_append v _ i
  rw [h1, h2, h3]
  exact hq

end LinkPoly
