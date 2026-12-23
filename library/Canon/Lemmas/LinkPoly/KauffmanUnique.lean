/-
Uniqueness of Kauffman's invariant of regular isotopy and of the Kauffman polynomial.
-/
import Canon.LinkPoly.Kauffman
import Canon.Lemmas.LinkPoly.KauffmanPlanarForm
import Canon.Lemmas.LinkPoly.KauffmanWitness
import Canon.Lemmas.Diagram.SkeinTriples
import Canon.Lemmas.Diagram.MoveWrithe
import Canon.Lemmas.Diagram.PlanarResolve
import Canon.Lemmas.Diagram.ErasePlanar
import Canon.Lemmas.Diagram.ShadowInduction

/-!
# Uniqueness of Kauffman's invariant of regular isotopy

Two functions on diagrams that both have the properties of Kauffman's invariant of regular
isotopy, for the same parameters `a` and `z` with `z` a regular element of the ring, take the
same value on every planar diagram other than the empty one.  They agree on the diagrams of
circles without crossings, by the relation between the four diagrams at the crossing of a curl,
and the agreement is passed on along each of the operations by which a planar diagram is reduced
to diagrams with fewer crossings (`Diagram.PD.IsPlanar.shadow_induction`): the change of a
crossing, whose two smoothings have fewer crossings, the removal of a curl, the removal of a face
with two sides, and the move of a strand across a triangle.

## Main results

* `LinkPoly.IsKauffmanLambda.eq_of_isPlanar`: uniqueness of Kauffman's invariant of regular
  isotopy on the planar diagrams.
* `LinkPoly.IsKauffmanF.eq_of_isPlanar`: uniqueness of the Kauffman polynomial.
* `LinkPoly.IsKauffmanLambda.eq_unlink`: the two functions agree on the diagrams of circles
  without crossings.
* `LinkPoly.IsKauffmanLambda.eq_of_crossingChange`, `LinkPoly.IsKauffmanLambda.eq_of_addsCurl`,
  `LinkPoly.IsKauffmanLambda.eq_of_addsBigon`, `LinkPoly.IsKauffmanLambda.eq_of_flipsTriangle`:
  the four steps.
* `LinkPoly.IsQPolynomial.isKauffmanLambda`, `LinkPoly.IsKauffmanLambda.isQPolynomial`: a
  function has the properties of the Q polynomial if and only if it has those of Kauffman's
  invariant with `a = 1`.
* `Diagram.PD.Erases.numCrossings_lt`, `Diagram.PD.resolve_pos`: erasing crossings lowers the
  number of crossings, and a smoothing is never the empty diagram.
-/

namespace Diagram

namespace PD

/-- Erasing the crossings of a list that is not empty gives a diagram with fewer crossings. -/
theorem Erases.numCrossings_lt {D' D : PD} {cs : List D'.Crossing} (h : D'.Erases cs D)
    {b : D'.Crossing} (hb : b ∈ cs) : D.numCrossings < D'.numCrossings := by
  obtain ⟨f, r, -, hinj, hcs, -, -⟩ := h
  have hlt := Fintype.card_lt_of_injective_of_notMem f hinj (b := b)
    (fun ⟨x, hx⟩ => (hcs b).1 hb x hx)
  rwa [Fintype.card_fin, Fintype.card_fin] at hlt

/-- A diagram with a crossing smoothed is not the empty diagram: it has a crossing or a component
without crossings. -/
theorem resolve_pos (D : PD) (c : D.Crossing) (b : Bool) :
    0 < (D.resolve c b).numCrossings + (D.resolve c b).loops := by
  change 0 < D.numCrossings - 1 + (D.loops + D.resolveLoops c b)
  by_contra hcon
  have hn : D.numCrossings = 1 := by have := c.2; omega
  have hl : D.resolveLoops c b = 0 := by omega
  have hsub : ∀ d : D.Dart, d.1 = c := fun d => Fin.ext (by have := d.1.2; have := c.2; omega)
  unfold resolveLoops at hl
  by_cases h0 : D.edge (c, 0) = D.smooth (fun _ => b) (c, 0)
  · rw [if_pos h0] at hl
    omega
  · rw [if_neg h0, if_pos (show _ ∧ _ ∧ _ from ⟨hsub _, hsub _, h0⟩)] at hl
    omega

end PD

end Diagram

namespace LinkPoly

open Diagram

variable {R : Type*} [CommRing R]

namespace KauffmanWitness

/-- The diagram of `k` circles without crossings together with a circle with one positive
crossing. -/
def kinkLoops (k : ℕ) : PD := { kink with loops := k }

/-- The diagram of circles and of one circle with a positive crossing, and the same diagram with
the crossing changed, can be drawn on the sphere. -/
theorem isPlanar_kinkLoops (k : ℕ) :
    (kinkLoops k).IsPlanar ∧ ((kinkLoops k).crossingChange (0 : Fin 1)).IsPlanar :=
  ⟨isPlanar_kink.1, isPlanar_kink.2.1⟩

/-- The diagram of `k` circles and of one circle with a positive crossing is the diagram of
`k + 1` circles with a positive curl added. -/
theorem addsCurl_unlink_kinkLoops (k : ℕ) : PD.AddsCurl true (unlink (k + 1)) (kinkLoops k) := by
  obtain ⟨d, h1, h2, f, r, h3, h4, h5, h6, h7⟩ := addsCurl_unknot_kink
  refine ⟨d, h1, h2, f, r, ?_, h4, h5, h6, h7⟩
  change 1 = 0 + kink.closedStrands [d.1] at h3
  change k + 1 = k + kink.closedStrands [d.1]
  omega

/-- Changing the crossing of the diagram of `k` circles and of one circle with a positive crossing
gives the diagram of `k + 1` circles with a negative curl added. -/
theorem addsCurl_unlink_kinkLoops_crossingChange (k : ℕ) :
    PD.AddsCurl false (unlink (k + 1)) ((kinkLoops k).crossingChange (0 : Fin 1)) := by
  obtain ⟨d, h1, h2, f, r, h3, h4, h5, h6, h7⟩ := addsCurl_unknot_kink_crossingChange
  refine ⟨d, h1, h2, f, r, ?_, h4, h5, h6, h7⟩
  change 1 = 0 + kink.closedStrands [d.1] at h3
  change k + 1 = k + kink.closedStrands [d.1]
  omega

/-- The `A`-smoothing of the crossing of the diagram of `k` circles and of one circle with a
positive crossing has no crossing and `k + 2` circles, and its `B`-smoothing has no crossing and
`k + 1` circles. -/
theorem resolve_kinkLoops (k : ℕ) : ((kinkLoops k).resolve (0 : Fin 1) false).numCrossings = 0 ∧
    ((kinkLoops k).resolve (0 : Fin 1) false).loops = k + 2 ∧
    ((kinkLoops k).resolve (0 : Fin 1) true).numCrossings = 0 ∧
    ((kinkLoops k).resolve (0 : Fin 1) true).loops = k + 1 := by
  obtain ⟨-, h2, -, h4⟩ := resolve_kink
  change 0 + kink.resolveLoops (0 : Fin 1) false = 2 at h2
  change 0 + kink.resolveLoops (0 : Fin 1) true = 1 at h4
  refine ⟨rfl, ?_, rfl, ?_⟩
  · change k + kink.resolveLoops (0 : Fin 1) false = k + 2
    omega
  · change k + kink.resolveLoops (0 : Fin 1) true = k + 1
    omega

end KauffmanWitness

open KauffmanWitness

/-- A function with the properties of Kauffman's invariant of regular isotopy satisfies
`z Λ(U ⊔ O) = (a + a⁻¹ - z) Λ(U)` for every diagram `U` of circles without crossings, at least
one, and the diagram `U ⊔ O` with one circle more: this is the relation between the four diagrams
at the crossing of a curl on one of the circles. -/
theorem IsKauffmanLambda.mul_unlink_succ {a : Rˣ} {z : R} {Λ : PD → R}
    (h : IsKauffmanLambda a z Λ) (k : ℕ) :
    z * Λ (unlink (k + 2)) = (a + (a⁻¹ : Rˣ) - z) * Λ (unlink (k + 1)) := by
  replace h := h.planarForm
  have hK := isPlanar_kinkLoops k
  have hr := resolve_kinkLoops k
  have hp0 := PD.isPlanar_of_numCrossings_eq_zero _ hr.1
  have hp1 := PD.isPlanar_of_numCrossings_eq_zero _ hr.2.2.1
  have hq := h.2.2.2.2 _ _ _ _ hK.1 hK.2 hp0 hp1 ⟨(0 : Fin 1), rfl, rfl, rfl⟩
  rw [h.2.2.1 _ _ (isPlanar_unlink _) hK.1 (addsCurl_unlink_kinkLoops k),
    h.2.2.2.1 _ _ (isPlanar_unlink _) hK.2 (addsCurl_unlink_kinkLoops_crossingChange k),
    ← h.1 (unlink (k + 2)) _ (isPlanar_unlink _) hp0
      (Or.inl (iso_of_numCrossings_eq_zero rfl hr.1 hr.2.1.symm)),
    ← h.1 (unlink (k + 1)) _ (isPlanar_unlink _) hp1
      (Or.inl (iso_of_numCrossings_eq_zero rfl hr.2.2.1 hr.2.2.2.symm))] at hq
  linear_combination -hq

/-- Two functions with the properties of Kauffman's invariant of regular isotopy, for the same
parameters `a` and `z` with `z` regular, agree on the diagrams of circles without crossings. -/
theorem IsKauffmanLambda.eq_unlink {a : Rˣ} {z : R} (hz : IsLeftRegular z) {Λ Λ' : PD → R}
    (h : IsKauffmanLambda a z Λ) (h' : IsKauffmanLambda a z Λ') (k : ℕ) :
    Λ (unlink (k + 1)) = Λ' (unlink (k + 1)) := by
  induction k with
  | zero => rw [h.2.1 (unlink 1) rfl rfl, h'.2.1 (unlink 1) rfl rfl]
  | succ k ih =>
    exact hz (by
      change z * Λ (unlink (k + 2)) = z * Λ' (unlink (k + 2))
      rw [h.mul_unlink_succ k, h'.mul_unlink_succ k, ih])

/-- Two functions with the properties of Kauffman's invariant of regular isotopy, for the same
parameters, that agree on the two smoothings of a crossing of a planar diagram and on the diagram
with the crossing changed agree on the diagram. -/
theorem IsKauffmanLambda.eq_of_crossingChange {a : Rˣ} {z : R} {Λ Λ' : PD → R}
    (h : IsKauffmanLambda a z Λ) (h' : IsKauffmanLambda a z Λ') {D : PD} (c : D.Crossing)
    (hD : D.IsPlanar) (hres : ∀ b, (D.resolve c b).IsPlanar)
    (h0 : ∀ b, Λ (D.resolve c b) = Λ' (D.resolve c b))
    (hc : Λ (D.crossingChange c) = Λ' (D.crossingChange c)) : Λ D = Λ' D := by
  have hDc := (D.crossingChange_isPlanar_iff c).2 hD
  have hq := h.planarForm.2.2.2.2 D _ _ _ hD hDc (hres false) (hres true) ⟨c, rfl, rfl, rfl⟩
  have hq' := h'.planarForm.2.2.2.2 D _ _ _ hD hDc (hres false) (hres true) ⟨c, rfl, rfl, rfl⟩
  rw [hc, h0 false, h0 true, ← hq'] at hq
  exact add_right_cancel hq

/-- Two functions with the properties of Kauffman's invariant of regular isotopy, for the same
parameters, that agree on a planar diagram agree on the planar diagrams obtained from it by
adding a curl. -/
theorem IsKauffmanLambda.eq_of_addsCurl {a : Rˣ} {z : R} {Λ Λ' : PD → R}
    (h : IsKauffmanLambda a z Λ) (h' : IsKauffmanLambda a z Λ') {positive : Bool} {D₀ D : PD}
    (hD₀ : D₀.IsPlanar) (hD : D.IsPlanar) (hc : D₀.AddsCurl positive D) (h0 : Λ D₀ = Λ' D₀) :
    Λ D = Λ' D := by
  cases positive
  · rw [h.planarForm.2.2.2.1 D₀ D hD₀ hD hc, h'.planarForm.2.2.2.1 D₀ D hD₀ hD hc, h0]
  · rw [h.planarForm.2.2.1 D₀ D hD₀ hD hc, h'.planarForm.2.2.1 D₀ D hD₀ hD hc, h0]

/-- Two functions with the properties of Kauffman's invariant of regular isotopy, for the same
parameters, that agree on a planar diagram agree on the planar diagrams obtained from it by
pushing one strand over another. -/
theorem IsKauffmanLambda.eq_of_addsBigon {a : Rˣ} {z : R} {Λ Λ' : PD → R}
    (h : IsKauffmanLambda a z Λ) (h' : IsKauffmanLambda a z Λ') {D₀ D : PD}
    (hD₀ : D₀.IsPlanar) (hD : D.IsPlanar) (hb : D₀.AddsBigon D) (h0 : Λ D₀ = Λ' D₀) :
    Λ D = Λ' D := by
  rw [← h.planarForm.1 D₀ D hD₀ hD (Or.inr (Or.inl (PD.isOmega2_iff.2 (Or.inl hb)))),
    ← h'.planarForm.1 D₀ D hD₀ hD (Or.inr (Or.inl (PD.isOmega2_iff.2 (Or.inl hb)))), h0]

/-- Two functions with the properties of Kauffman's invariant of regular isotopy, for the same
parameters, that agree on a planar diagram agree on the planar diagrams from which it is obtained
by moving a strand across a triangle. -/
theorem IsKauffmanLambda.eq_of_flipsTriangle {a : Rˣ} {z : R} {Λ Λ' : PD → R}
    (h : IsKauffmanLambda a z Λ) (h' : IsKauffmanLambda a z Λ') {D D' : PD}
    (hD : D.IsPlanar) (hD' : D'.IsPlanar) (hf : D.FlipsTriangle D') (h0 : Λ D' = Λ' D') :
    Λ D = Λ' D := by
  rw [h.planarForm.1 D D' hD hD' (Or.inr (Or.inr (Or.inl hf))),
    h'.planarForm.1 D D' hD hD' (Or.inr (Or.inr (Or.inl hf))), h0]

/-- **Uniqueness of Kauffman's invariant of regular isotopy.**  Two functions on diagrams with the
properties of Kauffman's invariant of regular isotopy, for the same parameters `a` and `z` with
`z` regular, take the same value on every planar diagram other than the empty one.  The proof is
an induction on the number of crossings: up to changes of crossings, whose smoothings have fewer
crossings, a planar diagram with a crossing can be brought by moves of strands across triangles
to a diagram with a curl or with a face with two sides, which can be removed. -/
theorem IsKauffmanLambda.eq_of_isPlanar {a : Rˣ} {z : R} (hz : IsLeftRegular z)
    {Λ Λ' : PD → R} (h : IsKauffmanLambda a z Λ) (h' : IsKauffmanLambda a z Λ') (D : PD)
    (hD : D.IsPlanar) (hne : 0 < D.numCrossings + D.loops) : Λ D = Λ' D := by
  suffices H : ∀ (n : ℕ) (D : PD), D.numCrossings = n → D.IsPlanar →
      0 < D.numCrossings + D.loops → Λ D = Λ' D from H _ D rfl hD hne
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro D hn hD hne
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · rw [h0] at hn
    obtain ⟨k, hk⟩ : ∃ k, D.loops = k + 1 := ⟨D.loops - 1, by omega⟩
    have hiso : (unlink (k + 1)).Iso D := iso_of_numCrossings_eq_zero rfl hn hk.symm
    rw [← h.planarForm.1 _ D (isPlanar_unlink _) hD (Or.inl hiso),
      ← h'.planarForm.1 _ D (isPlanar_unlink _) hD (Or.inl hiso)]
    exact h.eq_unlink hz h' k
  · refine PD.IsPlanar.shadow_induction (E := fun D => Λ D = Λ' D) (n := n) ?_ ?_ ?_ ?_ D hD hn
      hpos
    · intro D c hD hn hE
      refine h.eq_of_crossingChange h' c hD (hD.resolve c) (fun b => ?_) hE
      exact ih (n - 1) (by omega) _ (by rw [← hn]; rfl) (hD.resolve c b) (D.resolve_pos c b)
    · intro D d hD hn hd
      obtain ⟨D₀, he, hD₀⟩ := hD.exists_erases_curl hd
      have hlt := he.numCrossings_lt List.mem_cons_self
      obtain ⟨f, r, hv⟩ := he
      have hp := hv.pos (List.nodup_singleton _) (Or.inl (by omega))
      exact h.eq_of_addsCurl h' hD₀ hD ⟨d, hd, (Bool.not_not _).symm, f, r, hv⟩
        (ih _ (by omega) D₀ rfl hD₀ (by omega))
    · intro D x y hD hn hxy h1 h2 hov
      obtain ⟨D₀, he, hD₀⟩ := hD.exists_erases_bigon hxy h1 h2
      have hlt := he.numCrossings_lt List.mem_cons_self
      obtain ⟨f, r, hv⟩ := he
      have hp := hv.pos
        (List.nodup_cons.2 ⟨fun hm => hxy (List.mem_singleton.1 hm), List.nodup_singleton _⟩)
        (Or.inl (by omega))
      exact h.eq_of_addsBigon h' hD₀ hD ⟨x, y, hxy, h1, h2, hov, f, r, hv⟩
        (ih _ (by omega) D₀ rfl hD₀ (by omega))
    · intro D x y w hD hn hxy hyw hxw h1 h2 h3 hl hE
      exact h.eq_of_flipsTriangle h' hD (hD.flipTriangle hxy hyw hxw h1 h2 h3)
        (PD.flipsTriangle_iff.2 ⟨x, y, w, hxy, hyw, hxw, h1, h2, h3, hl, PD.Iso.refl _⟩) hE

/-- **Uniqueness of the Kauffman polynomial.**  Two functions on oriented diagrams that are both
the Kauffman polynomial with parameters `a` and `z`, with `z` regular, take the same value on
every planar diagram other than the empty one. -/
theorem IsKauffmanF.eq_of_isPlanar {a : Rˣ} {z : R} (hz : IsLeftRegular z)
    {F F' : (Σ D : PD, D.Orientation) → R} (h : IsKauffmanF a z F) (h' : IsKauffmanF a z F')
    (D : PD) (o : D.Orientation) (hD : D.IsPlanar) (hne : 0 < D.numCrossings + D.loops) :
    F ⟨D, o⟩ = F' ⟨D, o⟩ := by
  obtain ⟨Λ, hΛ, hF⟩ := h
  obtain ⟨Λ', hΛ', hF'⟩ := h'
  rw [hF D o D.planar.out, hF' D o D.planar.out, hΛ.eq_of_isPlanar hz hΛ' D hD hne]

/-- The Q polynomial is Kauffman's invariant of regular isotopy for `a = 1`: a function with the
properties of the Q polynomial with parameter `z` has those of Kauffman's invariant with
parameters `1` and `z`. -/
theorem IsQPolynomial.isKauffmanLambda {z : R} {Q : PD → R} (h : IsQPolynomial z Q) :
    IsKauffmanLambda 1 z Q := by
  refine ⟨fun D D' hD hD' hm => h.1 D D' hD hD' ?_, h.2.1, fun D D' hD hD' hc => ?_,
    fun D D' hD hD' hc => ?_, h.2.2⟩
  · rcases hm with hm | hm | hm
    · exact Or.inl hm
    · exact Or.inr (Or.inr (Or.inl hm))
    · exact Or.inr (Or.inr (Or.inr hm))
  · rw [Units.val_one, one_mul]
    exact (h.1 D D' hD hD' (Or.inr (Or.inl (Or.inl ⟨true, hc⟩)))).symm
  · rw [inv_one, Units.val_one, one_mul]
    exact (h.1 D D' hD hD' (Or.inr (Or.inl (Or.inl ⟨false, hc⟩)))).symm

/-- Kauffman's invariant of regular isotopy for `a = 1` is the Q polynomial: a function with the
properties of Kauffman's invariant with parameters `1` and `z` is unchanged by curls, so it has
the properties of the Q polynomial with parameter `z`. -/
theorem IsKauffmanLambda.isQPolynomial {z : R} {Λ : PD → R} (h : IsKauffmanLambda 1 z Λ) :
    IsQPolynomial z Λ := by
  obtain ⟨hinv, hunknot, hpos, hneg, hskein⟩ := h
  have hcurl : ∀ (p : Bool) (D D' : PD), D.AddsCurl p D' → Λ D = Λ D' := by
    intro p D D' hc
    cases p
    · have e := hneg D D' D.planar.out D'.planar.out hc
      rw [inv_one, Units.val_one, one_mul] at e
      exact e.symm
    · have e := hpos D D' D.planar.out D'.planar.out hc
      rw [Units.val_one, one_mul] at e
      exact e.symm
  refine ⟨?_, hunknot, hskein⟩
  rintro D D' hD hD' (hiso | (⟨p, hp⟩ | ⟨p, hp⟩) | h2 | h3)
  · exact hinv D D' hD hD' (Or.inl hiso)
  · exact hcurl p D D' hp
  · exact (hcurl p D' D hp).symm
  · exact hinv D D' hD hD' (Or.inr (Or.inl h2))
  · exact hinv D D' hD hD' (Or.inr (Or.inr h3))

end LinkPoly
