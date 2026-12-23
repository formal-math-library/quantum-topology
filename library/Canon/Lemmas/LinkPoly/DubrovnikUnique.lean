/-
Uniqueness of the Dubrovnik form of Kauffman's invariant of regular isotopy and of the Dubrovnik
polynomial.
-/
import Canon.Lemmas.LinkPoly.KauffmanUnique

/-!
# Uniqueness of the Dubrovnik polynomial

Two functions on diagrams that both have the properties of the Dubrovnik form of Kauffman's
invariant of regular isotopy, for the same parameters `a` and `z` with `z` a regular element of
the ring, take the same value on every planar diagram other than the empty one.  They agree on
the diagrams of circles without crossings, by the rule for an added circle, and the agreement is
passed on along each of the operations by which a planar diagram is reduced to diagrams with
fewer crossings (`Diagram.PD.IsPlanar.shadow_induction`), as for Kauffman's invariant
(`LinkPoly.IsKauffmanLambda.eq_of_isPlanar`).

## Main results

* `LinkPoly.IsDubrovnik.eq_of_isPlanar`: uniqueness of the Dubrovnik form of Kauffman's invariant
  of regular isotopy on the planar diagrams.
* `LinkPoly.IsDubrovnikF.eq_of_isPlanar`: uniqueness of the Dubrovnik polynomial of oriented
  diagrams.
-/

namespace LinkPoly

open Diagram KauffmanWitness

variable {R : Type*} [CommRing R]

/-- Two functions with the properties of the Dubrovnik form of Kauffman's invariant of regular
isotopy, for the same parameters `a` and `z` with `z` regular, agree on the diagrams of circles
without crossings. -/
theorem IsDubrovnik.eq_unlink {a : Rˣ} {z : R} (hz : IsLeftRegular z) {Λ Λ' : PD → R}
    (h : IsDubrovnik a z Λ) (h' : IsDubrovnik a z Λ') (k : ℕ) :
    Λ (unlink (k + 1)) = Λ' (unlink (k + 1)) := by
  induction k with
  | zero => rw [h.2.1 (unlink 1) rfl rfl, h'.2.1 (unlink 1) rfl rfl]
  | succ k ih =>
    have hne : (unlink (k + 1)).numCrossings + (unlink (k + 1)).loops ≠ 0 := by
      change 0 + (k + 1) ≠ 0
      omega
    have h1 := h.2.2.1 (unlink (k + 1)) (PD.planar _).out hne
    have h2 := h'.2.2.1 (unlink (k + 1)) (PD.planar _).out hne
    exact hz (by
      change z * Λ (unlink (k + 1)).addLoop = z * Λ' (unlink (k + 1)).addLoop
      rw [h1, h2, ih])

/-- Two functions with the properties of the Dubrovnik form, for the same parameters, that agree
on the two smoothings of a crossing of a planar diagram and on the diagram with the crossing
changed agree on the diagram. -/
theorem IsDubrovnik.eq_of_crossingChange {a : Rˣ} {z : R} {Λ Λ' : PD → R}
    (h : IsDubrovnik a z Λ) (h' : IsDubrovnik a z Λ') {D : PD} (c : D.Crossing)
    (hD : D.IsPlanar) (hres : ∀ b, (D.resolve c b).IsPlanar)
    (h0 : ∀ b, Λ (D.resolve c b) = Λ' (D.resolve c b))
    (hc : Λ (D.crossingChange c) = Λ' (D.crossingChange c)) : Λ D = Λ' D := by
  have hDc := (D.crossingChange_isPlanar_iff c).2 hD
  have hq := h.planarForm.2.2.2.2.2 D _ _ _ hD hDc (hres false) (hres true) ⟨c, rfl, rfl, rfl⟩
  have hq' := h'.planarForm.2.2.2.2.2 D _ _ _ hD hDc (hres false) (hres true)
    ⟨c, rfl, rfl, rfl⟩
  rw [hc, h0 false, h0 true, ← hq'] at hq
  exact sub_left_injective hq

/-- Two functions with the properties of the Dubrovnik form, for the same parameters, that agree
on a planar diagram agree on the planar diagrams obtained from it by adding a curl. -/
theorem IsDubrovnik.eq_of_addsCurl {a : Rˣ} {z : R} {Λ Λ' : PD → R}
    (h : IsDubrovnik a z Λ) (h' : IsDubrovnik a z Λ') {positive : Bool} {D₀ D : PD}
    (hD₀ : D₀.IsPlanar) (hD : D.IsPlanar) (hc : D₀.AddsCurl positive D) (h0 : Λ D₀ = Λ' D₀) :
    Λ D = Λ' D := by
  cases positive
  · rw [h.planarForm.2.2.2.2.1 D₀ D hD₀ hD hc, h'.planarForm.2.2.2.2.1 D₀ D hD₀ hD hc, h0]
  · rw [h.planarForm.2.2.2.1 D₀ D hD₀ hD hc, h'.planarForm.2.2.2.1 D₀ D hD₀ hD hc, h0]

/-- Two functions with the properties of the Dubrovnik form, for the same parameters, that agree
on a planar diagram agree on the planar diagrams obtained from it by pushing one strand over
another. -/
theorem IsDubrovnik.eq_of_addsBigon {a : Rˣ} {z : R} {Λ Λ' : PD → R}
    (h : IsDubrovnik a z Λ) (h' : IsDubrovnik a z Λ') {D₀ D : PD}
    (hD₀ : D₀.IsPlanar) (hD : D.IsPlanar) (hb : D₀.AddsBigon D) (h0 : Λ D₀ = Λ' D₀) :
    Λ D = Λ' D := by
  rw [← h.planarForm.1 D₀ D hD₀ hD (Or.inr (Or.inl (PD.isOmega2_iff.2 (Or.inl hb)))),
    ← h'.planarForm.1 D₀ D hD₀ hD (Or.inr (Or.inl (PD.isOmega2_iff.2 (Or.inl hb)))), h0]

/-- Two functions with the properties of the Dubrovnik form, for the same parameters, that agree
on a planar diagram agree on the planar diagrams from which it is obtained by moving a strand
across a triangle. -/
theorem IsDubrovnik.eq_of_flipsTriangle {a : Rˣ} {z : R} {Λ Λ' : PD → R}
    (h : IsDubrovnik a z Λ) (h' : IsDubrovnik a z Λ') {D D' : PD}
    (hD : D.IsPlanar) (hD' : D'.IsPlanar) (hf : D.FlipsTriangle D') (h0 : Λ D' = Λ' D') :
    Λ D = Λ' D := by
  rw [h.planarForm.1 D D' hD hD' (Or.inr (Or.inr (Or.inl hf))),
    h'.planarForm.1 D D' hD hD' (Or.inr (Or.inr (Or.inl hf))), h0]

/-- **Uniqueness of the Dubrovnik form of Kauffman's invariant of regular isotopy.**  Two
functions on diagrams with the properties of the Dubrovnik form, for the same parameters `a` and
`z` with `z` regular, take the same value on every planar diagram other than the empty one.  The
proof is the induction on the number of crossings of `LinkPoly.IsKauffmanLambda.eq_of_isPlanar`:
up to changes of crossings, whose smoothings have fewer crossings, a planar diagram with a
crossing can be brought by moves of strands across triangles to a diagram with a curl or with a
face with two sides, which can be removed. -/
theorem IsDubrovnik.eq_of_isPlanar {a : Rˣ} {z : R} (hz : IsLeftRegular z)
    {Λ Λ' : PD → R} (h : IsDubrovnik a z Λ) (h' : IsDubrovnik a z Λ') (D : PD)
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

/-- **Uniqueness of the Dubrovnik polynomial.**  Two functions on oriented diagrams that are both
the Dubrovnik form of the Kauffman polynomial with parameters `a` and `z`, with `z` regular, take
the same value on every planar diagram other than the empty one. -/
theorem IsDubrovnikF.eq_of_isPlanar {a : Rˣ} {z : R} (hz : IsLeftRegular z)
    {F F' : (Σ D : PD, D.Orientation) → R} (h : IsDubrovnikF a z F) (h' : IsDubrovnikF a z F')
    (D : PD) (o : D.Orientation) (hD : D.IsPlanar) (hne : 0 < D.numCrossings + D.loops) :
    F ⟨D, o⟩ = F' ⟨D, o⟩ := by
  obtain ⟨Λ, hΛ, hF⟩ := h
  obtain ⟨Λ', hΛ', hF'⟩ := h'
  rw [hF D o D.planar.out, hF' D o D.planar.out, hΛ.eq_of_isPlanar hz hΛ' D hD hne]

end LinkPoly
