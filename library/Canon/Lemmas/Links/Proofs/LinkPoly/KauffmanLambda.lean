import Canon.Lemmas.Links.Proofs.Diagram.CodeMoves
import Canon.Other.Proofs.KnotPolynomial.Kauffman
import Canon.LinkPoly.Kauffman
import Canon.Lemmas.Diagram.KinkedUnlink

/-!
# Kauffman's invariant of regular isotopy, in two forms

Kauffman's invariant `Λ` of unoriented link diagrams is described in the library as a function on
the codes `Diagram.PD` (`LinkPoly.IsKauffmanLambda`) and as a function on the codes
`Canon.UnorientedDiagram` (`Canon.IsKauffmanLambda`). The second kind of codes also has codes that
are not planar. There, and on the code without components, the second description fixes the value
`0`; the first one says nothing about the code without components. This is the only difference.

## Main results

* `Published.Links.LinkPoly.isKauffmanLambda_iff`: a function on `Canon.UnorientedDiagram` is
  Kauffman's invariant exactly when it is so on the codes `Diagram.PD` and vanishes outside the
  planar codes with a component.
* `Published.Links.LinkPoly.isKauffmanLambda_extend_iff`: a function on `Diagram.PD` is Kauffman's
  invariant exactly when it does not depend on the labels and its extension by `0` to
  `Canon.UnorientedDiagram` is.
-/

namespace Published.Links.LinkPoly

open _root_.Diagram _root_.Diagram.PD Published.Links.Diagram
open Canon (UnorientedDiagram)

variable {R : Type*} [CommRing R] {a : Rˣ} {z : R}

/-- A code without crossings and with one circle is the code of a circle. -/
theorem isIso_circles_one {P : PD} (h₀ : P.numCrossings = 0) (h₁ : P.loops = 1) :
    P.toUnoriented.IsIso (.circles 1) :=
  ⟨h₁, finCongr h₀, fun _ => false, fun x => (Fin.cast h₀ x.1).elim0⟩

/-- Kauffman's invariant of numbered codes is Kauffman's invariant of codes with labelled darts. -/
theorem isKauffmanLambda_toUnoriented {Φ : UnorientedDiagram → R}
    (h : Canon.IsKauffmanLambda a z Φ) :
    _root_.LinkPoly.IsKauffmanLambda a z fun P => Φ P.toUnoriented := by
  have hiso : ∀ (P : PD) (D : UnorientedDiagram), P.toUnoriented.IsIso D →
      Φ P.toUnoriented = Φ D := fun P D hi =>
    h.invariant _ _ P.isPlanar_toUnoriented (hi.isPlanar_iff.1 P.isPlanar_toUnoriented) (.inl hi)
  have h2 : ∀ P Q : PD, AddsBigon Q P → Φ Q.toUnoriented = Φ P.toUnoriented := fun P Q hb => by
    obtain ⟨E, hE, hm⟩ := addsBigon_iff.1 hb
    exact (hiso Q E hE).trans (h.invariant _ _ P.isPlanar_toUnoriented
      (hE.isPlanar_iff.1 Q.isPlanar_toUnoriented) (.inr (.inl hm))).symm
  have h3 : ∀ P Q : PD, P.FlipsTriangle Q → Φ P.toUnoriented = Φ Q.toUnoriented := fun P Q hb => by
    obtain ⟨E, hE, hm⟩ := flipsTriangle_iff_isReidemeisterThree.1 hb
    exact (h.invariant _ _ P.isPlanar_toUnoriented
      (hE.isPlanar_iff.1 Q.isPlanar_toUnoriented) (.inr (.inr hm))).trans (hiso Q E hE).symm
  have h1 : ∀ (b : Bool) (P Q : PD), AddsCurl b Q P →
      Φ P.toUnoriented = (if b then (a : R) else (a⁻¹ : Rˣ)) * Φ Q.toUnoriented := by
    intro b P Q hb
    obtain ⟨c, s, E, e, hk, hs, hE, he⟩ := addsCurl_iff.1 hb
    rw [hiso Q E hE, h.curl _ _ c s e P.isPlanar_toUnoriented
      (hE.isPlanar_iff.1 Q.isPlanar_toUnoriented) hk he]
    simp only [hs]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro P Q - - (hi | hb | hb)
    · exact hiso P _ hi.isIso_toUnoriented
    · rcases isOmega2_iff.1 hb with hb | hb
      · exact h2 _ _ hb
      · exact (h2 _ _ hb).symm
    · rcases hb with hb | hb
      · exact h3 _ _ hb
      · exact (h3 _ _ hb).symm
  · exact fun P h₀ h₁ => (hiso P _ (isIso_circles_one h₀ h₁)).trans h.circle
  · exact fun Q P _ _ hb => h1 true P Q hb
  · exact fun Q P _ _ hb => h1 false P Q hb
  · rintro P M Z I - - - - ⟨c, rfl, rfl, rfl⟩
    change Φ _ + Φ _ = z * (Φ _ + Φ _)
    rw [hiso _ _ (isIso_crossingChange P c), hiso _ _ (isIso_resolve P c false),
      hiso _ _ (isIso_resolve P c true)]
    exact h.skein _ P.isPlanar_toUnoriented c

/-- A function of numbered codes that is Kauffman's invariant on codes with labelled darts, and
vanishes outside the planar codes with a component, is Kauffman's invariant. -/
theorem isKauffmanLambda_of_toUnoriented {Φ : UnorientedDiagram → R}
    (h : _root_.LinkPoly.IsKauffmanLambda a z fun P => Φ P.toUnoriented)
    (h0 : ∀ D : UnorientedDiagram, ¬(D.IsPlanar ∧ D.numComponents ≠ 0) → Φ D = 0) :
    Canon.IsKauffmanLambda a z Φ := by
  obtain ⟨hinv, hcirc, hpos, hneg, hskein⟩ := h
  have hsurj : ∀ {D : UnorientedDiagram}, D.IsPlanar → ∃ P : PD, P.toUnoriented = D := fun hD =>
    ⟨_, toUnoriented_ofUnoriented _ hD⟩
  have hrefl := Canon.UnorientedDiagram.isIso_refl
  have hiso : ∀ (P : PD) (E : UnorientedDiagram), P.toUnoriented.IsIso E →
      Φ P.toUnoriented = Φ E := fun P E hi => by
    obtain ⟨Q, rfl⟩ := hsurj (hi.isPlanar_iff.1 P.isPlanar_toUnoriented)
    exact hinv P Q P.planar.out Q.planar.out (.inl (isIso_toUnoriented_iff.1 hi))
  refine ⟨⟨?_, ?_, fun D hD => h0 D fun h => hD h.1⟩, ?_, fun D hD => h0 D fun h => h.2 hD, ?_⟩
  · rintro D E hD hE (hi | hm | hm)
    all_goals
      obtain ⟨P, rfl⟩ := hsurj hD
      obtain ⟨Q, rfl⟩ := hsurj hE
    · exact hiso P _ hi
    · exact hinv P Q P.planar.out Q.planar.out (.inr (.inl (isOmega2_iff.2 (.inr
        (addsBigon_iff.2 ⟨_, hrefl _, hm⟩)))))
    · exact hinv P Q P.planar.out Q.planar.out (.inr (.inr (.inl
        (flipsTriangle_iff_isReidemeisterThree.2 ⟨_, hrefl _, hm⟩))))
  · intro D E c s e hD hE hk he
    obtain ⟨P, rfl⟩ := hsurj hD
    obtain ⟨Q, rfl⟩ := hsurj hE
    have hc : ∀ b : Bool, (b = true ↔ Even (s : ℕ)) → AddsCurl b Q P := fun b hb =>
      addsCurl_iff.2 ⟨c, s, _, e, hk, hb, hrefl _, he⟩
    split_ifs with hs
    · exact hpos Q P Q.planar.out P.planar.out (hc true (by simpa using hs))
    · exact hneg Q P Q.planar.out P.planar.out (hc false (by simpa using hs))
  · obtain ⟨P, hP⟩ := hsurj (D := .circles 1) (by unfold UnorientedDiagram.IsPlanar; decide)
    rw [← hP]
    exact hcirc P (congrArg UnorientedDiagram.numCrossings hP)
      (congrArg UnorientedDiagram.numFreeCircles hP)
  · intro D hD c
    obtain ⟨P, rfl⟩ := hsurj hD
    rw [← hiso _ _ (isIso_crossingChange P c), ← hiso _ _ (isIso_resolve P c false),
      ← hiso _ _ (isIso_resolve P c true)]
    exact hskein P _ _ _ P.planar.out (planar _).out (planar _).out (planar _).out
      ⟨c, rfl, rfl, rfl⟩

/-- **Kauffman's invariant of regular isotopy.** A function of the codes `Canon.UnorientedDiagram`
is Kauffman's invariant in the sense of `Canon.IsKauffmanLambda` exactly when, on the codes
`Diagram.PD`, it is Kauffman's invariant in the sense of `LinkPoly.IsKauffmanLambda`, with the same
parameters, and it is `0` on all codes that are not planar or have no component. -/
theorem isKauffmanLambda_iff {Φ : UnorientedDiagram → R} :
    Canon.IsKauffmanLambda a z Φ ↔
      _root_.LinkPoly.IsKauffmanLambda a z (fun P => Φ P.toUnoriented) ∧
        ∀ D : UnorientedDiagram, ¬(D.IsPlanar ∧ D.numComponents ≠ 0) → Φ D = 0 :=
  ⟨fun h => ⟨isKauffmanLambda_toUnoriented h, h.eq_zero⟩,
    fun h => isKauffmanLambda_of_toUnoriented h.1 h.2⟩

/-! ### Extending a function of codes with labelled darts -/

/-- A code with a crossing has a component. -/
theorem numComponents_ne_zero_of_crossing (P : PD) (c : P.Crossing) : P.numComponentsB ≠ 0 :=
  fun h => (Fin.cast ((numComponents_eq_zero_iff P).1 h).1 c).elim0

/-- Two codes without components are the same up to relabelling. -/
theorem iso_of_numComponents_eq_zero {P Q : PD} (hP : P.numComponentsB = 0)
    (hQ : Q.numComponentsB = 0) : P.Iso Q := by
  obtain ⟨hP₀, hP₁⟩ := (numComponents_eq_zero_iff P).1 hP
  obtain ⟨hQ₀, hQ₁⟩ := (numComponents_eq_zero_iff Q).1 hQ
  exact ⟨hP₁.trans hQ₁.symm, finCongr (hP₀.trans hQ₀.symm), fun _ => 0,
    fun x => (Fin.cast hP₀ x).elim0, fun x => (Fin.cast hP₀ x).elim0⟩

/-- Whether a function is Kauffman's invariant depends only on its values on the codes with a
component, provided that it is constant on the codes without components. -/
theorem isKauffmanLambda_congr {Λ Λ' : PD → R}
    (h : ∀ P : PD, P.numComponentsB ≠ 0 → Λ P = Λ' P)
    (h' : ∀ P Q : PD, P.numComponentsB = 0 → Q.numComponentsB = 0 → Λ' P = Λ' Q)
    (hΛ : _root_.LinkPoly.IsKauffmanLambda a z Λ) : _root_.LinkPoly.IsKauffmanLambda a z Λ' := by
  obtain ⟨hinv, hcirc, hpos, hneg, hskein⟩ := hΛ
  have hcurl : ∀ {b : Bool} {P Q : PD}, AddsCurl b Q P →
      P.numComponentsB ≠ 0 ∧ Q.numComponentsB ≠ 0 := fun {b P Q} hb => by
    have hP : P.numComponentsB ≠ 0 := numComponents_ne_zero_of_crossing P hb.choose.1
    exact ⟨hP, hb.numComponents_eq.trans_ne hP⟩
  refine ⟨fun P Q hP hQ hm => ?_, fun P h₀ h₁ => ?_, fun Q P hQ hP hb => ?_, fun Q P hQ hP hb => ?_,
    fun P M Z I hP hM hZ hI hq => ?_⟩
  · have h0 : P.numComponentsB = Q.numComponentsB := by
      rcases hm with hm | hm | hm
      · exact hm.numComponents_eq
      · exact hm.numComponents_eq
      · exact hm.numComponents_eq
    by_cases hc : P.numComponentsB = 0
    · exact h' P Q hc (h0 ▸ hc)
    · rw [← h P hc, ← h Q (h0 ▸ hc)]
      exact hinv P Q hP hQ hm
  · rw [← h P (by rw [numComponents_of_numCrossings_eq_zero P h₀, h₁]; exact one_ne_zero)]
    exact hcirc P h₀ h₁
  · rw [← h P (hcurl hb).1, ← h Q (hcurl hb).2]
    exact hpos Q P hQ hP hb
  · rw [← h P (hcurl hb).1, ← h Q (hcurl hb).2]
    exact hneg Q P hQ hP hb
  · have h0 := hskein P M Z I hP hM hZ hI hq
    obtain ⟨c, rfl, rfl, rfl⟩ := hq
    rwa [h P (numComponents_ne_zero_of_crossing P c),
      h _ (numComponents_ne_zero_of_crossing (P.crossingChange c) c),
      h _ (numComponents_resolve_pos P c false).ne',
      h _ (numComponents_resolve_pos P c true).ne'] at h0

open scoped Classical in
/-- The function of numbered codes that is `0` outside the planar codes with a component, and on
these is a given function of codes with labelled darts. -/
noncomputable def extend (Λ : PD → R) (D : UnorientedDiagram) : R :=
  if h : D.IsPlanar ∧ D.numComponents ≠ 0 then Λ (ofUnoriented D h.1) else 0

/-- The extension of a function that does not depend on the labels agrees with it on the codes with
a component. -/
theorem extend_toUnoriented {Λ : PD → R} (hΛ : ∀ P Q : PD, P.Iso Q → Λ P = Λ Q) {P : PD}
    (hP : P.numComponentsB ≠ 0) : extend Λ P.toUnoriented = Λ P :=
  (dif_pos ⟨P.isPlanar_toUnoriented, (numComponents_toUnoriented P).trans_ne hP⟩).trans
    (hΛ _ _ P.iso_ofUnoriented_toUnoriented)

/-- The extension is `0` on the codes without components. -/
theorem extend_toUnoriented_of_eq_zero (Λ : PD → R) {P : PD} (hP : P.numComponentsB = 0) :
    extend Λ P.toUnoriented = 0 :=
  dif_neg fun h => h.2 ((numComponents_toUnoriented P).trans hP)

/-- **Kauffman's invariant of regular isotopy.** A function of the codes `Diagram.PD` is Kauffman's
invariant in the sense of `LinkPoly.IsKauffmanLambda` exactly when it does not depend on the labels
of the codes and its extension by `0` is Kauffman's invariant in the sense of
`Canon.IsKauffmanLambda`, with the same parameters. -/
theorem isKauffmanLambda_extend_iff {Λ : PD → R} :
    _root_.LinkPoly.IsKauffmanLambda a z Λ ↔
      Canon.IsKauffmanLambda a z (extend Λ) ∧ ∀ P Q : PD, P.Iso Q → Λ P = Λ Q := by
  constructor
  · intro h
    have hΛ : ∀ P Q : PD, P.Iso Q → Λ P = Λ Q := fun P Q hi =>
      h.1 P Q P.planar.out Q.planar.out (.inl hi)
    refine ⟨isKauffmanLambda_of_toUnoriented (isKauffmanLambda_congr
      (fun P hP => (extend_toUnoriented hΛ hP).symm) (fun P Q hP hQ => ?_) h)
      fun D hD => dif_neg hD, hΛ⟩
    rw [extend_toUnoriented_of_eq_zero Λ hP, extend_toUnoriented_of_eq_zero Λ hQ]
  · rintro ⟨h, hΛ⟩
    exact isKauffmanLambda_congr (fun P hP => extend_toUnoriented hΛ hP)
      (fun P Q hP hQ => hΛ P Q (iso_of_numComponents_eq_zero hP hQ))
      (isKauffmanLambda_toUnoriented h)

/-- Kauffman's invariant of numbered codes is the extension by `0` of its values on the codes with
labelled darts. -/
theorem extend_comp_toUnoriented {Φ : UnorientedDiagram → R} (h : Canon.IsKauffmanLambda a z Φ) :
    extend (fun P => Φ P.toUnoriented) = Φ := by
  funext D
  by_cases hD : D.IsPlanar ∧ D.numComponents ≠ 0
  · exact (dif_pos hD).trans (congrArg Φ (toUnoriented_ofUnoriented D hD.1))
  · exact (dif_neg hD).trans (h.eq_zero D hD).symm

end Published.Links.LinkPoly
