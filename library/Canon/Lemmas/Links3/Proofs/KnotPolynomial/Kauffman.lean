import Canon.Bridge.Proofs.Diagram.Represents
import Canon.Lemmas.Diagram.CircleCard
import Canon.Lemmas.Diagram.ResolveCommute
import Canon.Lemmas.LinkPoly.KauffmanPlanarForm
import Canon.Lemmas.LinkPoly.KauffmanUnique
import Canon.Lemmas.Links3.Proofs.Diagram.CrossingChange
import Canon.Lemmas.Links3.Proofs.Diagram.Smoothing
import Canon.Lemmas.Links3.Proofs.Diagram.UnorientedMoves
import Canon.Other.Proofs.KnotPolynomial.Kauffman
import Canon.Other.Proofs.Lemmas.KnotPolynomial.BracketInvariance

/-!
# The Kauffman polynomials on the two codes of link diagrams

Kauffman's invariant `Λ` of regular isotopy, its Dubrovnik form and the polynomial `F` of oriented
links are characterised twice: for functions of the official codes `Diagram.PD`, and for functions
of the codes `Canon.UnorientedDiagram`, which are planar or not.  The official conditions leave the
value on the code without components free; the others fix it, and the values on codes that are not
planar, to be zero.  Otherwise the characterisations are the same.

## Main results

* `Published3.Links.Kauffman.isRegularInvariant_iff`: invariants of regular isotopy.
* `Published3.Links.Kauffman.isKauffmanLambda_iff`: Kauffman's invariant `Λ`.
* `Published3.Links.Kauffman.isDubrovnikPolynomial_iff`: the Dubrovnik polynomial.
* `Published3.Links.Kauffman.isKauffmanPolynomial_iff`: the Kauffman polynomial of oriented links.
-/

namespace Published3.Links.Kauffman

open Diagram Diagram.PD
open scoped Manifold

/-! ### Codes -/

/-- A planar code read as an official one and back. -/
theorem toUnoriented_ofUnoriented (D : Canon.UnorientedDiagram) (h : D.IsPlanar) :
    (ofUnoriented D h).toUnoriented = D :=
  (slotCode_slotShift _).symm.trans (slotCode_zero_ofUnoriented D h)

/-- **The smoothings of one crossing agree**, up to isomorphism. -/
theorem isIso_toUnoriented_resolve (P : PD) (c : P.Crossing) (b : Bool) :
    (P.resolve c b).toUnoriented.IsIso (P.toUnoriented.smooth c b) := by
  have hv : (ofUnoriented P.toUnoriented P.isPlanar_toUnoriented).IsIsoVia P (Equiv.refl _)
      P.slotShift :=
    ⟨rfl, fun c i => (P.slotMap_edge_toUnoriented (c, i)).symm, fun c i =>
      (P.isOver_slotMap (c, i)).trans (by simp [ofUnoriented, overOfOdd])⟩
  have h := (congrArg PD.toUnoriented (CodeSmoothing.ofUnoriented_smooth P.toUnoriented
    P.isPlanar_toUnoriented c b)).symm.trans (toUnoriented_ofUnoriented _ _)
  exact h ▸ (Iso.resolve hv c b).isIso_toUnoriented.symm

/-- A code without crossings and with one circle. -/
theorem isIso_toUnoriented_circles {P : PD} (hc : P.numCrossings = 0) (hl : P.loops = 1) :
    P.toUnoriented.IsIso (.circles 1) :=
  ⟨hl, finCongr hc, fun _ => false, fun x => (Fin.cast hc x.1).elim0⟩

variable {R : Type*} [CommRing R] {a : Rˣ} {z : R} {Φ : Canon.UnorientedDiagram → R}

/-- **Invariants of regular isotopy agree**: a function of codes is an invariant of regular isotopy
with curl factor `a` exactly when it vanishes on the codes that are not planar and, as a function of
official codes, is invariant under relabellings and the second and third moves and gets the
factor `a` from a positive and `a⁻¹` from a negative curl. -/
theorem isRegularInvariant_iff : Canon.IsRegularInvariant a Φ ↔
    ((∀ P P' : PD, (P.Iso P' ∨ P.IsOmega2 P' ∨ P.IsOmega3 P') →
      Φ P.toUnoriented = Φ P'.toUnoriented) ∧
    (∀ P P' : PD, P.AddsCurl true P' → Φ P'.toUnoriented = a * Φ P.toUnoriented) ∧
    (∀ P P' : PD, P.AddsCurl false P' → Φ P'.toUnoriented = (a⁻¹ : Rˣ) * Φ P.toUnoriented)) ∧
    ∀ D : Canon.UnorientedDiagram, ¬ D.IsPlanar → Φ D = 0 := by
  constructor
  · intro h
    have hiso : ∀ {D D' : Canon.UnorientedDiagram}, D.IsPlanar → D.IsIso D' → Φ D = Φ D' :=
      fun hD hi => h.invariant _ _ hD (hi.isPlanar_iff.1 hD) (.inl hi)
    have h₂ : ∀ P P' : PD, P.AddsBigon P' → Φ P.toUnoriented = Φ P'.toUnoriented :=
      fun P P' hb => by
        obtain ⟨E, hE, hE'⟩ := UnorientedMoves.exists_isReidemeisterTwo_toUnoriented hb
        exact (hiso P.isPlanar_toUnoriented hE).trans (h.invariant _ _ P'.isPlanar_toUnoriented
          (hE.isPlanar_iff.1 P.isPlanar_toUnoriented) (.inr (.inl hE'))).symm
    have h₃ : ∀ P P' : PD, P.FlipsTriangle P' → Φ P.toUnoriented = Φ P'.toUnoriented :=
      fun P P' hb => by
        obtain ⟨E, hE, hE'⟩ := UnorientedMoves.exists_isReidemeisterThree_toUnoriented hb
        exact (h.invariant _ _ P.isPlanar_toUnoriented (hE.isPlanar_iff.1 P'.isPlanar_toUnoriented)
          (.inr (.inr hE'))).trans (hiso P'.isPlanar_toUnoriented hE).symm
    have h₁ : ∀ (p : Bool) (P P' : PD), P.AddsCurl p P' →
        Φ P'.toUnoriented = (if p then (a : R) else (↑a⁻¹ : R)) * Φ P.toUnoriented :=
      fun p P P' hb => by
        obtain ⟨E, hE, c, s, e, hk, rfl, he⟩ := UnorientedMoves.exists_isKink_toUnoriented hb
        rw [h.curl _ _ c s e P'.isPlanar_toUnoriented (hE.isPlanar_iff.1 P.isPlanar_toUnoriented)
          hk he, hiso P.isPlanar_toUnoriented hE]
        simp only [decide_eq_true_eq]
    refine ⟨⟨fun P P' hb => ?_, fun P P' hb => ?_, fun P P' hb => ?_⟩, h.eq_zero_of_not_isPlanar⟩
    · rcases hb with hb | ⟨hb | hb, -⟩ | hb | hb
      exacts [hiso P.isPlanar_toUnoriented hb.isIso_toUnoriented, h₂ _ _ hb, (h₂ _ _ hb).symm,
        h₃ _ _ hb, (h₃ _ _ hb).symm]
    · simpa using h₁ true P P' hb
    · simpa using h₁ false P P' hb
  · rintro ⟨⟨h, hpos, hneg⟩, h₀⟩
    refine ⟨fun D D' hD hD' hb => ?_, fun D D' c s e hD hD' hk he => ?_, h₀⟩
    · rw [← toUnoriented_ofUnoriented D hD, ← toUnoriented_ofUnoriented D' hD']
      refine h _ _ ?_
      rcases hb with hb | hb | hb
      exacts [.inl (hb.iso_ofUnoriented hD hD'), .inr (.inl ⟨.inr
        (UnorientedMoves.addsBigon_ofUnoriented hD' hD hb), PD.sameGenus _ _⟩),
        .inr (.inr (.inl (UnorientedMoves.flipsTriangle_ofUnoriented hD hD' hb)))]
    · have hc := UnorientedMoves.addsCurl_ofUnoriented hD' hD hk he
      have hD₁ := toUnoriented_ofUnoriented D hD
      have hD₂ := toUnoriented_ofUnoriented D' hD'
      by_cases hs : Even (s : ℕ)
      · rw [decide_eq_true hs] at hc
        have := hpos _ _ hc
        rwa [hD₁, hD₂, ← if_pos (c := Even (s : ℕ)) (t := (a : R)) (e := (↑a⁻¹ : R)) hs] at this
      · rw [decide_eq_false hs] at hc
        have := hneg _ _ hc
        rwa [hD₁, hD₂, ← if_neg (c := Even (s : ℕ)) (t := (a : R)) (e := (↑a⁻¹ : R)) hs] at this

/-- **The four diagrams of a skein relation agree**: a relation between the values on a planar code,
on the code with one crossing switched and on its two smoothings holds for all planar codes exactly
when it holds for all official quadruples. -/
theorem skein_iff (hΦ : Canon.IsRegularInvariant a Φ) (F : R → R → R → R → Prop) :
    (∀ D : Canon.UnorientedDiagram, D.IsPlanar → ∀ c,
      F (Φ D) (Φ (D.switchCrossing c)) (Φ (D.smooth c false)) (Φ (D.smooth c true))) ↔
    ∀ Dp Dm D0 Di : PD, PD.IsKauffmanQuadruple Dp Dm D0 Di →
      F (Φ Dp.toUnoriented) (Φ Dm.toUnoriented) (Φ D0.toUnoriented) (Φ Di.toUnoriented) := by
  have hiso : ∀ {P : PD} {D : Canon.UnorientedDiagram}, P.toUnoriented.IsIso D →
      Φ P.toUnoriented = Φ D := fun {P D} hi => hΦ.invariant _ _ P.isPlanar_toUnoriented
    (hi.isPlanar_iff.1 P.isPlanar_toUnoriented) (.inl hi)
  constructor
  · rintro h P _ _ _ ⟨c, rfl, rfl, rfl⟩
    rw [hiso (CrossingChange.isIso_toUnoriented_crossingChange P c),
      hiso (isIso_toUnoriented_resolve P c _), hiso (isIso_toUnoriented_resolve P c _)]
    exact h _ P.isPlanar_toUnoriented c
  · intro h D hD c
    have h' := h (ofUnoriented D hD) _ _ _ ⟨c, rfl, rfl, rfl⟩
    have hs := (congrArg Φ (toUnoriented_ofUnoriented (D.switchCrossing c) _)).symm.trans
      (hiso (CrossingChange.iso_ofUnoriented_switchCrossing hD c).isIso_toUnoriented)
    have hr : ∀ b, ((ofUnoriented D hD).resolve c b).toUnoriented = D.smooth c b := fun b =>
      (congrArg PD.toUnoriented (CodeSmoothing.ofUnoriented_smooth D hD c b)).symm.trans
        (toUnoriented_ofUnoriented _ _)
    rwa [toUnoriented_ofUnoriented, ← hs, hr, hr] at h'

/-- The value on a circle. -/
theorem circle_iff (hΦ : Canon.IsRegularInvariant a Φ) : Φ (.circles 1) = 1 ↔
    ∀ P : PD, P.numCrossings = 0 → P.loops = 1 → Φ P.toUnoriented = 1 := by
  have hiso : ∀ P : PD, P.numCrossings = 0 → P.loops = 1 → Φ P.toUnoriented = Φ (.circles 1) :=
    fun P hc hl => hΦ.invariant _ _ P.isPlanar_toUnoriented
      ((isIso_toUnoriented_circles hc hl).isPlanar_iff.1 P.isPlanar_toUnoriented)
      (.inl (isIso_toUnoriented_circles hc hl))
  have hp : (Canon.UnorientedDiagram.circles 1).IsPlanar := by
    unfold Canon.UnorientedDiagram.IsPlanar
    decide
  exact ⟨fun h P hc hl => (hiso P hc hl).trans h, fun h =>
    (hiso (ofUnoriented _ hp) rfl rfl).symm.trans (h (ofUnoriented _ hp) rfl rfl)⟩

/-- **Kauffman's invariant of regular isotopy agrees** for the two codes of link diagrams: `Φ` is
Kauffman's invariant with parameters `a` and `z` exactly when it is officially so on the official
codes and vanishes off the nonempty planar codes. -/
theorem isKauffmanLambda_iff : Canon.IsKauffmanLambda a z Φ ↔
    LinkPoly.IsKauffmanLambda a z (fun P => Φ P.toUnoriented) ∧
      ∀ D : Canon.UnorientedDiagram, ¬ (D.IsPlanar ∧ D.numComponents ≠ 0) → Φ D = 0 := by
  rw [LinkPoly.isKauffmanLambda_iff]
  constructor
  · intro h
    obtain ⟨⟨h₁, h₂, h₃⟩, -⟩ := isRegularInvariant_iff.1 h.toIsRegularInvariant
    exact ⟨⟨h₁, (circle_iff h.toIsRegularInvariant).1 h.circle, h₂, h₃,
      (skein_iff h.toIsRegularInvariant fun p m A B => p + m = z * (A + B)).1 h.skein⟩, h.eq_zero⟩
  · rintro ⟨⟨h₁, hc, h₂, h₃, hs⟩, h₀⟩
    have h : Canon.IsRegularInvariant a Φ :=
      isRegularInvariant_iff.2 ⟨⟨h₁, h₂, h₃⟩, fun D hD => h₀ D fun h => hD h.1⟩
    exact ⟨h, (circle_iff h).2 hc, fun D hD => h₀ D fun h => h.2 hD,
      (skein_iff h fun p m A B => p + m = z * (A + B)).2 hs⟩

/-- **The Dubrovnik polynomials agree** for the two codes of link diagrams: `Φ` is the Dubrovnik
polynomial with parameters `a` and `z` exactly when it is officially so on the official codes and
vanishes off the nonempty planar codes. -/
theorem isDubrovnikPolynomial_iff : Canon.IsDubrovnikPolynomial a z Φ ↔
    LinkPoly.IsDubrovnik a z (fun P => Φ P.toUnoriented) ∧
      ∀ D : Canon.UnorientedDiagram, ¬ (D.IsPlanar ∧ D.numComponents ≠ 0) → Φ D = 0 := by
  rw [LinkPoly.isDubrovnik_iff]
  have hne : ∀ P : PD, P.numCrossings + P.loops ≠ 0 ↔ P.toUnoriented.numComponents ≠ 0 :=
    fun P => Iff.trans (b := P.numCrossings ≠ 0 ∨ P.loops ≠ 0) (by omega)
      (Canon.UnorientedDiagram.numComponents_ne_zero_iff P.toUnoriented).symm
  have hadd : ∀ x y : R, z * (x - y) = ((a : R) - (↑a⁻¹ : R)) * y ↔
      z * x = (a - (a⁻¹ : Rˣ) + z) * y := fun x y => by
    rw [mul_sub, add_mul, sub_eq_iff_eq_add]
  constructor
  · intro h
    obtain ⟨⟨h₁, h₂, h₃⟩, -⟩ := isRegularInvariant_iff.1 h.toIsRegularInvariant
    exact ⟨⟨h₁, (circle_iff h.toIsRegularInvariant).1 h.circle, fun P hP =>
      (hadd _ _).1 (h.split_circle _ P.isPlanar_toUnoriented ((hne P).1 hP)), h₂, h₃,
      (skein_iff h.toIsRegularInvariant fun p m A B => p - m = z * (A - B)).1 h.skein⟩, h.eq_zero⟩
  · rintro ⟨⟨h₁, hc, hl, h₂, h₃, hs⟩, h₀⟩
    have h : Canon.IsRegularInvariant a Φ :=
      isRegularInvariant_iff.2 ⟨⟨h₁, h₂, h₃⟩, fun D hD => h₀ D fun h => hD h.1⟩
    refine ⟨h, (circle_iff h).2 hc, fun D hD => h₀ D fun h => h.2 hD,
      (skein_iff h fun p m A B => p - m = z * (A - B)).2 hs, fun D hD hn => (hadd _ _).2 ?_⟩
    have hD' := toUnoriented_ofUnoriented D hD
    have := hl (ofUnoriented D hD) ((hne _).2 (hD'.symm ▸ hn))
    rwa [CodeSmoothing.toUnoriented_addLoop, hD'] at this

/-! ### The Kauffman polynomial of oriented links -/

/-- Kauffman's invariant may take any value on the code without components. -/
theorem isKauffmanLambda_ite {Λ : PD → R} (h : LinkPoly.IsKauffmanLambda a z Λ) :
    LinkPoly.IsKauffmanLambda a z fun P => if P.numComponentsB = 0 then 0 else Λ P := by
  obtain ⟨h₁, hc, h₂, h₃, hs⟩ := LinkPoly.isKauffmanLambda_iff.1 h
  have hpos : ∀ (P : PD), P.Crossing → P.numComponentsB ≠ 0 := fun P c h =>
    (Fin.cast (P.numComponents_eq_zero_iff.1 h).1 c).elim0
  have hres : ∀ (P : PD) (c : P.Crossing) (b : Bool), (P.resolve c b).numComponentsB ≠ 0 :=
    fun P c b h => by
      have h' := (PD.numComponents_eq_zero_iff _).1 h
      exact (P.resolve_pos c b).ne' (by rw [h'.1, h'.2])
  refine LinkPoly.isKauffmanLambda_iff.2 ⟨fun P P' hm => ?_, fun P h0 hl => ?_, fun P P' hm => ?_,
    fun P P' hm => ?_, ?_⟩
  · have hn : P.numComponentsB = P'.numComponentsB := by
      rcases hm with hm | hm | hm
      exacts [hm.numComponents_eq, hm.numComponents_eq, hm.numComponents_eq]
    simp only [hn, h₁ P P' hm]
  · rw [if_neg fun h => by have := (P.numComponents_eq_zero_iff.1 h).2; omega]
    exact hc P h0 hl
  · simp only [hm.numComponents_eq, h₂ P P' hm]
    split_ifs <;> simp
  · simp only [hm.numComponents_eq, h₃ P P' hm]
    split_ifs <;> simp
  · rintro P _ _ _ ⟨c, rfl, rfl, rfl⟩
    rw [if_neg (hpos P c), if_neg (hpos (P.crossingChange c) c), if_neg (hres P c _),
      if_neg (hres P c _)]
    exact hs P _ _ _ ⟨c, rfl, rfl, rfl⟩

/-- **The Kauffman polynomials of oriented links agree**: a function `F` of the types of nonempty
oriented links is a Kauffman polynomial with parameters `a` and `z` exactly when there is an
official Kauffman polynomial `F'` of oriented codes, with the same parameters, whose value on every
diagram of a nonempty link is the value of `F` on the link. -/
theorem isKauffmanPolynomial_iff {F : Canon.NonemptyLinkType → R} :
    Canon.IsKauffmanPolynomial a z F ↔ ∃ F' : (Σ P : PD, P.Orientation) → R,
      LinkPoly.IsKauffmanF a z F' ∧ ∀ (n : ℕ) (hn : n ≠ 0)
        (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (P : PD)
        (o : P.Orientation), P.IsDiagramOf o L → F (.of L.toPeriodOne hn) = F' ⟨P, o⟩ := by
  classical
  constructor
  · rintro ⟨Φ, hΦ, hF⟩
    refine ⟨fun X => (a ^ (-X.1.writhe X.2) : Rˣ) * Φ X.1.toUnoriented,
      ⟨_, (isKauffmanLambda_iff.1 hΦ).1, fun _ _ _ => rfl⟩, fun n hn L P o hP => ?_⟩
    rw [hF _ hn _ (isDiagramOf_iff_represents.1 hP), writhe_toLinkDiagram,
      hΦ.invariant _ _ (P.toLinkDiagram_isPlanar o) P.isPlanar_toUnoriented
        (.inl (isIso_toLinkDiagram_toUnoriented P o))]
  · rintro ⟨F', ⟨Λ, hΛ, hF'⟩, hF⟩
    let Φ : Canon.UnorientedDiagram → R := fun D =>
      if h : D.IsPlanar ∧ D.numComponents ≠ 0 then Λ (ofUnoriented D h.1) else 0
    have hΦ : (fun P : PD => Φ P.toUnoriented) =
        fun P => if P.numComponentsB = 0 then 0 else Λ P := by
      funext P
      have hn : P.toUnoriented.numComponents = P.numComponentsB := by
        rw [← slotCode_slotShift]
        exact P.numComponents_slotCode _
      by_cases h : P.numComponentsB = 0
      · rw [if_pos h]
        exact dif_neg fun h' => h'.2 (hn.trans h)
      · rw [if_neg h]
        exact (dif_pos ⟨P.isPlanar_toUnoriented, hn ▸ h⟩).trans
          ((LinkPoly.isKauffmanLambda_iff.1 hΛ).1 _ _ (.inl P.iso_ofUnoriented_toUnoriented))
    refine ⟨Φ, isKauffmanLambda_iff.2 ⟨hΦ ▸ isKauffmanLambda_ite hΛ, fun D hD => dif_neg hD⟩,
      fun L hL D hD => ?_⟩
    obtain ⟨n, K, rfl⟩ : ∃ (n : ℕ) (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3)) n), K.toPeriodOne = L :=
      ⟨_, _, Knot.Link.toPeriodOne_ofPeriodOne L⟩
    have hi := D.isIso_toLinkDiagram_ofUnoriented hD.isPlanar
    rw [hF n hL K _ _ (isDiagramOf_iff_represents.2 (hD.of_isIso hi.symm)),
      hF' _ _ (ofUnoriented D.toUnorientedDiagram hD.isPlanar).planar.out, ← writhe_toLinkDiagram,
      hi.writhe_eq]
    have hne : D.IsPlanar ∧ D.numComponents ≠ 0 := ⟨hD.isPlanar, hD.numComponents_eq.trans_ne hL⟩
    exact congrArg _ (show Φ D.toUnorientedDiagram = _ from dif_pos hne).symm

end Published3.Links.Kauffman
