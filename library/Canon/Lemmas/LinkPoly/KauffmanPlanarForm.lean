/-
The rules of the Kauffman polynomials for all codes of diagrams, and with Euler's formula for the
diagrams as explicit hypotheses.
-/
import Canon.LinkPoly.Kauffman

/-!
# The rules of the Kauffman polynomials for all codes

The rules that define Kauffman's invariant of regular isotopy, its Dubrovnik form and the Q
polynomial are stated for the codes whose pairing of the ends is planar
(`Diagram.IsPlanarPairing`).  Every code `Diagram.PD` is the code of a diagram in the plane, so
the rules hold for all codes.  This file gives them without the hypotheses of planarity:

* `LinkPoly.isKauffmanLambda_iff`, `LinkPoly.isKauffmanF_iff`;
* `LinkPoly.isDubrovnik_iff`, `LinkPoly.isDubrovnikF_iff`;
* `LinkPoly.isQPolynomial_iff`.

Many lemmas on diagrams take Euler's formula `Diagram.PD.IsPlanar` for the diagrams involved as a
hypothesis.  The file also gives the rules in that form, with one hypothesis of planarity for each
diagram, in both directions:

* `LinkPoly.IsKauffmanLambda.planarForm`, `LinkPoly.IsKauffmanLambda.of_planarForm`;
* `LinkPoly.IsKauffmanF.planarForm`, `LinkPoly.IsKauffmanF.of_planarForm`;
* `LinkPoly.IsDubrovnik.planarForm`, `LinkPoly.IsDubrovnik.of_planarForm`;
* `LinkPoly.IsDubrovnikF.planarForm`, `LinkPoly.IsDubrovnikF.of_planarForm`;
* `LinkPoly.IsQPolynomial.planarForm`, `LinkPoly.IsQPolynomial.of_planarForm`.
-/

namespace LinkPoly

open Diagram

variable {R : Type*} [CommRing R] {a : Rˣ} {z : R}

/-- A function is Kauffman's invariant of regular isotopy exactly when it satisfies the rules of
the invariant on all codes: the hypotheses of planarity hold for every code. -/
theorem isKauffmanLambda_iff {Λ : PD → R} :
    IsKauffmanLambda a z Λ ↔
      (∀ D D' : PD, (D.Iso D' ∨ D.IsOmega2 D' ∨ D.IsOmega3 D') → Λ D = Λ D') ∧
      (∀ D : PD, D.numCrossings = 0 → D.loops = 1 → Λ D = 1) ∧
      (∀ D D' : PD, D.AddsCurl true D' → Λ D' = a * Λ D) ∧
      (∀ D D' : PD, D.AddsCurl false D' → Λ D' = (a⁻¹ : Rˣ) * Λ D) ∧
      ∀ Dp Dm D0 Di : PD,
        PD.IsKauffmanQuadruple Dp Dm D0 Di → Λ Dp + Λ Dm = z * (Λ D0 + Λ Di) :=
  ⟨fun h => ⟨fun D D' => h.1 D D' D.planar.out D'.planar.out, h.2.1,
      fun D D' => h.2.2.1 D D' D.planar.out D'.planar.out,
      fun D D' => h.2.2.2.1 D D' D.planar.out D'.planar.out,
      fun Dp Dm D0 Di =>
        h.2.2.2.2 Dp Dm D0 Di Dp.planar.out Dm.planar.out D0.planar.out Di.planar.out⟩,
    fun h => ⟨fun D D' _ _ => h.1 D D', h.2.1, fun D D' _ _ => h.2.2.1 D D',
      fun D D' _ _ => h.2.2.2.1 D D', fun Dp Dm D0 Di _ _ _ _ => h.2.2.2.2 Dp Dm D0 Di⟩⟩

/-- A function of oriented diagrams is the Kauffman polynomial exactly when it is given on all
codes by Kauffman's invariant of regular isotopy and the writhe. -/
theorem isKauffmanF_iff {F : (Σ D : PD, D.Orientation) → R} :
    IsKauffmanF a z F ↔ ∃ Λ : PD → R, IsKauffmanLambda a z Λ ∧
      ∀ (D : PD) (o : D.Orientation), F ⟨D, o⟩ = (a ^ (-D.writhe o) : Rˣ) * Λ D :=
  ⟨fun ⟨Λ, hΛ, hF⟩ => ⟨Λ, hΛ, fun D o => hF D o D.planar.out⟩,
    fun ⟨Λ, hΛ, hF⟩ => ⟨Λ, hΛ, fun D o _ => hF D o⟩⟩

/-- A function is the Dubrovnik form of Kauffman's invariant of regular isotopy exactly when it
satisfies the rules of that form on all codes: the hypotheses of planarity hold for every code. -/
theorem isDubrovnik_iff {Λ : PD → R} :
    IsDubrovnik a z Λ ↔
      (∀ D D' : PD, (D.Iso D' ∨ D.IsOmega2 D' ∨ D.IsOmega3 D') → Λ D = Λ D') ∧
      (∀ D : PD, D.numCrossings = 0 → D.loops = 1 → Λ D = 1) ∧
      (∀ D : PD, D.numCrossings + D.loops ≠ 0 →
        z * Λ D.addLoop = (a - (a⁻¹ : Rˣ) + z) * Λ D) ∧
      (∀ D D' : PD, D.AddsCurl true D' → Λ D' = a * Λ D) ∧
      (∀ D D' : PD, D.AddsCurl false D' → Λ D' = (a⁻¹ : Rˣ) * Λ D) ∧
      ∀ Dp Dm D0 Di : PD,
        PD.IsKauffmanQuadruple Dp Dm D0 Di → Λ Dp - Λ Dm = z * (Λ D0 - Λ Di) :=
  ⟨fun h => ⟨fun D D' => h.1 D D' D.planar.out D'.planar.out, h.2.1,
      fun D => h.2.2.1 D D.planar.out,
      fun D D' => h.2.2.2.1 D D' D.planar.out D'.planar.out,
      fun D D' => h.2.2.2.2.1 D D' D.planar.out D'.planar.out,
      fun Dp Dm D0 Di =>
        h.2.2.2.2.2 Dp Dm D0 Di Dp.planar.out Dm.planar.out D0.planar.out Di.planar.out⟩,
    fun h => ⟨fun D D' _ _ => h.1 D D', h.2.1, fun D _ => h.2.2.1 D,
      fun D D' _ _ => h.2.2.2.1 D D', fun D D' _ _ => h.2.2.2.2.1 D D',
      fun Dp Dm D0 Di _ _ _ _ => h.2.2.2.2.2 Dp Dm D0 Di⟩⟩

/-- A function of oriented diagrams is the Dubrovnik form of the Kauffman polynomial exactly when
it is given on all codes by the Dubrovnik form of Kauffman's invariant and the writhe. -/
theorem isDubrovnikF_iff {F : (Σ D : PD, D.Orientation) → R} :
    IsDubrovnikF a z F ↔ ∃ Λ : PD → R, IsDubrovnik a z Λ ∧
      ∀ (D : PD) (o : D.Orientation), F ⟨D, o⟩ = (a ^ (-D.writhe o) : Rˣ) * Λ D :=
  ⟨fun ⟨Λ, hΛ, hF⟩ => ⟨Λ, hΛ, fun D o => hF D o D.planar.out⟩,
    fun ⟨Λ, hΛ, hF⟩ => ⟨Λ, hΛ, fun D o _ => hF D o⟩⟩

/-- A function is the Q polynomial exactly when it satisfies the rules of the Q polynomial on all
codes: the hypotheses of planarity hold for every code. -/
theorem isQPolynomial_iff {Q : PD → R} :
    IsQPolynomial z Q ↔
      (∀ D D' : PD, (D.Iso D' ∨ D.IsReidemeisterMove D') → Q D = Q D') ∧
      (∀ D : PD, D.numCrossings = 0 → D.loops = 1 → Q D = 1) ∧
      ∀ Dp Dm D0 Di : PD,
        PD.IsKauffmanQuadruple Dp Dm D0 Di → Q Dp + Q Dm = z * (Q D0 + Q Di) :=
  ⟨fun h => ⟨fun D D' => h.1 D D' D.planar.out D'.planar.out, h.2.1,
      fun Dp Dm D0 Di =>
        h.2.2 Dp Dm D0 Di Dp.planar.out Dm.planar.out D0.planar.out Di.planar.out⟩,
    fun h => ⟨fun D D' _ _ => h.1 D D', h.2.1, fun Dp Dm D0 Di _ _ _ _ => h.2.2 Dp Dm D0 Di⟩⟩

/-- The rules of Kauffman's invariant of regular isotopy, each with Euler's formula for the
diagrams involved as hypotheses. -/
theorem IsKauffmanLambda.planarForm {Λ : PD → R} (h : IsKauffmanLambda a z Λ) :
    (∀ D D' : PD, D.IsPlanar → D'.IsPlanar → (D.Iso D' ∨ D.IsOmega2 D' ∨ D.IsOmega3 D') →
      Λ D = Λ D') ∧
    (∀ D : PD, D.numCrossings = 0 → D.loops = 1 → Λ D = 1) ∧
    (∀ D D' : PD, D.IsPlanar → D'.IsPlanar → D.AddsCurl true D' → Λ D' = a * Λ D) ∧
    (∀ D D' : PD, D.IsPlanar → D'.IsPlanar → D.AddsCurl false D' → Λ D' = (a⁻¹ : Rˣ) * Λ D) ∧
    ∀ Dp Dm D0 Di : PD, Dp.IsPlanar → Dm.IsPlanar → D0.IsPlanar → Di.IsPlanar →
      PD.IsKauffmanQuadruple Dp Dm D0 Di → Λ Dp + Λ Dm = z * (Λ D0 + Λ Di) :=
  have h := isKauffmanLambda_iff.1 h
  ⟨fun D D' _ _ => h.1 D D', h.2.1, fun D D' _ _ => h.2.2.1 D D', fun D D' _ _ => h.2.2.2.1 D D',
    fun Dp Dm D0 Di _ _ _ _ => h.2.2.2.2 Dp Dm D0 Di⟩

/-- A function that satisfies the rules of Kauffman's invariant of regular isotopy on the diagrams
for which Euler's formula holds, that is, on all diagrams, is Kauffman's invariant. -/
theorem IsKauffmanLambda.of_planarForm {Λ : PD → R}
    (h : (∀ D D' : PD, D.IsPlanar → D'.IsPlanar → (D.Iso D' ∨ D.IsOmega2 D' ∨ D.IsOmega3 D') →
        Λ D = Λ D') ∧
      (∀ D : PD, D.numCrossings = 0 → D.loops = 1 → Λ D = 1) ∧
      (∀ D D' : PD, D.IsPlanar → D'.IsPlanar → D.AddsCurl true D' → Λ D' = a * Λ D) ∧
      (∀ D D' : PD, D.IsPlanar → D'.IsPlanar → D.AddsCurl false D' →
        Λ D' = (a⁻¹ : Rˣ) * Λ D) ∧
      ∀ Dp Dm D0 Di : PD, Dp.IsPlanar → Dm.IsPlanar → D0.IsPlanar → Di.IsPlanar →
        PD.IsKauffmanQuadruple Dp Dm D0 Di → Λ Dp + Λ Dm = z * (Λ D0 + Λ Di)) :
    IsKauffmanLambda a z Λ :=
  isKauffmanLambda_iff.2 ⟨fun D D' => h.1 D D' D.isPlanar D'.isPlanar, h.2.1,
    fun D D' => h.2.2.1 D D' D.isPlanar D'.isPlanar,
    fun D D' => h.2.2.2.1 D D' D.isPlanar D'.isPlanar,
    fun Dp Dm D0 Di => h.2.2.2.2 Dp Dm D0 Di Dp.isPlanar Dm.isPlanar D0.isPlanar Di.isPlanar⟩

/-- The Kauffman polynomial of oriented diagrams, with Euler's formula for the diagram as a
hypothesis of the formula. -/
theorem IsKauffmanF.planarForm {F : (Σ D : PD, D.Orientation) → R} (h : IsKauffmanF a z F) :
    ∃ Λ : PD → R, IsKauffmanLambda a z Λ ∧
      ∀ (D : PD) (o : D.Orientation), D.IsPlanar → F ⟨D, o⟩ = (a ^ (-D.writhe o) : Rˣ) * Λ D :=
  let ⟨Λ, hΛ, hF⟩ := isKauffmanF_iff.1 h
  ⟨Λ, hΛ, fun D o _ => hF D o⟩

/-- A function of oriented diagrams that is given by Kauffman's invariant and the writhe on the
diagrams for which Euler's formula holds is the Kauffman polynomial. -/
theorem IsKauffmanF.of_planarForm {F : (Σ D : PD, D.Orientation) → R}
    (h : ∃ Λ : PD → R, IsKauffmanLambda a z Λ ∧
      ∀ (D : PD) (o : D.Orientation), D.IsPlanar →
        F ⟨D, o⟩ = (a ^ (-D.writhe o) : Rˣ) * Λ D) :
    IsKauffmanF a z F :=
  let ⟨Λ, hΛ, hF⟩ := h
  isKauffmanF_iff.2 ⟨Λ, hΛ, fun D o => hF D o D.isPlanar⟩

/-- The rules of the Dubrovnik form of Kauffman's invariant, each with Euler's formula for the
diagrams involved as hypotheses. -/
theorem IsDubrovnik.planarForm {Λ : PD → R} (h : IsDubrovnik a z Λ) :
    (∀ D D' : PD, D.IsPlanar → D'.IsPlanar → (D.Iso D' ∨ D.IsOmega2 D' ∨ D.IsOmega3 D') →
      Λ D = Λ D') ∧
    (∀ D : PD, D.numCrossings = 0 → D.loops = 1 → Λ D = 1) ∧
    (∀ D : PD, D.IsPlanar → D.numCrossings + D.loops ≠ 0 →
      z * Λ D.addLoop = (a - (a⁻¹ : Rˣ) + z) * Λ D) ∧
    (∀ D D' : PD, D.IsPlanar → D'.IsPlanar → D.AddsCurl true D' → Λ D' = a * Λ D) ∧
    (∀ D D' : PD, D.IsPlanar → D'.IsPlanar → D.AddsCurl false D' → Λ D' = (a⁻¹ : Rˣ) * Λ D) ∧
    ∀ Dp Dm D0 Di : PD, Dp.IsPlanar → Dm.IsPlanar → D0.IsPlanar → Di.IsPlanar →
      PD.IsKauffmanQuadruple Dp Dm D0 Di → Λ Dp - Λ Dm = z * (Λ D0 - Λ Di) :=
  have h := isDubrovnik_iff.1 h
  ⟨fun D D' _ _ => h.1 D D', h.2.1, fun D _ => h.2.2.1 D, fun D D' _ _ => h.2.2.2.1 D D',
    fun D D' _ _ => h.2.2.2.2.1 D D', fun Dp Dm D0 Di _ _ _ _ => h.2.2.2.2.2 Dp Dm D0 Di⟩

/-- A function that satisfies the rules of the Dubrovnik form of Kauffman's invariant on the
diagrams for which Euler's formula holds, that is, on all diagrams, is the Dubrovnik form. -/
theorem IsDubrovnik.of_planarForm {Λ : PD → R}
    (h : (∀ D D' : PD, D.IsPlanar → D'.IsPlanar → (D.Iso D' ∨ D.IsOmega2 D' ∨ D.IsOmega3 D') →
        Λ D = Λ D') ∧
      (∀ D : PD, D.numCrossings = 0 → D.loops = 1 → Λ D = 1) ∧
      (∀ D : PD, D.IsPlanar → D.numCrossings + D.loops ≠ 0 →
        z * Λ D.addLoop = (a - (a⁻¹ : Rˣ) + z) * Λ D) ∧
      (∀ D D' : PD, D.IsPlanar → D'.IsPlanar → D.AddsCurl true D' → Λ D' = a * Λ D) ∧
      (∀ D D' : PD, D.IsPlanar → D'.IsPlanar → D.AddsCurl false D' →
        Λ D' = (a⁻¹ : Rˣ) * Λ D) ∧
      ∀ Dp Dm D0 Di : PD, Dp.IsPlanar → Dm.IsPlanar → D0.IsPlanar → Di.IsPlanar →
        PD.IsKauffmanQuadruple Dp Dm D0 Di → Λ Dp - Λ Dm = z * (Λ D0 - Λ Di)) :
    IsDubrovnik a z Λ :=
  isDubrovnik_iff.2 ⟨fun D D' => h.1 D D' D.isPlanar D'.isPlanar, h.2.1,
    fun D => h.2.2.1 D D.isPlanar,
    fun D D' => h.2.2.2.1 D D' D.isPlanar D'.isPlanar,
    fun D D' => h.2.2.2.2.1 D D' D.isPlanar D'.isPlanar,
    fun Dp Dm D0 Di => h.2.2.2.2.2 Dp Dm D0 Di Dp.isPlanar Dm.isPlanar D0.isPlanar Di.isPlanar⟩

/-- The Dubrovnik form of the Kauffman polynomial of oriented diagrams, with Euler's formula for
the diagram as a hypothesis of the formula. -/
theorem IsDubrovnikF.planarForm {F : (Σ D : PD, D.Orientation) → R} (h : IsDubrovnikF a z F) :
    ∃ Λ : PD → R, IsDubrovnik a z Λ ∧
      ∀ (D : PD) (o : D.Orientation), D.IsPlanar → F ⟨D, o⟩ = (a ^ (-D.writhe o) : Rˣ) * Λ D :=
  let ⟨Λ, hΛ, hF⟩ := isDubrovnikF_iff.1 h
  ⟨Λ, hΛ, fun D o _ => hF D o⟩

/-- A function of oriented diagrams that is given by the Dubrovnik form of Kauffman's invariant
and the writhe on the diagrams for which Euler's formula holds is the Dubrovnik form of the
Kauffman polynomial. -/
theorem IsDubrovnikF.of_planarForm {F : (Σ D : PD, D.Orientation) → R}
    (h : ∃ Λ : PD → R, IsDubrovnik a z Λ ∧
      ∀ (D : PD) (o : D.Orientation), D.IsPlanar →
        F ⟨D, o⟩ = (a ^ (-D.writhe o) : Rˣ) * Λ D) :
    IsDubrovnikF a z F :=
  let ⟨Λ, hΛ, hF⟩ := h
  isDubrovnikF_iff.2 ⟨Λ, hΛ, fun D o => hF D o D.isPlanar⟩

/-- The rules of the Q polynomial, each with Euler's formula for the diagrams involved as
hypotheses. -/
theorem IsQPolynomial.planarForm {Q : PD → R} (h : IsQPolynomial z Q) :
    (∀ D D' : PD, D.IsPlanar → D'.IsPlanar → (D.Iso D' ∨ D.IsReidemeisterMove D') →
      Q D = Q D') ∧
    (∀ D : PD, D.numCrossings = 0 → D.loops = 1 → Q D = 1) ∧
    ∀ Dp Dm D0 Di : PD, Dp.IsPlanar → Dm.IsPlanar → D0.IsPlanar → Di.IsPlanar →
      PD.IsKauffmanQuadruple Dp Dm D0 Di → Q Dp + Q Dm = z * (Q D0 + Q Di) :=
  have h := isQPolynomial_iff.1 h
  ⟨fun D D' _ _ => h.1 D D', h.2.1, fun Dp Dm D0 Di _ _ _ _ => h.2.2 Dp Dm D0 Di⟩

/-- A function that satisfies the rules of the Q polynomial on the diagrams for which Euler's
formula holds, that is, on all diagrams, is the Q polynomial. -/
theorem IsQPolynomial.of_planarForm {Q : PD → R}
    (h : (∀ D D' : PD, D.IsPlanar → D'.IsPlanar → (D.Iso D' ∨ D.IsReidemeisterMove D') →
        Q D = Q D') ∧
      (∀ D : PD, D.numCrossings = 0 → D.loops = 1 → Q D = 1) ∧
      ∀ Dp Dm D0 Di : PD, Dp.IsPlanar → Dm.IsPlanar → D0.IsPlanar → Di.IsPlanar →
        PD.IsKauffmanQuadruple Dp Dm D0 Di → Q Dp + Q Dm = z * (Q D0 + Q Di)) :
    IsQPolynomial z Q :=
  isQPolynomial_iff.2 ⟨fun D D' => h.1 D D' D.isPlanar D'.isPlanar, h.2.1,
    fun Dp Dm D0 Di => h.2.2 Dp Dm D0 Di Dp.isPlanar Dm.isPlanar D0.isPlanar Di.isPlanar⟩

end LinkPoly
