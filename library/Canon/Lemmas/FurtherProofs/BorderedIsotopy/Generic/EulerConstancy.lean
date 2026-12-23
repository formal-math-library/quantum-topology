/-
Euler characteristics of the sources of twisted curves of one class.
-/
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Adjunction.Adjunction
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Count.CurveClasses
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Generic.Constancy

/-!
# Constancy of the Euler characteristic

By the adjunction the Euler characteristic of the source of an embedded twisted curve is read from
its domain, its generators and its chords.  So the sources of twisted curves near an embedded one
have the Euler characteristic of its source, also when their twists differ.

## Main results

* `BorderedFloer.Isotopy.eulerCharacteristic_eq_of_twiceIota`,
  `BorderedFloer.Isotopy.eulerCharacteristic_eq_of_isDomain`: the class fixes the Euler
  characteristic of an embedded curve.
* `BorderedFloer.Isotopy.IsEmbeddedApproximation.eventually_eulerCharacteristic_eq`: late sources
  have the Euler characteristic of the limit.
-/

open scoped Manifold Topology
open Set Filter HeegaardFloer FloerAnalysis AlgebraicTopology

noncomputable section

namespace BorderedFloer.Isotopy

open Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {N : Set H.Surface} {V : H.Surface → ℂ} {n : H.Surface → ℤ}

/-- **The class and the chords' `ι` fix the Euler characteristic.**  The sources of two embedded
curves, for two twists of the diagram, with the same domain, generators and `ι` of the chords have
the same Euler characteristic. -/
theorem eulerCharacteristic_eq_of_twiceIota {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace 2) Y] {T : Twist H.1} {c f} {J' : H.StructureFamily}
    {Pm' Pp' E' : Set Y} {u' : Y → H.Surface} {v' : Y → ℂ}
    {ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    (hι : twiceIotaSequence ρs' = twiceIotaSequence ρs) (hN : N ∈ 𝓝 H.puncture)
    (hV : IsAngularField H V) (hV' : IsAngularField ⟨H.1, T, c, f⟩ V)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver N)
    (hJ' : (J' : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver N)
    (hc : H.IsCurve J x y ρs Pm Pp E u v)
    (hc' : TwistedDiagram.IsCurve ⟨H.1, T, c, f⟩ J' x y ρs' Pm' Pp' E' u' v')
    (hn : H.IsDomain Pm Pp u v n) (hn' : H.IsDomain Pm' Pp' u' v' n) :
    eulerCharacteristic Y = eulerCharacteristic X := by
  have hd := (isSimpleCurve_of_isCurve hc).isChordDomain hN hJ hn
  have hd' := (isSimpleCurve_of_isCurve hc').isChordDomain hN hJ' hn'
  choose! m hm using fun p (hp : p ∈ H.alphaSet ∩ H.betaSet) =>
    IndexAdditivity.exists_hasQuadrantSum hd.corners hp
  have hm' : ∀ a ∈ x.1 ∪ y.1, H.HasQuadrantSum n a (m a) := fun a ha => hm a
    (ha.elim (fun ha => ⟨(x.2.1 ha).1.1, (x.2.1 ha).2⟩) fun ha => ⟨(y.2.1 ha).1.1, (y.2.1 ha).2⟩)
  have h1 := Adjunction.adjunction_of_isCurve hc hN hJ hV hn hd hm'
  have h2 := Adjunction.adjunction_of_isCurve hc' hN hJ' hV' hn' hd' hm'
  rw [hι] at h2
  linarith

/-- **The class fixes the Euler characteristic.**  The sources of two embedded curves, for two
twists of the diagram, with the same domain, generators and chords have the same Euler
characteristic. -/
theorem eulerCharacteristic_eq_of_isDomain {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace 2) Y] {T : Twist H.1} {c f} {J' : H.StructureFamily}
    {Pm' Pp' E' : Set Y} {u' : Y → H.Surface} {v' : Y → ℂ} (hN : N ∈ 𝓝 H.puncture)
    (hV : IsAngularField H V) (hV' : IsAngularField ⟨H.1, T, c, f⟩ V)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver N)
    (hJ' : (J' : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver N)
    (hc : H.IsCurve J x y ρs Pm Pp E u v)
    (hc' : TwistedDiagram.IsCurve ⟨H.1, T, c, f⟩ J' x y ρs Pm' Pp' E' u' v')
    (hn : H.IsDomain Pm Pp u v n) (hn' : H.IsDomain Pm' Pp' u' v' n) :
    eulerCharacteristic Y = eulerCharacteristic X :=
  eulerCharacteristic_eq_of_twiceIota rfl hN hV hV' hJ hJ' hc hc' hn hn'

variable {H : TwistedSequence Z} {J : H.StructureFamily} {Jn : ℕ → H.StructureFamily}
  {x y : H.Generator} {u : X → H.Surface} {N : Set H.Surface} {V : H.Surface → ℂ}
  {w : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {Xn : ℕ → Type} [∀ j, TopologicalSpace (Xn j)]
  [∀ j, ChartedSpace (EuclideanHalfSpace 2) (Xn j)] {Pmn Ppn En : ∀ j, Set (Xn j)}
  {un : ∀ j, Xn j → H.Surface} {vn : ∀ j, Xn j → ℂ}

/-- **Late sources have the Euler characteristic of the limit.** -/
theorem IsEmbeddedApproximation.eventually_eulerCharacteristic_eq
    (hA : IsEmbeddedApproximation H J Jn x y ρs Pm Pp E u v w Pmn Ppn En un vn)
    (hN : N ∈ 𝓝 H.puncture) (hV : IsAngularField H.1 V) (hVn : ∀ j, IsAngularField (H.late j) V)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver N)
    (hJn : ∀ j, (Jn j : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver N) :
    ∀ᶠ j in atTop, eulerCharacteristic (Xn j) = eulerCharacteristic X := by
  obtain ⟨n, hn⟩ := hA.curve.exists_isDomain
  exact (hA.eventually_isDomain hn).mono fun j hj =>
    eulerCharacteristic_eq_of_isDomain hN hV (hVn j) hJ (hJn j) hA.embedded (hA.embeddeds j) hn hj

end BorderedFloer.Isotopy
