/-
The degeneration parity of a diagram with one basepoint vanishes.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Degeneration.Renumber
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.Vanishing
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Proofs.Parity.GraphPair
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Proofs.Parity.WellDefined

/-!
# The degeneration parity vanishes at good paths

A good path of a diagram with one basepoint is a realisation of the two cut systems that its
circles give, so its parity is the parity of the systems, which obeys the laws and therefore
vanishes.

## Main definitions

* `FloerAnalysis.MinusParity.SystemInputs`: the analysis that gives the laws to the parity of cut
  systems.

## Main results

* `FloerAnalysis.MinusParity.parity_eq_zero`: the parity of a diagram with one basepoint vanishes.
* `FloerAnalysis.DoublyPointed.parity_eq_zero`: the same for doubly pointed diagrams.
-/

open Set Function Canon HeegaardFloer
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

namespace MinusParity

open _root_.FloerAnalysis.MinusParity

/-- What the parity of cut systems on closed connected surfaces still needs of the paths of
diagrams: small product triangles have common realisations with triangle inputs. -/
structure SystemInputs : Prop where
  /-- Small product triangles of systems of genus many circles have realisations. -/
  triangle : ∀ {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
    [IsManifold (𝓡 2) ∞ F] [T2Space F] [CompactSpace F] [ConnectedSpace F] {n : ℕ}, 0 < n →
    ∀ (o : Canon.ManifoldOrientation (𝓡 2) F) (C : Target)
      (e : F ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℂ)⟯ C.Surface), IsPositive o e →
      _root_.Surface.IsOfType C.Surface n 0 0 →
    ∀ (α β γ : Fin n → SimpleClosedCurve (𝓡 2) F)
      (Z : Fin n → F), IsTransversePair α β Z → IsTransversePair β γ Z →
      IsTransversePair α γ Z →
      (∀ i j k, (α i).range ∩ (β j).range ∩ (γ k).range ⊆ range Z) → HasOneTurn o α β γ Z →
      HasTriangleModel (fun C a b J => IsDiagramPath C a b J) o α β γ Z

/-- The parity of a realisation of a system and graphs with two zeros over it vanishes. -/
theorem Realisation.value_eq_zero_of_isGraphOver {F : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] {n : ℕ}
    {o : Canon.ManifoldOrientation (𝓡 2) F} {β γ : Fin n → SimpleClosedCurve (𝓡 2) F}
    {Z : Fin n → F} (hg : IsGraphOver β γ Z)
    (R : Realisation (fun C a b J => IsDiagramPath C a b J) o β γ Z) : R.value = 0 := by
  obtain ⟨C, e, he, a, b, ha, hb, -, J, hgood, x, -⟩ := R
  show Degeneration.parity a b J x = 0
  cases hgood with
  | intro D hk A J hJ hr =>
    exact parity_eq_zero_of_isGraphOver hg e ha.range_eq hb.range_eq hk A hJ hr x

/-- **The degeneration parity of a diagram with one basepoint vanishes** at every regular path
for analytic data. -/
theorem parity_eq_zero [Fact (1 ≤ (3 : ℝ≥0∞))] (I : SystemInputs) (D : PointedDiagram)
    (hk : D.k = 1) (A : AnalyticData D) {J : D.target.Path D.d} (hJ : A.IsPath J)
    (hreg : D.IsMinusRegular 3 J) (x : D.Generator) :
    Degeneration.parity D.lower D.upper J x = 0 := by
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  obtain ⟨F, _, _, _, o, e, σ, α, β, Z, _, _, _, he, hpair, hα, hβ, hx⟩ :=
    exists_systems D ⟨0, by omega⟩ x
  have hx' : x.1 ∈ torus (range ∘ D.lower) ∩ torus (range ∘ (D.upper ∘ σ)) := by
    rw [← comp_assoc, torus_comp_perm]
    exact x.2
  let R : Realisation (fun C a b J => IsDiagramPath C a b J) o α β Z :=
    { target := D.target
      e := e
      positive := he
      a := D.lower
      b := D.upper ∘ σ
      isImage_left := ⟨D.isCurveFamily_lower, hα⟩
      isImage_right := ⟨(D.renumberUpper σ).isCurveFamily_upper, hβ⟩
      crosses := (D.renumberUpper σ).crosses
      J := J
      good := .intro (D.renumberUpper σ) hk (A.renumberUpper σ) J hJ (hreg.renumberUpper σ)
      x := ⟨x.1, hx'⟩
      x_eq := hx }
  have hgenus : D.genus = D.d := by have := D.d_add_one; omega
  have hlaws := parityLaws_systemParity (isWellDefined_isDiagramPath o)
    (I.triangle D.d_pos o D.target e he (hgenus ▸ D.isOfType))
    fun β γ Z _ hg R => R.value_eq_zero_of_isGraphOver hg
  have h := systemParity_eq_value (isWellDefined_isDiagramPath o) R
  rw [hlaws.eq_zero hpair] at h
  rw [← Degeneration.parity_comp_perm σ x ⟨x.1, hx'⟩ rfl]
  exact h.symm

end MinusParity

/-- **The degeneration parity of a doubly pointed diagram vanishes** at every good path. -/
theorem DoublyPointed.parity_eq_zero (I : MinusParity.SystemInputs) {P : DoublyPointed}
    {A : AnalyticData P.D} {J : P.Path} (h : P.IsGood A J) (x : P.D.Generator) :
    Degeneration.parity P.D.lower P.D.upper J x = 0 := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  exact MinusParity.parity_eq_zero I P.D P.k_eq_one A h.1 h.2 x

end FurtherProofs.RationalSurgery.FloerAnalysis
