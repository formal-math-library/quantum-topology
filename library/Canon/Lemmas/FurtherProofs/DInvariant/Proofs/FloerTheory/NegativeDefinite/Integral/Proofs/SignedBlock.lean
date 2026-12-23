import Canon.Lemmas.FloerTheory.NegativeDefinite.Step.BlockMap
import Canon.Lemmas.HeegaardFloer.Proofs.RationalGrading
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinClass.Proofs.GeneratorClasses
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.Invariance.Proofs.SelfMatching
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.TorsionChernClass

/-!
# Signed maps between structures

Integral coefficients between all the generators of two diagrams that commute with the signed
counts of their discs restrict to chain maps between the generators of any two structures, since
discs join generators of one structure: chain maps of the infinity complexes over the integers
wherever they raise the degree by `r + 2 n`.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.comm_infinity_of_coefficients`: the
  restriction is a chain map.
-/

open scoped Manifold ContDiff Polynomial

open Set HeegaardFloer FurtherProofs.DInvariant.HeegaardFloer AlgebraicTopology FloerAnalysis
  FurtherProofs.DInvariant.FloerAnalysis FloerAnalysis.FlavourLevels FloerAnalysis.Degeneration

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

/-- Signed counts of discs of a diagram between the generators of one structure are the integral
coefficients of its complex. -/
theorem integralCoefficients_apply {M : BordismB.ClosedOrientedManifold 3}
    {D : AnalyticDiagram M.orientation} (hz : D.basepoint ∈ offCurves (range ∘ D.lower)
      (range ∘ D.upper)) (or : D.Orientations) {J : D.StructurePath}
    (hnn : ∀ (x y : D.Generator) (t : Disc D.lower D.upper J x y) n,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint t.1.1 n → 0 ≤ n)
    (hfin : ∀ x y n, Finite (DiscLevels.LevelDisc D.lower D.upper D.basepoint J x y n))
    {G : Set D.Generator} (x y : G) :
    integralCoefficients or J G x y = DiscLevels.weightCount (fun _ _ t : _ => t.1.1)
      (fun a b (t : Disc D.lower D.upper J a b) =>
        CoherentOrientation.diskSign or (x := a) (y := b) J t.1.1 t.2.1) D.basepoint x.1 y.1 :=
  funext fun n => integralHomology_count_eq_weightCount or J hnn hz (hfin x.1 y.1 n)

/-- A signed count between two generators that is not zero keeps the structure. -/
theorem mem_spinGenerators_of_weightCount_ne_zero {M : BordismB.ClosedOrientedManifold 3}
    [ConnectedSpace M.carrier]
    {D : AnalyticDiagram M.orientation} {J : D.StructurePath}
    {a : ∀ x y, Disc D.lower D.upper J x y → ℤ} {x y : D.Generator} {n : ℤ}
    (h : DiscLevels.weightCount (fun _ _ t : _ => t.1.1) a D.basepoint x y n ≠ 0)
    {t : Manifold.VectorFieldClass (𝓡 3) M.carrier} :
    (x ∈ D.spinGenerators t → y ∈ D.spinGenerators t) ∧
      (y ∈ D.spinGenerators t → x ∈ D.spinGenerators t) := by
  obtain ⟨φ⟩ : Nonempty (WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : D.SymProduct) (y : D.SymProduct)) := by
    by_contra hE
    have : IsEmpty (DiscLevels.Counted (A := Disc D.lower D.upper J) (fun _ _ t : _ => t.1.1)
        D.basepoint x y n) := ⟨fun t => hE ⟨t.1.1.1⟩⟩
    exact h (finsum_of_isEmpty _)
  exact ⟨fun hx => (SpinClass.mem_spinGenerators_iff_joined D hx).2 ⟨φ⟩, fun hy => by
    obtain ⟨s, hs, -⟩ := SpinClass.existsUnique_mem_spinGenerators D x
    exact SpinClass.eq_of_mem_spinGenerators_of_whitneyClass D hs hy φ ▸ hs⟩

variable {M N : BordismB.ClosedOrientedManifold 3}

/-- **Coefficients between all generators give chain maps between two structures.** -/
theorem comm_infinity_of_coefficients
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier) {deg : DegreeFamily}
    (hdeg : IsAbsoluteGrading deg) {D : AnalyticDiagram M.orientation} (hg : 0 < D.genus)
    {D' : AnalyticDiagram N.orientation} (hg' : 0 < D'.genus)
    {t : Manifold.VectorFieldClass (𝓡 3) M.carrier}
    {t' : Manifold.VectorFieldClass (𝓡 3) N.carrier} {r : ℚ} (or : D.Orientations)
    (or' : D'.Orientations) {J : D.StructurePath} {J' : D'.StructurePath}
    (hz : D.basepoint ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    (hz' : D'.basepoint ∈ offCurves (range ∘ D'.lower) (range ∘ D'.upper))
    (hnn : ∀ (x y : D.Generator) (t : Disc D.lower D.upper J x y) n,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint t.1.1 n → 0 ≤ n)
    (hfin : ∀ x y n, Finite (DiscLevels.LevelDisc D.lower D.upper D.basepoint J x y n))
    (hnn' : ∀ (x y : D'.Generator) (t : Disc D'.lower D'.upper J' x y) n,
      IsClassMultiplicity (range ∘ D'.lower) (range ∘ D'.upper) D'.basepoint t.1.1 n → 0 ≤ n)
    (hfin' : ∀ x y n, Finite (DiscLevels.LevelDisc D'.lower D'.upper D'.basepoint J' x y n))
    {f : D.Generator → D'.Generator → ℤ → ℤ} (hneg : ∀ x y n, n < 0 → f x y n = 0)
    (hd : ∀ x ∈ D.spinGenerators t, ∀ y ∈ D'.spinGenerators t', ∀ n, f x y n ≠ 0 →
      deg D' y - deg D x = r + 2 * n)
    (hcomm : convolve (DiscLevels.weightCount (fun _ _ t : _ => t.1.1)
        (fun a b (s : Disc D.lower D.upper J a b) =>
          CoherentOrientation.diskSign or (x := a) (y := b) J s.1.1 s.2.1) D.basepoint) f =
      convolve f (DiscLevels.weightCount (fun _ _ t : _ => t.1.1)
        (fun a b (s : Disc D'.lower D'.upper J' a b) =>
          CoherentOrientation.diskSign or' (x := a) (y := b) J' s.1.1 s.2.1) D'.basepoint))
    (v : D.spinGenerators t × Flavour.infinity.levels →₀ ℤ) :
    levelDifferential (integralCoefficients or' J' (D'.spinGenerators t'))
        Flavour.infinity.levels (levelMap (fun (x : D.spinGenerators t) (y : D'.spinGenerators t') =>
          f x y) Flavour.infinity.levels v) =
      levelMap (fun (x : D.spinGenerators t) (y : D'.spinGenerators t') => f x y)
        Flavour.infinity.levels (levelDifferential
          (integralCoefficients or J (D.spinGenerators t)) Flavour.infinity.levels v) := by
  have : ConnectedSpace M.carrier := hM.2.2.2.2.1
  have : ConnectedSpace N.carrier := hN.2.2.2.2.1
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  have : Finite D'.Generator := AnalyticBridge.finite_generator D'
  obtain ⟨L, a, hL⟩ := hdeg.lifts D t hg
    (hasTorsionChernClass_of_isRationalHomologySphere M.orientation hM t)
  obtain ⟨L', a', hL'⟩ := hdeg.lifts D' t' hg'
    (hasTorsionChernClass_of_isRationalHomologySphere N.orientation hN t')
  have hcf := (GradedTower.isGradedBy_integralCoefficients or J hL.1
    (RationalGrading.gradingIndeterminacy_eq_zero hM D hg _)).finite
  have hc'f := (GradedTower.isGradedBy_integralCoefficients or' J' hL'.1
    (RationalGrading.gradingIndeterminacy_eq_zero hN D' hg' _)).finite
  have e : integralCoefficients or J (D.spinGenerators t) = fun x y : D.spinGenerators t => _ :=
    funext fun x => funext fun y => integralCoefficients_apply hz or hnn hfin x y
  have e' : integralCoefficients or' J' (D'.spinGenerators t') =
      fun x y : D'.spinGenerators t' => _ :=
    funext fun x => funext fun y => integralCoefficients_apply hz' or' hnn' hfin' x y
  rw [e, e']
  refine levelMap_infinity_block_comm (DiscLevels.weightCount_of_neg hnn)
    (DiscLevels.weightCount_of_neg hnn') hneg
    (fun x y n hn => (mem_spinGenerators_of_weightCount_ne_zero hn).1)
    (fun x y n hn => (mem_spinGenerators_of_weightCount_ne_zero hn).2)
    (fun x hx y hy => by simpa [e] using hcf ⟨x, hx⟩ ⟨y, hy⟩)
    (fun x hx y hy => by simpa [e'] using hc'f ⟨x, hx⟩ ⟨y, hy⟩)
    (fun x hx y hy => Set.Subsingleton.finite fun n hn m hm => ?_) hcomm v
  have hn' := hd x hx y hy n hn
  have hm' := hd x hx y hy m hm
  exact_mod_cast (show (n : ℚ) = m by linarith)

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
