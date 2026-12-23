/-
The regular choice behind the map of a turned two-handle over the integers.
-/
import Canon.Lemmas.FurtherTheory.Naturality.Proofs.StepPaths
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.GenericAssembly
import Canon.Lemmas.FloerAnalysis.TRI.TriangleFamilyMono
import Canon.Lemmas.Links2.Proofs.FloerAnalysis.RegularPath
import Canon.Lemmas.Links5.RegularTriangle
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.TurnedPaths
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerChange.Proofs.RestrictedCounts
import Canon.Lemmas.StatementNotions.SignedTriangleMap.SignedMaps

/-!
# The regular choice behind the map of a turned two-handle

The map of a turned two-handle over the integers is the signed count of the triangles for one path
of the middle corner and one family over the triangle that are cut out transversally.  These are
regular in the sense of the triples of circles, so that the theorems on triples apply to the map.

## Main results

* `FurtherProofs.OpenBook.exists_regularChoice`: the statement above.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherProofs.ContactClass StatementNotions
open FarFloer.ContactIndependence (TriangleOrientation IsIntegralTopGenerator middleCoefficient
  triangleFamilies nearlySymmetricFor)
open FloerTheory.TriangleEdges (triple tripleData)
open FloerAnalysis.AnalyticBridge (pointed data IsRegular)
open scoped Manifold ContDiff ENNReal Polynomial

noncomputable section

namespace FurtherProofs.OpenBook

section General

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hp : 2 < p) (hp' : p ≠ ⊤) {i j l : Fin N} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
include hp hp'

/-- A path that is cut out transversally is regular in both readings. -/
theorem isRegularPath_of_isTransverse {P : D.PathOn} (hP : (Δ.pairData i j hij).IsPath P)
    (h : IsTransverseStripFamily (fun s _ => P s) (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j))) : Δ.IsRegularPath p i j hij P :=
  FurtherTheory.TriangleEdges.isRegularPath_of_isMinusRegular Δ hij hP
    fun x y _ u ⟨_, hw, _, hol⟩ ⟨z, hz⟩ =>
      (Published2.Links.FloerAnalysis.hasRegularDiscs_iff Δ hij hp hp' hP).2 h hP x y u ⟨hw, hol⟩
        ⟨z, ⟨-Complex.I, by simp⟩, (hw.1 ⟨-Complex.I, by simp⟩ rfl).symm ▸ hz⟩

/-- A family with transverse triangles is regular. -/
theorem isRegularFamily_of_hasRegularTriangles {J : Fin N → Fin N → D.PathOn}
    (hJij : (Δ.pairData i j hij).IsPath (J i j)) (hJjl : (Δ.pairData j l hjl).IsPath (J j l))
    (hJil : (Δ.pairData i l hil).IsPath (J i l)) {K : D.FamilyOn}
    (hK : K ∈ triangleFamilies (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l))
    (h : Published5.HasRegularTriangles K (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l))) : Δ.IsRegularFamily p J i j l K :=
  hK.elim fun T hT => ⟨(Links5.hasRegularTriangles_iff Δ hij hjl hil hJij hJjl hJil hT hp hp').1 h,
    max 1 T, le_max_left _ _, hT.mono (le_max_right _ _)⟩

end General

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {W : BasedCobordism X X₀}
  {T : Knot.Tube K} {c : X.carrier × unitInterval → W.bordism.carrier} {h : W.IsTwoHandle T c}
  {D₀ : AnalyticDiagram (-X₀.orientation)} {J₀ : D₀.StructurePath}
  {D : AnalyticDiagram (-X.orientation)} {J : D.StructurePath}
  (σ : TurnedTwoHandleTriple h D₀ J₀ D J) {hd : 0 < D₀.genus + 1 - 1} {hd' : 0 < D.genus + 1 - 1}

/-- **The regular choice** behind the map of a turned two-handle over the integers. -/
theorem exists_regularChoice [Fact (1 ≤ (3 : ℝ≥0∞))] (hJ₀ : IsRegular D₀ hd J₀)
    (hJ : IsRegular D hd' J) {o₀ : D₀.Orientations} {o : D.Orientations} {G₀ : Set D₀.Generator}
    {G : Set D.Generator}
    {f : D₀.integralHomology o₀ J₀ Flavour.hat G₀ →ₗ[ℤ[X]] D.integralHomology o J Flavour.hat G}
    (hf : IsSignedUpperMap.ofTriple (X := TurnedTwoHandleTriple.reversed X₀)
      (X' := TurnedTwoHandleTriple.reversed X) (D := D₀) (D' := D) σ.toTripleData σ.output
        σ.surfaceEquiv.1 o₀ o f) :
    ∃ (Q : D₀.StructurePath)
      (oβ : CoherentOrientation (nearlySymmetricFor σ.nearDiagonal σ.metric)
        (torus (range ∘ D₀.upper)) (torus (range ∘ σ.third)))
      (oγ : CoherentOrientation (nearlySymmetricFor σ.nearDiagonal σ.metric)
        (torus (range ∘ D₀.lower)) (torus (range ∘ σ.third)))
      (θ : ↥(torus (range ∘ D₀.upper) ∩ torus (range ∘ σ.third)) × ↥(Iic (0 : ℤ)) →₀ ℤ)
      (τ : TriangleOrientation o₀ oβ oγ J₀ Q σ.output
        (triangleFamilies (range ∘ D₀.lower) (range ∘ D₀.upper) (range ∘ σ.third)
          σ.marked σ.nearDiagonal σ.metric J₀ Q σ.output) ∅)
      (L : EndomorphismFamily 𝓘(ℝ, Fin (D₀.genus + 1 - 1) → ℂ) D₀.SymProduct),
      (tripleData σ.toTripleData hd).IsRegularPath 3 1 2 (by decide) Q ∧
      IsIntegralTopGenerator (range ∘ D₀.upper) (range ∘ σ.third) D₀.basepoint σ.marked oβ Q θ ∧
      (tripleData σ.toTripleData hd).IsRegularFamily 3
        (FurtherProofs.FloerNaturality.trianglePaths (0 : Fin 3) 2 J₀ Q σ.output) 0 1 2 L ∧
      InducesOnHomology (levelMap (fun (x : G₀) (y : G) =>
        middleCoefficient τ D₀.basepoint L σ.surfaceEquiv.1 θ 1 x.1 y.1.1) Flavour.hat.levels)
          f := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  obtain ⟨hP, hR⟩ := isRegularPath_turned σ hd hd' hJ₀ hJ
  obtain ⟨Q, oβ, oγ, θ, τ, L, F, hθ, hL, hreg, -, -, hF⟩ := hf
  have hQ' := isRegularPath_of_isTransverse (tripleData σ.toTripleData hd) hp hp' (i := 1)
    (j := 2) (by decide) hθ.1.1.1 hθ.1.2
  have hL' := isRegularFamily_of_hasRegularTriangles (tripleData σ.toTripleData hd) hp hp'
    (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide)
      (J := FloerNaturality.trianglePaths (0 : Fin 3) 2 J₀ Q σ.output) hP.path hQ'.path hR.path hL
        hreg
  have hF' := hasCoefficients_iff.1 hF
  exact ⟨Q, oβ, oγ, θ, τ, L, hQ', hθ, hL', hF'⟩

end FurtherProofs.OpenBook

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
