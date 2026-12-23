/-
Lemmas only: the values of the map of a surgery on a binding lift to the integers.
-/
import Canon.Lemmas.FloerTheory.TriangleEdges.CornerCycle
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.Proofs.HasLevelEnds
import Canon.Lemmas.FloerAnalysis.Naturality.PushVertex
import Canon.Lemmas.HeegaardFloer.Invariance.Proofs.SpinGeneratorsClosed
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.LiftedMap
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.IntegralCoefficients
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.Parts
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.TurnedPaths

/-!
# The values of the map lift to the integers

The map of a turned two-handle counts the holomorphic triangles with a top generator in the middle
corner.  For some structures the top generator is a single one and these numbers are the reductions
of a chain map over the integers, so for some orientations of the two diagrams the map carries
reductions of classes over the integers to such reductions.

## Main results

* `FurtherProofs.ContactClass.exists_liftedValues`: the map of one triple.
* `FurtherProofs.ContactClass.hasIntegralValues`: all triples of a surgery on a binding.
-/

open scoped Manifold ContDiff Topology ENNReal Polynomial
open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration
open FloerTheory.TriangleEdges (triple tripleData)
open FloerTheory.TriangleLevels (signedDiscs)
open FloerAnalysis.AnalyticBridge (pointed data IsRegular)

noncomputable section

namespace FurtherProofs.ContactClass

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {W : BasedCobordism X X₀}
  {T : Knot.Tube K} {c : X.carrier × unitInterval → W.bordism.carrier} {h : W.IsTwoHandle T c}
  {D₀ : AnalyticDiagram (-X₀.orientation)} {J₀ : D₀.StructurePath}
  {D : AnalyticDiagram (-X.orientation)} {J : D.StructurePath}

/-- The coefficients at a single generator in the middle corner. -/
theorem coefficient_single (σ : TurnedTwoHandleTriple h D₀ J₀ D J)
    (L : ℂ → ∀ x : SymmetricProductSpace D₀.Surface (D₀.genus + 1 - 1),
      TangentSpace 𝓘(ℝ, Fin (D₀.genus + 1 - 1) → ℂ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (D₀.genus + 1 - 1) → ℂ) x)
    (top : ↥(torus (range ∘ D₀.upper) ∩ torus (range ∘ σ.third))) {G₀ : Set D₀.Generator}
    {G : Set D.Generator} (x : G₀) {y : G}
    {v : ↥(torus (range ∘ D₀.lower) ∩ torus (range ∘ σ.third))}
    (hv : Carries σ.surfaceEquiv.1 v.1 y.1.1) (n : ℤ) :
    σ.coefficient L (Finsupp.single (top, ⟨0, mem_Iic.2 le_rfl⟩) 1) G₀ G x y n =
      triangleLevelCount (range ∘ D₀.lower) (range ∘ D₀.upper) (range ∘ σ.third) D₀.basepoint L
        x.1.1 top.1 v.1 n := by
  refine (finsum_eq_single _ v fun w hw => if_neg fun hw' =>
    hw (Subtype.ext (Carries.unique hw'.symm hv.symm))).trans ((if_pos hv).trans ?_)
  rw [TurnedTwoHandleTriple.cornerSum, Finsupp.sum_single_index (zero_mul _), one_mul, add_zero]

/-- **The values of the map of a turned two-handle lift to the integers.** -/
theorem exists_liftedValues (σ : TurnedTwoHandleTriple h D₀ J₀ D J)
    (hd : 0 < D₀.genus + 1 - 1) (hd' : 0 < D.genus + 1 - 1) (hJ₀ : IsRegular D₀ hd J₀)
    (hJ : IsRegular D hd' J) {G₀ : Set D₀.Generator}
    (hG₀ : FlavourLevels.IsClassClosed (pointed D₀ hd) G₀)
    {m : D₀.homology J₀ Flavour.hat G₀ →ₗ[(ZMod 2)[X]] D.homology J Flavour.hat univ}
    (hm : σ.IsMap G₀ univ m) :
    ∃ (or₀ : D₀.Orientations) (or : D.Orientations),
      ∀ (a : D₀.integralHomology or₀ J₀ Flavour.hat G₀) (g : D₀.homology J₀ Flavour.hat G₀),
        IsModTwoReduction a g → ∃ c : D.integralHomology or J Flavour.hat univ,
          AnalyticDiagram.ReducesModTwo c (m g) := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have h₁₃ := isRegularPath_turned σ hd hd' hJ₀ hJ
  have hs := σ.surfaceEquiv.2.2.2.2.1
  have hs' : HasSubordinatePosition ((triple σ.toTripleData hd).curve 1)
      ((triple σ.toTripleData hd).curve 2) ((triple σ.toTripleData hd).w 0) 1 :=
    hasSubordinatePosition_symm (((triple σ.toTripleData hd).isCurveFamily_curve 2).injective)
      (fun i => ⟨((triple σ.toTripleData hd).isCurveFamily_curve 1).continuous i,
        ((triple σ.toTripleData hd).isCurveFamily_curve 1).injective i⟩) hs.2
  have key := exists_integralCoefficients
    (tripleData σ.toTripleData hd) (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide)
    rfl 0 (isAdmissible_triple σ hd) hs' (p := 3) (by norm_num) ENNReal.ofNat_ne_top h₁₃.1 h₁₃.2
    (Q := fun θ L => InducesOnHomology (levelMap (σ.coefficient L θ G₀ univ)
      Flavour.hat.levels) m) hm
  obtain ⟨top, L, oab, oac, f, hL, hneg, hf, hcomm⟩ := key
  have hl := range_backwards_lower σ hd hd'
  have hu := range_backwards_upper σ hd hd'
  have hE := exists_carriedGenerators (P := pointed D hd')
    (Q := (triple σ.toTripleData hd).pair 0 2 (by decide)) (backwards σ) hl hu
  obtain ⟨E, hE⟩ := hE
  have h₀ := exists_carriedSystem (data D₀ hd)
    ((tripleData σ.toTripleData hd).pairData 0 1 (by decide)) (Diffeomorph.refl 𝓘(ℂ) D₀.Surface ∞)
    rfl rfl oab
  obtain ⟨or₀, hor₀⟩ := h₀
  have h₂ := exists_carriedSystem (data D hd')
    ((tripleData σ.toTripleData hd).pairData 0 2 (by decide)) (backwards σ) hl hu oac
  obtain ⟨or, hor⟩ := h₂
  have hP₀ : (data D₀ hd).IsPath J₀ := hJ₀.1
  have e₀ : ∀ x y : D₀.Generator, ∀ n,
      AnalyticDiagram.integralHomology.count SymmetricProductSpace.mk (range ∘ D₀.lower)
        (range ∘ D₀.upper) D₀.basepoint J₀ x.1 y.1
        (fun φ O => CoherentOrientation.diskSign or₀ (x := x) (y := y) J₀ φ O) n =
      pairCount (tripleData σ.toTripleData hd) (i := 0) (j := 1) (by decide) oab J₀ D₀.basepoint
        x y n := fun x y n =>
    hor₀ J₀ J₀ hP₀ h₁₃.1.path (intertwinesPaths_id J₀) x y x y ((carries_id_iff _ _).2 rfl)
      ((carries_id_iff _ _).2 rfl) D₀.basepoint n
  have hb : backwards σ D.basepoint = D₀.basepoint :=
    σ.surfaceEquiv.1.symm_apply_eq.2 σ.surfaceEquiv.2.1.2.2.2.1.symm
  have e₁ : ∀ x y : D.Generator, ∀ n,
      AnalyticDiagram.integralHomology.count SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper) D.basepoint J x.1 y.1
        (fun φ O => CoherentOrientation.diskSign or (x := x) (y := y) J φ O) n =
      pairCount (tripleData σ.toTripleData hd) (i := 0) (j := 2) (by decide) oac σ.output
        D₀.basepoint (E x) (E y) n := fun x y n => by
    rw [← hb]
    exact hor J σ.output hJ.1 h₁₃.2.path (intertwinesPaths_backwards σ) x y (E x) (E y) (hE x)
      (hE y) D.basepoint n
  have hcl : ∀ x ∈ G₀, ∀ y ∉ G₀, ∀ n, pairCount (tripleData σ.toTripleData hd) (i := 0) (j := 1)
      (by decide) oab J₀ D₀.basepoint x y n = 0 := fun x hx y hy n =>
    pairCount_eq_zero _ _ _ _ _ (fun hne => hy ((hG₀ x y hne).1 hx)) n
  have hcomm' := convolve_restrict hcomm hcl E
  refine ⟨or₀, or, fun a g hag => ?_⟩
  have : Finite D₀.Generator := AnalyticBridge.finite_generator D₀
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  have : Finite G₀ := Finite.of_injective (fun x : G₀ => (x : D₀.Generator)) Subtype.val_injective
  have : Finite (univ : Set D.Generator) := Finite.of_injective
    (fun x : (univ : Set D.Generator) => (x : D.Generator)) Subtype.val_injective
  have e₀' : (fun x y : G₀ => pairCount (tripleData σ.toTripleData hd) (i := 0) (j := 1)
      (by decide) oab J₀ D₀.basepoint x.1 y.1) = fun x y : G₀ =>
      AnalyticDiagram.integralHomology.count SymmetricProductSpace.mk (range ∘ D₀.lower)
        (range ∘ D₀.upper) D₀.basepoint J₀ x.1.1 y.1.1
        (fun φ O => CoherentOrientation.diskSign or₀ (x := x.1) (y := y.1) J₀ φ O) :=
    funext fun x => funext fun y => funext fun n => (e₀ x.1 y.1 n).symm
  have e₁' : (fun x y : (univ : Set D.Generator) => pairCount (tripleData σ.toTripleData hd)
      (i := 0) (j := 2) (by decide) oac σ.output D₀.basepoint (E x.1) (E y.1)) =
      fun x y : (univ : Set D.Generator) =>
      AnalyticDiagram.integralHomology.count SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper) D.basepoint J x.1.1 y.1.1
        (fun φ O => CoherentOrientation.diskSign or (x := x.1) (y := y.1) J φ O) :=
    funext fun x => funext fun y => funext fun n => (e₁ x.1 y.1 n).symm
  have e₂ := congrArg (fun u => FlavourLevels.convolve u
    fun (x : G₀) (y : (univ : Set D.Generator)) => f x.1 (E y.1)) e₀'
  have e₃ := congrArg (fun u => FlavourLevels.convolve
    (fun (x : G₀) (y : (univ : Set D.Generator)) => f x.1 (E y.1)) u) e₁'
  have e₄ := e₂.symm.trans (hcomm'.trans e₃)
  have e₅ : ∀ (x : G₀) (y : (univ : Set D.Generator)), (f x.1 (E y.1) 0 : ZMod 2) =
      σ.coefficient L (Finsupp.single (top, ⟨0, mem_Iic.2 le_rfl⟩) 1) G₀ univ x y 0 := fun x y =>
    (hf x.1 (E y.1) 0).trans (coefficient_single σ L top x (hE y.1).symm 0).symm
  exact exists_isModTwoReduction_map (G := G₀) (G' := (univ : Set D.Generator))
    (f := fun (x : G₀) (y : (univ : Set D.Generator)) => f x.1 (E y.1))
    (fun x y n hn => if_pos hn) (fun x y n hn => if_pos hn)
    (fun x y n hn => hneg x.1 (E y) n hn) e₄ e₅ hL hag

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {π : X.carrier → ℂ}

/-- **The values of the maps of a surgery on a binding lift to the integers.** -/
theorem hasIntegralValues (S : BindingSurgery X K π) : HasIntegralValues S := by
  intro D₀ D
  by_cases hd : 0 < D₀.genus + 1 - 1
  · refine AnalyticDiagram.holdsForGenericPath_mono
      (AnalyticBridge.holdsForGenericPath_isRegular D₀ hd) fun J₀ hJ₀ => ?_
    by_cases hd' : 0 < D.genus + 1 - 1
    · exact AnalyticDiagram.holdsForGenericPath_mono
        (AnalyticBridge.holdsForGenericPath_isRegular D hd') fun J hJ σ m hm =>
          exists_liftedValues σ hd hd' hJ₀ hJ (isClassClosed_spinGenerators hd _) hm
    · exact holdsForGenericPath_of_forall D fun J σ => absurd (pos_of_turnedTwoHandle' σ) hd'
  · exact holdsForGenericPath_of_forall D₀ fun J₀ => holdsForGenericPath_of_forall D fun J σ =>
      absurd (pos_of_turnedTwoHandle σ) hd

end FurtherProofs.ContactClass

end
