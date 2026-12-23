/-
Lemmas only: a homogeneous value of the map of a turned two-handle, read in its triple.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.Parts
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.TurnedMap
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.BookDegree
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.PlusCycles
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.RelatedImages

/-!
# Homogeneous values of the map of a turned two-handle

Let the map of a turned two-handle carry a generator of the plus group to a class that is
homogeneous modulo an integer.  Then the triangle maps of its three families of circles have a
homogeneous image.

## Main results

* `FurtherProofs.OpenBook.hasHomogeneousTriple_turned`: the statement above.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
  FurtherProofs.FloerNaturality FurtherProofs.ContactClass
open FurtherTheory.FloerNaturality.Associativity (rightProduct discs)
open FloerTheory.TriangleEdges (triple tripleData)
open FloerAnalysis.AnalyticBridge (pointed data IsRegular)
open FloerAnalysis.FlavourLevels (restrictCoeff IsClassClosed)
open HeegaardFloer.PolynomialHomology ContactCurves.CobordismReduction
open scoped Manifold ContDiff ENNReal Polynomial

noncomputable section

namespace FurtherProofs.OpenBook

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {W : BasedCobordism X X₀}
  {T : Knot.Tube K} {c : X.carrier × unitInterval → W.bordism.carrier} {h : W.IsTwoHandle T c}
  {D₀ : AnalyticDiagram (-X₀.orientation)} {J₀ : D₀.StructurePath}
  {D : AnalyticDiagram (-X.orientation)} {J : D.StructurePath}
  (σ : TurnedTwoHandleTriple h D₀ J₀ D J) {hd : 0 < D₀.genus + 1 - 1} {hd' : 0 < D.genus + 1 - 1}

/-- **The triple of a turned two-handle** whose map, for one regular choice, has a homogeneous value
at a generator of the plus group. -/
theorem hasHomogeneousTriple_turned [Fact (1 ≤ (3 : ℝ≥0∞))] (hJ₀ : IsRegular D₀ hd J₀)
    (hJ : IsRegular D hd' J) {Q : D₀.StructurePath}
    (hQ : (tripleData σ.toTripleData hd).IsRegularPath 3 1 2 (by decide) Q)
    {θ : ↥(torus (range ∘ D₀.upper) ∩ torus (range ∘ σ.third)) × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (hθ : IsTopGenerator (range ∘ D₀.upper) (range ∘ σ.third) D₀.basepoint Q θ)
    {L : EndomorphismFamily 𝓘(ℝ, Fin (D₀.genus + 1 - 1) → ℂ) D₀.SymProduct}
    (hL : (tripleData σ.toTripleData hd).IsRegularFamily 3
      (trianglePaths (0 : Fin 3) 2 J₀ Q σ.output) 0 1 2 L)
    {G₀ : Set D₀.Generator} (hG₀ : IsClassClosed (pointed D₀ hd) G₀)
    {g : D₀.homology J₀ Flavour.hat G₀} (hg : IsPlusGenerator J₀ G₀ g)
    {s : Manifold.VectorFieldClass (𝓡 3) X.carrier} (ht : HasTorsionChernClass (-X.orientation) s)
    (hs : D.spinGenerators s = univ)
    {M : D.Generator → ℤ} (hM : D.IsRelativeGrading (D.spinGenerators s) M) {n : ℕ}
    (hn : ∀ m : D₀.homology J₀ Flavour.hat G₀ →ₗ[(ZMod 2)[X]] D.homology J Flavour.hat univ,
      InducesOnHomology (levelMap (σ.coefficient L θ G₀ univ) Flavour.hat.levels) m →
        IsHomogeneousModulo (fun y : (univ : Set D.Generator) => M y) n (m g)) :
    HasHomogeneousTriple (triple σ.toTripleData hd) 0 0 1 2 n G₀ := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have := INV.compactSpace_surface D₀.isDiagram
  obtain ⟨hP, hR⟩ := isRegularPath_turned σ hd hd' hJ₀ hJ
  have hφ : IsUpperMap (tripleData σ.toTripleData hd) 0 .hat h12 J₀ σ.output
      (levelMap (restrictCoeff (rightProduct (D := triple σ.toTripleData hd) (i := 0) (j := 1)
        (l := 2) 0 L θ) G₀ univ) Flavour.hat.levels) := by
    have := isUpperMap_rightProduct (m := 0) (f := .hat) (S₁ := G₀)
      (S₃ := (univ : Set ((triple σ.toTripleData hd).Generator 0 2))) h01 h12 hL
      (by rwa [trianglePaths_snd _ _ _ h01]) (by rwa [trianglePaths_snd _ _ _ h01])
    rwa [trianglePaths_fst _ _ _ h12, trianglePaths_top] at this
  obtain ⟨e, hcar, he, hσ⟩ := exists_carriedOutput σ hd
  have hrel := isEquivariantChainMap_relabel (L := Flavour.hat.levels) e
    (b := fun x y : (univ : Set D.Generator) => levelCount SymmetricProductSpace.mk
      (range ∘ D.lower) (range ∘ D.upper) D.basepoint J x.1.1 y.1.1)
    (a := restrictCoeff (discs (D := triple σ.toTripleData hd) (i := 0) (j := 2) 0 σ.output) univ
      univ) he
  have hmap := levelMap_eq_relabel_comp e (L := Flavour.hat.levels)
    (c := restrictCoeff (rightProduct (D := triple σ.toTripleData hd) (i := 0) (j := 1) (l := 2) 0
      L θ) G₀ univ) (hσ L θ G₀)
  have hchain := (hφ.areHomotopicAt (isProductSetting_of_isAdmissible (f := .hat) rfl
    (isAdmissible_triple σ hd) 0 h01 h12 h02 hG₀ fun h => absurd (show (-1 : ℤ) = 0 from h)
      (by norm_num)) hP hR hφ).comp_left hrel
  rw [← hmap] at hchain
  obtain ⟨m, hm⟩ := exists_inducesOnHomology hchain.1.2 hchain.1.1
  obtain ⟨k, v, hv, hk, hkv⟩ := hn m hm
  replace hm := (congrArg (InducesOnHomology · m) hmap).mp hm
  have : Finite D₀.Generator := AnalyticBridge.finite_generator D₀
  have : Finite G₀ := Finite.of_injective (fun x : G₀ => (x : D₀.Generator)) Subtype.val_injective
  obtain ⟨x, hx, rfl, hr, hgen⟩ := exists_homogeneous_cycle (fun x y n hn => if_pos hn) hg
  obtain ⟨v, rfl⟩ := (bijective_relabel e).2 v
  obtain ⟨hfx, hfe⟩ := hm.2.2 x ((mem_stableCycles (commute_lowerLevel_hat _)).2 hx)
  obtain ⟨w, hw⟩ := PolynomialHomology.sub_mem_range (commute_lowerLevel_hat _)
    (hv := (mem_stableCycles (commute_lowerLevel_hat _)).1 hfx)
    (hw := (mem_stableCycles (commute_lowerLevel_hat _)).1 hv) (hfe.symm.trans hkv.symm)
  obtain ⟨w, rfl⟩ := (bijective_relabel e).2 w
  refine ⟨h01, h12, h02, tripleData σ.toTripleData hd, J₀, σ.output, _, hP, hR, hφ, x, v,
    ⟨hx, fun p hp q hq => ?_, hgen⟩, fun p hp q hq => ?_, w, (bijective_relabel e).1 ?_⟩
  · obtain ⟨φ, r, hφr, hμ⟩ := hr p hp q hq
    have := hasDegreeDifference_of_discClass (D := triple σ.toTripleData hd) rfl 0 h01 hμ hφr
    exact ⟨0, by simpa using this⟩
  · have hmod : ∀ {p : ↥(univ : Set ((triple σ.toTripleData hd).Generator 0 2)) ×
        Flavour.hat.levels}, p ∈ v.support → M (e p.1) ≡ k [ZMOD n] := fun {p} hp => by
      have := hk (e p.1, p.2) (Finsupp.mem_support_iff.2 ((Finsupp.mapDomain_apply
        (e.injective.prodMap injective_id) v p).trans_ne (Finsupp.mem_support_iff.1 hp)))
      rwa [levelDegree, show (p.2 : ℤ) = 0 from p.2.2, mul_zero, add_zero] at this
    obtain ⟨l, el⟩ := ((hmod hq).trans (hmod hp).symm).dvd
    have hgen : ∀ y : D.Generator, y ∈ D.spinGenerators s := fun y => hs ▸ mem_univ y
    obtain ⟨ξ, μ, r, hμ, hr⟩ :=
      FloerTheory.ConjugationDegree.exists_class (hgen (e p.1)) (hgen (e q.1))
    obtain ⟨hl, hu, -, hz, -, hh, hh'⟩ := σ.surfaceEquiv.2.1
    obtain ⟨hD, hD', -⟩ := RationalGrading.crossing_families D
    obtain ⟨η, hμ', hr'⟩ := exists_class_of_carries
      ((triple σ.toTripleData hd).isCurveFamily_curve 0)
      ((triple σ.toTripleData hd).isCurveFamily_curve 2) hD hD' hh hh' σ.intertwines hl hu
      (hcar p.1) (hcar q.1) ξ hμ (hz ▸ hr)
    have := hasDegreeDifference_of_discClass (D := triple σ.toTripleData hd) rfl 0 h02 hμ' hr'
    rw [← FloerTheory.ConjugationDegree.sub_eq_shiftedIndex ht hM (hgen _) (hgen _) ξ hμ hr] at this
    exact ⟨l, el ▸ this⟩
  · exact (LinearMap.congr_fun hrel.2 w).trans (hw.trans (map_sub _ _ _).symm)

end FurtherProofs.OpenBook

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
