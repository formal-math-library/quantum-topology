/-
Lemmas only: homogeneous images of the triangle maps in the quadruple of a frame.
-/
import Canon.Lemmas.FloerTheory.InvolutiveCobordism.Proofs.SpinClass
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.PlacedTriples
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.ReducedMap
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.TurnedImages

/-!
# Homogeneous classes of open books and the quadruple of a frame

Let the class over the integers of an open book of an integral homology sphere be homogeneous modulo
an integer.  Then all triangle maps of the first three families of the quadruple of a frame, if
these are the circles of the triple up to isotopies and handleslides, have a homogeneous image.

## Main results

* `FurtherProofs.OpenBook.isPlusGenerator_vertex`: homogeneous generators reduce.
* `FurtherProofs.OpenBook.hasHomogeneousTriple_of_integral`: the triple of an open book.
* `FurtherProofs.OpenBook.hasHomogeneousTriple_quadruple`: the quadruple of a frame.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality Manifold3
open FurtherProofs.FloerNaturality FurtherProofs.ContactClass
open ContactCurves.CobordismReduction (CountsReduce)
open FarFloer.ContactIndependence (TriangleOrientation IsIntegralTopGenerator middleCoefficient
  nearlySymmetricFor triangleFamilies)
open FloerTheory.TriangleEdges (triple tripleData)
open FloerAnalysis.AnalyticBridge (pointed data IsRegular)
open FloerAnalysis.FlavourLevels (IsClassClosed)
open FloerAnalysis.Surgery (TriangleFrame)
open scoped Manifold ContDiff ENNReal Polynomial

noncomputable section

namespace FurtherProofs.OpenBook

/-- A based manifold with first homology of order one is an integral homology sphere. -/
theorem isIntegralHomologySphere_of_order {X : BasedThreeManifold}
    (hX : firstHomologyOrder X.carrier = 1) : IsIntegralHomologySphere (𝓡 3) X.carrier :=
  ⟨by simp, inferInstance, inferInstance, inferInstance, inferInstance,
    (Nat.card_eq_one_iff_unique.1 hX).1⟩

/-- **Homogeneous generators at a vertex reduce** to generators of the plus group modulo two. -/
theorem isPlusGenerator_vertex {X : BasedThreeManifold} {s : X.SpinClass}
    (m : FloerVertex X Flavour.hat s) (o : m.diagram.Orientations) (hd : 0 < m.diagram.genus)
    (hp : Nonempty (m.diagram.integralHomology o m.path Flavour.plus
      (m.diagram.spinGenerators s) ≃+ ℤ))
    {a : m.diagram.integralHomology o m.path Flavour.hat (m.diagram.spinGenerators s)}
    {g : m.diagram.homology m.path Flavour.hat (m.diagram.spinGenerators s)}
    (ha : m.diagram.IsHomogeneousGenerator o m.path (m.diagram.spinGenerators s) a)
    (hg : IsModTwoReduction a g) : IsPlusGenerator m.path (m.diagram.spinGenerators s) g := by
  obtain ⟨e⟩ := hp
  have : Finite m.diagram.Generator := AnalyticBridge.finite_generator m.diagram
  have hd' : 0 < m.diagram.genus + 1 - 1 := hd
  exact isHomogeneousGenerator_of_isModTwoReduction (c := signedCoefficients o m.path _)
    (FloerTheory.ContactClass.countsReduce_vertex m o) (fun x y n hn => if_pos hn)
    (levelDifferential_plus_comp_self_of_antichain
      (FloerTheory.GenericPaths.isRegular_of_mem hd' m.mem_generic)
      (FloerTheory.GenericPaths.hasDomainAntichain_of_isAdmissibleFor hd' m.isAdmissible) o) e ha hg

/-- The second and third families of a turned two-handle are in subordinate position. -/
theorem hasSubordinatePosition_turned {X X₀ : BasedThreeManifold}
    {K : Knot.Link (𝓡 3) X.carrier 1} {W : BasedCobordism X X₀} {T : Knot.Tube K}
    {c : X.carrier × unitInterval → W.bordism.carrier} {h : W.IsTwoHandle T c}
    {D₀ : AnalyticDiagram (-X₀.orientation)} {J₀ : D₀.StructurePath}
    {D : AnalyticDiagram (-X.orientation)} {J : D.StructurePath}
    (σ : TurnedTwoHandleTriple h D₀ J₀ D J) (hd : 0 < D₀.genus + 1 - 1) :
    HasSubordinatePosition ((triple σ.toTripleData hd).curve 1)
      ((triple σ.toTripleData hd).curve 2) ((triple σ.toTripleData hd).w 0) 1 :=
  hasSubordinatePosition_symm (((triple σ.toTripleData hd).isCurveFamily_curve 2).injective)
    (fun i => ⟨((triple σ.toTripleData hd).isCurveFamily_curve 1).continuous i,
      ((triple σ.toTripleData hd).isCurveFamily_curve 1).injective i⟩)
    σ.surfaceEquiv.2.2.2.2.1.2

variable {X : BasedThreeManifold} {s : X.SpinClass} {K : Knot.Link (𝓡 3) X.carrier 1}
  {π : X.carrier → ℂ} {S : BindingSurgery X K π}
  {n : FloerVertex (⟨X.carrier, -X.orientation, X.basepoint⟩ : BasedThreeManifold) Flavour.hat s}
  {m : FloerVertex (⟨S.result.carrier, -S.result.orientation, S.result.basepoint⟩ :
    BasedThreeManifold) Flavour.hat S.canonicalClass}
  (σ : TurnedTwoHandleTriple S.isTwoHandle m.diagram m.path n.diagram n.path)
  {hd : 0 < m.diagram.genus + 1 - 1}

/-- **The triple of an open book** whose class over the integers, for one regular choice of the data
of the triangles, is homogeneous modulo an integer has a homogeneous image. -/
theorem hasHomogeneousTriple_of_integral [Fact (1 ≤ (3 : ℝ≥0∞))]
    (hX : firstHomologyOrder X.carrier = 1) {o₀ : m.diagram.Orientations}
    {o : n.diagram.Orientations}
    (hp : Nonempty (m.diagram.integralHomology o₀ m.path Flavour.plus
      (m.diagram.spinGenerators S.canonicalClass) ≃+ ℤ)) {M : n.diagram.Generator → ℤ}
    (hM : n.diagram.IsRelativeGrading univ M) {Q : m.diagram.StructurePath}
    (hQ : (tripleData σ.toTripleData hd).IsRegularPath 3 1 2 (by decide) Q)
    {oβ : CoherentOrientation (nearlySymmetricFor σ.nearDiagonal σ.metric)
      (torus (range ∘ m.diagram.upper)) (torus (range ∘ σ.third))}
    {oγ : CoherentOrientation (nearlySymmetricFor σ.nearDiagonal σ.metric)
      (torus (range ∘ m.diagram.lower)) (torus (range ∘ σ.third))}
    {θ : ↥(torus (range ∘ m.diagram.upper) ∩ torus (range ∘ σ.third)) × ↥(Iic (0 : ℤ)) →₀ ℤ}
    (hθ : IsIntegralTopGenerator (range ∘ m.diagram.upper) (range ∘ σ.third) m.diagram.basepoint
      σ.marked oβ Q θ)
    {L : EndomorphismFamily 𝓘(ℝ, Fin (m.diagram.genus + 1 - 1) → ℂ) m.diagram.SymProduct}
    (hL : (tripleData σ.toTripleData hd).IsRegularFamily 3
      (trianglePaths (0 : Fin 3) 2 m.path Q σ.output) 0 1 2 L)
    (τ : TriangleOrientation o₀ oβ oγ m.path Q σ.output
      (triangleFamilies (range ∘ m.diagram.lower) (range ∘ m.diagram.upper) (range ∘ σ.third)
        σ.marked σ.nearDiagonal σ.metric m.path Q σ.output) ∅)
    {f : m.diagram.integralHomology o₀ m.path Flavour.hat
        (m.diagram.spinGenerators S.canonicalClass) →ₗ[ℤ[X]]
      n.diagram.integralHomology o n.path Flavour.hat univ}
    (hf : InducesOnHomology (levelMap (fun (x : m.diagram.spinGenerators S.canonicalClass)
      (y : (univ : Set n.diagram.Generator)) =>
        middleCoefficient τ m.diagram.basepoint L σ.surfaceEquiv.1 θ 1 x.1 y.1.1)
          Flavour.hat.levels) f)
    {a : m.diagram.integralHomology o₀ m.path Flavour.hat
      (m.diagram.spinGenerators S.canonicalClass)}
    (ha : m.diagram.IsHomogeneousGenerator o₀ m.path (m.diagram.spinGenerators S.canonicalClass) a)
    {N : ℕ} (hN : IsHomogeneousModulo (c := diskCoefficient
      (X := ⟨X.carrier, -X.orientation, X.basepoint⟩) o n.path univ)
        (fun x : (univ : Set n.diagram.Generator) => M x) N (f a)) :
    HasHomogeneousTriple (triple σ.toTripleData hd) 0 0 1 2 N
      (m.diagram.spinGenerators S.canonicalClass) := by
  have hI := isIntegralHomologySphere_of_order hX
  have hR := FloerTheory.InvolutiveCobordism.isRationalHomologySphere hI
  obtain ⟨hone⟩ := FloerTheory.InvolutiveCobordism.nonempty_unique_spinClass X hI
  have hG : n.diagram.spinGenerators s = univ := eq_univ_of_forall fun x => by
    obtain ⟨t, ht, -⟩ := SpinClass.existsUnique_mem_spinGenerators n.diagram x
    exact (hone.uniq t).trans (hone.uniq s).symm ▸ ht
  have hd' := pos_of_turnedTwoHandle' σ
  have hJ₀ := FloerTheory.GenericPaths.isRegular_of_mem hd m.mem_generic
  have hJ := FloerTheory.GenericPaths.isRegular_of_mem hd' n.mem_generic
  have hc : CountsReduce o n.path univ := hG ▸ FloerTheory.ContactClass.countsReduce_vertex n o
  have : Finite n.diagram.Generator := AnalyticBridge.finite_generator n.diagram
  obtain ⟨g, hg, -⟩ := FloerTheory.ContactClass.existsUnique_reducesModTwo_vertex m o₀ a
  exact hasHomogeneousTriple_turned σ hJ₀ hJ hQ
    (isTopGenerator_of_isIntegralTopGenerator (tripleData σ.toTripleData hd) (by decide) rfl 0
      (isAdmissible_triple σ hd) (hasSubordinatePosition_turned σ hd) hQ hθ) hL
    (isClassClosed_spinGenerators hd _) (isPlusGenerator_vertex m o₀ hd hp ha hg)
    (hasTorsionChernClass_of_isRationalHomologySphere _ hR s) hG (hG.symm ▸ hM) fun m₂ hm₂ =>
      hN.reduction hc (isModTwoReduction_of_induces
        (fun x y => cast_middleCoefficient σ hd hd' hJ₀ hJ hQ hL τ θ x y 0) hf hm₂ hg)

section Frame

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {W : BasedCobordism X X₀}
  {T : Knot.Tube K} {c : X.carrier × unitInterval → W.bordism.carrier} {h : W.IsTwoHandle T c}
  {D₀ : AnalyticDiagram (-X₀.orientation)} {J₀ : D₀.StructurePath}
  {D : AnalyticDiagram (-X.orientation)} {J : D.StructurePath}
  (σ : TurnedTwoHandleTriple h D₀ J₀ D J) {hd : 0 < D₀.genus + 1 - 1}

/-- **The quadruple of a frame** of a turned two-handle. -/
theorem hasHomogeneousTriple_quadruple [Fact (1 ≤ (3 : ℝ≥0∞))] {t : ℕ}
    {F : TriangleFrame D₀.Surface t} {V C : Set D₀.Surface} {circ : D₀.Surface → Fin (t + 1)}
    {lo hi : D₀.Surface → ℝ} {ch : D₀.Surface → OpenPartialHomeomorph (univ : Set D₀.Surface) ℂ}
    {q : D₀.Surface → ZMod 4 → D₀.Surface} {ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1}
    (hs : F.IsSmall V C circ lo hi ch q hε hε')
    (hS : _root_.Surface.IsOfType D₀.Surface (t + 1) 0 0)
    (hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ)
    (hQ : (F.quadruple hs hS hc).IsAdmissible) (hw : F.base = D₀.basepoint)
    (ht : t + 1 = D₀.genus + 1 - 1) (h0 : range (range ∘ F.lower) = range (range ∘ D₀.lower))
    (h1 : range (range ∘ F.meridianSystem) = range (range ∘ D₀.upper))
    (h2 : AreEquivalentFamilies F.base (fun i => σ.third (Fin.cast ht i)) (F.middleSystem hε hε'))
    {G : Set D₀.Generator} (hG : IsClassClosed (pointed D₀ hd) G) {n : ℕ}
    (H : HasHomogeneousTriple (triple σ.toTripleData hd) 0 0 1 2 n G) :
    IsClassClosed ((F.quadruple hs hS hc).pair 0 1 (by decide)) {y | ∃ x ∈ G, HEq x.1 y.1} ∧
      HasHomogeneousTriple (F.quadruple hs hS hc) (0 : Fin 1) 0 1 2 n
        {y | ∃ x ∈ G, HEq x.1 y.1} :=
  H.quadruple hs hS hc hQ rfl (isAdmissible_triple σ hd) hw.symm ht h0 h1 h2
    (hasSubordinatePosition_turned σ hd) hG

end Frame

end FurtherProofs.OpenBook

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
