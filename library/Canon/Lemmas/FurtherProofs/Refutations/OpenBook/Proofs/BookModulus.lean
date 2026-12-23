/-
Lemmas only: the modulus of the class of an open book with one more boundary twist.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.BoundaryTwist.Proofs.MiddleMoves
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.TopAssembly
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.FrameImages
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.FrameOfTriple
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.LongitudeProduct

/-!
# The modulus of the class of a twisted open book

Let an open book of an integral homology sphere come from another one by one more twist along the
boundary of the page, and let the surgery on the old binding have a triple with a nonzero product.
If the class of the new book, modulo two, is homogeneous modulo an integer, then this integer
divides twice the genus of the fibre less two.  Both surgeries have one result, and their triples
are two faces of the quadruple of a twisted frame.

## Main results

* `FurtherProofs.OpenBook.isUnit_det_middleSystem`: the diagram of the manifold of the new book.
* `FurtherProofs.OpenBook.dvd_of_twistedSurgery`: the statement above.
-/

open Set Function FloerAnalysis FloerAnalysis.Surgery HeegaardFloer Knot.Tube Canon Manifold3
open FurtherProofs.ContactClass
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open FloerTheory.TriangleEdges (triple)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.OpenBook

/-- **The middle family** of a twisted frame makes a diagram of the manifold of the knot with the
lower circles. -/
theorem isUnit_det_middleSystem {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1}
    {T : Knot.Tube K} {E : DualTube X X₀ T} {W : BasedCobordism X X₀}
    {c : X.carrier × unitInterval → W.bordism.carrier} {h : W.IsTwoHandle T c}
    {D₀ : AnalyticDiagram (-X₀.orientation)} {J₀ : D₀.StructurePath}
    {D : AnalyticDiagram (-X.orientation)} {J : D.StructurePath}
    (σ : TurnedTwoHandleTriple h D₀ J₀ D J) {t : ℕ} {F : TriangleFrame D₀.Surface t}
    {i k : Fin (D₀.genus + 1 - 1)} {G : ℝ × ℝ → D₀.Surface} {γ : Circle → D₀.Surface} {s₀ δ : ℝ}
    {χ : ℝ → ℝ} {Q L : Set D₀.Surface} {circ : D₀.Surface → Fin (t + 1)} {lo hi : D₀.Surface → ℝ}
    {ch : D₀.Surface → OpenPartialHomeomorph (univ : Set D₀.Surface) ℂ}
    {q : D₀.Surface → ZMod 4 → D₀.Surface} {ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1} [Nonempty D₀.Surface]
    (hF : IsTwistedFrame D₀.upper σ.third F i k G γ s₀ δ χ)
    (hE : ∀ y, E.toBase y ∉ T.closedTube → W.bordism.outEnd y = c (E.toBase y, 1))
    (hX : firstHomologyOrder X.carrier = 1)
    (hlow : range (range ∘ F.lower) = range (range ∘ D₀.lower))
    (hs : F.IsSmall Q L circ lo hi ch q hε hε')
    (hS : _root_.Surface.IsOfType D₀.Surface (t + 1) 0 0)
    (hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ)
    (hadm : (F.quadruple hs hS hc).IsAdmissible) :
    IsUnit (Matrix.of fun i j =>
      algebraicIntersection (F.lower i) (F.middleSystem hε hε' j)).det := by
  obtain ⟨-, -, -, hside, himage⟩ := isTurnedTriple_triple σ i.pos hE
  have himage' : E.toBase '' interior D₀.lowerBody = (closure (interior D.upperBody))ᶜ :=
    (congrArg (image E.toBase) himage).symm.trans (image_preimage_eq _ E.toBase.surjective)
  rw [← himage'] at hside
  exact isUnit_det_of_stage (M := (reversed X).toClosed) {
    diagram :=
      ((F.quadruple hs hS hc).face ![0, 1, 2] (by decide) (by norm_num)).pair 0 2 (by decide)
    k_eq_one := rfl
    side := E.toBase '' interior D₀.lowerBody
    isOpen_side := BP.isOpen_of_isSide hside
    map := E.toBase ∘ D₀.inclusion
    placed := (hF.isTurnedTriple_middle hE (fun j => (hlow.subset (mem_range_self j)).imp
      fun _ h => h.symm) hs hS hc hadm).placed_base } hside hX

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {N X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) N.carrier 1}
  {T : Knot.Tube K} {π : N.carrier → ℂ} {B : DualTube N X (backTurn T)} {E : DualTube X X₀ B.tube}
  {hB : IsSupportingOpenBook.IsOpenBook N.orientation K π} {hπ : IsPageFramed K π T}
  {hw : N.basepoint ∉ T.closedTube} {u : CrossField E (π ∘ B.toBase)}

/-- One triple of the surgery on the old binding with a nonzero product. -/
theorem exists_turnedTriple {hTo : T.PreservesOrientation N.orientation}
    (hone : HasNonzeroTriple (untwistedSurgery B E hB hπ hw u hTo)) :
    ∃ (D₀ : AnalyticDiagram (-X₀.orientation)) (J₀ : D₀.StructurePath)
      (D : AnalyticDiagram (-N.orientation)) (J : D.StructurePath)
      (σ : TurnedTwoHandleTriple (untwistedSurgery B E hB hπ hw u hTo).isTwoHandle D₀ J₀ D J),
      HasNonzeroProduct (triple σ.toTripleData (pos_of_turnedTwoHandle σ)) 0 1 2
        (D₀.spinGenerators (twistedSurgery B E hB hπ hw u).canonicalClass) := by
  obtain ⟨E', D', U', e', hD, hE, hU, hX, hs, hK, hQ⟩ := hone
  obtain ⟨D₀, D, -, -, h⟩ := hD.exists_turnedTwoHandleTriple
    (untwistedSurgery B E hB hπ hw u hTo).isTwoHandle hE hU hX hs hK
  obtain ⟨J₀, h⟩ := AnalyticBridge.exists_of_holdsForGenericPath h
  obtain ⟨J, ⟨σ⟩⟩ := AnalyticBridge.exists_of_holdsForGenericPath h
  exact ⟨D₀, J₀, D, J, σ, hD.hasNonzeroProducts hE hU hX hs hK hQ _ _ _ _ σ⟩

/-- **The modulus of the class of a twisted open book** of an integral homology sphere divides twice
the genus of the fibre less two, if the surgery on the old binding has a nonzero product. -/
theorem dvd_of_twistedSurgery (hN : ∀ p, ∃ φ, IsSpaceChart N p φ)
    {hTo : T.PreservesOrientation N.orientation}
    (hone : HasNonzeroTriple (untwistedSurgery B E hB hπ hw u hTo))
    (hX : firstHomologyOrder X.carrier = 1) {S : BindingSurgery X B.knot (π ∘ B.toBase)}
    (hST : S = twistedSurgery B E hB hπ hw u) {g : ℕ} (hg : 2 ≤ g)
    (hfib : _root_.Surface.IsOfType ↥{q | S.fibration q = 1} g 0 0)
    {D₀ : AnalyticDiagram (-S.result.orientation)} {J₀ : D₀.StructurePath}
    {D : AnalyticDiagram (-X.orientation)} {J : D.StructurePath}
    (σ : TurnedTwoHandleTriple S.isTwoHandle D₀ J₀ D J) {r : ℕ}
    (hH : HasHomogeneousTriple (triple σ.toTripleData (pos_of_turnedTwoHandle σ)) 0 0 1 2 r
      (D₀.spinGenerators S.canonicalClass)) : r ∣ 2 * g - 2 := by
  have hd := pos_of_turnedTwoHandle σ
  obtain ⟨k₀, i₀, h1⟩ := exists_ncard_eq_one σ
  obtain ⟨v, hv, hvs, hpos, hcl⟩ := exists_smooth_normal S
  have hloop {k i} (h : (range (σ.third k) ∩ range (D₀.upper i)).ncard = 1) :=
    exists_index_loop D₀ (isHandleTriple_turned σ hX h) S.isExtended.1 S.isExtended.2.1 hvs
      hpos hv hg hfib
  obtain ⟨⟨P, hP, hne⟩, -⟩ := hloop h1
  have : Nonempty D₀.Surface := ⟨D₀.basepoint⟩
  obtain ⟨t, F, i, k, G, γ, s₀, δ, χ, ht, hF, hz, hlo, hme, hik, Q, L, circ, lo, hi, ch, q, ε, hε,
    hε', hs, hS, hcon, hadm, hdvd⟩ := exists_isTwistedFrame σ.surfaceEquiv.2.2.2.2.1
    (fun k i h => isHandleTriple_turned σ hX h) σ.surfaceEquiv.2.2.2.2.2 hP hne
  obtain ⟨-, η, hη, hidx⟩ := hloop hik
  rw [← hcl] at hidx
  subst hST
  obtain ⟨hG, hH'⟩ := hasHomogeneousTriple_quadruple σ hs hS hcon hadm hz ht hlo hme
    (hF.areEquivalentFamilies_middle hz hs (hcon 2 (by decide)) ht)
    (isClassClosed_spinGenerators hd _) hH
  obtain ⟨D₀', J₀', D', J', σ', hσ'⟩ := exists_turnedTriple hone
  have hE : ∀ y, E.toBase y ∉ B.tube.closedTube →
      (twistedSurgery B E hB hπ hw u).cobordism.bordism.outEnd y =
        (twistedSurgery B E hB hπ hw u).cylinder (E.toBase y, 1) := fun y hy =>
    (traceBordism_outEnd B.tube E y).trans (traceOut_of_notMem_closedTube B.tube E
      ((E.toBase_mem_closedTube_iff y).not.1 hy))
  have key := hdvd (isUnit_det_middleSystem σ hF hE hX hlo hs hS hcon hadm) _ _ r hidx hG hH'
    (hasNonzeroProduct_longitude hN hTo hF hE hs hS hcon hadm ht hlo hme hz hB hπ hw u σ' hσ')
  have hdvd' : (r : ℤ) ∣ ((2 * g - 2 : ℕ) : ℤ) := by
    rw [show ((2 * g - 2 : ℕ) : ℤ) = 2 * g - 2 by omega]
    rcases hη with rfl | rfl
    · rwa [← dvd_neg, neg_sub, ← one_mul (2 - 2 * (g : ℤ))]
    · convert key using 1
      ring
  exact_mod_cast hdvd'

end FurtherProofs.OpenBook

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
