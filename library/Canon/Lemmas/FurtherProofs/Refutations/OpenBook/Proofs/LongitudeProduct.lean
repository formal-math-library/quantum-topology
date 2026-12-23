/-
The product of the longitude triple of a twisted frame.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.BoundaryTwist.Proofs.TwistedTriples
import Canon.Lemmas.FurtherProofs.ContactClass.BoundaryTwist.SharedSurgery
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.ReadingMap
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.SkippedTriples

/-!
# The longitude triple of a twisted frame

The frame of an open book with one more boundary twist carries a triple of the surgery on the old
binding.  Its product is not zero on the generators of the canonical structure when some triple of
the two-handle of that surgery has such a product.

## Main result

* `FurtherProofs.OpenBook.hasNonzeroProduct_longitude`
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.Surgery Manifold3
open FloerTheory.TriangleEdges (triple)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.OpenBook

open ContactClass

variable {N X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) N.carrier 1} {T : Knot.Tube K}
  {B : DualTube N X (backTurn T)} {E : DualTube X X₀ B.tube} {W : BasedCobordism X X₀}
  {c : X.carrier × unitInterval → W.bordism.carrier} {h : W.IsTwoHandle B.tube c}
  {D₀ : AnalyticDiagram (-X₀.orientation)} {J₀ : D₀.StructurePath}
  {D : AnalyticDiagram (-X.orientation)} {J : D.StructurePath}
  {σ : TurnedTwoHandleTriple h D₀ J₀ D J}
  {t : ℕ} {F : TriangleFrame D₀.Surface t} {i k : Fin (D₀.genus + 1 - 1)} {G : ℝ × ℝ → D₀.Surface}
  {γ : Circle → D₀.Surface} {s₀ δ : ℝ} {χ : ℝ → ℝ} {Q L : Set D₀.Surface}
  {circ : D₀.Surface → Fin (t + 1)} {lo hi : D₀.Surface → ℝ}
  {ch : D₀.Surface → OpenPartialHomeomorph (univ : Set D₀.Surface) ℂ}
  {q : D₀.Surface → ZMod 4 → D₀.Surface} {ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1} {π : N.carrier → ℂ}

/-- **The triple with the longitude family** has a product that is not zero on the generators of the
canonical structure, when a triple of the surgery on the old binding has such a product. -/
theorem hasNonzeroProduct_longitude [Fact (1 ≤ (3 : ℝ≥0∞))] [Nonempty D₀.Surface]
    (hN : ∀ p, ∃ φ, IsSpaceChart N p φ) (hTo : T.PreservesOrientation N.orientation)
    (hF : IsTwistedFrame D₀.upper σ.third F i k G γ s₀ δ χ)
    (hE : ∀ y, E.toBase y ∉ B.tube.closedTube → W.bordism.outEnd y = c (E.toBase y, 1))
    (hs : F.IsSmall Q L circ lo hi ch q hε hε') (hS : Surface.IsOfType D₀.Surface (t + 1) 0 0)
    (hc : ∀ i, i ≠ 0 → IsPreconnected (Manifold3.circleSet (F.families hε hε' i))ᶜ)
    (hadm : (F.quadruple hs hS hc).IsAdmissible) (ht : t + 1 = D₀.genus + 1 - 1)
    (h0 : range (range ∘ F.lower) = range (range ∘ D₀.lower))
    (h1 : range (range ∘ F.meridianSystem) = range (range ∘ D₀.upper))
    (hw : F.base = D₀.basepoint)
    (hB : IsSupportingOpenBook.IsOpenBook N.orientation K π) (hπ : IsPageFramed K π T)
    (hwT : N.basepoint ∉ T.closedTube) (u : CrossField E (π ∘ B.toBase))
    {D₀' : AnalyticDiagram (-X₀.orientation)} {J₀' : D₀'.StructurePath}
    {D' : AnalyticDiagram (-N.orientation)} {J' : D'.StructurePath}
    (σ' : TurnedTwoHandleTriple (untwistedSurgery B E hB hπ hwT u hTo).isTwoHandle D₀' J₀' D' J')
    (hP : HasNonzeroProduct (triple σ'.toTripleData (pos_of_turnedTwoHandle σ')) 0 1 2
      (D₀'.spinGenerators (untwistedSurgery B E hB hπ hwT u hTo).canonicalClass)) :
    HasNonzeroProduct (F.quadruple hs hS hc) 0 1 3
      {y | ∃ x ∈ D₀.spinGenerators (twistedSurgery B E hB hπ hwT u).canonicalClass,
        HEq x.1 y.1} := by
  have hQ := hF.isTurnedTriple_longitude hN hTo hE (fun j => by
    obtain ⟨l, hl⟩ := h0.subset ⟨j, rfl⟩
    exact ⟨l, hl.symm⟩) hs hS hc hadm
  have hd := pos_of_turnedTwoHandle σ
  have h2 := hasNonzeroProduct_skipTube σ hd hE σ' (pos_of_turnedTwoHandle σ')
    (fun y hy => (traceBordism_outEnd T (skipTube B E) y).trans
      (traceOut_of_notMem_closedTube T (skipTube B E)
        (((skipTube B E).toBase_mem_closedTube_iff y).not.1 hy))) hQ hP
  obtain ⟨-, hgen, hU, -⟩ := isTurnedTriple_triple σ hd hE
  obtain ⟨hij, hjl, hil, Δ, P, V, R, C, hP, hV, hR, hC, x, z, hx, hxz⟩ :=
    (hasNonzeroProduct_face_iff (D := F.quadruple hs hS hc) (e := ![0, 1, 3])
      (by decide) (by norm_num) (a := 0) (b := 1) (c := 2) rfl hadm (by decide)
      (hQ.isClassClosed hU _)).1 h2
  refine ⟨hij, hjl, hil, Δ, P, V, R, C, hP, hV, hR, hC, x, z, hx.trans ?_, hxz⟩
  -- the generators are those of the diagram
  rintro y ⟨m, v, hv, hy⟩
  change IsGeneratorSpinClass _ _ _ _ (D₀.inclusion F.base) _ _ at hy
  rw [hw] at hy
  obtain ⟨ρ, hρ⟩ := Transport.exists_equiv_of_range_eq
    (Transport.injective_range_of_disjoint ((F.quadruple hs hS hc).curve_disjoint 0))
    (Transport.injective_range_of_disjoint (AnalyticBridge.pointed D₀ hd).lower_disjoint) h0
  obtain ⟨τ, hτ⟩ := Transport.exists_equiv_of_range_eq
    (Transport.injective_range_of_disjoint ((F.quadruple hs hS hc).curve_disjoint 1))
    (Transport.injective_range_of_disjoint (AnalyticBridge.pointed D₀ hd).upper_disjoint) h1
  obtain ⟨x', hx', ⟨p, r, hp, rfl⟩, hxs⟩ := FloerNaturality.exists_carries_of_circles (h := id)
    (ι' := D₀.inclusion) (fun _ => rfl) hρ hτ y.2 ⟨v, hv, hy⟩
  refine ⟨⟨_, hx'⟩, hgen _ ▸ ⟨0, hxs⟩, ?_⟩
  have key : ∀ {a b : ℕ} (_ : a = b) (p : Fin a → D₀.Surface) (r : Fin b ≃ Fin a),
      HEq (SymmetricProductSpace.mk (p ∘ r)) (SymmetricProductSpace.mk p) := by
    rintro a _ rfl p r
    exact heq_of_eq ((SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨r.symm, by simp [comp_assoc]⟩)
  exact hp ▸ key ht p r

end FurtherProofs.OpenBook

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
