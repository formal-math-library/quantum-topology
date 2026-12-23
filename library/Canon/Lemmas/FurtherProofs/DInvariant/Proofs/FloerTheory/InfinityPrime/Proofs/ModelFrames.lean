import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.InfinityPrime.Proofs.ModelCounts
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.InfinityPrime.Proofs.Models

/-!
# Common frames of a model

The tori of the five families of a frame in general position have one frame each, standard at the
common points of any two, so the model and the auxiliary quadruple share the frames of their upper
families.  With transported signs in these frames, cancelling weights at the upper families and
class sums give the signed inequality of the frame.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.InfinityPrime.modelFrames`: the frames of the model among
  those of the five families.
* `FurtherProofs.DInvariant.FloerTheory.InfinityPrime.auxFrames`: those of the auxiliary quadruple.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.InfinityPrime.exists_multiDiagramFrames`: common frames of a
  multi-diagram.
* `FurtherProofs.DInvariant.FloerTheory.InfinityPrime.hasSignedTriangles_of_topCounts`: the signed
  inequality.
-/

open scoped Manifold ContDiff Topology ENNReal

open Set Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FloerAnalysis.Surgery

open FloerAnalysis.Orientation (FramedTori IsSignSystem)

open FarFloer.Signs (SignFunction IsNormalised IsTriangleSignSystem)

open FloerTheory.RectangleSigns (FramedQuadruple)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.InfinityPrime

open _root_.FloerTheory

/-- **Common frames exist** along the tori of a multi-diagram. -/
theorem exists_multiDiagramFrames {n : ℕ} (M : MultiDiagram n) :
    ∃ (f : Fin n → SymmetricProductSpace M.Surface M.d →
        (Fin M.d → ℂ) →L[ℂ] (Fin M.d → ℂ))
      (P : ∀ i j, i < j → FramedTori (d := M.d) (torus (range ∘ M.curve i))
        (torus (range ∘ M.curve j))),
      ∀ i j h, (P i j h).ExtendsLocally ∧ (P i j h).frameα = f i ∧ (P i j h).frameβ = f j :=
  RectangleSigns.exists_commonFrames M.isCurveFamily_curve
    (fun i j h => M.transverse i j h.ne)
    (fun i k => (M.curve_isSmoothEmbedding i k).contMDiff.comp contMDiff_circleExp)
    fun i j l hij hjl => FarFloer.Signs.torus_inter_inter_eq_empty M.d_pos
      (M.no_triple_point i j l hij.ne hjl.ne (hij.trans hjl).ne)

section Frames

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {t : ℕ} {F : TriangleFrame S t} {Q K : Set S} {circ : S → Fin (t + 1)} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S} {ε : ℝ} {hε : 0 < ε}
  {hε' : ε ≤ 1} (h : F.IsAuxSmall Q K circ lo hi ch q hε hε')
  (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
  (hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ)
  {f : Fin 5 → SymmetricProductSpace (TriangleFrame.auxPentagon h hS hc).Surface
    (TriangleFrame.auxPentagon h hS hc).d →
      (Fin (TriangleFrame.auxPentagon h hS hc).d → ℂ) →L[ℂ]
        (Fin (TriangleFrame.auxPentagon h hS hc).d → ℂ)}
  (T : ∀ i j, i < j → FramedTori (d := (TriangleFrame.auxPentagon h hS hc).d)
    (torus (range ∘ (TriangleFrame.auxPentagon h hS hc).curve i))
    (torus (range ∘ (TriangleFrame.auxPentagon h hS hc).curve j)))
  (hT : ∀ i j l, (T i j l).ExtendsLocally ∧ (T i j l).frameα = f i ∧ (T i j l).frameβ = f j)

/-- The frames of the model: the common ones of the lower and the three upper families. -/
def modelFrames : FramedQuadruple (d := (F.quadruple h.isSmall hS hc).d)
    (torus (range ∘ (F.quadruple h.isSmall hS hc).curve 0))
    (torus (range ∘ (F.quadruple h.isSmall hS hc).curve 1))
    (torus (range ∘ (F.quadruple h.isSmall hS hc).curve 2))
    (torus (range ∘ (F.quadruple h.isSmall hS hc).curve 3)) :=
  FramedQuadruple.ofCommon T hT (i := 0) (j := 2) (l := 3) (o := 4) (by decide) (by decide)
    (by decide)

theorem extendsLocally_modelFrames : (modelFrames h hS hc T hT).ExtendsLocally :=
  FramedQuadruple.extendsLocally_ofCommon T hT _ _ _

/-- The frames of the auxiliary quadruple: the common ones of the auxiliary and the three upper
families. -/
def auxFrames : FramedQuadruple (d := (TriangleFrame.auxPentagon h hS hc).d)
    (torus (range ∘ (TriangleFrame.auxPentagon h hS hc).curve 1))
    (torus (range ∘ (TriangleFrame.auxPentagon h hS hc).curve 2))
    (torus (range ∘ (TriangleFrame.auxPentagon h hS hc).curve 3))
    (torus (range ∘ (TriangleFrame.auxPentagon h hS hc).curve 4)) :=
  FramedQuadruple.ofCommon T hT (by decide) (by decide) (by decide)

theorem bcd_auxFrames : (auxFrames h hS hc T hT).bcd = (modelFrames h hS hc T hT).bcd := rfl

end Frames

/-- **The signed inequality of a frame** from cancelling weights at the upper families and class
sums, both for the transported signs in common frames of the five families. -/
theorem hasSignedTriangles_of_topCounts {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] [CompactSpace S] {t : ℕ} [Fact (1 ≤ (3 : ℝ≥0∞))]
    [Fact (1 ≤ (4 : ℝ≥0∞))]
    (F : TriangleFrame S t) {q : ℕ} (hq : q.Prime)
    (hmodel : ∀ (hS : _root_.Surface.IsOfType S (t + 1) 0 0) (Q K : Set S)
      (circ : S → Fin (t + 1)) (lo hi : S → ℝ)
      (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ) (q' : S → ZMod 4 → S),
      HS.IsFarData F.lower F.coarseSystem Q K circ lo hi ch q' →
      ∀ (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1), ε < 1 / 32 → ε ≤ F.radius / 2 →
      ∀ (h : F.IsAuxSmall Q K circ lo hi ch q' hε hε')
        (hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ)
        (P : MultiAnalyticData (TriangleFrame.auxPentagon h hS hc)) (z : Finset S)
        (O : Set (EndomorphismPath 𝓘(ℝ, Fin (F.quadruple h.isSmall hS hc).d → ℂ)
          (SymmetricProductSpace (F.quadruple h.isSmall hS hc).Surface
            (F.quadruple h.isSmall hS hc).d)))
        (g : (F.quadruple h.isSmall hS hc).Generator 0 1 ⊕
            (F.quadruple h.isSmall hS hc).Generator 0 3 ≃
          (F.quadruple h.isSmall hS hc).Generator 0 2),
        (F.quadruple h.isSmall hS hc).IsAdmissible →
        TriangleModel (h.quadrupleData P) F.coarseSystem Q K circ lo hi ch q' z O
          (h.isSmall.topFirst hS hc) (h.isSmall.topSecond hS hc) g →
      ∀ (f : Fin 5 → SymmetricProductSpace (TriangleFrame.auxPentagon h hS hc).Surface
          (TriangleFrame.auxPentagon h hS hc).d →
            (Fin (TriangleFrame.auxPentagon h hS hc).d → ℂ) →L[ℂ]
              (Fin (TriangleFrame.auxPentagon h hS hc).d → ℂ))
        (T : ∀ i j, i < j → FramedTori (d := (TriangleFrame.auxPentagon h hS hc).d)
          (torus (range ∘ (TriangleFrame.auxPentagon h hS hc).curve i))
          (torus (range ∘ (TriangleFrame.auxPentagon h hS hc).curve j)))
        (hT : ∀ i j l, (T i j l).ExtendsLocally ∧ (T i j l).frameα = f i ∧ (T i j l).frameβ = f j)
        (s : (Fin (F.quadruple h.isSmall hS hc).d → ℝ) →
          (Fin (F.quadruple h.isSmall hS hc).d → ℝ) →
            SignFunction (F.quadruple h.isSmall hS hc).d)
        (sgn : (Fin (F.quadruple h.isSmall hS hc).d → ℝ) →
          (Fin (F.quadruple h.isSmall hS hc).d → ℝ) → (Fin (F.quadruple h.isSmall hS hc).d → ℝ) →
            SignFunction (F.quadruple h.isSmall hS hc).d)
        (hs : IsSignSystem s) (hins : IsNormalised s), IsTriangleSignSystem s sgn →
        HasTopCounts (h.quadrupleData P) sgn (extendsLocally_modelFrames h hS hc T hT) hs hins
            (h.isSmall.topFirst hS hc) (h.isSmall.topSecond hS hc) ⟨0, Nat.one_pos⟩ q ∧
          HasPlumbedSums (h.quadrupleData P) sgn (extendsLocally_modelFrames h hS hc T hT) hs hins
            (h.isSmall.topFirst hS hc) (h.isSmall.topSecond hS hc) ⟨0, Nat.one_pos⟩) :
    HasSignedTriangles F q :=
  hasSignedTriangles_of_modelCounts F hq fun hS Q K circ lo hi ch q' hfar ε hε hε' h₁ h₂ h hc P z O
      g hadm _ H hfirst hsecond _ => by
    obtain ⟨f, T, hT⟩ := exists_multiDiagramFrames (TriangleFrame.auxPentagon h hS hc)
    obtain ⟨s, hs, hins⟩ :=
      FloerAnalysis.Orientation.exists_isSignSystem_insertion (F.quadruple h.isSmall hS hc).d
    obtain ⟨sgn, hsgn⟩ := FarFloer.Signs.exists_isTriangleSignSystem hs hins
    obtain ⟨htop, hsums⟩ := hmodel hS Q K circ lo hi ch q' hfar ε hε hε' h₁ h₂ h hc P z O g hadm H
      f T hT s sgn hs hins hsgn
    exact hasModelCounts_of_topCounts _ _ _ hs hins rfl hadm hsgn htop hsums hfirst hsecond

end FurtherProofs.DInvariant.FloerTheory.InfinityPrime

end
