import Canon.Lemmas.FloerTheory.NegativeDefinite.Wind.Proofs.FrameTriple
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.GradingAgreement.Proofs.RealisationHomology
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Wind.Proofs.RankOne
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Wind.Proofs.SquarePeriodic

/-!
# A periodic domain of nonzero square on the triple of a frame

When the pairs of the lower circles with the meridian system and with the middle family are
diagrams of rational homology spheres, their intersection matrices are nondegenerate, and of the
meridian and middle circles only the last two cross algebraically, once.  So the triple has a
triply periodic domain of nonzero square (Ozsváth and Szabó, Section 9 of *Holomorphic disks and
three-manifold invariants: properties and applications*).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.natAbs_det_eq_firstHomologyOrder`: the
  order of the homology.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.det_ne_zero_of_isRationalHomologySphere`:
  the matrices.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_frame_periodic`: the domain. -/

open scoped Manifold ContDiff

open Set Function Topology Manifold HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FloerAnalysis.Surgery FloerAnalysis.Surgery.TriangleFrame FloerTheory.GradingAgreement
  FurtherProofs.DInvariant.FloerTheory.GradingAgreement

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]

omit [Nonempty S] in
/-- **A complex diagram has the order of the first homology as absolute determinant.** -/
theorem natAbs_det_eq_firstHomologyOrder {g : ℕ} {a b : Fin g → Circle → S} {z : S}
    (ha : IsAttachingFamily a z) (hb : IsAttachingFamily b z) (hab : IsTransversePair a b)
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {A B : Set M} {ι : S → M}
    {w : Fin 1 → M}
    (d : IsComplexHeegaardDiagram o g 1 A B (fun k : Fin (g + 1 - 1) => ι ∘ a k)
      (fun k : Fin (g + 1 - 1) => ι ∘ b k) w ι) :
    (Matrix.of fun i j => algebraicIntersection (a i) (b j)).det.natAbs =
      Manifold3.firstHomologyOrder M := by
  have h : IsHeegaardDiagram g A B (fun k => ι ∘ a k) (fun k => ι ∘ b k) :=
    d.isPointed.isHeegaardDiagram
  have : ConnectedSpace M := h.isHeegaardSplitting.connectedSpace
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨y⟩ : Nonempty M := ConnectedSpace.toNonempty
  rw [← natCard_abelianization_eq_natAbs_det h d.complexStructure.isEmbedding
    d.complexStructure.range_eq ha hb hab (fun i => rfl) (fun i => rfl) y]
  exact Nat.card_congr (Additive.ofMul.trans (Hurewicz.hurewiczAddEquiv
    (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv y).toEquiv)

omit [Nonempty S] in
/-- **A complex diagram of a rational homology sphere has nondegenerate intersection matrix.** -/
theorem det_ne_zero_of_isRationalHomologySphere {g : ℕ} {a b : Fin g → Circle → S} {z : S}
    (ha : IsAttachingFamily a z) (hb : IsAttachingFamily b z) (hab : IsTransversePair a b)
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {A B : Set M} {ι : S → M}
    {w : Fin 1 → M}
    (d : IsComplexHeegaardDiagram o g 1 A B (fun k : Fin (g + 1 - 1) => ι ∘ a k)
      (fun k : Fin (g + 1 - 1) => ι ∘ b k) w ι)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M) :
    (Matrix.of fun i j => algebraicIntersection (a i) (b j)).det ≠ 0 := by
  rw [← Int.natAbs_ne_zero, natAbs_det_eq_firstHomologyOrder ha hb hab d]
  have := hM.2.2.2.2.2
  exact Nat.card_pos.ne'

variable [CompactSpace S] {t : ℕ} {F : TriangleFrame S t} {Q K : Set S} {circ : S → Fin (t + 1)}
  {lo hi : S → ℝ} {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S} {ε : ℝ}
  {hε : 0 < ε} {hε' : ε ≤ 1}

/-- **The triple of a frame has a periodic domain of nonzero square** when the two pairs of the
lower circles are diagrams of rational homology spheres. -/
theorem exists_frame_periodic (hs : F.IsSmall Q K circ lo hi ch q hε hε')
    (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
    (hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ)
    {M₀ : Type} [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₀]
    [IsManifold (𝓡 3) ∞ M₀] {o₀ : Manifold.Orientation (𝓡 3) M₀} {A₀ B₀ : Set M₀} {ι₀ : S → M₀}
    {w₀ : Fin 1 → M₀}
    (d₀ : IsComplexHeegaardDiagram o₀ (t + 1) 1 A₀ B₀
      (fun k : Fin (t + 1 + 1 - 1) => ι₀ ∘ F.lower k)
      (fun k : Fin (t + 1 + 1 - 1) => ι₀ ∘ F.meridianSystem k) w₀ ι₀)
    (hM₀ : Manifold3.IsRationalHomologySphere (𝓡 3) M₀)
    {M₁ : Type} [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
    [IsManifold (𝓡 3) ∞ M₁] {o₁ : Manifold.Orientation (𝓡 3) M₁} {A₁ B₁ : Set M₁} {ι₁ : S → M₁}
    {w₁ : Fin 1 → M₁}
    (d₁ : IsComplexHeegaardDiagram o₁ (t + 1) 1 A₁ B₁
      (fun k : Fin (t + 1 + 1 - 1) => ι₁ ∘ F.lower k)
      (fun k : Fin (t + 1 + 1 - 1) => ι₁ ∘ F.middleSystem hε hε' k) w₁ ι₁)
    (hM₁ : Manifold3.IsRationalHomologySphere (𝓡 3) M₁)
    {x y v : SymmetricProductSpace S (t + 1)}
    (ψ : TriangleClass (torus (range ∘ F.lower)) (torus (range ∘ F.meridianSystem))
      (torus (range ∘ F.middleSystem hε hε')) x y v) :
    ∃ P qP, HasIntersectionPairing F.lower F.meridianSystem (F.middleSystem hε hε') F.base P P qP ∧
      qP ≠ 0 := by
  have hT := isPointedTriple_frame hs hS hc
  obtain ⟨-, ha, hb, hc', tab, tac, -, -⟩ := id hT
  exact exists_periodic_square_ne_zero hT
    (det_ne_zero_of_isRationalHomologySphere ha hb tab d₀ hM₀)
    (det_ne_zero_of_isRationalHomologySphere ha hc' tac d₁ hM₁) (l := Fin.last t)
    (fun i j => algebraicIntersection_meridian_middle_eq_zero F hε hs.lt_half hs.le_radius)
    (by rw [algebraicIntersection_last F hε hs.lt_half hs.le_radius]; norm_num) ψ

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
