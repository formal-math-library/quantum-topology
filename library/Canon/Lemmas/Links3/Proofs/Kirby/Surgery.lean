import Canon.Bridge.Proofs.Surgery.Converse
import Canon.Kirby.SurgeryManifold
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Diffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GluingPostcomp

/-!
# Surgery on framed links: open gluings and the boundary of the trace

Some proofs describe surgery on a link of `ℝ³ ⊆ S³` by an open gluing of new solid tori to the
complement of the link (`Canon.Link.IsIntegralSurgery`), and surgery on a framed link by such a
gluing on an isotopic framed link (`Canon.SpatialFramedLink.IsSurgeryPresentation`). Officially
the result of surgery is the boundary of the trace (`Kirby.IsSurgery`, `Kirby.IsSurgeryManifold`).
For every framed link of `ℝ³` the two descriptions have the same results, with their smooth
structures and their orientations. The official notions also apply to the links of the sphere that
pass through the point at infinity; these are isotopic to framed links of `ℝ³`, with which they
share their results.
-/

noncomputable section

open scoped Manifold ContDiff
open Metric

namespace Published3.Links.Surgery

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- Every link with an integer on each component has a result of integral surgery. -/
theorem exists_isIntegralSurgery (L : Canon.Link) (f : Fin L.numComponents → ℤ) :
    ∃ N : Canon.ClosedOrientedManifold 3, L.IsIntegralSurgery f N.orientation := by
  obtain ⟨v, hv, hn⟩ := Canon.SpatialFramedLink.exists_framingNumber_eq_apply L f
  obtain ⟨τ, hτ⟩ := (⟨L, v, hv⟩ : Canon.SpatialFramedLink).exists_hasTubeFramings
  obtain ⟨N, ψ, σ, g⟩ := hτ.1.exists_isSurgeryGluing
  refine ⟨N, τ, ψ, σ, ⟨hτ.1, fun i => ?_⟩, g⟩
  obtain ⟨h, h'⟩ := hτ.2 i
  exact ⟨h, h'.trans (hn i)⟩

/-- A result of surgery on a framed link is a Hausdorff space. -/
theorem t2Space_of_isSurgery
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {o : Manifold.Orientation (𝓡 3) M} (h : Kirby.IsSurgery L M o) : T2Space M := by
  obtain ⟨-, T, -, φ, -⟩ := h
  have := Kirby.Trace.t2Space (Kirby.attachingMap T) (Kirby.continuous_attachingMap T)
  exact φ.symm.t2Space

/-- An oriented manifold is a result of integral surgery, by an open gluing, on a link of period
one exactly when it is a result of surgery on the framed link of period `2π` in the sphere with the
same integers. -/
theorem isIntegralSurgery_iff_isSurgery (L : Canon.Link) (f : Fin L.numComponents → ℤ)
    (e : Fin n ≃ Fin L.numComponents) (o : Canon.ManifoldOrientation (𝓡 3) M) :
    L.IsIntegralSurgery f o ↔
      Kirby.IsSurgery ⟨(Knot.Link.ofPeriodOne L e).toSphere, fun i => f (e i)⟩ M
        (Manifold.Orientation.ofOther o) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h.choose_spec.choose_spec.choose_spec.2.t2Space
    exact Kirby.isSurgery_of_isIntegralSurgery h e
  · obtain ⟨N, hN⟩ := exists_isIntegralSurgery L f
    have hN' := Kirby.isSurgery_of_isIntegralSurgery hN e
    have := t2Space_of_isSurgery h
    have := h.compactSpace
    have := h.connectedSpace
    have := hN'.connectedSpace
    obtain ⟨φ, hφ⟩ := hN'.areOrientedHomeomorphic h
    obtain ⟨D, hD⟩ := Canon.exists_diffeomorph_of_homeomorph N.orientation o φ hφ
    obtain ⟨τ, ψ, σ, hτ, g⟩ := hN
    exact ⟨τ, D ∘ ψ, fun i => D ∘ σ i, hτ, g.postcomp_diffeomorph D hD⟩

/-- **Integral surgery.** For a link of `ℝ³` with an integer on each component, the oriented
smooth manifolds obtained by an open gluing along tubes with these framings are the oriented
smooth manifolds obtained as boundary of the trace of the framed link in the sphere. -/
theorem isIntegralSurgery_agreement
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (o : Manifold.Orientation (𝓡 3) M) :
    L.toLink.toPeriodOne.IsIntegralSurgery L.framing o.toOther ↔
      Kirby.IsSurgery L.toSphere M o := by
  have h := isIntegralSurgery_iff_isSurgery L.toLink.toPeriodOne L.framing (Equiv.refl _) o.toOther
  rw [Knot.Link.ofPeriodOne_toPeriodOne] at h
  exact h

/-- **Surgery on links of the sphere.** A framed link of the sphere, which may pass through the
point at infinity, is isotopic to framed links of `ℝ³`, and its results of surgery are the results
of integral surgery on each of these. -/
theorem isSurgery_iff_isIntegralSurgery
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    (∃ K : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n, L.IsotopicB K.toSphere) ∧
    ∀ K : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n, L.IsotopicB K.toSphere →
      ∀ o : Manifold.Orientation (𝓡 3) M, Kirby.IsSurgery L M o ↔
        K.toLink.toPeriodOne.IsIntegralSurgery K.framing o.toOther := by
  refine ⟨?_, fun K hK o => ?_⟩
  · obtain ⟨F, e, h⟩ := L.exists_isotopicB_ofPeriodOne
    exact ⟨_, h⟩
  · rw [isIntegralSurgery_agreement]
    exact ⟨fun h => h.of_isotopicB hK, fun h => h.of_isotopicB hK.symm⟩

/-- **Surgery presentations.** A framed link of `ℝ³`, with a vector field as framing, presents an
oriented smooth manifold exactly when this manifold is the surgery manifold of the framed link in
the sphere that has the framing numbers as framings. -/
theorem isSurgeryPresentation_agreement (F : Canon.SpatialFramedLink)
    (e : Fin n ≃ Fin F.numComponents) (o : Manifold.Orientation (𝓡 3) M) :
    F.IsSurgeryPresentation o.toOther ↔
      Kirby.IsSurgeryManifold (Knot.IntFramedLink.ofPeriodOne F e).toSphere M o := by
  constructor
  · rintro ⟨G, hG, hI⟩
    have h := (isIntegralSurgery_iff_isSurgery G.toLink G.framingNumber (Equiv.refl _) _).1 hI
    have h' := Knot.IntFramedLink.isIsotopicUnoriented_iff_isotopicB_toSphere (G := G) e (.refl _)
    exact Kirby.IsSurgery.of_isotopicB h (h'.1 hG).symm
  · exact fun h => ⟨F, Canon.SpatialFramedLink.isIsotopicUnoriented_refl F,
      (isIntegralSurgery_iff_isSurgery F.toLink F.framingNumber e o.toOther).2 h⟩

/-- **The number of negative eigenvalues.** The number `σ₋` of a framed link of `ℝ³`, the negative
index of the form of its linking matrix, is the number of negative eigenvalues of this matrix, and
also of the official linking matrix of the framed link in the sphere that has the framing numbers
as framings. -/
theorem sigmaNeg_agreement (F : Canon.SpatialFramedLink) (e : Fin n ≃ Fin F.numComponents) :
    F.sigmaNeg = (F.linkingMatrix.map (Int.cast : ℤ → ℝ)).negInertia ∧
      F.sigmaNeg = (((Knot.IntFramedLink.ofPeriodOne F e).toSphere.toLink.linkingMatrix
        (Knot.IntFramedLink.ofPeriodOne F e).toSphere.framing).map
          (Int.cast : ℤ → ℝ)).negInertia := by
  have h : F.sigmaNeg = (F.linkingMatrix.map (Int.cast : ℤ → ℝ)).negInertia := by
    rw [Canon.SpatialFramedLink.sigmaNeg, Canon.IntegralForm.realForm,
      ← QuadraticForm.negInertia_toMatrix _ (Pi.basisFun ℝ _),
      Knot.IntFramedLink.toMatrix_toQuadraticForm' _ (F.isSymm_linkingMatrix.map _)]
  exact ⟨h, (Knot.IntFramedLink.negInertia_linkingMatrix_ofPeriodOne F e).symm⟩

end Published3.Links.Surgery
