import Canon.Bridge.Proofs.Hennings.ClosurePresentation
import Canon.Bridge.Proofs.Kirby.Assembly
import Canon.Lemmas.Links3.Proofs.Diagram.BottomTangle
import Canon.Published3.Tangle.SignFramedClosure

/-!
# The framed link of a bottom tangle and of signs

For a bottom tangle `T` with zero linking matrix and signs `ε₁, …, εₙ`, the proofs say which framed
links of space are presented by the closure of a sliced diagram of `T` with curls.  Their
components have no numbers and no directions.  Officially `L(T; ε₁, …, εₙ)` is a framed link of the
3-sphere with numbered and directed components.  A framed link of space is presented exactly when
its image in the 3-sphere is isotopic to `L(T; ε₁, …, εₙ)`, up to numbers and directions.

## Main results

* `Published3.Links.isFramedPresentation_iff_of_draws`
-/

open scoped Manifold ContDiff
open Diagram Diagram.Sliced Metric

namespace Published3.Links

variable {m n : ℕ} {w : List (List Elementary)}

/-- The closure of a bottom tangle diagram with zero linking matrix, with curls given by the
integers `f`, draws a framed link of space exactly when the image of this link in the 3-sphere is
isotopic to the closure of the tangle with the framings `f`. -/
theorem representsFramed_framedClosure_iff
    {K : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (hK : IsClosureLink w n K) (h0 : bottomTangleLinkingMatrix w n = 0) (f : Fin n → ℤ)
    {F : Canon.SpatialFramedLink} (a : Fin m ≃ Fin F.numComponents) :
    (hK.1.toDiagram.framedClosure f).linkDiagram.toUnorientedDiagram.RepresentsFramed F ↔
      Knot.IntFramedLink.IsotopicB ⟨K.toLink, f⟩ (Knot.IntFramedLink.ofPeriodOne F a).toSphere := by
  obtain ⟨⟨l, g⟩, G, e, hiso, hl, hg, hrep, -⟩ := hK.exists_framedClosure f
  obtain rfl : l = Knot.Link.ofPeriodOne G.toLink e := hl
  obtain rfl : g = fun i => G.framingNumber (e i) := funext hg
  have hf : (fun i => K.framing i + f i) = f := funext fun i => by
    rw [hK.2.1 i, show bottomLinkingMatrix w n = 0 from h0, Matrix.zero_apply, zero_add]
  rw [hf] at hiso
  have hGF := Knot.IntFramedLink.isIsotopicUnoriented_iff_isotopicB_toSphere (F := G) (G := F) e a
  exact ⟨fun h => hiso.trans (hGF.1 (hrep.isIsotopicUnoriented_of_sliced h)),
    fun h => hrep.of_isIsotopicUnoriented (hGF.2 (hiso.symm.trans h))⟩

/-- A bottom tangle diagram with integers presents a framed link `F` of space exactly when the
integers are signs and the image of `F` in the 3-sphere is isotopic to the framed link of the tangle
and of these signs. -/
theorem isFramedPresentation_iff_of_draws {T : Canon.BottomTangleDiagram n} (h : Draws w T.diagram)
    {ε : Fin n → ℤ} {F : Canon.SpatialFramedLink} (a : Fin m ≃ Fin F.numComponents) :
    T.IsFramedPresentation ε F ↔ ∃ σ : Fin n → ℤˣ, (∀ i, ε i = σ i) ∧
      ∃ K : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n,
        IsSignFramedClosure w σ K ∧ K.IsotopicB (Knot.IntFramedLink.ofPeriodOne F a).toSphere := by
  have hw : IsBottomTangle w n := (isBottomTangle_iff_of_draws h).2 ⟨T, rfl⟩
  have hz := hasZeroLinkingMatrix_iff_of_draws h
  obtain rfl : hw.toDiagram = T := by
    have hd := (draws_iff_toDiagram_eq hw).1 h
    obtain ⟨d, hbij, hpair⟩ := T
    subst hd
    rfl
  constructor
  · rintro ⟨hε, h0, hF⟩
    choose σ hσ using fun i => Int.isUnit_iff.2 (hε i)
    obtain ⟨K, hK⟩ := hw.exists_isClosureLink
    refine ⟨σ, fun i => (hσ i).symm, _, ⟨hz.1 h0, K, hK, rfl⟩, ?_⟩
    rw [show (fun i => (σ i : ℤ)) = ε from funext hσ]
    exact (representsFramed_framedClosure_iff hK (hz.1 h0) ε a).1 hF
  · rintro ⟨σ, hσ, -, ⟨h0, K, hK, rfl⟩, hF⟩
    refine ⟨fun i => Int.isUnit_iff.1 ⟨σ i, (hσ i).symm⟩, hz.2 h0, ?_⟩
    rw [show ε = fun i => (σ i : ℤ) from funext hσ]
    exact (representsFramed_framedClosure_iff hK h0 _ a).2 hF

end Published3.Links
