/-
Khovanov maps obstruct smooth isotopy of surfaces in the four-ball.
-/
import Canon.Bridge.Proofs.BarNatan.TriangleReadings
import Canon.Knot.BallSurface.Proofs.Presentations
import Canon.Lasagna.KhovanovTheory
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Ball.Isotopy
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Ball.SphereStraightening
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.Ball.SlabIsotopy
import Canon.Lemmas.Surface.TypeCompact
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.TrackInverse

/-!
# The smooth obstruction

Two surfaces in the ball with the same boundary knot that are smoothly isotopic rel boundary have
Khovanov maps to the homology of the empty link that agree up to one sign: the end of the isotopy
makes the cobordisms in the slab isotopic rel boundary.  If the knot has trivial symmetry group the
isotopy may move the boundary.

## Main result

* `FurtherProofs.HaydenSundberg.not_smoothlyIsotopic_of_homologyMap`.
-/

open BarNatan CategoryTheory Lasagna
open scoped Manifold ContDiff Topology
open Set Metric

noncomputable section

namespace FurtherProofs.HaydenSundberg

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- Movies between chosen diagrams that present cobordisms isotopic rel boundary induce one map up
to sign. -/
theorem homologyMap_eq_or_eq_neg_of_isIsotopicRelBoundary {n n' : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n'} {C C' : Knot.LinkCobordism L L'}
    (hC : C.toSlab.IsIsotopicRelBoundary C'.toSlab) (so : StateOrders)
    {A : ClarkMorrisonWalker.DiagramChoice L} {B : ClarkMorrisonWalker.DiagramChoice L'}
    {m m' : Movie A.diagram B.diagram} (hm : ClarkMorrisonWalker.IsPresentedBy A B C m)
    (hm' : ClarkMorrisonWalker.IsPresentedBy A B C' m') :
    (∀ i, m.homologyMap khFunctor so i = m'.homologyMap khFunctor so i) ∨
      ∀ i, m.homologyMap khFunctor so i = -m'.homologyMap khFunctor so i := by
  obtain ⟨J, S, -, hm, hS⟩ := hm
  obtain ⟨J', S', -, hm', hS'⟩ := hm'
  have : IsIso A.track.toCollared.toHom :=
    Canon.LinkCobordism.IsTrack.isIso_toHom (Knot.LinkCobordism.IsTrack.isTrack_toSlab
      ⟨_, A.isotopy, Knot.Link.Isotopy.isTrackOf_track _ _ _⟩)
  have hC : C.toCollared.toHom = C'.toCollared.toHom :=
    Quotient.sound (hC.isIsotopicRelCollars C.isCollared_toSlab C'.isCollared_toSlab)
  have hclass : S.toCollared.toHom = S'.toCollared.toHom := by
    have h := Knot.LinkCobordism.toHom_toCollared_eq hS
    have h' := Knot.LinkCobordism.toHom_toCollared_eq hS'
    rw [Knot.LinkCobordism.toHom_toCollared_stack, Knot.LinkCobordism.toHom_toCollared_stack]
      at h h'
    rw [← cancel_epi A.track.toCollared.toHom, h, h', hC]
  let V := stepValues_of_readings (so := so) hasReadings
  obtain ⟨g, hg, hgm⟩ := V.movie m _ J _ S hm
  obtain ⟨g', hg', hgm'⟩ := V.movie m' _ J' _ S' hm'
  have hgg : g = g' := hg.eq (hg'.of_isotopic
    (Canon.LinkCobordism.IsIsotopicRelCollars.isIsotopicRelBoundary (Quotient.exact hclass)))
  exact homology_map_eq_or_eq_neg
    ((projectivization_map_eq_iff _ _).2 (by rw [hgm, hgm', hgg]))

variable {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
  {M : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0} {C C' : Knot.LinkCobordism L M} {g : ℕ}

/-- A cobordism whose surface in the ball is connected is connected. -/
theorem isPreconnected_surface (hC : IsPreconnected C.ballSurface) : IsPreconnected C.surface := by
  have := isCompact_iff_compactSpace.1 (show IsCompact C.surface from C.isCompact')
  have hi : Function.Injective fun z : C.surface => Knot.slabToBall z := fun z w h =>
    Subtype.ext (Knot.injOn_slabToBall (z.2.2.2.trans_lt one_lt_two)
      (w.2.2.2.trans_lt one_lt_two) h)
  have he := (Knot.contDiff_slabToBall.continuous.comp continuous_subtype_val).isClosedEmbedding hi
  rw [isPreconnected_iff_preconnectedSpace, preconnectedSpace_iff_univ,
    ← he.isInducing.isPreconnected_image, image_univ, range_comp, Subtype.range_coe]
  exact hC

/-- **Khovanov maps obstruct smooth isotopy.** -/
theorem not_smoothlyIsotopic_of_homologyMap
    (hC : Knot.IsProperBallSurface L.toSphere C.ballSurface g) (so : StateOrders)
    {D : ClarkMorrisonWalker.DiagramChoice L} {D₀ : ClarkMorrisonWalker.DiagramChoice M}
    {m m' : Movie D.diagram D₀.diagram}
    (hm : ClarkMorrisonWalker.IsPresentedBy D D₀ C m)
    (hm' : ClarkMorrisonWalker.IsPresentedBy D D₀ C' m')
    (hne : ∃ i, m.homologyMap khFunctor so i ≠ m'.homologyMap khFunctor so i)
    (hneg : ∃ i, m.homologyMap khFunctor so i ≠ -m'.homologyMap khFunctor so i) :
    ¬ Knot.SmoothlyIsotopicRelBoundary C.ballSurface C'.ballSurface ∧
      (Knot.HasTrivialSymmetryGroup L.toSphere →
        ¬ Knot.SmoothlyIsotopicInBall C.ballSurface C'.ballSurface) := by
  have hs : IsPreconnected C.surface := isPreconnected_surface
    (isConnected_iff_connectedSpace.2 (Surface.IsOfType.connectedSpace hC.2.2)).isPreconnected
  have hL : L.carrier.Nonempty := ⟨_, L.mem_carrier.2 ⟨0, 0, rfl⟩⟩
  have key : ∀ Φ : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4, (∀ x, ‖x‖ = 1 → Φ x = x) →
      Φ '' closedBall 0 1 = closedBall 0 1 → Φ '' C.ballSurface ≠ C'.ballSurface :=
    fun Φ hs1 hB hΦ => by
      rcases homologyMap_eq_or_eq_neg_of_isIsotopicRelBoundary
        (isIsotopicRelBoundary_of_diffeomorph hs hL Φ hs1 hB hΦ) so hm hm' with e | e
      · exact hne.elim fun i hi => hi (e i)
      · exact hneg.elim fun i hi => hi (e i)
  refine ⟨?_, fun hsym => ?_⟩
  · rintro ⟨hSC, -, ψ, hψ, hfix, hψC⟩
    obtain ⟨Φ, hΦψ, -, hB⟩ := (isClosedBallMotion_of_isBallIsotopy hψ).exists_diffeomorph
    refine key Φ (fun x hx => ?_) hB ((image_congr fun x hx => hΦψ (hSC hx)).trans hψC)
    rw [hΦψ (mem_closedBall_zero_iff.2 hx.le)]
    exact hfix 1 x (mem_sphere_zero_iff_norm.2 hx)
  · rintro ⟨hSC, -, ψ, hψ, hψC⟩
    obtain ⟨Φ, hΦψ, h1, hB⟩ := (isClosedBallMotion_of_isBallIsotopy hψ).exists_diffeomorph
    obtain ⟨Φ', -, hs', hB', hΦ'⟩ := exists_diffeomorph_fixing_sphere hsym Φ h1 hB
      ((image_congr fun x hx => hΦψ (hSC hx)).trans hψC)
    exact key Φ' hs' hB' hΦ'

end FurtherProofs.HaydenSundberg

end
