/-
The Steenrod squares of the Khovanov spectra of the diagrams of one link.
-/
import Canon.Lemmas.Burnside.CubeDevissage
import Canon.Lemmas.Homfly.DiagramInvariant
import Canon.Lemmas.Khovanov.SpectrumAssembly
import Canon.Lemmas.Khovanov.SpectrumBigon
import Canon.Lemmas.Khovanov.SpectrumCurl
import Canon.Lemmas.Khovanov.SpectrumIndependent
import Canon.Lemmas.Khovanov.SpectrumRelabel
import Canon.Lemmas.Khovanov.SpectrumTriangle
import Canon.Lemmas.Topology.MooreWedge
import Canon.Lemmas.Topology.Whisker

/-!
# Steenrod squares of Khovanov spectra

The base point of the realisation of a spatial refinement on the cube is cofibred, because the
base points of the wedges of spheres are.  So stably equivalent Khovanov spectra have the same
Steenrod squares, and by the invariance of the spectrum the squares depend only on the link: if
a square does not vanish on a Khovanov spectrum of one diagram of a link of the 3-sphere, it
does not vanish on any Khovanov spectrum of any diagram of the link.  A spectrum with a
non-zero `Sq²` is not stably equivalent to a formal suspension of a wedge of Moore spaces.

## Main results

* `Burnside.SpatialRefinement.cofibred_realization_pt`: the base point of the realisation is
  cofibred.
* `KhovanovB.IsSpectrum.stablyEquivalent_of_isDiagramOfSphere`: the spectra of two diagrams of
  one link of the 3-sphere are stably equivalent.
* `KhovanovB.IsSpectrum.sq_ne_zero_of_isDiagramOfSphere`: invariance of the non-vanishing of the
  Steenrod squares.
* `KhovanovB.IsSpectrum.sq_two_eq_zero_of_stablyEquivalent_mooreWedge`: the obstruction to being
  a wedge of Moore spectra.
-/

universe u

open CategoryTheory HomotopyCoherentDiagram Topology

open scoped Manifold

namespace Burnside

namespace SpatialRefinement

variable {n k : ℕ} {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{u}}

open CubePlus in
/-- The base point of the realisation of a spatial refinement on the cube is cofibred. -/
theorem cofibred_realization_pt (R : SpatialRefinement F k) :
    Cofibred ({R.realization.space.pt} : Set R.realization.space.right) := by
  have := compactSpace_wedge F k
  have := Hocolim.finite_noIdentity_paths (chainLengthLE n)
  have := Hocolim.compactSpace (extend R.diagram) (chainLengthLE n)
  have := Hocolim.t2Space (extend R.diagram) eq_of_hom
  have h := Hocolim.cofibred_sub (extend R.diagram)
    (Hocolim.uniqueReduced eq_of_hom (extend R.diagram))
    (fun c => {Space.base (fun v => (BoxMap.Wedge.base : BoxMap.Wedge (F.obj ⟨v⟩).carrier k)) c})
    (fun c => by
      cases c with
      | vertex v => exact BoxMap.Wedge.cofibred_singleton_base
      | star =>
        have e : ({Space.base (fun v => (BoxMap.Wedge.base : BoxMap.Wedge (F.obj ⟨v⟩).carrier k))
            CubePlus.star} : Set _) = Set.univ := Set.eq_univ_of_forall fun _ => rfl
        rw [e]
        exact cofibred_univ)
    (fun _ => rfl) (fun p t a ha => by
      rw [Set.mem_singleton_iff] at ha ⊢
      rw [ha]
      exact (extend R.diagram).map_base p t)
  refine Eq.subst (motive := fun S : Set _ => Cofibred S) ?_ h
  ext z
  refine ⟨?_, fun hz => Or.inl hz⟩
  rintro (hz | ⟨x, y, p, t, a, ha, rfl⟩)
  · exact hz
  · rw [Set.mem_singleton_iff] at ha
    rw [ha]
    exact Hocolim.mk_base _ p t

end SpatialRefinement

end Burnside

namespace KhovanovB

/-- The base point of a Khovanov spectrum is cofibred. -/
theorem IsSpectrum.cofibred_pt {D : Diagram.PD} {o : D.Orientation} {J : Set ℤ}
    {X : Topology.FormalSuspension.{0}} (hX : IsSpectrum D o J X) :
    Cofibred ({X.space.pt} : Set X.space.right) := by
  obtain ⟨F, -, k, R, rfl⟩ := hX
  exact R.cofibred_realization_pt

/-- **The obstruction to being a wedge of Moore spectra.**  A Khovanov spectrum that is stably
homotopy equivalent to a formal suspension of a wedge of Moore spaces has `Sq² = 0` in every
degree. -/
theorem IsSpectrum.sq_two_eq_zero_of_stablyEquivalent_mooreWedge {D : Diagram.PD}
    {o : D.Orientation} {J : Set ℤ} {X : Topology.FormalSuspension.{0}} (hX : IsSpectrum D o J X)
    {ι : Type} {M : ι → PointedTopCat.{0}} {c : Limits.Cofan M} (hc : Limits.IsColimit c) {d : ℤ}
    (hM : ∀ a, ∃ (G : Type) (_ : AddCommGroup G) (n : ℕ), Topology.IsMooreSpace G n (M a).right)
    (h : X.StablyEquivalent ⟨c.pt, d⟩) (i : ℤ) : Topology.FormalSuspension.sq 2 X i = 0 := by
  obtain ⟨Q, hQ, hXQ⟩ := hX.cofibred_pt.exists_isWellPointed_basedHomotopyEquiv
  obtain ⟨e, he⟩ :=
    Topology.FormalSuspension.exists_linearEquiv_sq_of_basedHomotopyEquiv X.degree hXQ
  have hQ0 := Topology.FormalSuspension.sq_two_eq_zero_of_stablyEquivalent_mooreWedge
    (E := ⟨Q, X.degree⟩) hQ hc hM
    ((Topology.FormalSuspension.stablyEquivalent_of_basedHomotopyEquiv
      (E := X) (F := ⟨Q, X.degree⟩) rfl hXQ).symm.trans h) i
  refine LinearMap.ext fun x => (e (i + 2)).injective ((he 2 i x).trans ?_)
  rw [hQ0, LinearMap.zero_apply, LinearMap.zero_apply, _root_.map_zero]

variable {k : ℕ} {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
  {D D' : Diagram.PD} {o : D.Orientation} {o' : D'.Orientation} {j : ℤ}
  {X X' : Topology.FormalSuspension.{0}}

/-- **Invariance of the spectrum for links of the sphere.**  Khovanov spectra in one quantum
grading of two diagrams of one link of the 3-sphere are stably homotopy equivalent. -/
theorem IsSpectrum.stablyEquivalent_of_isDiagramOfSphere (hX : IsSpectrum D o {j} X)
    (hX' : IsSpectrum D' o' {j} X') (hD : D.IsDiagramOfSphere o K)
    (hD' : D'.IsDiagramOfSphere o' K) : X.StablyEquivalent X' :=
  stablyEquivalent_of_planarChain_of_steps
    (fun _ _ _ _ h h' => h.stablyEquivalent h')
    (fun _ _ h => exists_stablyEquivalent_of_isoCarrying h j)
    (fun _ _ _ _ h => exists_stablyEquivalent_of_addsOrientedCurl h j)
    (fun parallel firstPositive _ _ h hg =>
      exists_stablyEquivalent_of_orientedBigon (parallel := parallel)
        (firstPositive := firstPositive) ⟨h, hg⟩ j)
    (fun _ _ _ _ _ h => exists_stablyEquivalent_of_flipsOrientedTriangle h j)
    (X := ⟨D, o⟩) (Y := ⟨D', o'⟩) (hD.planarChain hD' (Knot.Link.Equivalent.refl K)) hX hX'

/-- **The Steenrod squares of the Khovanov spectrum are invariants of the link.**  If the square
`Sqᵏ` is not zero on the reduced cohomology modulo 2 in the degree `i` of a Khovanov spectrum of
a diagram of a link of the 3-sphere, then it is not zero in that degree on the Khovanov spectra
in the same quantum grading of any other diagram of the link. -/
theorem IsSpectrum.sq_ne_zero_of_isDiagramOfSphere (hX : IsSpectrum D o {j} X)
    (hX' : IsSpectrum D' o' {j} X') (hD : D.IsDiagramOfSphere o K)
    (hD' : D'.IsDiagramOfSphere o' K) {m : ℕ} {i : ℤ}
    (h : Topology.FormalSuspension.sq m X i ≠ 0) : Topology.FormalSuspension.sq m X' i ≠ 0 := by
  obtain ⟨e, he⟩ := Topology.FormalSuspension.StablyEquivalent.exists_linearEquiv_sq_of_cofibred
    hX.cofibred_pt hX'.cofibred_pt (hX.stablyEquivalent_of_isDiagramOfSphere hX' hD hD')
  refine fun h0 => h (LinearMap.ext fun c => (e (i + m)).injective ?_)
  rw [he, h0, LinearMap.zero_apply, LinearMap.zero_apply, _root_.map_zero]

end KhovanovB
