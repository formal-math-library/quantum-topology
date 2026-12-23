import Canon.Lemmas.DefectTQFT.HQFT.SphereCobordism
import Canon.Lemmas.FurtherTheory.DijkgraafWitten.LensBordism
import Canon.Lemmas.FurtherTheory.TuraevViro.ClosedManifolds
import Canon.Lemmas.Triangulation.NegSigns

/-!
# The lens space as a cobordism between empty surfaces

The lens space `L(4, 1)` is an X-cobordism between empty surfaces.  For the lines of the cyclic
group of order four, twisted by a cocycle, its relative state sum is `(1 + i) / 2` or `(1 - i) / 2`,
according to the signs of the tetrahedra.

* `FurtherTheory.LensFourOne.xCobordism`
* `FurtherTheory.LensFourOne.exists_isFundamentalCycle`: it has triangulations.
* `FurtherTheory.LensFourOne.relativeStateSum_eq`: their state sums.
-/

open AlgebraicTopology DefectTQFT FurtherTheory.GradedLines HQFT Manifold3
open scoped Manifold

universe v'

noncomputable section

namespace FurtherTheory.LensFourOne

variable {X : Type v'} [TopologicalSpace X] (x : X)

/-- The lens space `L(4, 1)`, with the orientation of the 3-sphere and the constant map, as a
cobordism between empty surfaces. -/
def xCobordism : XCobordism.{0} X x 2 where
  W := bordism.carrier
  orientation := SphereCobordism.ofOrientation bordism.orientation
  base₀ := SphereCobordism.emptySurface
  base₁ := SphereCobordism.emptySurface
  incl₀ e := isEmptyElim e
  incl₁ e := isEmptyElim e
  isClosedEmbedding₀ := Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    (continuous_iff_continuousAt.2 isEmptyElim) (fun a => isEmptyElim a) fun s _ => by
      rw [Set.eq_empty_of_isEmpty s, Set.image_empty]
      exact isClosed_empty
  isClosedEmbedding₁ := Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    (continuous_iff_continuousAt.2 isEmptyElim) (fun a => isEmptyElim a) fun s _ => by
      rw [Set.eq_empty_of_isEmpty s, Set.image_empty]
      exact isClosed_empty
  contMDiff₀ e := isEmptyElim e
  contMDiff₁ e := isEmptyElim e
  disjoint_range := by simp [Set.range_eq_empty]
  range_union := by
    have := SphereQuotient.boundarylessManifold Quaternion.quarterSubgroup
    have : BoundarylessManifold (𝓡∂ 3) bordism.carrier :=
      inferInstanceAs (BoundarylessManifold (𝓡∂ 3) (Manifold.OverHalfSpace 3 Lens))
    rw [Set.range_eq_empty, Set.union_empty]
    exact ModelWithCorners.Boundaryless.boundary_eq_empty.symm
  orientation₀ e := isEmptyElim e
  orientation₁ e := isEmptyElim e
  charMap := ContinuousMap.const _ x
  charMap_basepoint₀ e := isEmptyElim e
  charMap_basepoint₁ e := isEmptyElim e

theorem toOrientation_xCobordism :
    (xCobordism x).orientation.toOrientation = bordism.orientation :=
  SphereCobordism.toOrientation_ofOrientation _

/-- The lens space has a triangulation of class `C¹`, with signs of the tetrahedra. -/
theorem exists_isFundamentalCycle :
    ∃ (T : TriangulationB (xCobordism x).W) (ε : T.Simplex 3 → ℤˣ), T.IsOfClass (𝓡∂ 3) 1 ∧
      Manifold.IsFundamentalCycle (xCobordism x).orientation.toOrientation (T.signedChain ε) := by
  obtain ⟨t⟩ := nonempty_triangulation
  exact ⟨t.toTriangulation, t.sign, t.isOfClass, toOrientation_xCobordism x ▸ t.isFundamentalCycle⟩

variable {n : ℕ} (f : Fin n ≃ Multiplicative (ZMod 4))

/-- **The state sum of the lens space** for the lines of the cyclic group of order four: the number
`(1 + i) / 2` if the tetrahedra against the orientation are the positive ones, and `(1 - i) / 2` if
those along it are. -/
theorem relativeStateSum_eq {T : TriangulationB (xCobordism x).W} (hT : T.IsOfClass (𝓡∂ 3) 1)
    {ε : T.Simplex 3 → ℤˣ} (hε : Manifold.IsFundamentalCycle
      (xCobordism x).orientation.toOrientation (T.signedChain ε)) (s : ℤˣ)
    (ι₀ ι₁ : Fin SphereCobordism.emptyTriangulation.numVertices → Fin T.numVertices) (c₁ c₀) :
    relativeStateSum ℂ (family (invertedCocycle _ isMulCocycle₃_cocycle) f) Finset.univ
        T.complex.toPreAbstractSimplicialComplex (fun _ => Finset.univ)
        (T.signedOrderings fun t => s * ε t)
        SphereCobordism.emptyTriangulation.complex.toPreAbstractSimplicialComplex
        (fun _ => Finset.univ) ι₀
        SphereCobordism.emptyTriangulation.complex.toPreAbstractSimplicialComplex
        (fun _ => Finset.univ) ι₁ c₁ c₀ =
      (1 - (s : ℤ) * Complex.I) / 2 := by
  rw [toOrientation_xCobordism] at hε
  let t := BordismStateSum.ofClosed (W := bordism) T hT ε hε
  obtain ⟨o, ho⟩ := BordismStateSum.exists_orientation t
  have hDW := dijkgraafWitten_eq t o ho
  obtain rfl : ι₀ = t.inVertex := funext fun v => v.elim0
  obtain rfl : ι₁ = t.outVertex := funext fun v => v.elim0
  rcases Int.units_eq_one_or s with rfl | rfl
  · let W : BordismB (BordismB.ClosedOrientedManifold.empty 2)
        (BordismB.ClosedOrientedManifold.empty 2) :=
      { bordism with
        orientation := -bordism.orientation
        preserves_inCollar := fun p => isEmptyElim p.2
        reverses_outCollar := fun p => isEmptyElim p.2 }
    have h : Manifold.IsFundamentalCycle (-bordism.orientation)
        (t.toTriangulation.signedChain o.negSigns.sign) := by
      have h1 : t.toTriangulation.signedChain o.negSigns.sign =
          -t.toTriangulation.signedChain o.sign := o.singularChain_negSigns
      rw [h1, ho]
      exact Manifold.IsFundamentalCycle.neg t.isFundamentalCycle
    let t' : BordismTriangulation W (EmptyModel.triangulation _) (EmptyModel.triangulation _) :=
      { t with
        sign := o.negSigns.sign
        isFundamentalCycle := h }
    have h' := relativeStateSum_eq_dijkgraafWitten t' isMulCocycle₃_cocycle f o.negSigns rfl c₁ c₀
    have hs : (fun u => -t'.sign u) = fun u => 1 * ε u := by
      funext u
      show - -o.sign u = 1 * ε u
      rw [ho, neg_neg, one_mul]
      rfl
    rw [hs] at h'
    refine h'.trans ((TriangulationB.dijkgraafWitten_negSigns o _).trans ?_)
    rw [hDW, map_div₀, map_add, map_one, Complex.conj_I, map_ofNat]
    simp [sub_eq_add_neg]
  · have h' := relativeStateSum_eq_dijkgraafWitten t isMulCocycle₃_cocycle f o ho c₁ c₀
    have hs : (fun u => -t.sign u) = fun u => -1 * ε u := funext fun u => (neg_one_mul _).symm
    rw [hs] at h'
    refine h'.trans (hDW.trans ?_)
    simp

end FurtherTheory.LensFourOne

end
