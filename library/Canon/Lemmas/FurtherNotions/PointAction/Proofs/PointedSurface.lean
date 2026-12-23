/-
The operators of links on the vector space of a closed surface with coloured marked points.
-/
import Canon.Lemmas.FurtherTheory.OddTheory.SurfaceHomology
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Canon.Lemmas.FurtherNotions.ColouredCylinder.LinkLift
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.MarkedRelators
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.PointRadical

/-!
# The operators of links of a closed surface with coloured marked points

The framed links of the thickened surface without the marked points act on the vector space of the
universal construction for a connected closed surface with coloured banded points: a link that
misses the intervals acts by gluing the cylinder with the link and with the straight strands over
the points.  The relations of the operator space `QuantumRep.OperatorSpace` act by zero.

## Main results

* `FurtherNotions.PointAction.relations_le_ker_markedMap`: the relations of the operator space act by
  zero.
* `FurtherNotions.PointAction.markedMap_mk_mk`: the operator of a link that misses the intervals.
-/

open scoped Manifold ContDiff
open BordismB Function Set Skein TopologicalSpace WRT

noncomputable section

namespace FurtherNotions.PointAction

open QuantumRep (punctured)

/-- A connected closed oriented surface has a genus. -/
theorem exists_isOfType (S : ClosedOrientedManifold 2) [ConnectedSpace S.carrier] :
    ∃ g, Surface.IsOfType S.carrier g 0 0 := by
  obtain ⟨x⟩ : Nonempty S.carrier := inferInstance
  obtain ⟨g, hg⟩ := FurtherTheory.OddTheory.exists_isOfType_connectedComponent S x
  exact ⟨g, hg.of_homeomorph ((Homeomorph.setCongr
    (PreconnectedSpace.connectedComponent_eq_univ x)).trans (Homeomorph.Set.univ _))⟩

variable {S : ExtendedSurface} [ConnectedSpace S.surface.carrier] {P : BandedPoints S} {p : ℕ}
  {A : ℂˣ} (hp : 3 ≤ p) (hA : orderOf A = 2 * p)

/-- **The relations of the operator space act by zero.** -/
theorem relations_le_ker_markedMap (hP : (markedPoints P).Nonempty)
    (h4 : p = 4 → ∀ i, P.colour i ≤ 1)
    (c : ConnectedComponents ((𝓡 2).boundary S.surface.carrier) → ℕ) {d : S.surface.carrier → ℕ}
    (hd : ∀ i, d (P.interval i 0) = P.colour i) :
    QuantumRep.relations (markedOrientation P) A c d ≤ LinearMap.ker (markedMap P hp hA) := by
  have : IsEmpty ((𝓡 2).boundary S.surface.carrier) := by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty]
    infer_instance
  obtain ⟨g, hS⟩ := exists_isOfType S.surface
  rw [QuantumRep.relations, QuantumRep.boundaryRelators_of_isEmpty, union_empty]
  refine sup_le (fun x hx => ?_) (span_markedPointRelators_le_ker hp hA hS h4 hd)
  obtain ⟨y, rfl⟩ := (offEquiv P A).surjective x
  rw [LinearMap.mem_ker, markedMap_offEquiv]
  exact pointMap_eq_zero_of_mem_radical hp hA hP hx

omit [ConnectedSpace S.surface.carrier] in
/-- The inclusion of the thickened surface without the intervals is a local diffeomorphism. -/
theorem isLocalDiffeomorph_offInclusion :
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (offInclusion P) := by
  have h : ∀ U : Opens S.surface.carrier, IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ))
      ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (Prod.map Subtype.val id : U × ℝ → S.surface.carrier × ℝ) := fun U =>
    (Manifold.isLocalDiffeomorph_subtype_val U).prodMap
      (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph
  exact fun q => IsLocalDiffeomorphAt.of_comp_left
    (offInclusion_embedding P).1.continuous.continuousAt (h _ _) (h (punctured (intervalSet P)) q)

omit [ConnectedSpace S.surface.carrier] in
/-- The operator of a framed link which misses the intervals of the banded points. -/
theorem markedMap_mk_mk (L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured (markedPoints P) × ℝ))
    (hL : Disjoint (QuantumRep.shadow L) (intervalSet P ×ˢ univ)) {F : PointFilling P}
    {X : ExtendedBordismB F.1.1 S} {LX : Set X.toBordismB.carrier}
    (hLX : P.IsTangle X.toBordismB.outCollar LX)
    {j₁ : F.2.1.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : (BordismB.cylinder S.surface).carrier → X.toBordismB.carrier}
    (hX : F.2.1.IsGluing (QuantumAction.cylinder S) X j₁ j₂)
    (hset : LX = j₁ '' F.2.2.1 ∪
      j₂ '' (QuantumAction.squeeze S.surface '' QuantumRep.shadow L ∪ P.strands)) :
    markedMap P hp hA (SkeinModule.mk (markedOrientation P) ℂ A L) (PointStateSpace.mk p A F) =
      PointStateSpace.mk p A ⟨F.1, X, LX, hLX⟩ := by
  obtain ⟨hi, hii, hio⟩ := offInclusion_embedding P
  obtain ⟨K, -, hK⟩ := ColouredCylinder.exists_image_eq (f := offInclusion P) isOpen_univ
    (fun q _ => isLocalDiffeomorph_offInclusion q) hii.injOn L fun q hq => by
      have hq' : (q.1 : S.surface.carrier) ∉ intervalSet P := fun h =>
        disjoint_left.1 hL (mem_image_of_mem _ hq) ⟨h, trivial⟩
      refine ⟨(⟨q.1, fun h => hq' ((isClosed_intervalSet P).closure_eq ▸ h)⟩, q.2), trivial, rfl⟩
  have h1 : SkeinModule.mk (markedOrientation P) ℂ A L =
      offEquiv P A (SkeinModule.mk (offOrientation P) ℂ A K) :=
    (SkeinModule.map_mk_of_coe_eq hi hii hio hK.symm).symm
  have h2 : QuantumAction.squeeze S.surface '' QuantumRep.shadow L = offSqueeze P '' K := by
    rw [QuantumRep.shadow, ← hK, image_image, image_image]
    rfl
  rw [h1, markedMap_offEquiv, pointMap_mk]
  exact pointOperator_mk hp hA hX K hLX (h2 ▸ hset)

end FurtherNotions.PointAction
