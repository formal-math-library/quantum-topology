/-
The two parts of the double of a three-manifold are mirror images.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.SideUnion

/-!
# Mirror images in a double

The double of a manifold is the union of two copies of it along their common boundary.  Its group
acts on the tree of this surface.  The second copy at a component of the boundary is a mirror image
of the first one: its group is the same, and so are the edges at its vertex.

## Main results

* `UniversalPairing.exists_mirrorModel`: the mirror image at a component of the boundary.
-/

open scoped Manifold
open Function Set MulAction FiniteGauge BordismB FieldTheoryResults.UniversalPairing FundamentalGroup Topology
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (Piece)

noncomputable section

namespace UniversalPairing

/-- A path to a point and back along a path from there, which is run again. -/
theorem mk_trans_cast_trans {X : Type*} [TopologicalSpace X] {x y y' z : X} (e : y = y')
    (p : Path x y) (q : Path z y') :
    (qmk (p.trans (q.symm.cast e rfl))).trans (qmk q) = qmk (p.cast rfl e.symm) := by
  subst e
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
  exact (congrArg _ (Path.Homotopic.Quotient.symm_trans (qmk q))).trans
    (Path.Homotopic.Quotient.trans_refl _)

variable {S : ClosedOrientedManifold 2} {A : Bool → SigmaManifold S} {x : Bool}
  {X : ClosedOrientedManifold 3} {p : (A x).carrier}

/-- The edges from a vertex of the second part lead back to the vertex of the first part. -/
theorem edgeRight_of {y : Bool} {a' : EuclideanHalfSpace 1 × S.carrier → (A x).carrier}
    {b' : EuclideanHalfSpace 1 × S.carrier → (A y).carrier} {i : (A x).carrier → X.carrier}
    {j : (A y).carrier → X.carrier} (h : (A x).IsUnionAlong (A y) a' b' X i j)
    {q : (A y).carrier} {s : S.carrier} (γ : Path p (boundaryInclusion (A x) s))
    (δ : Path q (boundaryInclusion (A y) s)) :
    edgeRight h (seamPath (unionLeft_boundary h) γ δ) (Piece.of (mem_range_self s) (qmk δ)) =
      leftVertex h p := by
  refine congrArg Sum.inl (Piece.of_eq_of_iff.2 ⟨((γ.map (unionLeft h).continuous).cast rfl
    (unionLeft_boundary h s).symm), fun t => mem_range_self (γ t), ?_⟩).symm
  exact (mk_trans_cast_trans (unionLeft_boundary h s) _ _).trans
    (Path.Homotopic.Quotient.refl_trans _).symm

variable {a' b' : EuclideanHalfSpace 1 × S.carrier → (A x).carrier}
  {i j : (A x).carrier → X.carrier} (h : (A x).IsUnionAlong (A x) a' b' X i j)
  [ConnectedSpace X.carrier]

/-- **Mirror images in a double.**  The second copy of the manifold at a component of the boundary
is a model of its vertex which agrees with the first copy on the group of the component. -/
theorem exists_mirrorModel
    (hinj : ∀ s, Injective (FundamentalGroup.map (boundaryInclusion (A x)) s))
    (e : Piece p (range (boundaryInclusion (A x)))) :
    ∃ (f' : FundamentalGroup (A x).carrier p →* FundamentalGroup X.carrier (unionLeft h p))
      (ε' : Piece p (range (boundaryInclusion (A x))) → _),
      IsVertexModel (seamGraph (range (unionLeft h)) (range (unionRight h)) _)
        (edgeLeft h (.refl _) e) f' ε' ∧ ε' e = leftVertex h p ∧
      ∀ c ∈ stabilizer (FundamentalGroup (A x).carrier p) e,
        f' c = FundamentalGroup.map (unionLeft h) p c := by
  obtain ⟨_, ⟨s, rfl⟩, c, rfl⟩ := e.exists_of
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective c
  let κ := seamPath (unionLeft_boundary h) γ γ
  refine ⟨peripheral (unionRight h) κ, edgeRight h κ, ?_, edgeRight_of h γ γ, fun c hc => ?_⟩
  · rw [edgeLeft_of γ γ]
    exact isVertexModel_right h hinj hinj κ
  · rw [stabilizer_of_range (A x).isBoundary_boundaryMap.2.1] at hc
    obtain ⟨c, rfl⟩ := hc
    have h1 := mulEquivOfPath_peripheral (f := (unionLeft h).comp (boundaryInclusion (A x)))
      (f' := (unionRight h).comp (boundaryInclusion (A x)))
      (ContinuousMap.ext (unionLeft_boundary h)) (s := s) (γ.map (unionLeft h).continuous)
      (γ.map (unionRight h).continuous) c
    refine (MulEquiv.symm_apply_eq (fundamentalGroupMulEquivOfPath κ)).2
      ((map_peripheral _ _ _ c).trans (h1.symm.trans ?_))
    exact congrArg _ (map_peripheral _ _ _ c).symm

end UniversalPairing
