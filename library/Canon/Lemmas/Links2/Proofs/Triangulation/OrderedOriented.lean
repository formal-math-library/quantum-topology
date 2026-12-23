/-
Ordered oriented combinatorial 4-manifolds: the notion of the proofs and the official one.
-/
import Canon.Lemmas.Links2.Proofs.Triangulation.CombinatorialSphere
import Canon.Lemmas.Links2.Proofs.Triangulation.SimplexSigns
import Canon.Lemmas.SimplicialComplex.OnFinsuppVertexOrder
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.OrderedOriented

/-!
# Ordered oriented combinatorial 4-manifolds

The proofs describe an ordered oriented combinatorial 4-manifold on a finite vertex set by an
abstract complex, a total order of the vertices and coherent signs on the 4-simplices.  The official
notion is a structure on a geometric complex, and allows a boundary.  On the standard realisations
of abstract complexes the manifolds of the proofs are the official ones without boundary.

## Main definitions

* `Published2.Links.Triangulation.officialOrientation`: the orientation of the standard realisation.
* `Published2.Links.Triangulation.orderedOrientedEquiv`: the bijection.
-/

open Geometry Geometry.SimplicialComplex

noncomputable section

namespace Published2.Links.Triangulation

universe u

variable {V : Type u} [DecidableEq V] [Fintype V]

/-- The orientation of the standard realisation of an oriented combinatorial 4-manifold. -/
def officialOrientation (M : Canon.OrientedCombinatorialFourManifold V) :
    (onFinsupp (𝕜 := ℝ) M.toPreAbstractSimplicialComplex).Orientation 4 :=
  orientationEquiv M.toOrderedSimplicialComplex 3 ⟨M.sign, M.sign_coherent⟩

/-- The standard realisation of an ordered oriented combinatorial 4-manifold, with its orientation
and the order of its vertices. -/
def toOrderedOriented (M : Canon.OrientedCombinatorialFourManifold V) :
    (onFinsupp (𝕜 := ℝ)
      M.toPreAbstractSimplicialComplex).OrderedOrientedCombinatorialManifold 4 where
  isCombinatorialManifoldWithBoundary :=
    have h := (isCombinatorialFourManifold_iff _).1 M.isCombinatorialFourManifold
    ⟨h.1, fun v hv => Or.inl (h.2 v hv)⟩
  orientation := officialOrientation M
  order := @onFinsuppVertexOrder V _ M.toAbstractSimplicialComplex M.order

/-- The closed official ordered oriented combinatorial 4-manifolds on standard realisations of
complexes with vertex set `V`. -/
abbrev ClosedOrderedOriented (V : Type u) [DecidableEq V] :=
  Σ K : AbstractSimplicialComplex V,
    {_M : (onFinsupp (𝕜 := ℝ)
      K.toPreAbstractSimplicialComplex).OrderedOrientedCombinatorialManifold 4 //
        (onFinsupp (𝕜 := ℝ) K.toPreAbstractSimplicialComplex).IsCombinatorialManifold 4}

omit [Fintype V] in
/-- An order of the indices is determined by the order of the vertices. -/
theorem onFinsuppVertexOrder_injective (K : AbstractSimplicialComplex V) :
    Function.Injective fun o : LinearOrder V => @onFinsuppVertexOrder V _ K o := by
  intro o o' h
  refine LinearOrder.ext fun x y => ?_
  have h' := congrArg (fun o : LinearOrder _ =>
    o.le (onFinsuppVertexEquiv K x) (onFinsuppVertexEquiv K y)) h
  change o.le ((onFinsuppVertexEquiv K).symm _) ((onFinsuppVertexEquiv K).symm _) =
    o'.le ((onFinsuppVertexEquiv K).symm _) ((onFinsuppVertexEquiv K).symm _) at h'
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h'
  exact iff_of_eq h'

omit [Fintype V] in
/-- Every order of the vertices is one by indices. -/
theorem onFinsuppVertexOrder_lift (K : AbstractSimplicialComplex V)
    (o : LinearOrder (onFinsupp (𝕜 := ℝ) K.toPreAbstractSimplicialComplex).vertices) :
    @onFinsuppVertexOrder V _ K
      (LinearOrder.lift' (onFinsuppVertexEquiv K) (onFinsuppVertexEquiv K).injective) = o := by
  refine LinearOrder.ext fun x y => ?_
  change o.le (onFinsuppVertexEquiv K ((onFinsuppVertexEquiv K).symm x))
    (onFinsuppVertexEquiv K ((onFinsuppVertexEquiv K).symm y)) ↔ _
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- A complex whose simplices are ordered by a total order of all vertices. -/
def orderedComplex (K : AbstractSimplicialComplex V) (o : LinearOrder V) :
    Canon.OrderedSimplicialComplex V where
  toAbstractSimplicialComplex := K
  rel v w := o.lt v w ∧ {v, w} ∈ K.faces
  mem_of_rel h := h.2
  rel_irrefl v h := lt_irrefl v h.1
  rel_trans hs _ hu _ _ _ hw huv hvw := ⟨lt_trans huv.1 hvw.1,
    (K.isRelLowerSet_faces hs).2 (Finset.insert_subset hu (Finset.singleton_subset_iff.2 hw))
      (Finset.insert_nonempty _ _)⟩
  rel_or_rel hs _ hv _ hw hne := hne.lt_or_gt.imp
    (fun h => ⟨h, (K.isRelLowerSet_faces hs).2
      (Finset.insert_subset hv (Finset.singleton_subset_iff.2 hw)) (Finset.insert_nonempty _ _)⟩)
    fun h => ⟨h, (K.isRelLowerSet_faces hs).2
      (Finset.insert_subset hw (Finset.singleton_subset_iff.2 hv)) (Finset.insert_nonempty _ _)⟩

/-- An official ordered oriented combinatorial manifold is determined by its orientation and its
order. -/
theorem orderedOriented_ext {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    {K : SimplicialComplex ℝ E} {n : ℕ} {M M' : K.OrderedOrientedCombinatorialManifold n}
    (h : M.orientation = M'.orientation) (h' : M.order = M'.order) : M = M' := by
  cases M
  cases M'
  cases h
  cases h'
  rfl

/-- **Ordered oriented combinatorial 4-manifolds.**  The ordered oriented combinatorial 4-manifolds
of the proofs on a finite vertex set `V` are the official ones without boundary on the standard
realisations of complexes with vertex set `V`.  The bijection keeps the complex, the order of the
vertices and the orientation. -/
def orderedOrientedEquiv :
    Canon.OrientedCombinatorialFourManifold V ≃ ClosedOrderedOriented V :=
  Equiv.ofBijective (fun M => ⟨M.toAbstractSimplicialComplex, toOrderedOriented M,
    (isCombinatorialFourManifold_iff _).1 M.isCombinatorialFourManifold⟩) <| by
    constructor
    · rintro ⟨⟨K, r, _, _, _, _⟩, o, hr, _, ε, _⟩ ⟨⟨K', r', _, _, _, _⟩, o', hr', _, ε', _⟩ h
      obtain rfl : K = K' := congrArg Sigma.fst h
      have h' := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj h).2)
      obtain rfl : o = o' := onFinsuppVertexOrder_injective K
        (congrArg OrderedOrientedCombinatorialManifold.order h')
      obtain rfl : r = r' := funext fun v => funext fun w =>
        propext ((hr v w).trans (hr' v w).symm)
      obtain rfl : ε = ε' := congrArg Subtype.val ((orientationEquiv _ 3).injective
        (congrArg OrderedOrientedCombinatorialManifold.orientation h'))
      rfl
    · rintro ⟨K, ⟨hN, ω, o⟩, hK⟩
      let o' : LinearOrder V :=
        LinearOrder.lift' (onFinsuppVertexEquiv K) (onFinsuppVertexEquiv K).injective
      let ε := (orientationEquiv (orderedComplex K o') 3).symm ω
      refine ⟨⟨orderedComplex K o', o', fun _ _ => Iff.rfl,
        (isCombinatorialFourManifold_iff K).2 hK, ε.1, ε.2⟩,
          Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))⟩
      exact orderedOriented_ext ((orientationEquiv (orderedComplex K o') 3).apply_symm_apply ω)
        (onFinsuppVertexOrder_lift K o)

end Published2.Links.Triangulation
