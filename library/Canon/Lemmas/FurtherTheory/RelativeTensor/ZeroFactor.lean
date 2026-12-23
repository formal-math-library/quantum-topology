import Canon.Lemmas.FurtherTheory.RelativeTensor.PointTarget
import Canon.Lemmas.FurtherTheory.RelativeTensor.RightSegal
import Canon.Lemmas.FurtherTheory.StableRelativeTensor.LevelColimits
import Canon.Lemmas.InfinityCat.HomotopyIndex

/-!
# Tensor products with a zero module

Let `N` be tensored over `A` from the left, all of its objects being initial.  Then every balanced
functor on a bar construction `M ×_A N` has initial values, and so the functor to the point is
universal among them.

## Main results

* `FurtherTheory.isHomInitial_app_of_zero_right`
* `FurtherTheory.isEquivalence_balancedRestriction_of_zero_right`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherTheory

variable {A M N E : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {l : N ⟶ A}

/-- A vertex is initial if an invertible edge leads from it to an initial one. -/
theorem isHomInitial_of_isInvertibleEdge [Quasicategory E] {x y : E _⦋0⦌} {e : Edge x y}
    (he : InfinityCat.IsInvertibleEdge e) (hy : IsHomInitial E y) : IsHomInitial E x := by
  obtain ⟨I⟩ := he.nonempty_invStruct
  exact ((isStronglyInitial_of_isHomInitial hy).of_invStruct
    (e := I.inv) ⟨e, I.invHomId, I.homInvId⟩).isHomInitial

/-- If all objects of the second factor are initial, a balanced functor has initial values. -/
theorem isHomInitial_app_of_zero_right [Quasicategory E]
    (hr : IsLeftTensored (reversedMonoidal p) r) (hl : IsLeftTensored p l)
    (hN : ∀ z, IsHomInitial (tensoredUnderlying p l : SSet.{u}) z) {G : pullback r l ⟶ E}
    (hG : IsBalancedCocontinuous.{w} p r l G) (v : (pullback r l) _⦋0⦌) :
    IsHomInitial E (G.app _ v) := by
  have hb := (StableRelativeTensor.isCoCartesianFibration_and_components
    hl.isDeltaMonoidal.isCoCartesianFibration (RightTensored.isCoCartesianFibration hr)
    hl.isCoCartesianFibration (RightTensored.isCoCartesianEdge_map hr) hl.isCoCartesianEdge_map
    hl.isIsofibration).1
  obtain ⟨hi, H, hH, hGH⟩ := hG
  let φ := barToBase p r l
  let s : (NDelta.{u} 1) _⦋0⦌ := NDelta.pt fun _ => ⦋0⦌
  let g : nerveEquiv (φ.app _ v) ⟶ nerveEquiv s :=
    (show (nerveEquiv s).unop ⟶ (nerveEquiv (φ.app _ v)).unop from fun k =>
      SimplexCategory.const _ _ 0).op
  obtain ⟨y, e, hpe, he⟩ := hb.exists_edge v g
  have hy : φ.app _ y = s := by
    refine (congrArg (φ.app _) e.tgt_eq.symm).trans ((δ_naturality_apply φ 0 e.edge).trans ?_)
    exact (congrArg _ hpe).trans ((nerve.edgeMk g).tgt_eq.trans (nerveEquiv.symm_apply_apply _))
  let y' : (fibre φ s : SSet.{u}) _⦋0⦌ := ⟨y, (vertex_mem_fibre_iff _ _ _).2 hy⟩
  obtain ⟨d, hd⟩ := hGH.exists_edge y'
  refine isHomInitial_of_isInvertibleEdge (e := e.map G)
    (isInvertibleEdge_of_edge_eq (f := Edge.mk' (G.app _ e.edge)) rfl (hi _ he))
    (isHomInitial_of_isInvertibleEdge hd ?_)
  let x := (barEnds p r l).app _ y'
  have := isHomInitial_app_of_preservesSmallColimits (hH.2 x.1) (hN x.2)
  convert this using 1
  exact congrArg (H.app _) (Prod.ext
    (SSet.const_app_vertex (Z := (tensoredUnderlying p l : SSet.{u})) x.1 x.2).symm rfl)

/-- **Zero.**  If all objects of the second factor are initial, restriction along the functor to
the point is an equivalence. -/
theorem isEquivalence_balancedRestriction_of_zero_right [Quasicategory E]
    (hr : IsLeftTensored (reversedMonoidal p) r) (hl : IsLeftTensored p l)
    (hN : ∀ z, IsHomInitial (tensoredUnderlying p l : SSet.{u}) z) (hE : HasSmallColimits.{w} E)
    (P : pullback r l ⟶ nerve PUnit.{u + 1}) :
    InfinityCat.IsEquivalence
      (balancedRestriction (isBalancedCocontinuous_toPoint.{w} (p := p) P) E) :=
  isEquivalence_balancedRestriction_toPoint P hE fun _ hG =>
    isHomInitial_app_of_zero_right hr hl hN hG

end FurtherTheory
