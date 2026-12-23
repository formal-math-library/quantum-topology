import Canon.LanglandsStatement.HalfTwist

/-!
# Square roots with the opposite pairing

The negative of the pairing of a square root is again one, which gives an endofunctor of the gerbe
of square roots of a line.  It takes the change of signs to itself.  It is not isomorphic to the
identity: of the trivial line a free root with its multiplication has no map to the same root with
the opposite pairing unless `-1` is a square.

* `LanglandsStatement.oppositePairing L`: the endofunctor.
* `LanglandsStatement.dgPointsMap_oppositePairing_mem_negLoops`: the loops of `-1` go to such loops.
* `LanglandsStatement.isEmpty_hom_opposite`: a free root has no map to the opposite one.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite

namespace LanglandsStatement

open DerivedGeometry

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {L : StackLine X}

namespace SquareRootPoint

/-- The square root with the opposite pairing. -/
def opposite (P : SquareRootPoint L) : SquareRootPoint L where
  point := P.point
  root := P.root
  invertible := P.invertible
  square := -P.square
  square_surjective z := by
    obtain ⟨w, hw⟩ := P.square_surjective (-z)
    have h : TensorProduct.lift (-P.square) = -TensorProduct.lift P.square :=
      TensorProduct.ext' fun x y => rfl
    exact ⟨w, by rw [h, LinearMap.neg_apply, hw, neg_neg]⟩

/-- A map of square roots respects the opposite pairings. -/
def oppositeMap {P Q : SquareRootPoint L} (m : P ⟶ Q) : P.opposite ⟶ Q.opposite where
  point := m.point
  root := m.root
  root_smul := m.root_smul
  span_range_root := m.span_range_root
  map_square x y := ((L.map m.point).map_neg _).trans (congrArg Neg.neg (m.map_square x y))

end SquareRootPoint

variable (L) in
/-- **The change of the pairing of a square root to its negative**, with the same maps. -/
def oppositePairing :
    (squareRootGerbe L).toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory where
  obj P := SquareRootPoint.opposite P
  map m := SquareRootPoint.oppositeMap m
  map_id _ := rfl
  map_comp _ _ := rfl
  w := rfl

/-- It takes the change of sign of a root to that of its image. -/
theorem oppositePairing_map_gerbeNeg (P : (squareRootGerbe L).obj) :
    (oppositePairing L).map ((gerbeNeg L).hom.app P) =
      (gerbeNeg L).hom.app ((oppositePairing L).obj P) :=
  SquareRootPoint.Hom.ext rfl rfl

/-- **It takes the loops of `-1` to loops of `-1`.** -/
theorem dgPointsMap_oppositePairing_mem_negLoops
    {e : (Prestack.dgPoints (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋1⦌} (he : e ∈ negLoops L) :
    (Prestack.dgPointsMap (ClassicalPrestack.deRhamMap (oppositePairing L))).app _ e ∈
      negLoops L := by
  obtain ⟨P, a, R, h, hR⟩ := he
  obtain ⟨⟨⟨⟨p, b⟩, hpb⟩, S⟩, hS⟩ := e
  obtain ⟨rfl, rfl⟩ : p = ComposableArrows.mk₁ ((gerbeNeg L).hom.app P) ∧
      b = (animatedAlgebras k).σ 0 a := Prod.ext_iff.1 h
  refine ⟨(oppositePairing L).obj P, a, R, Prod.ext (ComposableArrows.ext₁ rfl rfl ?_) rfl, hR⟩
  exact (oppositePairing_map_gerbeNeg P).trans
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- **A free root of the trivial line has no map to the opposite one**, unless `-1` is a square. -/
theorem isEmpty_hom_opposite {P : SquareRootPoint (StackLine.trivial X)}
    (e : X.p.obj P.point ≃ₗ[X.p.obj P.point] P.root)
    (he : P.square (e 1) (e 1) = (1 : X.p.obj P.point))
    (h : ¬ IsSquare (-1 : X.p.obj P.point)) : IsEmpty (P ⟶ P.opposite) := by
  refine ⟨fun m => ?_⟩
  let y : P.root := m.root (e 1)
  have h₁ : (1 : X.p.obj P.point) = -P.square y y :=
    ((map_one (X.p.map m.point).hom).symm.trans
      (congrArg (X.p.map m.point).hom he.symm)).trans (m.map_square (e 1) (e 1))
  have h₂ : P.square y y = (e.symm y * e.symm y) • P.square (e 1) (e 1) := by
    conv_lhs => rw [show y = e.symm y • e 1 by
      rw [← map_smul, smul_eq_mul, mul_one, e.apply_symm_apply]]
    rw [map_smul, LinearMap.map_smul₂, smul_smul]
  exact h ⟨e.symm y, neg_eq_iff_eq_neg.2 (h₁.trans (congrArg Neg.neg
    (h₂.trans ((congrArg _ he).trans (mul_one (e.symm y * e.symm y))))))⟩

end LanglandsStatement
