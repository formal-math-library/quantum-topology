/-
The homomorphisms between realised weight modules respect the tensor product.
-/
import Canon.Lemmas.QuantumSl2.TiltingRealization

/-!
# Realisations and the monoidal structure

Let `M`, `N` be representations of Lusztig's form of quantum `sl₂` that realise the weight modules
`X`, `Y` with divided powers.  A morphism `X ⟶ Y` gives a homomorphism `M ⟶ N`
(`QuantumSl2.LusztigModule.IsRealization.hom`).  This passage keeps tensor products with an object
and the associativity and unit isomorphisms.

* `FurtherTheorems.VerlindeTilting.isoOfIso`: isomorphic weight modules have isomorphic realisations.
* `FurtherTheorems.VerlindeTilting.hom_whiskerRight`, `FurtherTheorems.VerlindeTilting.hom_whiskerLeft`:
  tensor products with an object.
* `FurtherTheorems.VerlindeTilting.hom_associator`, `FurtherTheorems.VerlindeTilting.hom_leftUnitor`,
  `FurtherTheorems.VerlindeTilting.hom_rightUnitor`: the associativity and unit isomorphisms.
-/

namespace FurtherTheorems.VerlindeTilting

open QuantumSl2 LusztigModule CategoryTheory MonoidalCategory

open scoped Kronecker

universe u

variable {k : Type u} [Field k] {q : kˣ} {X Y Z : LusztigModule q}
  {M N P : Hopf.FDRep k (LusztigForm q)} {b : Module.Basis X.obj.ι k M.V}
  {c : Module.Basis Y.obj.ι k N.V} {d : Module.Basis Z.obj.ι k P.V}

/-- An isomorphism of weight modules with divided powers gives an isomorphism of the representations
that realise them. -/
noncomputable def isoOfIso (hX : IsRealization X M b) (hY : IsRealization Y N c) (e : X ≅ Y) :
    M ≅ N where
  hom := hX.hom hY e.hom
  inv := hY.hom hX e.inv
  hom_inv_id := by rw [← IsRealization.hom_comp, e.hom_inv_id, hX.hom_id]
  inv_hom_id := by rw [← IsRealization.hom_comp, e.inv_hom_id, hY.hom_id]

/-- The linear map of the matrix of a reindexing sends basis vectors to basis vectors. -/
theorem toLin_submatrix_one_apply {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (b : Module.Basis ι k V) (c : Module.Basis κ k W) (e : ι ≃ κ) (i : ι) :
    Matrix.toLin b c ((1 : Matrix κ κ k).submatrix id e) (b i) = c (e i) := by
  rw [Matrix.toLin_self, Finset.sum_eq_single (e i) (fun j _ hj => by
    rw [Matrix.submatrix_apply, id, Matrix.one_apply_ne hj, zero_smul])
    fun h => absurd (Finset.mem_univ _) h, Matrix.submatrix_apply, id, Matrix.one_apply_eq,
    one_smul]

variable [Algebra ℚ k]

/-- The homomorphism of `f ▷ Z`. -/
theorem hom_whiskerRight (hX : IsRealization X M b) (hY : IsRealization Y N c)
    (hZ : IsRealization Z P d) (f : X ⟶ Y) :
    (hX.tensor hZ).hom (hY.tensor hZ) (f ▷ Z) = hX.hom hY f ▷ P :=
  Hopf.FDRep.hom_ext <| (Matrix.toLin_kronecker b d c d f.1.1 1).trans
    (congrArg (TensorProduct.map (Matrix.toLin b c f.1.1)) (Matrix.toLin_one d))

/-- The homomorphism of `Z ◁ f`. -/
theorem hom_whiskerLeft (hX : IsRealization X M b) (hY : IsRealization Y N c)
    (hZ : IsRealization Z P d) (f : X ⟶ Y) :
    (hZ.tensor hX).hom (hZ.tensor hY) (Z ◁ f) = P ◁ hX.hom hY f :=
  Hopf.FDRep.hom_ext <| (Matrix.toLin_kronecker d b d c 1 f.1.1).trans
    (congrArg (TensorProduct.map · (Matrix.toLin b c f.1.1)) (Matrix.toLin_one d))

/-- The associativity isomorphism gives the associativity isomorphism. -/
theorem hom_associator (hX : IsRealization X M b) (hY : IsRealization Y N c)
    (hZ : IsRealization Z P d) :
    ((hX.tensor hY).tensor hZ).hom (hX.tensor (hY.tensor hZ)) (α_ X Y Z).hom = (α_ M N P).hom :=
  Hopf.FDRep.hom_ext <| (congrArg (Matrix.toLin _ _)
    (TensorProduct.toMatrix_assoc b c d).symm).trans (Matrix.toLin_toMatrix _ _ _)

/-- The left unit isomorphism gives the left unit isomorphism. -/
theorem hom_leftUnitor (hX : IsRealization X M b) :
    (IsRealization.unit.tensor hX).hom hX (λ_ X).hom = (λ_ M).hom := by
  refine Hopf.FDRep.hom_ext (((Module.Basis.singleton Unit k).tensorProduct b).ext fun i => ?_)
  refine (toLin_submatrix_one_apply ((Module.Basis.singleton Unit k).tensorProduct b) b
    (Equiv.punitProd X.obj.ι) i).trans ?_
  rw [Module.Basis.tensorProduct_apply', Module.Basis.singleton_apply]
  exact (one_smul k (b i.2)).symm

/-- The right unit isomorphism gives the right unit isomorphism. -/
theorem hom_rightUnitor (hX : IsRealization X M b) :
    (hX.tensor IsRealization.unit).hom hX (ρ_ X).hom = (ρ_ M).hom := by
  refine Hopf.FDRep.hom_ext ((b.tensorProduct (Module.Basis.singleton Unit k)).ext fun i => ?_)
  refine (toLin_submatrix_one_apply (b.tensorProduct (Module.Basis.singleton Unit k)) b
    (Equiv.prodPUnit X.obj.ι) i).trans ?_
  rw [Module.Basis.tensorProduct_apply', Module.Basis.singleton_apply]
  exact (one_smul k (b i.1)).symm

end FurtherTheorems.VerlindeTilting
