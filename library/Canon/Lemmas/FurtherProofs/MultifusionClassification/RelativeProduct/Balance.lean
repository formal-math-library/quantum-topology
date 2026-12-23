import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.FirstCentral
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Leg

/-!
# The two central functors to a relative tensor product

The central functors of the two factors of a relative tensor product are isomorphic.

## Main definitions

* `firstProduct X D`, `secondProduct X D`: the product with the central functor of each factor.
* `balanceIso X D`, `balanceHom X D`: the isomorphism.

## Main results

* `isIso_balance`: the exchange of the two values of an object is invertible.
-/

universe w u v

open CategoryTheory Bicategory HigherFusion TensorCat

namespace FurtherProofs.RelativeProduct

open Cells LinearTwoCat
open MonoidalCategory (tensorObj tensorUnit)

variable {k : Type w} [Field k] [IsAlgClosed k] {ι : Type} {E : Type v} [Category.{u} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E] [IsMultifusion k E]
  (X D : CentralCat.{w, u} k ι E) {i j : ι}

/-- The relative tensor product with the central functor from the first factor. -/
noncomputable abbrev firstProduct : CentralCat.{w, u} k ι E :=
  ⟨relativeProduct X D, firstCentral D X.central⟩

/-- The relative tensor product with the central functor from the second factor. -/
noncomputable abbrev secondProduct : CentralCat.{w, u} k ι E :=
  ⟨relativeProduct X D, productCentral X D.central⟩

theorem balance_natural (i : ι) {e e' : E} (s : e ⟶ e') :
    cell (((firstProduct X D).central.fn i).map s) * cell (balance X D i e') =
      cell (balance X D i e) * cell (((secondProduct X D).central.fn i).map s) := by
  refine (((word_balance X D i e).comp (word_productMap X D.central i s)).eq_of_moves
    ((word_firstMap D X.central i s).comp_tensor (word_balance X D i e')) s ?_ ?_).symm
  · rw [map_one, one_mul, one_mul, mul_one]
    exact (left_id_cell _).trans (actMap_unit X i s)
  · rw [map_one, one_mul, one_mul, mul_one]
    exact (right_id_cell _).trans (actMap_unit D i s)

theorem balance_unit (i : ι) :
    cell (unitIso (firstProduct X D).central i).hom * cell (balance X D i (tensorUnit E)) =
      cell (unitIso (secondProduct X D).central i).hom := by
  refine ((word_firstUnit D X.central i).comp_tensor (word_balance X D i (tensorUnit E))).eq
    (word_productUnit X D.central i).isTensorWord ?_ ?_
  · rw [mul_one, one_mul]
    exact ((left_id_cell _).trans (cell_actUnit_unit X i)).symm
  · rw [map_one, one_mul, ← cell_actUnit_unit]
    exact ((congrArg (· * _) (right_id_cell _)).trans (cell_inv_hom _)).symm

theorem balance_mul (i : ι) (e e' : E) :
    cell (mulIso (firstProduct X D).central i e e').hom * cell (balance X D i (tensorObj e e')) =
      right (((firstProduct X D).central.fn i).obj e') (cell (balance X D i e)) *
        left (((secondProduct X D).central.fn i).obj e) (cell (balance X D i e')) *
        cell (mulIso (secondProduct X D).central i e e').hom := by
  refine Eq.trans ?_ (congrArg (· * _) (exchange (balance X D i e) (balance X D i e')))
  refine ((word_firstMul D X.central i e e').comp_tensor
    (word_balance X D i (tensorObj e e'))).eq (((word_left_balance X D i e e').comp_tensor
      (word_right_balance X D i e e')).comp (word_productMul X D.central i e e')) ?_ ?_
  · simp only [map_one, one_mul, mul_one]
    refine (cell_actTensor_unit X i e e').symm.trans ((left_id_cell _).symm.trans ?_)
    exact congrArg (fun f => left f _) (Bicategory.Strict.id_comp (𝟙 (X.toGrayCat.unit i))).symm
  · simp only [map_one, mul_one]
    refine (cell_inv_hom (actTensor D (D.toGrayCat.unit i) e e')).symm.trans
      (congrArg₂ (· * ·) ((right_id_cell _).symm.trans ?_) (cell_actTensor_unit D i e e'))
    exact congrArg (fun f => right f _) (Bicategory.Strict.id_comp (𝟙 (D.toGrayCat.unit i))).symm

theorem balance_half (e : E) (P : (relativeProduct X D).hom i j) :
    cell ((firstProduct X D).central.halfBraiding e P).hom *
        Cells.tensorLeft (relativeProduct X D) P (cell (balance X D j e)) =
      Cells.tensorRight (relativeProduct X D) P (cell (balance X D i e)) *
        cell ((secondProduct X D).central.halfBraiding e P).hom := by
  refine ((word_firstHalf D X.central e P).comp_tensor
    (((word_balance X D j e).tensorLeft P).castEnd ((relativeProduct X D).tensor_unit P))).eq
      (((word_balance X D i e).actRight P).comp (word_productHalf X D.central e P)) ?_ ?_
  · simp only [map_one, one_mul, mul_one]
    refine Eq.trans (congrArg (_ * ·) (Eq.trans ?_ (cell_passLeft_unit X e (Pair.fst P))))
      (half_mul_halfInv X e (Pair.fst P))
    exact (congrArg (fun f => left f _) ((X.toGrayCat.left (Pair.fst P)).map_id _)).trans
      (left_id_cell _)
  · simp only [map_one, one_mul, mul_one]
    refine Eq.trans ?_ (cell_passLeft_unit_inv D e (Pair.snd P))
    exact (congrArg (fun f => right f _) ((D.toGrayCat.left _).map_id _)).trans (right_id_cell _)

/-- The exchange of the two values of an object is invertible. -/
instance isIso_balance (i : ι) (e : E) : IsIso (balance X D i e) :=
  isIso_of_mul (k := k) (X := firstProduct X D) (Y := secondProduct X D)
    (𝟙 (relativeProduct X D)) (τ := fun e => balance X D i e)
    (fun s => (congrArg (· * _) (mapFun_id _)).trans (balance_natural X D i s))
    ((congrArg (· * _) (mapFun_id _)).trans (balance_unit X D i))
    (fun e e' => (congrArg (· * _) (mapFun_id _)).trans (balance_mul X D i e e')) e

/-- The isomorphism of the two values of an object of `E`. -/
noncomputable def balanceIso (i : ι) (e : E) :
    ((firstProduct X D).central.fn i).obj e ≅ ((secondProduct X D).central.fn i).obj e :=
  have := isIso_balance X D i e
  @asIso _ _ _ _ (balance X D i e) this

/-- The isomorphism of the two central functors. -/
noncomputable def balanceHom : firstProduct X D ⟶ secondProduct X D :=
  centralHom (𝟙 (relativeProduct X D)) (balanceIso X D)
    (fun i _ _ s => (congrArg (· * _) (mapFun_id _)).trans (balance_natural X D i s))
    (fun i => (congrArg (· * _) (mapFun_id _)).trans (balance_unit X D i))
    (fun i e e' => (congrArg (· * _) (mapFun_id _)).trans (balance_mul X D i e e'))
    (fun e _ _ P => (congrArg (· * _) (mapFun_id _)).trans (balance_half X D e P))

end FurtherProofs.RelativeProduct
