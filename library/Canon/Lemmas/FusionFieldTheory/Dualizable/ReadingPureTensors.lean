/-
The associator of a reading at pure tensors of bimodule categories.
-/
import Canon.Lemmas.FusionFieldTheory.Dualizable.Reading
import Canon.Lemmas.TensorCat.InducedFunctorExistence
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# The associator of a reading at pure tensors

The associator between two triple composites is read from a bimodule functor. As it is natural in
the three factors, its value at a pure tensor `(f m ⊠ g n) ⊠ h x` is the image under three
bimodule functors of its value at `(m ⊠ n) ⊠ x`. So its values at all pure tensors are known
from one value, once every object is the image of one object.

## Main results

* `FusionFieldTheory.Dualizable.TCReading.exists_assocFunctor`: the functors of the associator.
* `FusionFieldTheory.Dualizable.TCReading.nonempty_assoc_pure_iso`,
  `FusionFieldTheory.Dualizable.TCReading.nonempty_assocInv_pure_iso`: the images of one value.
-/

namespace FusionFieldTheory.Dualizable

open CategoryTheory Bicategory TensorCat TensorCat.FinBimodCat Limits

universe w w₁ v₁ u₁

/-- The pure tensor `m ⊠ n` in a composite. -/
abbrev pureTensor {k : Type w} [Field k] {A C D : FinTensorCat.{w, w, w + 1} k}
    {M : FinBimodCat k A C} {N : FinBimodCat k C D} {P : FinBimodCat k A D} (c : Composite M N P)
    (m : M.carrier) (n : N.carrier) : P.carrier :=
  (c.functor.functor.obj m).obj n

/-- Isomorphic objects in the factors give isomorphic pure tensors. -/
def pureTensorIso {k : Type w} [Field k] {A C D : FinTensorCat.{w, w, w + 1} k}
    {M : FinBimodCat k A C} {N : FinBimodCat k C D} {P : FinBimodCat k A D} (c : Composite M N P)
    {m m' : M.carrier} {n n' : N.carrier} (e : m ≅ m') (e' : n ≅ n') :
    pureTensor c m n ≅ pureTensor c m' n' :=
  (c.functor.functor.mapIso e).app n ≪≫ (c.functor.functor.obj m').mapIso e'

/-- Every pair of bimodule functors induces one between composites. -/
theorem exists_isInduced {k : Type w} [Field k] {A C D : FinTensorCat.{w, w, w + 1} k}
    {M M' : FinBimodCat k A C} {N N' : FinBimodCat k C D} {P P' : FinBimodCat k A D}
    (c : Composite M N P) (c' : Composite M' N' P') (f : M ⟶ M') (g : N ⟶ N') :
    ∃ h, c.IsInduced c' f g h :=
  c.isRelativeDeligneProduct.exists_isInducedFunctor P'.isFiniteAbelian.abelian
    c.isBimoduleBalanced c'.isBimoduleBalanced P.leftAction_bilinear.1 P.rightAction_bilinear.1
    P'.leftAction_bilinear.1 P'.rightAction_bilinear.1 f g

namespace TCReading

variable {k : Type w} [Field k] {B : Type u₁} [Bicategory.{w₁, v₁} B] (R : TCReading k B)
  {A C D E : FinTensorCat.{w, w, w + 1} k} {M M' : FinBimodCat k A C} {N N' : FinBimodCat k C D}
  {K K' : FinBimodCat k D E} {P P' : FinBimodCat k A D} {Q Q' : FinBimodCat k C E}
  {X X' Y Y' : FinBimodCat k A E} {cP : Composite M N P} {cX : Composite P K X}
  {cQ : Composite N K Q} {cY : Composite M Q Y} {cP' : Composite M' N' P'}
  {cX' : Composite P' K' X'} {cQ' : Composite N' K' Q'} {cY' : Composite M' Q' Y'}

variable (cP cX cQ cY) in
/-- The associator between triple composites is read from a bimodule functor with an inverse up to
isomorphism, read to its inverse. -/
theorem exists_assocFunctor :
    ∃ (θ : X ⟶ Y) (θi : Y ⟶ X), R.two θ = (R.assocIso cP cX cQ cY).hom ∧
      R.two θi = (R.assocIso cP cX cQ cY).inv ∧
      Nonempty (θ ≫ θi ≅ 𝟙 X) ∧ Nonempty (θi ≫ θ ≅ 𝟙 Y) := by
  obtain ⟨θ, hθ⟩ := R.exists_two (R.assocIso cP cX cQ cY).hom
  obtain ⟨θi, hi⟩ := R.exists_two (R.assocIso cP cX cQ cY).inv
  refine ⟨θ, θi, hθ, hi, R.two_eq_iff.1 ?_, R.two_eq_iff.1 ?_⟩ <;>
    simp [R.two_comp, R.two_id, hθ, hi]

variable (f : M ⟶ M') (g : N ⟶ N') (h : K ⟶ K') {m : M.carrier} {n : N.carrier} {x : K.carrier}
  {J : Type} [Finite J] {s : J → M.carrier} {t : J → N.carrier} {u : J → K.carrier}

/-- The value of the associator at the image of a pure tensor is the image of its value. -/
theorem nonempty_assoc_pure_iso [HasFiniteBiproducts Y.carrier] [HasFiniteBiproducts Y'.carrier]
    {θ : X ⟶ Y} {θ' : X' ⟶ Y'} (hθ : R.two θ = (R.assocIso cP cX cQ cY).hom)
    (hθ' : R.two θ' = (R.assocIso cP' cX' cQ' cY').hom)
    (e : θ.toFunctor.obj (pureTensor cX (pureTensor cP m n) x) ≅
      ⨁ fun j => pureTensor cY (s j) (pureTensor cQ (t j) (u j))) :
    Nonempty (θ'.toFunctor.obj (pureTensor cX'
        (pureTensor cP' (f.toFunctor.obj m) (g.toFunctor.obj n)) (h.toFunctor.obj x)) ≅
      ⨁ fun j => pureTensor cY' (f.toFunctor.obj (s j))
        (pureTensor cQ' (g.toFunctor.obj (t j)) (h.toFunctor.obj (u j)))) := by
  obtain ⟨hP, eP⟩ := exists_isInduced cP cP' f g
  obtain ⟨hQ, eQ⟩ := exists_isInduced cQ cQ' g h
  obtain ⟨hX, eX⟩ := exists_isInduced cX cX' hP h
  obtain ⟨hY, eY⟩ := exists_isInduced cY cY' f hQ
  obtain ⟨ψ⟩ : Nonempty (hX ≫ θ' ≅ θ ≫ hY) := R.two_eq_iff.1 (by
    rw [R.two_comp, R.two_comp, hθ, hθ', R.two_assocIso_naturality eP eX eQ eY])
  obtain ⟨iP, -⟩ := eP
  obtain ⟨iQ, -⟩ := eQ
  obtain ⟨iX, -⟩ := eX
  obtain ⟨iY, -⟩ := eY
  have : hY.toFunctor.Additive := hY.isRightExactLinear.1
  have : PreservesBiproduct (fun j => pureTensor cY (s j) (pureTensor cQ (t j) (u j)))
      hY.toFunctor := inferInstance
  let a : hX.toFunctor.obj (pureTensor cX (pureTensor cP m n) x) ≅ pureTensor cX'
      (pureTensor cP' (f.toFunctor.obj m) (g.toFunctor.obj n)) (h.toFunctor.obj x) :=
    iX _ _ ≪≫ pureTensorIso cX' (iP m n) (Iso.refl _)
  let b : θ'.toFunctor.obj (hX.toFunctor.obj (pureTensor cX (pureTensor cP m n) x)) ≅
      hY.toFunctor.obj (θ.toFunctor.obj (pureTensor cX (pureTensor cP m n) x)) :=
    { hom := ψ.hom.1.app _
      inv := ψ.inv.1.app _
      hom_inv_id := congrArg (fun η => η.1.app (pureTensor cX (pureTensor cP m n) x))
        ψ.hom_inv_id
      inv_hom_id := congrArg (fun η => η.1.app (pureTensor cX (pureTensor cP m n) x))
        ψ.inv_hom_id }
  exact ⟨θ'.toFunctor.mapIso a.symm ≪≫ b ≪≫ hY.toFunctor.mapIso e ≪≫
    hY.toFunctor.mapBiproduct _ ≪≫ biproduct.mapIso fun j =>
      iY _ _ ≪≫ pureTensorIso cY' (Iso.refl _) (iQ _ _)⟩

/-- The value of the inverse of the associator at the image of a pure tensor is the image of its
value. -/
theorem nonempty_assocInv_pure_iso [HasFiniteBiproducts X.carrier]
    [HasFiniteBiproducts X'.carrier] {θi : Y ⟶ X} {θi' : Y' ⟶ X'}
    (hθ : R.two θi = (R.assocIso cP cX cQ cY).inv)
    (hθ' : R.two θi' = (R.assocIso cP' cX' cQ' cY').inv)
    (e : θi.toFunctor.obj (pureTensor cY m (pureTensor cQ n x)) ≅
      ⨁ fun j => pureTensor cX (pureTensor cP (s j) (t j)) (u j)) :
    Nonempty (θi'.toFunctor.obj (pureTensor cY' (f.toFunctor.obj m)
        (pureTensor cQ' (g.toFunctor.obj n) (h.toFunctor.obj x))) ≅
      ⨁ fun j => pureTensor cX' (pureTensor cP' (f.toFunctor.obj (s j)) (g.toFunctor.obj (t j)))
        (h.toFunctor.obj (u j))) := by
  obtain ⟨hP, eP⟩ := exists_isInduced cP cP' f g
  obtain ⟨hQ, eQ⟩ := exists_isInduced cQ cQ' g h
  obtain ⟨hX, eX⟩ := exists_isInduced cX cX' hP h
  obtain ⟨hY, eY⟩ := exists_isInduced cY cY' f hQ
  obtain ⟨ψ⟩ : Nonempty (hY ≫ θi' ≅ θi ≫ hX) := R.two_eq_iff.1 (by
    rw [R.two_comp, R.two_comp, hθ, hθ', Iso.eq_inv_comp, ← Category.assoc,
      ← R.two_assocIso_naturality eP eX eQ eY, Category.assoc, Iso.hom_inv_id, Category.comp_id])
  obtain ⟨iP, -⟩ := eP
  obtain ⟨iQ, -⟩ := eQ
  obtain ⟨iX, -⟩ := eX
  obtain ⟨iY, -⟩ := eY
  have : hX.toFunctor.Additive := hX.isRightExactLinear.1
  have : PreservesBiproduct (fun j => pureTensor cX (pureTensor cP (s j) (t j)) (u j))
      hX.toFunctor := inferInstance
  let a : hY.toFunctor.obj (pureTensor cY m (pureTensor cQ n x)) ≅ pureTensor cY'
      (f.toFunctor.obj m) (pureTensor cQ' (g.toFunctor.obj n) (h.toFunctor.obj x)) :=
    iY _ _ ≪≫ pureTensorIso cY' (Iso.refl _) (iQ n x)
  let b : θi'.toFunctor.obj (hY.toFunctor.obj (pureTensor cY m (pureTensor cQ n x))) ≅
      hX.toFunctor.obj (θi.toFunctor.obj (pureTensor cY m (pureTensor cQ n x))) :=
    { hom := ψ.hom.1.app _
      inv := ψ.inv.1.app _
      hom_inv_id := congrArg (fun η => η.1.app (pureTensor cY m (pureTensor cQ n x)))
        ψ.hom_inv_id
      inv_hom_id := congrArg (fun η => η.1.app (pureTensor cY m (pureTensor cQ n x)))
        ψ.inv_hom_id }
  exact ⟨θi'.toFunctor.mapIso a.symm ≪≫ b ≪≫ hX.toFunctor.mapIso e ≪≫
    hX.toFunctor.mapBiproduct _ ≪≫ biproduct.mapIso fun j =>
      iX _ _ ≪≫ pureTensorIso cX' (iP _ _) (Iso.refl _)⟩

end TCReading

end FusionFieldTheory.Dualizable
