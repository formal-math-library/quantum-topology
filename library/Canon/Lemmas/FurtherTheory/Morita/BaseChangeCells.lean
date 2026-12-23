/-
The structure cells of extension of scalars between symmetric monoidal Morita bicategories.
-/
import Canon.Lemmas.FurtherTheory.Morita.BaseChangeTensor
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomomorphism.Basic

/-!
# The structure cells of extension of scalars

Let `K` be a commutative algebra over a commutative ring `k`. The comparisons
`(K ⊗ A) ⊗_K (K ⊗ B) ≃ K ⊗ (A ⊗ B)` and `K ≃ K ⊗ k` are compatible with the associativity, unit and
symmetry isomorphisms of algebras; this gives the invertible modifications of a symmetric monoidal
homomorphism.
-/

universe u

open CategoryTheory Bicategory MulOpposite
open scoped TensorProduct Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace FurtherTheory.MoritaBaseChange

open Morita Morita.Alg2 Morita.Bimodule
open Based (base)

set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 400000

/-! ### Extension of scalars of isomorphisms of algebras -/

/-- The extension of an algebra `A`, with `B` acting from the right through an isomorphism `e`, is
`K ⊗ A` with `K ⊗ B` acting through `K ⊗ e`. -/
theorem regular_restrict_isHom {k : Type u} [CommRing k] (K : Type*) [CommRing K] [Algebra k K]
    {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B] (e : A ≃ₐ[k] B) :
    IsHom (bimodule K ((regular k A).restrict (AlgHom.id k A) (AlgHom.op e.symm.toAlgHom)))
      ((regular K (K ⊗[k] A)).restrict (AlgHom.id K (K ⊗[k] A))
        (AlgHom.op (Algebra.TensorProduct.congr AlgEquiv.refl e :
          K ⊗[k] A ≃ₐ[K] K ⊗[k] B).symm.toAlgHom))
      LinearMap.id :=
  isHom_of_one_tmul K
    (fun a p => LinearMap.congr_fun
      (f := (bimodule K (regular k A)).lsmul ((1 : K) ⊗ₜ[k] a))
      (g := LinearMap.mulLeft K ((1 : K) ⊗ₜ[k] a))
      (ext_one_tmul K fun x => (Algebra.TensorProduct.tmul_mul_tmul (1 : K) 1 a x).symm) p)
    fun b p => LinearMap.congr_fun
      (f := (bimodule K (regular k A)).rsmul (op ((1 : K) ⊗ₜ[k] e.symm b)))
      (g := LinearMap.mulRight K ((1 : K) ⊗ₜ[k] e.symm b))
      (ext_one_tmul K fun x => (Algebra.TensorProduct.tmul_mul_tmul (1 : K) 1 x (e.symm b)).symm) p

variable {k : Type u} [CommRing k] (K : Type u) [CommRing K] [Algebra k K]
  {A B C D : Alg2.{u} k}

/-- The isomorphism `K ⊗ e` of algebras. -/
def extend (e : A.carrier ≃ₐ[k] B.carrier) :
    ((functor k K).obj A).carrier ≃ₐ[K] ((functor k K).obj B).carrier :=
  Algebra.TensorProduct.congr AlgEquiv.refl e

/-- A marking of a bimodule gives one of its extension. -/
def marking {M : A ⟶ B} {e : A.carrier ≃ₐ[k] B.carrier} (φ : Marking M e) :
    Marking ((functor k K).map M) (extend K e) :=
  (functor k K).map₂Iso φ ≪≫
    BimoduleCat.isoMk (LinearEquiv.refl K (K ⊗[k] A.carrier)) (regular_restrict_isHom K e)

/-! ### Marked elements -/

instance basedFunctorMap (M : A ⟶ B) [Based M] : Based ((functor k K).map M) :=
  basedMap K M

instance cyclicFunctorMap (M : A ⟶ B) [Based M] [Cyclic M] : Cyclic ((functor k K).map M) :=
  cyclicMap K M

instance preservesFunctorMap₂ {M N : A ⟶ B} [Based M] [Based N] (f : M ⟶ N) [Preserves f] :
    Preserves ((functor k K).map₂ f) :=
  preservesMap₂ K f

instance preservesFunctorMap₂Iso {M N : A ⟶ B} [Based M] [Based N] (e : M ≅ N)
    [Preserves e.hom] : Preserves ((functor k K).map₂Iso e).hom :=
  preservesMap₂ K e.hom

instance preservesFunctorMapId (A : Alg2.{u} k) : Preserves ((functor k K).mapId A).hom :=
  preservesMapId K A

instance preservesFunctorMapComp (M : A ⟶ B) (N : B ⟶ C) [Based M] [Based N] :
    Preserves ((functor k K).mapComp M N).hom :=
  preservesMapComp K M N

instance preservesFunctorMapComp₃ (M : A ⟶ B) (N : B ⟶ C) (P : C ⟶ D) [Based M] [Based N]
    [Based P] : Preserves ((functor k K).mapComp₃ M N P).hom := by
  unfold Pseudofunctor.mapComp₃
  infer_instance

instance preservesFunctorMapSquare {M : A ⟶ B} {N : B ⟶ D} {P : A ⟶ C} {Q : C ⟶ D} [Based M]
    [Based N] [Based P] [Based Q] (n : M ≫ N ≅ P ≫ Q) [Preserves n.hom] :
    Preserves ((functor k K).mapSquare n).hom := by
  unfold Pseudofunctor.mapSquare
  infer_instance

instance preservesMarking {M : A ⟶ B} [Based M] {e : A.carrier ≃ₐ[k] B.carrier} (φ : Marking M e)
    [Preserves φ.hom] : Preserves (marking K φ).hom := by
  have : Preserves (f := (functor k K).map (companion e)) (g := companion (extend K e))
    (BimoduleCat.isoMk (LinearEquiv.refl K (K ⊗[k] A.carrier)) (regular_restrict_isHom K e)).hom :=
    ⟨rfl⟩
  unfold marking
  infer_instance

/-! ### The comparison, its components typed by the tensor product of objects -/

/-- The component `(K ⊗ A) ⊗_K (K ⊗ B) ⟶ K ⊗ (A ⊗ B)` of the comparison. -/
abbrev chiApp (A B : Alg2.{u} k) :
    (tensorAssociator K).tensorObj ((functor k K).obj A) ((functor k K).obj B) ⟶
      (functor k K).obj ((tensorAssociator k).tensorObj A B) :=
  companion (chiEquiv K A B)

/-- The naturality square of the comparison. -/
def chiNat (f : A ⟶ C) (g : B ⟶ D) :
    (tensorAssociator K).tensorHom ((functor k K).map f) ((functor k K).map g) ≫ chiApp K C D ≅
      chiApp K A B ≫ (functor k K).map ((tensorAssociator k).tensorHom f g) :=
  squareIso ((isTransport k K).1 (f ×ₘ g))

instance preservesChiNat (f : A ⟶ C) (g : B ⟶ D) [Based f] [Based g] :
    Preserves (chiNat K f g).hom :=
  Preserves.squareIso
    (l := (tensorAssociator K).tensorHom ((functor k K).map f) ((functor k K).map g))
    (m := (functor k K).map ((tensorAssociator k).tensorHom f g))
    ((isTransport k K).1 (f ×ₘ g))
    (congrArg (fun r : K => r ⊗ₜ[k] ((base : f.carrier) ⊗ₜ[k] (base : g.carrier)))
      (mul_one (1 : K)))

/-- The isomorphism `K ≃ K ⊗ k` of algebras. -/
def unitEquiv (k K : Type u) [CommRing k] [CommRing K] [Algebra k K] :
    (tensorUnit K).unit.carrier ≃ₐ[K] ((functor k K).obj (tensorUnit k).unit).carrier :=
  (Algebra.TensorProduct.rid k K K).symm

/-- The component `K ⟶ K ⊗ k` of the unit comparison. -/
abbrev unitApp (k K : Type u) [CommRing k] [CommRing K] [Algebra k K] :
    (tensorUnit K).unit ⟶ (functor k K).obj (tensorUnit k).unit :=
  companion (unitEquiv k K)

/-- The comparison is marked by its isomorphism of algebras. -/
def chiMarking (A B : Alg2.{u} k) : Marking (chiApp K A B) (chiEquiv K A B) :=
  Marking.refl (f := chiApp K A B) (chiEquiv K A B)

instance preservesChiMarking (A B : Alg2.{u} k) : Preserves (chiMarking K A B).hom :=
  ⟨rfl⟩

/-- The unit comparison is marked by its isomorphism of algebras. -/
def unitMarking (k K : Type u) [CommRing k] [CommRing K] [Algebra k K] :
    Marking (unitApp k K) (unitEquiv k K) :=
  Marking.refl (f := unitApp k K) (unitEquiv k K)

instance preservesUnitMarking : Preserves (unitMarking k K).hom :=
  ⟨rfl⟩

/-! ### The equations between isomorphisms of algebras -/

/-- The comparison is compatible with associativity. -/
theorem omega_equiv (A B C : Alg2.{u} k) :
    ((Alg2.tensorEquiv (chiEquiv K A B) (AlgEquiv.refl (A₁ := ((functor k K).obj C).carrier))).trans
      ((chiEquiv K ((tensorAssociator k).tensorObj A B) C).trans
        (extend K (assocEquiv A B C)))).toLinearMap =
    ((assocEquiv ((functor k K).obj A) ((functor k K).obj B) ((functor k K).obj C)).trans
      ((Alg2.tensorEquiv (AlgEquiv.refl (A₁ := ((functor k K).obj A).carrier))
        (chiEquiv K B C)).trans
          (chiEquiv K A ((tensorAssociator k).tensorObj B C)))).toLinearMap :=
  TensorProduct.ext <| ext_one_tmul₂ K fun a b => ext_one_tmul K fun c =>
    congrArg (fun r : K => r ⊗ₜ[k] (a ⊗ₜ[k] (b ⊗ₜ[k] c))) (mul_assoc (1 : K) 1 1).symm

/-- The comparison is compatible with the left unit. -/
theorem gamma_equiv (A : Alg2.{u} k) :
    (leftEquiv ((functor k K).obj A)).toLinearMap =
    ((Alg2.tensorEquiv (unitEquiv k K) (AlgEquiv.refl (A₁ := ((functor k K).obj A).carrier))).trans
      ((chiEquiv K (tensorUnit k).unit A).trans (extend K (leftEquiv A)))).toLinearMap :=
  TensorProduct.ext <| LinearMap.ext_ring <| ext_one_tmul K fun a =>
    congrArg (fun b : A.carrier => (1 * 1 : K) ⊗ₜ[k] b) (one_smul k a).symm

/-- The comparison is compatible with the right unit. -/
theorem delta_equiv (A : Alg2.{u} k) :
    ((Alg2.tensorEquiv (AlgEquiv.refl (A₁ := ((functor k K).obj A).carrier)) (unitEquiv k K)).trans
      ((chiEquiv K A (tensorUnit k).unit).trans (extend K (rightEquiv A)))).toLinearMap =
    (rightEquiv ((functor k K).obj A)).toLinearMap :=
  TensorProduct.ext <| ext_one_tmul K fun a => LinearMap.ext_ring <|
    congrArg (fun b : A.carrier => (1 * 1 : K) ⊗ₜ[k] b) (one_smul k a)

/-- The comparison is compatible with the exchange of factors. -/
theorem braid_equiv (A B : Alg2.{u} k) :
    ((braidEquiv ((functor k K).obj A) ((functor k K).obj B)).trans (chiEquiv K B A)).toLinearMap =
    ((chiEquiv K A B).trans (extend K (braidEquiv A B))).toLinearMap :=
  ext_one_tmul₂ K fun a b => by rfl

/-! ### The cells -/

/-- The associativity cell. -/
def omegaCell (A B C : Alg2.{u} k) :
    (tensorAssociator K).tensorHom (chiApp K A B) (𝟙 ((functor k K).obj C)) ≫
        chiApp K ((tensorAssociator k).tensorObj A B) C ≫
          (functor k K).map ((tensorAssociator k).assocApp A B C) ≅
      (tensorAssociator K).assocApp ((functor k K).obj A) ((functor k K).obj B)
          ((functor k K).obj C) ≫
        (tensorAssociator K).tensorHom (𝟙 ((functor k K).obj A)) (chiApp K B C) ≫
          chiApp K A ((tensorAssociator k).tensorObj B C) :=
  Marking.cell
    (Marking.comp (Marking.tensor (chiMarking K A B) (Marking.id ((functor k K).obj C)))
      (Marking.comp (chiMarking K ((tensorAssociator k).tensorObj A B) C)
        (marking K (Marking.refl (f := (tensorAssociator k).assocApp A B C) (assocEquiv A B C)))))
    (Marking.comp
      (Marking.refl (f := (tensorAssociator K).assocApp ((functor k K).obj A) ((functor k K).obj B)
        ((functor k K).obj C)) (assocEquiv _ _ _))
      (Marking.comp (Marking.tensor (Marking.id ((functor k K).obj A)) (chiMarking K B C))
        (chiMarking K A ((tensorAssociator k).tensorObj B C))))
    (omega_equiv K A B C)

/-- The left unit cell. -/
def gammaCell (A : Alg2.{u} k) :
    (tensorUnit K).lApp ((functor k K).obj A) ≅
      (tensorAssociator K).tensorHom (unitApp k K) (𝟙 ((functor k K).obj A)) ≫
        chiApp K (tensorUnit k).unit A ≫ (functor k K).map ((tensorUnit k).lApp A) :=
  Marking.cell
    (Marking.refl (f := (tensorUnit K).lApp ((functor k K).obj A)) (leftEquiv _))
    (Marking.comp (Marking.tensor (unitMarking k K) (Marking.id ((functor k K).obj A)))
      (Marking.comp (chiMarking K (tensorUnit k).unit A)
        (marking K (Marking.refl (f := (tensorUnit k).lApp A) (leftEquiv A)))))
    (gamma_equiv K A)

/-- The right unit cell. -/
def deltaCell (A : Alg2.{u} k) :
    (tensorAssociator K).tensorHom (𝟙 ((functor k K).obj A)) (unitApp k K) ≫
        chiApp K A (tensorUnit k).unit ≫ (functor k K).map ((tensorUnit k).rApp A) ≅
      (tensorUnit K).rApp ((functor k K).obj A) :=
  Marking.cell
    (Marking.comp (Marking.tensor (Marking.id ((functor k K).obj A)) (unitMarking k K))
      (Marking.comp (chiMarking K A (tensorUnit k).unit)
        (marking K (Marking.refl (f := (tensorUnit k).rApp A) (rightEquiv A)))))
    (Marking.refl (f := (tensorUnit K).rApp ((functor k K).obj A)) (rightEquiv _))
    (delta_equiv K A)

/-- The braiding cell. -/
def braidCell (A B : Alg2.{u} k) :
    (braiding K).bApp ((functor k K).obj A) ((functor k K).obj B) ≫ chiApp K B A ≅
      chiApp K A B ≫ (functor k K).map ((braiding k).bApp A B) :=
  Marking.cell
    (Marking.comp
      (Marking.refl (f := (braiding K).bApp ((functor k K).obj A) ((functor k K).obj B))
        (braidEquiv _ _))
      (chiMarking K B A))
    (Marking.comp (chiMarking K A B)
      (marking K (Marking.refl (f := (braiding k).bApp A B) (braidEquiv A B))))
    (braid_equiv K A B)

instance preservesOmegaCell (A B C : Alg2.{u} k) : Preserves (omegaCell K A B C).hom := by
  unfold omegaCell
  infer_instance

instance preservesGammaCell (A : Alg2.{u} k) : Preserves (gammaCell K A).hom := by
  unfold gammaCell
  infer_instance

instance preservesDeltaCell (A : Alg2.{u} k) : Preserves (deltaCell K A).hom := by
  unfold deltaCell
  infer_instance

instance preservesBraidCell (A B : Alg2.{u} k) : Preserves (braidCell K A B).hom := by
  unfold braidCell
  infer_instance

end FurtherTheory.MoritaBaseChange
