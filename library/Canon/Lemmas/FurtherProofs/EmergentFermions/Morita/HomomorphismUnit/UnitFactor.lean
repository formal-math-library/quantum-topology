/-
Tensoring with an object equivalent to the unit.
-/
import Canon.Lemmas.Bicategory.MonoidalTransformationTransport
import Canon.Lemmas.Bicategory.TensorSquares
import Canon.Lemmas.FurtherTheory.FusionTwo.UnitInterchange
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.UnitExtension.Descent

/-!
# Tensoring with an object equivalent to the unit

If `P` is equivalent to the unit, `P ⊗ -` and `- ⊗ P` are equivalences on the categories of
1-cells. So squares commute if their tensors with an identity of `P` do, and cells between such
tensors come from cells.

* `CategoryTheory.TensorUnit.isEquivalence_tensorLeft`, `isEquivalence_tensorRight`
* `CategoryTheory.TensorUnit.squareComm_of_tensorLeft`, `squareComm_of_tensorRight`
* `CategoryTheory.TensorUnit.exists_tensorLeft_iso`, `exists_tensorRight_iso`
-/

universe w v u w₁ v₁ u₁

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

/-- Of two homomorphisms joined by natural squares over equivalences the second is an equivalence
on a category of 1-cells if the first is. -/
theorem isEquivalence_mapFunctor_of_squares {A : Type u} [Bicategory.{w, v} A] {B : Type u₁}
    [Bicategory.{w₁, v₁} B] {T₀ T : A ⥤ᵖ B} {a b : A} {p : T₀.obj a ⟶ T.obj a}
    {q : T₀.obj b ⟶ T.obj b} (hp : IsEquivalence p) (hq : IsEquivalence q)
    (n : ∀ f : a ⟶ b, T₀.map f ≫ q ≅ p ≫ T.map f)
    (hn : ∀ {f g : a ⟶ b} (η : f ⟶ g), LegsComm (n f) (n g) (T₀.map₂ η) (T.map₂ η))
    [(T₀.mapFunctor a b).IsEquivalence] : (T.mapFunctor a b).IsEquivalence := by
  obtain ⟨p', ⟨η⟩, ⟨ε⟩⟩ := hp
  obtain ⟨q', ⟨η'⟩, ⟨ε'⟩⟩ := hq
  have hp : (precomp (T.obj b) p).IsEquivalence :=
    ((Equivalence.mkOfAdjointifyCounit η ε).precompEquivalence _).isEquivalence_functor
  have hq : (postcomp (T₀.obj a) q).IsEquivalence :=
    ((Equivalence.mkOfAdjointifyCounit η' ε').postcompEquivalence _).isEquivalence_functor
  have i : T₀.mapFunctor a b ⋙ postcomp (T₀.obj a) q ≅ T.mapFunctor a b ⋙ precomp (T.obj b) p :=
    NatIso.ofComponents n hn
  have := Functor.isEquivalence_of_iso i
  exact Functor.isEquivalence_of_comp_right _ (precomp (T.obj b) p)

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M}

namespace TensorAssociator

variable (S) (P : M) {a b a' b' : M} {p : a ⟶ a'} {q : b ⟶ b'} {x : a ⟶ b} {x' : a' ⟶ b'}
  (n : p ≫ x' ≅ x ≫ q)

/-- The image of a square under the tensor product with an object on the left. -/
theorem mapSquare_tensorLeft :
    ((Bicategory.Prod.sectR P M).toPseudofunctor.comp S.tensor).mapSquare n =
      S.tensorNat (idNat (𝟙 P)) n := by
  have k : (Bicategory.Prod.sectR P M).toPseudofunctor.mapSquare n = Iso.prod (idNat (𝟙 P)) n := by
    refine Iso.ext (Prod.ext ?_ ?_)
    · change (ρ_ (𝟙 P)).hom ≫ 𝟙 _ ≫ (ρ_ (𝟙 P)).inv = (idNat (𝟙 P)).hom
      simp [idNat, unitors_inv_equal]
    · change 𝟙 _ ≫ n.hom ≫ 𝟙 _ = n.hom
      simp
  rw [Pseudofunctor.mapSquare_comp]
  exact congrArg S.tensor.mapSquare k

/-- The image of a square under the tensor product with an object on the right. -/
theorem mapSquare_tensorRight :
    ((Bicategory.Prod.sectL M P).toPseudofunctor.comp S.tensor).mapSquare n =
      S.tensorNat n (idNat (𝟙 P)) := by
  have k : (Bicategory.Prod.sectL M P).toPseudofunctor.mapSquare n = Iso.prod n (idNat (𝟙 P)) := by
    refine Iso.ext (Prod.ext ?_ ?_)
    · change 𝟙 _ ≫ n.hom ≫ 𝟙 _ = n.hom
      simp
    · change (λ_ (𝟙 P)).hom ≫ 𝟙 _ ≫ (λ_ (𝟙 P)).inv = (idNat (𝟙 P)).hom
      simp [idNat, unitors_equal]
  rw [Pseudofunctor.mapSquare_comp]
  exact congrArg S.tensor.mapSquare k

end TensorAssociator

namespace TensorUnit

variable (U : TensorUnit S) {P : M} {z : U.unit ⟶ P} (hz : IsEquivalence z) {a b : M}

include hz

section Local

variable (a b)

/-- Tensoring on the left with an object equivalent to the unit is an equivalence on every category
of 1-cells. -/
theorem _root_.CategoryTheory.TensorUnit.isEquivalence_tensorLeft :
    (((Bicategory.Prod.sectR P M).toPseudofunctor.comp S.tensor).mapFunctor a b).IsEquivalence := by
  have : ((Pseudofunctor.id M).mapFunctor a b).IsEquivalence :=
    inferInstanceAs (𝟭 (a ⟶ b)).IsEquivalence
  have := FurtherTheory.isEquivalence_mapFunctor_of_equivalence U.leftUnitor a b
  exact isEquivalence_mapFunctor_of_squares
    (T₀ := (Bicategory.Prod.sectR U.unit M).toPseudofunctor.comp S.tensor)
    (SymBicatGeneral.isEquivalence_tensorHom S hz (IsEquivalence.id a))
    (SymBicatGeneral.isEquivalence_tensorHom S hz (IsEquivalence.id b))
    (fun f => S.tensorNat (unitSquare z) (idNat f))
    fun η => S.tensorNat_legs (LegsComm.refl (unitSquare z)) (LegsComm.idNat η)

/-- Tensoring on the right with an object equivalent to the unit is an equivalence on every
category of 1-cells. -/
theorem _root_.CategoryTheory.TensorUnit.isEquivalence_tensorRight :
    (((Bicategory.Prod.sectL M P).toPseudofunctor.comp S.tensor).mapFunctor a b).IsEquivalence := by
  have : ((Pseudofunctor.id M).mapFunctor a b).IsEquivalence :=
    inferInstanceAs (𝟭 (a ⟶ b)).IsEquivalence
  have := FurtherTheory.isEquivalence_mapFunctor_of_equivalence U.rightUnitor a b
  exact isEquivalence_mapFunctor_of_squares
    (T₀ := (Bicategory.Prod.sectL M U.unit).toPseudofunctor.comp S.tensor)
    (SymBicatGeneral.isEquivalence_tensorHom S (IsEquivalence.id a) hz)
    (SymBicatGeneral.isEquivalence_tensorHom S (IsEquivalence.id b) hz)
    (fun f => S.tensorNat (idNat f) (unitSquare z))
    fun η => S.tensorNat_legs (LegsComm.idNat η) (LegsComm.refl (unitSquare z))

end Local

section Square

variable {p : P ⟶ P} (i : p ≅ 𝟙 P) {a' b' : M} {u : a ⟶ a'} {v : b ⟶ b'} {x y : a ⟶ b}
  {x' y' : a' ⟶ b'} {n₁ : u ≫ x' ≅ x ≫ v} {n₂ : u ≫ y' ≅ y ≫ v} {σ : x ⟶ y} {σ' : x' ⟶ y'}

include i

/-- A tensor factor isomorphic to an identity, at an object equivalent to the unit, is cancelled on
the left. -/
theorem _root_.CategoryTheory.TensorUnit.squareComm_of_tensorLeft
    (h : SquareComm (S.tensorNat (idNat p) n₁) (S.tensorNat (idNat p) n₂)
      (S.tensor.map₂ (𝟙 (𝟙 P) ×ₘ σ)) (S.tensor.map₂ (𝟙 (𝟙 P) ×ₘ σ'))) :
    SquareComm n₁ n₂ σ σ' := by
  have := U.isEquivalence_tensorLeft hz a b'
  apply SquareComm.of_map ((Bicategory.Prod.sectR P M).toPseudofunctor.comp S.tensor)
  rw [S.mapSquare_tensorLeft, S.mapSquare_tensorLeft]
  exact SquareComm.of_legsComm_iso (S.tensorHomIso i (Iso.refl u)) (S.tensorHomIso i (Iso.refl v))
    (S.tensorNat_legs (LegsComm.idNat i.hom) (LegsComm.refl n₁))
    (S.tensorNat_legs (LegsComm.idNat i.hom) (LegsComm.refl n₂)) h

/-- A tensor factor isomorphic to an identity, at an object equivalent to the unit, is cancelled on
the right. -/
theorem _root_.CategoryTheory.TensorUnit.squareComm_of_tensorRight
    (h : SquareComm (S.tensorNat n₁ (idNat p)) (S.tensorNat n₂ (idNat p))
      (S.tensor.map₂ (σ ×ₘ 𝟙 (𝟙 P))) (S.tensor.map₂ (σ' ×ₘ 𝟙 (𝟙 P)))) :
    SquareComm n₁ n₂ σ σ' := by
  have := U.isEquivalence_tensorRight hz a b'
  apply SquareComm.of_map ((Bicategory.Prod.sectL M P).toPseudofunctor.comp S.tensor)
  rw [S.mapSquare_tensorRight, S.mapSquare_tensorRight]
  exact SquareComm.of_legsComm_iso (S.tensorHomIso (Iso.refl u) i) (S.tensorHomIso (Iso.refl v) i)
    (S.tensorNat_legs (LegsComm.refl n₁) (LegsComm.idNat i.hom))
    (S.tensorNat_legs (LegsComm.refl n₂) (LegsComm.idNat i.hom)) h

end Square

/-- An invertible cell between tensors with an identity, behind an equivalence, comes from an
invertible cell. -/
theorem _root_.CategoryTheory.TensorUnit.exists_tensorLeft_iso {c : M} {t : c ⟶ S.tensorObj P a}
    (ht : IsEquivalence t)
    {f g : a ⟶ b} (Φ : t ≫ S.tensorHom (𝟙 P) f ≅ t ≫ S.tensorHom (𝟙 P) g) :
    ∃ σ : f ≅ g, t ◁ S.tensor.map₂ (𝟙 (𝟙 P) ×ₘ σ.hom) = Φ.hom := by
  let T : M ⥤ᵖ M := (Bicategory.Prod.sectR P M).toPseudofunctor.comp S.tensor
  have : (T.mapFunctor a b).IsEquivalence := U.isEquivalence_tensorLeft hz a b
  obtain ⟨r, ⟨η⟩, ⟨ε⟩⟩ := ht
  have : (precomp (a := c) (b := T.obj a) (T.obj b) t).IsEquivalence :=
    ((Equivalence.mkOfAdjointifyCounit η ε).precompEquivalence _).isEquivalence_functor
  let G := T.mapFunctor a b ⋙ precomp (a := c) (b := T.obj a) (T.obj b) t
  have : G.IsEquivalence := Functor.isEquivalence_trans _ _
  exact ⟨G.preimageIso Φ, G.map_preimage Φ.hom⟩

/-- An invertible cell between tensors with an identity comes from an invertible cell. -/
theorem _root_.CategoryTheory.TensorUnit.exists_tensorRight_iso {f g : a ⟶ b}
    (Φ : S.tensorHom f (𝟙 P) ≅ S.tensorHom g (𝟙 P)) :
    ∃ σ : f ≅ g, S.tensor.map₂ (σ.hom ×ₘ 𝟙 (𝟙 P)) = Φ.hom := by
  have := U.isEquivalence_tensorRight hz a b
  let G := ((Bicategory.Prod.sectL M P).toPseudofunctor.comp S.tensor).mapFunctor a b
  exact ⟨G.preimageIso Φ, G.map_preimage Φ.hom⟩

end TensorUnit

end CategoryTheory.Bicategory
