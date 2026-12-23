/-
Naturality of the structure cells of extension of scalars between Morita bicategories.
-/
import Canon.Lemmas.FurtherTheory.Morita.BaseChangeCells

/-!
# Naturality of the structure cells of extension of scalars

The associativity, unit and braiding cells of extension of scalars between Morita bicategories are
modifications: both sides of each square send the elements `(1 ⊗ m) ⊗ (1 ⊗ n) ⊗ ⋯` to the same
element.
-/

universe u

open CategoryTheory Bicategory MulOpposite
open scoped TensorProduct Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace FurtherTheory.MoritaBaseChange

open Morita Morita.Alg2 Morita.Bimodule TensorComparison
open Based (base)

set_option synthInstance.maxHeartbeats 4000000
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 4000000

variable {k : Type u} [CommRing k] (K : Type u) [CommRing K] [Algebra k K]
  {A B C A' B' C' : Alg2.{u} k} {X : Alg2.{u} K}

/-- Two 2-cells out of `((K ⊗ f) ⊗ (K ⊗ g)) ⊗ (K ⊗ h)`, followed by a cyclic 1-cell, are equal if
they agree at the elements `((1 ⊗ m) ⊗ (1 ⊗ n)) ⊗ (1 ⊗ o)`. -/
theorem ext_functor₃ {f : A ⟶ A'} {g : B ⟶ B'} {h : C ⟶ C'}
    {c : (tensorAssociator K).tensorObj ((tensorAssociator K).tensorObj ((functor k K).obj A')
      ((functor k K).obj B')) ((functor k K).obj C') ⟶ X} [Based c] [Cyclic c] {R : _ ⟶ X}
    {η θ : (tensorAssociator K).tensorHom ((tensorAssociator K).tensorHom ((functor k K).map f)
      ((functor k K).map g)) ((functor k K).map h) ≫ c ⟶ R}
    (H : ∀ (m : f.carrier) (n : g.carrier) (o : h.carrier),
      η (tmul ((tensorAssociator K).tensorHom ((tensorAssociator K).tensorHom ((functor k K).map f)
          ((functor k K).map g)) ((functor k K).map h)).str c.str
          ((((1 : K) ⊗ₜ[k] m) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] n)) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] o)) base) =
        θ (tmul ((tensorAssociator K).tensorHom ((tensorAssociator K).tensorHom
          ((functor k K).map f) ((functor k K).map g)) ((functor k K).map h)).str c.str
          ((((1 : K) ⊗ₜ[k] m) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] n)) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] o)) base)) : η = θ :=
  ext_comp_cyclic fun x => LinearMap.congr_fun
    (f := η.toLinearMap ∘ₗ (tmul ((tensorAssociator K).tensorHom ((tensorAssociator K).tensorHom
      ((functor k K).map f) ((functor k K).map g)) ((functor k K).map h)).str c.str).flip base)
    (g := θ.toLinearMap ∘ₗ (tmul ((tensorAssociator K).tensorHom ((tensorAssociator K).tensorHom
      ((functor k K).map f) ((functor k K).map g)) ((functor k K).map h)).str c.str).flip base)
    (TensorProduct.ext <| ext_one_tmul₂ K fun m n => ext_one_tmul K fun o => H m n o) x

/-- Two 2-cells out of `(K ⊗ f) ⊗ (K ⊗ g)`, followed by a cyclic 1-cell, are equal if they agree at
the elements `(1 ⊗ m) ⊗ (1 ⊗ n)`. -/
theorem ext_functor₂ {f : A ⟶ A'} {g : B ⟶ B'}
    {c : (tensorAssociator K).tensorObj ((functor k K).obj A') ((functor k K).obj B') ⟶ X}
    [Based c] [Cyclic c] {R : _ ⟶ X}
    {η θ : (tensorAssociator K).tensorHom ((functor k K).map f) ((functor k K).map g) ≫ c ⟶ R}
    (H : ∀ (m : f.carrier) (n : g.carrier),
      η (tmul ((tensorAssociator K).tensorHom ((functor k K).map f) ((functor k K).map g)).str c.str
          (((1 : K) ⊗ₜ[k] m) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] n)) base) =
        θ (tmul ((tensorAssociator K).tensorHom ((functor k K).map f) ((functor k K).map g)).str
          c.str (((1 : K) ⊗ₜ[k] m) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] n)) base)) : η = θ :=
  ext_comp_cyclic fun x => LinearMap.congr_fun
    (f := η.toLinearMap ∘ₗ (tmul ((tensorAssociator K).tensorHom ((functor k K).map f)
      ((functor k K).map g)).str c.str).flip base)
    (g := θ.toLinearMap ∘ₗ (tmul ((tensorAssociator K).tensorHom ((functor k K).map f)
      ((functor k K).map g)).str c.str).flip base)
    (ext_one_tmul₂ K H) x

/-- Two 2-cells out of `K ⊗_K (K ⊗ f)`, followed by a cyclic 1-cell, are equal if they agree at the
elements `1 ⊗ (1 ⊗ m)`. -/
theorem ext_functor_left {f : A ⟶ A'}
    {c : (tensorAssociator K).tensorObj (tensorUnit K).unit ((functor k K).obj A') ⟶ X}
    [Based c] [Cyclic c] {R : _ ⟶ X}
    {η θ : (tensorAssociator K).tensorHom (𝟙 (tensorUnit K).unit) ((functor k K).map f) ≫ c ⟶ R}
    (H : ∀ m : f.carrier,
      η (tmul ((tensorAssociator K).tensorHom (𝟙 (tensorUnit K).unit) ((functor k K).map f)).str
          c.str ((1 : K) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] m)) base) =
        θ (tmul ((tensorAssociator K).tensorHom (𝟙 (tensorUnit K).unit) ((functor k K).map f)).str
          c.str ((1 : K) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] m)) base)) : η = θ :=
  ext_comp_cyclic fun x => LinearMap.congr_fun
    (f := η.toLinearMap ∘ₗ (tmul ((tensorAssociator K).tensorHom (𝟙 (tensorUnit K).unit)
      ((functor k K).map f)).str c.str).flip base)
    (g := θ.toLinearMap ∘ₗ (tmul ((tensorAssociator K).tensorHom (𝟙 (tensorUnit K).unit)
      ((functor k K).map f)).str c.str).flip base)
    (TensorProduct.ext <| LinearMap.ext_ring <| ext_one_tmul K H) x

/-- Two 2-cells out of `(K ⊗ f) ⊗_K K`, followed by a cyclic 1-cell, are equal if they agree at the
elements `(1 ⊗ m) ⊗ 1`. -/
theorem ext_functor_right {f : A ⟶ A'}
    {c : (tensorAssociator K).tensorObj ((functor k K).obj A') (tensorUnit K).unit ⟶ X}
    [Based c] [Cyclic c] {R : _ ⟶ X}
    {η θ : (tensorAssociator K).tensorHom ((functor k K).map f) (𝟙 (tensorUnit K).unit) ≫ c ⟶ R}
    (H : ∀ m : f.carrier,
      η (tmul ((tensorAssociator K).tensorHom ((functor k K).map f) (𝟙 (tensorUnit K).unit)).str
          c.str (((1 : K) ⊗ₜ[k] m) ⊗ₜ[K] (1 : K)) base) =
        θ (tmul ((tensorAssociator K).tensorHom ((functor k K).map f) (𝟙 (tensorUnit K).unit)).str
          c.str (((1 : K) ⊗ₜ[k] m) ⊗ₜ[K] (1 : K)) base)) : η = θ :=
  ext_comp_cyclic fun x => LinearMap.congr_fun
    (f := η.toLinearMap ∘ₗ (tmul ((tensorAssociator K).tensorHom ((functor k K).map f)
      (𝟙 (tensorUnit K).unit)).str c.str).flip base)
    (g := θ.toLinearMap ∘ₗ (tmul ((tensorAssociator K).tensorHom ((functor k K).map f)
      (𝟙 (tensorUnit K).unit)).str c.str).flip base)
    (TensorProduct.ext <| ext_one_tmul K fun m => LinearMap.ext_ring (H m)) x

/-- The associativity cells are natural. -/
theorem omega_natural (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') :
    (tensorAssociator K).tensorHom ((tensorAssociator K).tensorHom ((functor k K).map f)
          ((functor k K).map g)) ((functor k K).map h) ◁ (omegaCell K A' B' C').hom ≫
        (pasteNat ((tensorAssociator K).assocNat ((functor k K).map f) ((functor k K).map g)
            ((functor k K).map h))
          (pasteNat ((tensorAssociator K).tensorNat (idNat ((functor k K).map f)) (chiNat K g h))
            (chiNat K f ((tensorAssociator k).tensorHom g h)))).hom =
      (pasteNat ((tensorAssociator K).tensorNat (chiNat K f g) (idNat ((functor k K).map h)))
          (pasteNat (chiNat K ((tensorAssociator k).tensorHom f g) h)
            ((functor k K).mapSquare ((tensorAssociator k).assocNat f g h)))).hom ≫
        (omegaCell K A B C).hom ▷ (functor k K).map ((tensorAssociator k).tensorHom f
          ((tensorAssociator k).tensorHom g h)) :=
  ext_functor₃ K fun m n o => by
    let : Based f := ⟨m⟩
    let : Based g := ⟨n⟩
    let : Based h := ⟨o⟩
    exact Preserves.map_base.trans Preserves.map_base.symm

/-- The unit comparison as a square at the identity of the unit. -/
def unitNat (k K : Type u) [CommRing k] [CommRing K] [Algebra k K] :
    𝟙 (tensorUnit K).unit ≫ unitApp k K ≅
      unitApp k K ≫ (functor k K).map (𝟙 (tensorUnit k).unit) :=
  λ_ (unitApp k K) ≪≫ (ρ_ (unitApp k K)).symm ≪≫
    whiskerLeftIso (unitApp k K) ((functor k K).mapId (tensorUnit k).unit).symm

instance preservesUnitNat : Preserves (unitNat k K).hom := by
  unfold unitNat
  infer_instance

/-- The left unit cells are natural. -/
theorem gamma_natural (f : A ⟶ A') :
    (tensorAssociator K).tensorHom (𝟙 (tensorUnit K).unit) ((functor k K).map f) ◁
          (gammaCell K A').hom ≫
        (pasteNat ((tensorAssociator K).tensorNat (unitNat k K) (idNat ((functor k K).map f)))
          (pasteNat (chiNat K (𝟙 (tensorUnit k).unit) f)
            ((functor k K).mapSquare ((tensorUnit k).lNat f)))).hom =
      ((tensorUnit K).lNat ((functor k K).map f)).hom ≫
        (gammaCell K A).hom ▷ (functor k K).map f :=
  ext_functor_left K fun m => by
    let : Based f := ⟨m⟩
    exact Preserves.map_base.trans Preserves.map_base.symm

/-- The right unit cells are natural. -/
theorem delta_natural (f : A ⟶ A') :
    (tensorAssociator K).tensorHom ((functor k K).map f) (𝟙 (tensorUnit K).unit) ◁
          (deltaCell K A').hom ≫ ((tensorUnit K).rNat ((functor k K).map f)).hom =
      (pasteNat ((tensorAssociator K).tensorNat (idNat ((functor k K).map f)) (unitNat k K))
          (pasteNat (chiNat K f (𝟙 (tensorUnit k).unit))
            ((functor k K).mapSquare ((tensorUnit k).rNat f)))).hom ≫
        (deltaCell K A).hom ▷ (functor k K).map f :=
  ext_functor_right K fun m => by
    let : Based f := ⟨m⟩
    exact Preserves.map_base.trans Preserves.map_base.symm

/-- The braiding cells are natural. -/
theorem braid_natural (f : A ⟶ A') (g : B ⟶ B') :
    (tensorAssociator K).tensorHom ((functor k K).map f) ((functor k K).map g) ◁
          (braidCell K A' B').hom ≫
        (pasteNat (chiNat K f g) ((functor k K).mapSquare ((braiding k).bNat f g))).hom =
      (pasteNat ((braiding K).bNat ((functor k K).map f) ((functor k K).map g))
          (chiNat K g f)).hom ≫
        (braidCell K A B).hom ▷ (functor k K).map ((tensorAssociator k).tensorHom g f) :=
  ext_functor₂ K fun m n => by
    let : Based f := ⟨m⟩
    let : Based g := ⟨n⟩
    exact Preserves.map_base.trans Preserves.map_base.symm

end FurtherTheory.MoritaBaseChange
