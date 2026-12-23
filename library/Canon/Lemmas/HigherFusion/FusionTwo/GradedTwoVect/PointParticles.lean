/-
The point particles of graded 2-vector spaces are vector spaces.
-/
import Canon.HigherFusion.FusionTwo.GradedTwoVect.Monoidal
import Canon.HigherFusion.FusionTwo.PointParticles
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The point particles of graded 2-vector spaces

An endomorphism of the unit of `2Vect_G^ω` is a finite family of basis vectors, that is a
finite-dimensional vector space, and composition is the tensor product. So the category of point
particles is `Vect`, whose only braiding is the flip: the point particles are Tannakian, for the
trivial group.

## Main results

* `HigherFusion.GradedTwoVect.hasTannakianPointParticles`: `2Vect_G^ω` has Tannakian point
  particles.
-/

universe u v w₁ w₂

open CategoryTheory MonoidalCategory Bicategory TensorProduct
open scoped Classical Matrix

noncomputable section

namespace HigherFusion

section Flip

variable {k : Type u} [Field k] {C : Type w₁} [Category.{w₂} C] [MonoidalCategory C]
  [BraidedCategory C] (F : C ⥤ FDRep k PUnit.{u + 1}) [F.Monoidal] [F.Full]

/-- The map from the unit to a representation of the trivial group sending `1` to a vector. -/
def vectorHom (X : FDRep k PUnit.{u + 1}) (x : X) : 𝟙_ (FDRep k PUnit.{u + 1}) ⟶ X where
  hom := FGModuleCat.ofHom (LinearMap.toSpanSingleton k X x)
  comm g := by
    obtain rfl : g = 1 := Subsingleton.elim g 1
    rw [map_one, map_one]
    exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- A full monoidal functor into the representations of the trivial group respects every
braiding, as there is only the flip. -/
theorem braided_of_full (X Y : C) :
    Functor.LaxMonoidal.μ F X Y ≫ F.map (β_ X Y).hom =
      (β_ (F.obj X) (F.obj Y)).hom ≫ Functor.LaxMonoidal.μ F Y X := by
  have key : ∀ (i : 𝟙_ C ⟶ X) (j : 𝟙_ C ⟶ Y),
      ((Functor.LaxMonoidal.ε F ≫ F.map i) ⊗ₘ (Functor.LaxMonoidal.ε F ≫ F.map j)) ≫
          Functor.LaxMonoidal.μ F X Y ≫ F.map (β_ X Y).hom =
        ((Functor.LaxMonoidal.ε F ≫ F.map i) ⊗ₘ (Functor.LaxMonoidal.ε F ≫ F.map j)) ≫
          (β_ (F.obj X) (F.obj Y)).hom ≫ Functor.LaxMonoidal.μ F Y X := by
    intro i j
    have h₁ : (β_ (𝟙_ C) (𝟙_ C)).hom = 𝟙 _ := by
      rw [braiding_tensorUnit_left, MonoidalCategory.unitors_equal, Iso.hom_inv_id]
    have h₂ : (β_ (𝟙_ (FDRep k PUnit.{u + 1})) (𝟙_ (FDRep k PUnit.{u + 1}))).hom = 𝟙 _ := by
      rw [braiding_tensorUnit_left, MonoidalCategory.unitors_equal, Iso.hom_inv_id]
    rw [BraidedCategory.braiding_naturality_assoc, h₂, Category.id_comp,
      ← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom, Category.assoc, Category.assoc,
      Functor.LaxMonoidal.μ_natural_assoc, Functor.LaxMonoidal.μ_natural, ← F.map_comp,
      BraidedCategory.braiding_naturality, h₁, Category.id_comp]
  ext : 2
  refine TensorProduct.ext' fun (x : F.obj X) (y : F.obj Y) => ?_
  let εi := inv (Functor.LaxMonoidal.ε F)
  have h := key (F.preimage (εi ≫ vectorHom _ x)) (F.preimage (εi ≫ vectorHom _ y))
  simp only [εi, Functor.map_preimage, IsIso.hom_inv_id_assoc] at h
  have h' := congrArg (fun f => f.hom.hom.hom ((1 : k) ⊗ₜ[k] (1 : k))) h
  have hx : LinearMap.toSpanSingleton k (F.obj X) x 1 = x := by simp
  have hy : LinearMap.toSpanSingleton k (F.obj Y) y 1 = y := by simp
  rw [← hx, ← hy]
  exact h'

end Flip

namespace GradedTwoVect

variable {k : Type u} [Field k] {G : Type v} [Group G]

/-- Two endomorphisms of the unit meet at every pair of basis vectors. -/
def meetEquiv (f g : unitObj k G ⟶ unitObj k G) : f.basis × g.basis ≃ (f ≫ g).basis where
  toFun p := Meet.mk p.1 p.2 (Subsingleton.elim (α := Unit) _ _)
  invFun p := (p.fst, p.snd)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The vector space of an endomorphism of the unit, with the trivial action. -/
def endRep (f : EndMonoidal (unitObj k G)) : FDRep k PUnit.{u + 1} :=
  FDRep.of (1 : PUnit.{u + 1} →* Module.End k (f.basis → k))

/-- An endomorphism of the unit is a finite-dimensional vector space. -/
def endToRep : EndMonoidal (unitObj k G) ⥤ FDRep k PUnit.{u + 1} where
  obj := endRep
  map {f g} η :=
    { hom := FGModuleCat.ofHom (Matrix.vecMulLinear (Matrix.of η.mat))
      comm := fun _ => by ext; rfl }
  map_id f := by
    ext : 2
    refine LinearMap.ext fun x => ?_
    exact (congrArg (x ᵥ* ·) (Matrix.ext fun b c => id_mat f b c)).trans (Matrix.vecMul_one x)
  map_comp {f g h} η θ := by
    ext : 2
    refine LinearMap.ext fun x => ?_
    exact (congrArg (x ᵥ* ·) (Matrix.ext fun b d => comp_mat η θ b d)).trans
      (Matrix.vecMul_vecMul x _ _).symm

instance : (endToRep (k := k) (G := G)).Faithful where
  map_injective {f g} η θ h := hom₂_ext fun b c => by
    have h' := congrArg (fun l => (l.hom.hom.hom : (f.basis → k) →ₗ[k] (g.basis → k))
      (Pi.single b 1) c) h
    change (Pi.single b 1 ᵥ* Matrix.of η.mat) c = (Pi.single b 1 ᵥ* Matrix.of θ.mat) c at h'
    rwa [Matrix.single_one_vecMul, Matrix.single_one_vecMul] at h'

instance : (endToRep (k := k) (G := G)).Full where
  map_surjective {f g} l := by
    let L : (f.basis → k) →ₗ[k] (g.basis → k) := l.hom.hom.hom
    refine ⟨⟨fun b c => L (Pi.single b 1) c, fun b c h => absurd
      ⟨Subsingleton.elim (α := Unit) _ _, Subsingleton.elim (α := Unit) _ _⟩ h⟩, ?_⟩
    ext : 2
    refine (Pi.basisFun k f.basis).ext fun b => ?_
    change (Pi.basisFun k f.basis b) ᵥ* Matrix.of (fun b c => L (Pi.single b 1) c) =
      L (Pi.basisFun k f.basis b)
    rw [Pi.basisFun_apply, Matrix.single_one_vecMul]
    rfl

instance : (endToRep (k := k) (G := G)).EssSurj where
  mem_essImage X := by
    let b := Module.finBasis k X
    let f : EndMonoidal (unitObj k G) :=
      ⟨Fin (Module.finrank k X), fun _ => (), fun _ => (), fun _ => rfl⟩
    refine ⟨f, ⟨Action.mkIso
        (LinearEquiv.toFGModuleCatIso (b.equivFun.symm : (f.basis → k) ≃ₗ[k] X))
      fun g => ?_⟩⟩
    obtain rfl : g = 1 := Subsingleton.elim g 1
    rw [map_one, map_one]
    exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- The line is the vector space of the identity. -/
def endRepUnit : 𝟙_ (FDRep k PUnit.{u + 1}) ≅ endRep (𝟙 (unitObj k G)) :=
  Action.mkIso (LinearEquiv.toFGModuleCatIso
    ((LinearEquiv.funUnique Unit k k).symm : k ≃ₗ[k] ((unitObj k G).ι → k))) fun _ => by ext; rfl

/-- Tensor products of coordinate spaces are the coordinate spaces of composites. -/
def endRepTensorEquiv (f g : EndMonoidal (unitObj k G)) :
    (f.basis → k) ⊗[k] (g.basis → k) ≃ₗ[k] ((f ≫ g).basis → k) :=
  (((Pi.basisFun k f.basis).tensorProduct (Pi.basisFun k g.basis)).reindex
    (meetEquiv f g)).equivFun

theorem endRepTensorEquiv_tmul (f g : EndMonoidal (unitObj k G)) (x : f.basis → k)
    (y : g.basis → k) (p : (f ≫ g).basis) :
    endRepTensorEquiv f g (x ⊗ₜ y) p = x p.fst * y p.snd := by
  rw [endRepTensorEquiv, Module.Basis.equivFun_apply, Module.Basis.repr_reindex_apply,
    Module.Basis.tensorProduct_repr_tmul_apply]
  exact mul_comm _ _

/-- The tensor product of two vector spaces is that of the composite. -/
def endRepTensor (f g : EndMonoidal (unitObj k G)) :
    endRep f ⊗ endRep g ≅ endRep (f ≫ g) :=
  Action.mkIso (LinearEquiv.toFGModuleCatIso (endRepTensorEquiv f g)) fun _ => by
    ext : 1
    refine TensorProduct.ext' fun _ _ => rfl

/-- A relabelling moves coordinates. -/
theorem vecMul_relabel {f g : unitObj k G ⟶ unitObj k G} (e : f.basis ≃ g.basis) (hs ht)
    (x : f.basis → k) (c : g.basis) :
    (x ᵥ* Matrix.of (relabel (k := k) e hs ht).hom.mat) c = x (e.symm c) := by
  change ∑ b, x b * (monoHom e (fun _ => ((1 : kˣ) : k)) hs ht).mat b c = _
  rw [Finset.sum_eq_single (e.symm c)]
  · simp [monoHom, Hom₂.mat]
  · intro b _ hb
    simp only [monoHom, Hom₂.mat]
    rw [if_neg fun h => hb (by rw [← h, Equiv.symm_apply_apply]), mul_zero]
  · simp

/-- The monoidal structure of `endToRep`. -/
def endToRepCore : (endToRep (k := k) (G := G)).CoreMonoidal where
  εIso := endRepUnit
  μIso := endRepTensor
  μIso_hom_natural_left {f f'} η g := by
    ext : 2
    refine TensorProduct.ext' fun (x : f.basis → k) (y : g.basis → k) => funext fun p => ?_
    change endRepTensorEquiv f' g ((x ᵥ* Matrix.of η.mat) ⊗ₜ y) p =
      ∑ q, endRepTensorEquiv f g (x ⊗ₜ y) q * (whiskerRightHom η g).mat q p
    simp only [endRepTensorEquiv_tmul]
    rw [← (meetEquiv f g).sum_comp, Fintype.sum_prod_type]
    refine (Finset.sum_mul _ _ _).trans (Finset.sum_congr rfl fun b _ => ?_)
    rw [Finset.sum_eq_single p.snd]
    · simp only [meetEquiv, Equiv.coe_fn_mk, whiskerRightHom, Hom₂.mat, Meet.mk_fst,
        Meet.mk_snd, if_true]
      rw [Matrix.of_apply]
      ring
    · intro c _ hc
      simp [meetEquiv, whiskerRightHom, Hom₂.mat, hc]
    · simp
  μIso_hom_natural_right {g g'} f η := by
    ext : 2
    refine TensorProduct.ext' fun (x : f.basis → k) (y : g.basis → k) => funext fun p => ?_
    change endRepTensorEquiv f g' (x ⊗ₜ (y ᵥ* Matrix.of η.mat)) p =
      ∑ q, endRepTensorEquiv f g (x ⊗ₜ y) q * (whiskerLeftHom f η).mat q p
    simp only [endRepTensorEquiv_tmul]
    rw [← (meetEquiv f g).sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single p.fst]
    · refine (Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl fun b _ => ?_)
      simp [meetEquiv, whiskerLeftHom, Hom₂.mat, mul_assoc]
    · intro b _ hb
      exact Finset.sum_eq_zero fun c _ => by simp [meetEquiv, whiskerLeftHom, Hom₂.mat, hb]
    · simp
  associativity f g h := by
    ext : 2
    refine TensorProduct.ext_threefold fun (x : f.basis → k) (y : g.basis → k)
      (z : h.basis → k) => funext fun p => ?_
    change (endRepTensorEquiv (f ≫ g) h (endRepTensorEquiv f g (x ⊗ₜ y) ⊗ₜ z) ᵥ*
        Matrix.of (relabel (assocEquiv f g h) (assocEquiv_src f g h)
          (assocEquiv_tgt f g h)).hom.mat) p =
      endRepTensorEquiv f (g ≫ h) (x ⊗ₜ endRepTensorEquiv g h (y ⊗ₜ z)) p
    rw [vecMul_relabel, endRepTensorEquiv_tmul, endRepTensorEquiv_tmul, endRepTensorEquiv_tmul,
      endRepTensorEquiv_tmul]
    exact mul_assoc _ _ _
  left_unitality f := by
    ext : 2
    refine TensorProduct.ext' fun (r : k) (x : f.basis → k) => funext fun p => ?_
    change r * x p = (endRepTensorEquiv (𝟙 (unitObj k G)) f
        ((fun _ => r) ⊗ₜ x) ᵥ*
      Matrix.of (relabel (idCompEquiv f) (idCompEquiv_src f) (idCompEquiv_tgt f)).hom.mat) p
    rw [vecMul_relabel, endRepTensorEquiv_tmul]
    rfl
  right_unitality f := by
    ext : 2
    refine TensorProduct.ext' fun (x : f.basis → k) (r : k) => funext fun p => ?_
    change r * x p = (endRepTensorEquiv f (𝟙 (unitObj k G))
        (x ⊗ₜ (fun _ => r)) ᵥ*
      Matrix.of (relabel (compIdEquiv f) (compIdEquiv_src f) (compIdEquiv_tgt f)).hom.mat) p
    rw [vecMul_relabel, endRepTensorEquiv_tmul]
    exact mul_comm _ _

instance : (endToRep (k := k) (G := G)).Monoidal := endToRepCore.toMonoidal

/-- The endomorphisms of the unit are Tannakian for every braiding. -/
theorem isTannakian_endUnit [BraidedCategory (EndMonoidal (unitObj k G))] :
    letI : Preadditive (EndMonoidal (unitObj k G)) :=
      inferInstanceAs (Preadditive (unitObj k G ⟶ unitObj k G))
    letI : Linear k (EndMonoidal (unitObj k G)) :=
      inferInstanceAs (Linear k (unitObj k G ⟶ unitObj k G))
    IsTannakian k (EndMonoidal (unitObj k G)) := by
  have : (endToRep (k := k) (G := G)).IsEquivalence := { }
  have hb : (endToRep (k := k) (G := G)).Braided :=
    { braided := fun X Y => braided_of_full endToRep X Y }
  exact ⟨PUnit.{u + 1}, inferInstance, inferInstance,
    (endToRep (k := k) (G := G)).asEquivalence, hb,
    { map_smul := fun η r => Action.Hom.ext (FGModuleCat.hom_ext
        (LinearMap.ext fun x => Matrix.vecMul_smul x r _)) }⟩

/-- `2Vect_G^ω` has Tannakian point particles: no emergent fermions. -/
theorem hasTannakianPointParticles (ω : (Fin 4 → G) → kˣ) (hω : IsNormalizedCocycle ω) :
    HasTannakianPointParticles k (monoidal ω hω) :=
  @isTannakian_endUnit k _ G _ (Supplements.endUnitBraided (monoidal ω hω))

end GradedTwoVect

end HigherFusion
