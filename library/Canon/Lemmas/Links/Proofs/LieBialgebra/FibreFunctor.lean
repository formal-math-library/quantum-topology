/-
The tensor structure of the fibre functor on Drinfeld–Yetter modules, in two conventions.
-/
import Canon.Lemmas.Links.Proofs.LieBialgebra.Braiding
import Canon.Lemmas.Links.Proofs.LieBialgebra.Constraints
import Canon.Lemmas.Links.Proofs.LieBialgebra.DimoduleTensor
import Canon.Lemmas.Links.Proofs.LieBialgebra.EnvelopingModule
import Canon.Lemmas.Quantization.FibreTwist
import Canon.Published.LieBialgebra.FibreFunctor

/-!
# The tensor structure of the fibre functor, in two conventions

The fibre functor on the Drinfeld–Yetter modules over a Lie bialgebra sends a module `V` to the
coinvariants of `U(g) ⊗ V`, which are `V` again. Its tensor structure comes from the coproduct of
`U(g)` and an exchange of the two middle factors. For
`Published.LieBialgebra.DrinfeldYetterModule.fibreTensor` they are exchanged by the inverse of the
braiding, for `LieBialgebra.FormalDimod.fibreTwist` by the braiding itself. So the first is the
second for the two modules in the opposite order, together with the braiding.

## Main results

* `Published.Links.FibreFunctor.envTheta_eq`: the two identifications of the coinvariants with `V`
  are equal.
* `Published.Links.FibreFunctor.fibreTensor_eq`: the two tensor structures differ by the braiding.
-/

open CategoryTheory MonoidalCategory TensorProduct LieBialgebra FormalHom
open scoped ComonObj

universe u v v₁ u₁

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace Published.Links.FibreFunctor

open Published.LieBialgebra Published.Links.DrinfeldYetter

attribute [local instance] envelopingLieRingModule envelopingLieModule

section Exchange

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]

/-- The exchange of the two middle factors by the inverse of the braiding. -/
def exchangeInv (X₁ X₂ Y₁ Y₂ : C) : (X₁ ⊗ X₂) ⊗ Y₁ ⊗ Y₂ ⟶ (X₁ ⊗ Y₁) ⊗ X₂ ⊗ Y₂ :=
  (α_ X₁ X₂ (Y₁ ⊗ Y₂)).hom ≫
    X₁ ◁ ((α_ X₂ Y₁ Y₂).inv ≫ (β_ Y₁ X₂).inv ▷ Y₂ ≫ (α_ Y₁ X₂ Y₂).hom) ≫
      (α_ X₁ Y₁ (X₂ ⊗ Y₂)).inv

/-- For a cocommutative comonoid, the exchanges of the middle factors by the braiding and by its
inverse differ by the braiding of the two results. -/
theorem comul_exchangeInv_braiding (M : C) [ComonObj M] [IsCommComonObj M] (X Y : C) :
    (Δ[M] ▷ (X ⊗ Y) ≫ exchangeInv M M X Y) ≫ (β_ (M ⊗ X) (M ⊗ Y)).hom =
      M ◁ (β_ X Y).hom ≫ Quantization.comonoidSplit M Y X := by
  have h : Δ[M] ▷ (Y ⊗ X) = Δ[M] ▷ (Y ⊗ X) ≫ (β_ M M).hom ▷ (Y ⊗ X) := by
    rw [← comp_whiskerRight, IsCommComonObj.comul_comm]
  have h' {Z : C} (f : M ⊗ (M ⊗ X) ⊗ Y ⟶ Z) :
      M ◁ (β_ X M).inv ▷ Y ≫ M ◁ (β_ X M).hom ▷ Y ≫ f = f := by
    rw [← whiskerLeft_comp_assoc, ← comp_whiskerRight, Iso.inv_hom_id]
    simp
  rw [Quantization.comonoidSplit, h, Category.assoc, Category.assoc, whisker_exchange_assoc]
  congr 1
  rw [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom,
    BraidedCategory.braiding_tensor_right_hom]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc, tensorμ,
    exchangeInv, whiskerLeft_hom_inv_assoc, h']
  monoidal

end Exchange

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g]
  {L : LieBialgebra k g}

/-- **The coinvariants.** The map `LieBialgebra.envTheta` of a dimodule is the map
`Published.LieBialgebra.coinvariantMap` of the Drinfeld–Yetter module. -/
theorem envTheta_eq {V : Type*} [AddCommGroup V] [Module k V] [LieRingModule g V] [LieModule k g V]
    (M : DrinfeldYetterModule (opposite L) V) :
    envTheta (equiv L V ⟨_, ‹_›, M⟩) = coinvariantMap k g V :=
  rfl

variable [Algebra ℚ k] (Φ : UnitAssociator k) {V W : Type (max u v)} [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- The coinvariants absorb the braiding. -/
theorem map_envTheta_comp_braidSeries (a : Dimodule L V) (b : Dimodule L W) :
    comp (const (TensorProduct.map (envTheta b) (envTheta a)))
        (Dimodule.braidSeries ((envDimod L).tensor a) ((envDimod L).tensor b)) =
      const ((TensorProduct.comm k V W).toLinearMap ∘ₗ
        TensorProduct.map (envTheta a) (envTheta b)) := by
  let U := UniversalEnvelopingAlgebra k g
  let p : (U ⊗[k] V) ⊗[k] (U ⊗[k] W) →ₗ[k] _ :=
    Dimodule.projPair ((envDimod L).tensor a) ((envDimod L).tensor b)
  let q := (TensorProduct.comm k V W).toLinearMap ∘ₗ
    TensorProduct.map (coinvEnvLeft a).toLinearMap (coinvEnvLeft b).toLinearMap
  have h1 : TensorProduct.map (envTheta b) (envTheta a) ∘ₗ
      (TensorProduct.comm k (U ⊗[k] V) (U ⊗[k] W)).toLinearMap = q ∘ₗ p :=
    TensorProduct.ext' fun x y => rfl
  have h2 : (TensorProduct.comm k V W).toLinearMap ∘ₗ
      TensorProduct.map (envTheta a) (envTheta b) = q ∘ₗ p :=
    TensorProduct.ext' fun x y => rfl
  rw [Dimodule.braidSeries, ← FormalHom.comp_assoc, const_comp_const, h1, ← const_comp_const,
    FormalHom.comp_assoc, FormalDimod.projPair_comp_halfExp, const_comp_const, ← h2]

variable [LieRingModule g V] [LieModule k g V] [LieRingModule g W] [LieModule k g W]

/-- The exchange of the two middle factors in the category of dimodules. -/
theorem interchange_eq {U X : Type (max u v)} [AddCommGroup U] [Module k U] [LieRingModule g U]
    [LieModule k g U] [AddCommGroup X] [Module k X] [LieRingModule g X] [LieModule k g X]
    {K : DrinfeldYetterModule (opposite L) U} {M : DrinfeldYetterModule (opposite L) V}
    {a : Dimodule L U} (ha : toDimodule K = a) {b : Dimodule L V} (hb : toDimodule M = b)
    (N : DrinfeldYetterModule (opposite L) W) (P : DrinfeldYetterModule (opposite L) X) :
    DrinfeldYetterModule.interchange Φ.1 K M N P =
      (exchangeInv (FormalDimod.ofDimod Φ a) (.ofDimod Φ b) (.ofDimod Φ (toDimodule N))
        (.ofDimod Φ (toDimodule P))).hom.series := by
  subst ha hb
  have h1 : toDimodule (N.tensor P) = (toDimodule N).tensor (toDimodule P) :=
    DimoduleTensor.equiv_tensor N P
  have h2 : toDimodule (M.tensor P) = (toDimodule M).tensor (toDimodule P) :=
    DimoduleTensor.equiv_tensor M P
  rw [DrinfeldYetterModule.interchange, DrinfeldConstraints.assocInv_eq,
    DrinfeldConstraints.assocInv_eq, DrinfeldConstraints.assocHom_eq,
    DrinfeldConstraints.assocHom_eq, braidInv_eq, h1, h2, ← FormalHom.comp_assoc,
    ← FormalHom.comp_assoc (Dimodule.assocSeries _ _ _ _)]
  rfl

/-- **The tensor structure of the fibre functor.** The tensor structure
`Published.LieBialgebra.DrinfeldYetterModule.fibreTensor` for two modules `V` and `W` is the
braiding `V ⊗ W → W ⊗ V`, followed by `LieBialgebra.FormalDimod.fibreTwist` for `W` and `V` and by
the flip. -/
theorem fibreTensor_eq (M : DrinfeldYetterModule (opposite L) V)
    (N : DrinfeldYetterModule (opposite L) W) :
    M.fibreTensor Φ.1 N =
      comp (const (TensorProduct.comm k W V).toLinearMap)
        (comp (FormalDimod.fibreTwist Φ (equiv L W ⟨_, ‹_›, N⟩) (equiv L V ⟨_, ‹_›, M⟩))
          (M.braidHom N)) := by
  let U := UniversalEnvelopingAlgebra k g
  let a := toDimodule M
  let b := toDimodule N
  have hE : toDimodule (envelopingModule (opposite L)) = envDimod L :=
    EnvelopingModule.envDimod_eq L
  obtain ⟨μ, hμ, hcat⟩ : ∃ μ : ℕ → (U ⊗[k] U) ⊗[k] (V ⊗[k] W) →ₗ[k] (U ⊗[k] V) ⊗[k] (U ⊗[k] W),
      DrinfeldYetterModule.interchange Φ.1 (envelopingModule (opposite L))
        (envelopingModule (opposite L)) M N = μ ∧
      comp (Dimodule.braidSeries ((envDimod L).tensor a) ((envDimod L).tensor b))
        (comp μ (rTensor (V ⊗[k] W) (const
          (UniversalEnvelopingAlgebra.hopfAlgebra.comul k g).toLinearMap))) =
      comp (FormalDimod.splitCoeff Φ b a) (lTensor U (Dimodule.braidSeries a b)) :=
    ⟨_, interchange_eq Φ hE hE M N, congrArg (fun f => f.hom.series)
      (comul_exchangeInv_braiding (envObj L Φ) (FormalDimod.ofDimod Φ a) (FormalDimod.ofDimod Φ b))⟩
  have hone : TensorProduct.mk k (U ⊗[k] U) (V ⊗[k] W) (1 ⊗ₜ 1) =
      (UniversalEnvelopingAlgebra.hopfAlgebra.comul k g).toLinearMap.rTensor (V ⊗[k] W) ∘ₗ
        TensorProduct.mk k U (V ⊗[k] W) 1 := by
    ext v w
    simp [Algebra.TensorProduct.one_def]
  have hbraid : comp (lTensor U (Dimodule.braidSeries a b))
        (const (TensorProduct.mk k U (V ⊗[k] W) 1)) =
      comp (const (TensorProduct.mk k U (W ⊗[k] V) 1)) (Dimodule.braidSeries a b) := by
    rw [comp_const, const_comp]
    rfl
  have ht : FormalDimod.fibreTwist Φ b a =
      comp (const (TensorProduct.map (envTheta b) (envTheta a)))
        (comp (FormalDimod.splitCoeff Φ b a) (const (TensorProduct.mk k U (W ⊗[k] V) 1))) := by
    rw [comp_const, const_comp]
    rfl
  have hm : const (TensorProduct.map (coinvariantMap k g V) (coinvariantMap k g W)) =
      comp (const (TensorProduct.comm k W V).toLinearMap)
        (comp (const (TensorProduct.map (envTheta b) (envTheta a)))
          (Dimodule.braidSeries ((envDimod L).tensor a) ((envDimod L).tensor b))) := by
    rw [map_envTheta_comp_braidSeries, const_comp_const]
    exact congrArg const (TensorProduct.ext' fun x y => rfl)
  have hcat' := congrArg (comp · (const (TensorProduct.mk k U (V ⊗[k] W) 1))) hcat
  change _ = comp _ (comp (FormalDimod.fibreTwist Φ b a) _)
  rw [DrinfeldYetterModule.fibreTensor, hμ, hone, ← const_comp_const, ← rTensor_const, braidHom_eq,
    ht, hm]
  simp only [FormalHom.comp_assoc, hbraid] at hcat' ⊢
  rw [hcat']
  rfl

end Published.Links.FibreFunctor
