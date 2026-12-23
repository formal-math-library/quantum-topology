import Canon.BraidedDualizability.Base.Proofs.Universal
import Canon.BraidedDualizability.BrFus.Proofs.Closure.Products
import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.Indecomposable
import Canon.Bridge.Proofs.PrTensor.Central
import Canon.Lemmas.PrTensor.CompactGenerators

/-!
# Central endomorphisms of the unit of a factor of a product

An endomorphism of the unit of a tensor category is central if it acts on every object from the
left as it does from the right. If the unit of a product of tensor categories has only scalar
central endomorphisms, then so has that of a factor, provided that the other factor is multifusion
and not zero.

## Main results

* `FurtherProofs.WittPowers.eq_zero_of_map_app_eq_zero`: tensoring with a compact object that is
  not zero is faithful.
* `FurtherProofs.WittPowers.exists_smul_eq_unit_of_product`: the factor.
-/

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace FurtherProofs.WittPowers

universe v u u₁

section Faithful

open Canon Canon.IsDeligneKellyProduct

variable {k : Type v} [Field k]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [IsLocallyPresentable.{v} M]
  [HasCoproducts.{v} M]
  {N : Type u₁} [Category.{v} N] [Abelian N] [Linear k N] [IsIndFiniteSemisimple k N]
  [HasCoproducts.{v} N]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  {F : M ⥤ N ⥤ P}

/-- In a Deligne–Kelly product tensoring with a compact object that is not zero is faithful. -/
theorem eq_zero_of_map_app_eq_zero (h : Canon.IsDeligneKellyProduct k F) {n : N}
    [IsFinitelyPresentable.{v} n] (hn : ¬ IsZero n) {m m' : M} {f : m ⟶ m'}
    (hf : (F.map f).app n = 0) : f = 0 := by
  obtain ⟨G, hG, ⟨e⟩⟩ := h.exists_functor _ (isCocontinuousBilinear_homCopower (k := k) n)
  have := hG.additive
  have h₁ : Copower.mapRight (ModuleCat.of k (n ⟶ n)) f = 0 := by
    let ε : G.obj ((F.obj m).obj n) ≅ Copower.obj (ModuleCat.of k (n ⟶ n)) m := (e.app m).app n
    have h₂ : ε.hom ≫ Copower.mapRight (ModuleCat.of k (n ⟶ n)) f =
        G.map ((F.map f).app n) ≫ (e.hom.app m').app n :=
      (congr_app (e.hom.naturality f) n).symm
    rw [hf, G.map_zero, zero_comp] at h₂
    exact (cancel_epi ε.hom).1 (h₂.trans comp_zero.symm)
  have hid : (𝟙 n : n ⟶ n) ≠ 0 := fun h0 ↦ hn ((IsZero.iff_id_eq_zero n).2 h0)
  obtain ⟨φ, hφ⟩ := not_forall.1 fun h0 ↦ hid ((Module.forall_dual_apply_eq_zero_iff k _).1 h0)
  let d := Copower.desc (V := ModuleCat.of k (n ⟶ n)) (φ.smulRight (𝟙 m'))
  have h₂ : f ≫ Copower.ι (ModuleCat.of k (n ⟶ n)) m' (𝟙 n) ≫ d = 0 := by
    rw [← Copower.ι_mapRight_assoc, h₁, zero_comp, comp_zero]
  have h₃ : φ (𝟙 n) • f = 0 := by
    rw [← h₂, Copower.ι_desc, LinearMap.smulRight_apply, Linear.comp_smul, Category.comp_id]
  exact (smul_eq_zero.1 h₃).resolve_left hφ

end Faithful

open PrTensor Canon.Bridge.PrTensorCells BraidedDualizability.Objects
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

section Scalars

variable {A B : Type*} [Category* A] [Category* B] [MonoidalCategory A] [MonoidalCategory B]
  (F : A ⥤ B) [F.Monoidal] (e : 𝟙_ A ⟶ 𝟙_ A) (X : A)

/-- Monoidal functors carry left scalars to left scalars. -/
theorem leftScalar_obj :
    leftScalar (ε F ≫ F.map e ≫ η F) (F.obj X) = F.map (leftScalar e X) := by
  simp [leftScalar, Functor.LaxMonoidal.left_unitality, Functor.OplaxMonoidal.left_unitality]

/-- Monoidal functors carry right scalars to right scalars. -/
theorem rightScalar_obj :
    rightScalar (ε F ≫ F.map e ≫ η F) (F.obj X) = F.map (rightScalar e X) := by
  simp [rightScalar, Functor.LaxMonoidal.right_unitality, Functor.OplaxMonoidal.right_unitality]

end Scalars

variable {k : Type u} [Field k] {C D E : CentralAlg (BrTensCat.vect k) (BrTensCat.vect k)}

/-- If the unit of a product has only scalar central endomorphisms, then so has the unit of the
first factor, provided that the second factor is multifusion and not zero. -/
theorem exists_smul_eq_unit_of_product (T : TensCat.Product C.toTensCat D.toTensCat E.toTensCat)
    (hD : (alg D).IsMultifusion) (hD0 : ¬ IsZero (𝟙_ D.carrier))
    (hE : ∀ e : 𝟙_ E.carrier ⟶ 𝟙_ E.carrier, (∀ X, leftScalar e X = rightScalar e X) →
      ∃ a : k, a • 𝟙 (𝟙_ E.carrier) = e)
    (e : 𝟙_ C.carrier ⟶ 𝟙_ C.carrier) (he : ∀ X, leftScalar e X = rightScalar e X) :
    ∃ a : k, a • 𝟙 (𝟙_ C.carrier) = e := by
  have h := BraidedDualizability.isDeligneKellyProduct_iff.1 T.isDeligneKellyProduct
  have := h.isLocallyPresentable
  let e' : 𝟙_ (C.carrier × D.carrier) ⟶ 𝟙_ (C.carrier × D.carrier) := e ×ₘ 𝟙 (𝟙_ D.carrier)
  have he' (p : C.carrier × D.carrier) : leftScalar e' p = rightScalar e' p := by
    refine Prod.hom_ext (he p.1) ?_
    simp [leftScalar, rightScalar, e']
  let r := ε T.functor ≫ T.functor.map e' ≫ η T.functor
  let l₁ : 𝟭 E.carrier ⟶ 𝟭 E.carrier :=
    { app := leftScalar r
      naturality := fun X Y f => leftScalar_naturality r f }
  let l₂ : 𝟭 E.carrier ⟶ 𝟭 E.carrier :=
    { app := rightScalar r
      naturality := fun X Y f => rightScalar_naturality r f }
  have hr : l₁ = l₂ := h.natTrans_ext ⟨inferInstance, inferInstance, inferInstance⟩
    ⟨inferInstance, inferInstance, inferInstance⟩ fun x y =>
      (leftScalar_obj T.functor e' (x, y)).trans ((congrArg T.functor.map (he' (x, y))).trans
        (rightScalar_obj T.functor e' (x, y)).symm)
  obtain ⟨a, ha⟩ := hE r fun X => congr_app hr X
  have hb := h.isCocontinuousBilinear.cocontinuousLinear_right (𝟙_ D.carrier)
  have := hb.additive
  have := hb.linear
  have h₁ : T.functor.map e' = a • 𝟙 _ := by
    rw [← cancel_epi (ε T.functor), ← cancel_mono (η T.functor), Category.assoc]
    refine ha.symm.trans ?_
    simp
  have h₂ : ((Functor.curry.obj T.functor).flip.obj (𝟙_ D.carrier)).map (e - a • 𝟙 _) = 0 := by
    rw [Functor.map_sub, Functor.map_smul, CategoryTheory.Functor.map_id]
    exact sub_eq_zero.2 h₁
  obtain ⟨iD, hfD⟩ := hD
  let _ := iD.abelian
  have := C.toTensCat.isPrTensor.locallyPresentable
  have := PrTensorLemmas.hasColimits_of_isLocallyPresentable this
  have := PrTensorLemmas.hasColimits_of_isLocallyPresentable
    D.toTensCat.isPrTensor.locallyPresentable
  have : IsFinitelyPresentable.{u} (𝟙_ D.carrier) :=
    Canon.IsIndFiniteSemisimple.isFinitelyPresentable_unit k
      (Canon.IsIndMultifusionCategory.preservesColimits_tensorLeft (k := k))
      fun X hX => (Canon.IsIndMultifusionCategory.hasDuals_of_compact (k := k) X hX).2
  exact ⟨a, (sub_eq_zero.1 (eq_zero_of_map_app_eq_zero h hD0 h₂)).symm⟩

end FurtherProofs.WittPowers
