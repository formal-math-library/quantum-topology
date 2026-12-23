import Canon.Lemmas.TopologicalTheories.Fusion.OppositeEnd.Fusion
import Canon.Lemmas.FurtherTheory.FusionTwo.ConnectedRegular
import Canon.Lemmas.FurtherTheory.FusionTwo.MonoidalEquivalenceTrans
import Canon.Lemmas.FurtherTheory.FusionTwo.UnitInterchange
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Anisotropy.EndBraiding
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.ConnectedModel
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.ConnectedTransfer
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Duals
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.OppositeInterchange
import Canon.Lemmas.ShortProofs.HigherFusion.FiniteSemisimpleTransfer

/-!
# A connected fusion 2-category as endofunctors

A connected fusion 2-category is the suspension of the endomorphisms `B` of its unit. The module
categories over `B` with the reverse braiding are a fusion 2-category too, and the endofunctors of
its regular module, multiplied in the opposite order, have the endomorphisms `B` of the unit. So
they are the given 2-category.

## Main results

* `FurtherProofs.EmergentFermions.isFusionTwoCategory_regularEnd`: the endofunctors of the regular
  module of a fusion 2-category are a fusion 2-category.
* `FurtherProofs.EmergentFermions.exists_functor_of_areMonoidallyEquivalent`: the endomorphisms of
  the unit of a suspension of `B` are `B`.
* `FurtherProofs.EmergentFermions.exists_functor_regularEnd`: every small braided fusion category
  is the endomorphisms of the identity of a regular module.
* `FurtherProofs.EmergentFermions.exists_areMonoidallyEquivalent_oppEnd`: a connected fusion
  2-category is equivalent to the endofunctors of a regular module with the opposite product.
-/

universe w w' w₁ w₂ v₁ v₂ u₁ u₂ v u

open CategoryTheory Bicategory MonoidalCategory HigherFusion HigherFusion.Reduction
open FarTopology.Fusion FurtherTheory ModuleTwoCategory TensorCat Functor.LaxMonoidal
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section RegularEnd

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u₁}
  [Bicategory.{w₁, v₁} C] [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)]
  {MC : MonoidalBicategory C}

/-- The endofunctors of the regular module of a fusion 2-category are a fusion 2-category. -/
theorem isFusionTwoCategory_regularEnd (h : IsFusionTwoCategory k MC) :
    haveI := h.isLinear.toLocallyLinear
    haveI := isLinear_regular k h.isLinear
    IsFusionTwoCategory k (LinearModuleEnd.monoidal k (regular MC)) := by
  have := h.isLinear.toLocallyLinear
  have := isLinear_regular k h.isLinear
  have hf := h.isFiniteSemisimpleTwoCategory
  let r : (ModuleTwoFunctor.id (regular MC)).comp (ModuleTwoFunctor.id (regular MC)) ⟶
      ModuleTwoFunctor.id (regular MC) := ModuleTwoFunctor.leftUnitTransformation _
  obtain ⟨s, ⟨η⟩, ⟨ε⟩⟩ : Bicategory.IsEquivalence r :=
    ModuleTwoFunctor.isEquivalence_of_app _ fun c => isEquivalence_id c
  let R : FreeRetraction k (regular MC) :=
    ⟨ModuleTwoFunctor.id _, ModuleTwoFunctor.id _, isLinear_id k, isLinear_id k, s, r, ε.inv,
      ε.hom, ε.inv_hom_id⟩
  have hr : HasAdjoints R.retr :=
    ShortProofs.HigherFusion.hasAdjoints_of_isEquivalence ⟨s, ⟨η⟩, ⟨ε⟩⟩
  have hs : HasAdjoints R.sect :=
    ShortProofs.HigherFusion.hasAdjoints_of_isEquivalence ⟨r, ⟨ε.symm⟩, ⟨η.symm⟩⟩
  have hsr (m : C) : Bicategory.IsEquivalence (s.trans.app m ≫ r.trans.app m) :=
    IsEquivalence.of_iso ⟨ε.inv.1.as.app m, ε.hom.1.as.app m,
      congrArg (fun z => z.1.as.app m) ε.inv_hom_id,
      congrArg (fun z => z.1.as.app m) ε.hom_inv_id⟩ (isEquivalence_id m)
  have := h.simple_unit
  refine R.isFusionTwoCategory_linearEnd (J := MC.tensorUnit.unit) hf hs hr (fun m hm => ?_)
    (R.exists_dualPairs_linearEnd h.isLinear hf.hasAdjoints hr ⟨s, hsr, hsr⟩
      h.exists_rightDual hf hs)
  obtain ⟨g, -, ⟨e⟩⟩ := Bicategory.isEquivalence_app MC.tensorUnit.rightUnitor m
  exact ⟨m, MC.tensorUnit.rApp m, fun hz => hm ((isZero_comp_right k g hz).of_iso e.symm)⟩

end RegularEnd

section Delooping

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]
  {N : Type u₁} [Bicategory.{w₁, v₁} N] {MN : MonoidalBicategory N}
  (K : MonoidalHomomorphism (interchangeDelooping B) MN)

/-- **A monoidal homomorphism out of the delooping of `B` gives a monoidal functor from `B` to the
endomorphisms of the unit**, which takes the braiding to the interchange. -/
theorem exists_monoidal_unitEndFunctor :
    ∃ i : Functor.Monoidal (D := EndMonoidal MN.tensorUnit.unit) (unitEndFunctor K),
      ∀ (θ : MN.tensorUnit.lApp MN.tensorUnit.unit ≅ MN.tensorUnit.rApp MN.tensorUnit.unit)
        (X Y : B), i.μ X Y ≫ (unitEndFunctor K).map (β_ X Y).hom =
          (MN.tensorUnit.endSwap θ ((unitEndFunctor K).obj X) ((unitEndFunctor K).obj Y)).hom ≫
            i.μ Y X := by
  let U := (interchangeDelooping B).tensorUnit.unit
  let i₁ := Pseudofunctor.endFunctorMonoidal K.toPseudofunctor U
  let i₂ := Bicategory.Equivalence.endFunctorMonoidal K.ι
  let i := @Functor.Monoidal.instComp _ _ (instMonoidalCategoryHom U) _ _ _ _ _ _
    (K.toPseudofunctor.endFunctor U) K.ι.endFunctor i₁ i₂
  let j := @Functor.Monoidal.instComp _ _ _ _ _ (instMonoidalCategoryHom U) _ _ _
    (DeloopingPoints.ofBase (B := B)) (K.toPseudofunctor.endFunctor U ⋙ K.ι.endFunctor)
    DeloopingPoints.ofBaseMonoidal i
  refine ⟨j, fun θ X Y => ?_⟩
  let P := K.toPseudofunctor.endFunctor U ⋙ K.ι.endFunctor
  have e (X Y : B) : j.μ X Y = i.μ X Y :=
    (congrArg (i.μ X Y ≫ ·) (P.map_id _)).trans (Category.comp_id _)
  have h := UnitBraiding.map_endSwap K θ (θ := deloopTheta) X Y
  have hβ := congrArg (fun x => P.map x) (endSwap_deloop deloopTheta X Y)
  exact (congrArg₂ (· ≫ ·) (e X Y) hβ.symm).trans (h.trans (congrArg (_ ≫ ·) (e Y X).symm))

end Delooping

section Model

attribute [local instance] mopPreadditive mopLinear mopMonoidalPreadditive mopMonoidalLinear
  mopIsMultifusion

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {B : Type w} [Category.{w} B]
  [Preadditive B] [Linear k B] [MonoidalCategory B] [MonoidalPreadditive B] [MonoidalLinear k B]
  [BraidedCategory B] [TensorCat.IsFusion k B]
  (Pr : TensorCat.Suspension.Products.{w, w, w} k Bᴹᵒᵖ)

/-- The module categories over a braided fusion category are connected. -/
theorem exists_hom_products (X : SemisimpleModuleCat.{w, w} k Bᴹᵒᵖ)
    (hX : ¬ Limits.IsZero (𝟙 X)) :
    ∃ f : Pr.monoidalBicategory.tensorUnit.unit ⟶ X, ¬ Limits.IsZero f := by
  have := SemisimpleModuleCat.locallyLinear.{w, w} (k := k) (A := Bᴹᵒᵖ)
  obtain ⟨r, -, -⟩ := exists_pointRetraction_regular.{w, w, w} k Bᴹᵒᵖ X
  refine ⟨r.point, fun h => hX ((Limits.IsZero.iff_id_eq_zero _).2 ?_)⟩
  rw [← r.sec_ret, (isZero_comp_right k r.back h).eq_of_tgt r.sec 0, Limits.zero_comp]

/-- The endomorphisms of the unit of a monoidal 2-category equivalent to the module categories over
`B` are `B`, with the braiding as interchange. -/
theorem exists_functor_of_areMonoidallyEquivalent {N : Type u₁} [Bicategory.{w₁, v₁} N]
    [∀ a b : N, Preadditive (a ⟶ b)] [∀ a b : N, Linear k (a ⟶ b)] [LocallyLinear k N]
    {MN : MonoidalBicategory N} (hc : AreMonoidallyEquivalent k Pr.monoidalBicategory MN) :
    ∃ (Φ : B ⥤ EndMonoidal MN.tensorUnit.unit) (_ : Φ.Monoidal),
      Φ.IsEquivalence ∧ IsTensorFunctor k Φ ∧
      ∀ (θ : MN.tensorUnit.lApp MN.tensorUnit.unit ≅ MN.tensorUnit.rApp MN.tensorUnit.unit)
        (X Y : B), μ Φ X Y ≫ Φ.map (β_ X Y).hom =
          (MN.tensorUnit.endSwap θ (Φ.obj X) (Φ.obj Y)).hom ≫ μ Φ Y X := by
  have := SemisimpleModuleCat.locallyLinear.{w, w} (k := k) (A := Bᴹᵒᵖ)
  obtain ⟨-, E, i₀, -⟩ := exists_suspension_data k B Pr
  obtain ⟨H, hl, he⟩ := hc
  let K := MonoidalHomomorphism.ofData
    (SymBicatComp.compMonoidal E.toMonoidalHomomorphismData H.toMonoidalHomomorphismData)
    (MonoidalHomomorphismData.compMonoidal_hta1 _ _ E.hta1 H.hta1)
    (MonoidalHomomorphismData.compMonoidal_hta2 _ _ E.hta2 H.hta2)
  obtain ⟨i, hi⟩ := exists_monoidal_unitEndFunctor K
  let o := MonoidalSingleObj.star B
  have := Suspension.inclusion_mapFunctor_isEquivalence k B o o
  have hE := isEquivalence_mapFunctor_of_equivalence i₀ o o
  have hH := he.isBiequivalence.2 (E.obj o) (E.obj o)
  have hΦ := isEquivalence_unitEndFunctor K (@Functor.isEquivalence_trans _ _ _ _ _ _
    (E.toPseudofunctor.mapFunctor o o) (H.toPseudofunctor.mapFunctor _ _) hE hH)
  have hk : (unitEndFunctor K).Linear k :=
    linear_unitEndFunctor K (Bicategory.Equivalence.id _) fun t c => by
      have := hl.linear (E.obj o) (E.obj o)
      exact (congrArg (fun z => H.map₂ z) (map₂_eq_smul_of_equivalence i₀
        (inclusion_map₂_smul k c t))).trans ((H.mapFunctor _ _).map_smul c _)
  have := IsLocallyFinite.hasFiniteBiproducts k B
  have := Limits.hasBinaryBiproducts_of_finite_biproducts B
  have := Limits.preservesBinaryBiproducts_of_preservesBinaryProducts (unitEndFunctor K)
  have ha : (unitEndFunctor K).Additive := Functor.additive_of_preservesBinaryBiproducts _
  exact ⟨unitEndFunctor K, i, hΦ, @IsTensorFunctor.of_isEquivalence _ _ _ _ _ _ _ _ _ _ _ _
    (unitEndFunctor K) i ha hk hΦ, hi⟩

variable (k B) in
/-- **A small braided fusion category is the endomorphisms of the identity of a regular module**,
that of a fusion 2-category, with the braiding as interchange. -/
theorem exists_functor_regularEnd :
    ∃ (C : Type (w + 1)) (_ : Bicategory.{w, w} C) (_ : ∀ a b : C, Preadditive (a ⟶ b))
      (_ : ∀ a b : C, Linear k (a ⟶ b)) (MC : MonoidalBicategory C),
      IsFusionTwoCategory k MC ∧
      ∃ (_ : LocallyLinear k C) (_ : (regular MC).IsLinear k),
        IsFusionTwoCategory k (LinearModuleEnd.monoidal k (regular MC)) ∧
        (∀ X : LinearModuleEnd k (regular MC), ¬ Limits.IsZero (𝟙 X) →
          ∃ f : LinearModuleEnd.unit k (regular MC) ⟶ X, ¬ Limits.IsZero f) ∧
        ∃ (Φ : B ⥤ EndMonoidal (LinearModuleEnd.unit k (regular MC))) (_ : Φ.Monoidal),
          Φ.IsEquivalence ∧ IsTensorFunctor k Φ ∧
          ∀ (θ : (LinearModuleEnd.tensorUnit k (regular MC)).lApp
                (LinearModuleEnd.unit k (regular MC)) ≅
              (LinearModuleEnd.tensorUnit k (regular MC)).rApp
                (LinearModuleEnd.unit k (regular MC))) (X Y : B),
            μ Φ X Y ≫ Φ.map (β_ X Y).hom =
              ((LinearModuleEnd.tensorUnit k (regular MC)).endSwap θ
                (Φ.obj X) (Φ.obj Y)).hom ≫ μ Φ Y X := by
  have := TensorCat.IsLocallyFinite.isIdempotentComplete k B
  obtain ⟨Pr⟩ := TensorCat.Suspension.nonempty_products.{w, w, w} k B
  obtain ⟨-, -, -, -, -, -, -, h⟩ := exists_suspension_data k B Pr
  have := h.isLinear.toLocallyLinear
  have := isLinear_regular k h.isLinear
  have hR := isFusionTwoCategory_regularEnd h
  have := hR.isLinear.toLocallyLinear
  have hc := areMonoidallyEquivalent_regularEnd h (exists_hom_products Pr)
  refine ⟨_, inferInstance, inferInstance, inferInstance, Pr.monoidalBicategory, h, inferInstance,
    inferInstance, hR, exists_hom_of_areMonoidallyEquivalent hc (exists_hom_products Pr), ?_⟩
  exact exists_functor_of_areMonoidallyEquivalent Pr hc

end Model

section Swap

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)

/-- The interchange in the opposite product is the inverse of the interchange. -/
theorem endSwap_oppEnd
    (θ : (OppEnd.monoidal k A).tensorUnit.lApp (OppEnd.monoidal k A).tensorUnit.unit ≅
      (OppEnd.monoidal k A).tensorUnit.rApp (OppEnd.monoidal k A).tensorUnit.unit)
    (θ' : (LinearModuleEnd.tensorUnit k A).lApp (LinearModuleEnd.unit k A) ≅
      (LinearModuleEnd.tensorUnit k A).rApp (LinearModuleEnd.unit k A))
    (f g : LinearModuleEnd.unit k A ⟶ LinearModuleEnd.unit k A) :
    ((OppEnd.monoidal k A).tensorUnit.endSwap θ f g).hom =
      ((LinearModuleEnd.tensorUnit k A).endSwap θ' g f).inv := by
  refine InducedBicategory.hom₂_ext (Subtype.ext
    (Pseudofunctor.StrongTrans.homCategory.ext fun m => (endSwap_oppEnd_app k A θ f g m).trans ?_))
  let x := (LinearModuleEnd.tensorUnit k A).endSwap θ' g f
  have h : component m x.hom ≫ component m x.inv = 𝟙 _ := congrArg (component m) x.hom_inv_id
  exact (cancel_epi (f.hom.trans.naturality (g.hom.trans.app m)).hom).1 ((Iso.hom_inv_id _).trans
    (h.symm.trans (congrArg (· ≫ _) (endSwap_app k A θ' g f m))))

end Swap

section Final

attribute [local instance] mopPreadditive mopLinear mopMonoidalPreadditive mopMonoidalLinear
  mopIsMultifusion

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {D : Type u} [Bicategory.{w', v} D]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)] {MD : MonoidalBicategory D}

/-- **A connected fusion 2-category is equivalent to the endofunctors, with the opposite product, of
the regular module of another one.** -/
theorem exists_areMonoidallyEquivalent_oppEnd (hD : IsFusionTwoCategory k MD)
    (hconn : ∀ d : D, ¬ Limits.IsZero (𝟙 d) → ∃ f : MD.tensorUnit.unit ⟶ d, ¬ Limits.IsZero f) :
    ∃ (C : Type (w + 1)) (_ : Bicategory.{w, w} C) (_ : ∀ a b : C, Preadditive (a ⟶ b))
      (_ : ∀ a b : C, Linear k (a ⟶ b)) (MC : MonoidalBicategory C),
      IsFusionTwoCategory k MC ∧
      ∃ (_ : LocallyLinear k C) (_ : (regular MC).IsLinear k),
        IsFusionTwoCategory k (OppEnd.monoidal k (regular MC)) ∧
        AreMonoidallyEquivalent k MD (OppEnd.monoidal k (regular MC)) := by
  have := hD.isLinear.toLocallyLinear
  obtain ⟨θ⟩ := nonempty_unitorsIso MD
  have hF := isFusion_endUnit hD
  let := UnitBraiding.endSwapBraided MD.tensorUnit θ
  obtain ⟨B, iC, iP, iL, iM, iβ, hB, Φ, iΦ, hΦ, hΦe⟩ :=
    exists_isBraidedEquivalent_small k (EndMonoidal MD.tensorUnit.unit)
  have : MonoidalPreadditive B := hB.monoidalPreadditiveB
  have : MonoidalLinear k B := hB.monoidalLinear
  obtain ⟨Pr⟩ := TensorCat.Suspension.nonempty_products.{w, w, w} k B
  obtain ⟨C, _, _, _, MC, h, _, _, hR, hc, Ψ, iΨ, hΨe, hΨ, hs⟩ :=
    @exists_functor_regularEnd k _ _ _ B _ _ _ _ _ _ (reverseBraiding B) _
  let Ψ' : B ⥤ EndMonoidal (OppEnd.monoidal k (regular MC)).tensorUnit.unit := Ψ
  let _ : Ψ'.Monoidal := iΨ
  have : Ψ'.IsEquivalence := hΨe
  have hO := OppEnd.isFusionTwoCategory hR
  have := hO.isLinear.toLocallyLinear
  obtain ⟨θ₁⟩ := nonempty_unitorsIso (LinearModuleEnd.monoidal k (regular MC))
  obtain ⟨θ₂⟩ := nonempty_unitorsIso (OppEnd.monoidal k (regular MC))
  refine ⟨C, inferInstance, inferInstance, inferInstance, MC, h, inferInstance, inferInstance, hO,
    areMonoidallyEquivalent_trans (areMonoidallyEquivalent_symm k
      (areMonoidallyEquivalent_products hD hconn Pr θ Φ hΦ fun X Y =>
        Functor.LaxBraided.braided X Y))
      (areMonoidallyEquivalent_products hO hc Pr θ₂ Ψ' hΨ fun X Y => ?_)⟩
  refine Eq.trans ((Iso.eq_inv_comp _).2 ?_)
    (congrArg (· ≫ μ Ψ Y X) (endSwap_oppEnd k (regular MC) θ₂ θ₁ (Ψ.obj X) (Ψ.obj Y)).symm)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Ψ.map (β_ X Y).hom)
    (hs θ₁ Y X).symm).trans ((Category.assoc _ _ _).trans ?_))
  exact (congrArg (μ Ψ Y X ≫ ·) ((Ψ.map_comp _ _).symm.trans ((congrArg Ψ.map
    (β_ X Y).inv_hom_id).trans (Ψ.map_id _)))).trans (Category.comp_id _)

end Final

end FurtherProofs.EmergentFermions
end
