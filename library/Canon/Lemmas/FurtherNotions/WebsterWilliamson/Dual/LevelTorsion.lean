import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Adic.SystemImage
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.GroupSections
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.SquareMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.TensorFunctors
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.TorsionComplexes
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedSingle
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.DirectImage

/-!
# Operations on torsion complexes

Twists, shifts, tensor products, inverse images and direct images of torsion complexes on quotient
stacks are torsion complexes.

## Main results

* `WebsterWilliamson.isLevelTorsion_singleFunctor`: the torsion sheaves.
* `WebsterWilliamson.IsLevelTorsion.unitTwist`, `WebsterWilliamson.IsLevelTorsion.sheafTensor`
* `WebsterWilliamson.IsLevelTorsion.inverseImage`, `WebsterWilliamson.IsLevelTorsion.directImage`
-/

open CategoryTheory DerivedCategory Limits Opposite FurtherNotions.WebsterWilliamson
open StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open QuotientStack Charts

/-- A transformation of functors that are compatible with a left adjoint vanishes on the image of an
object under the right adjoint if it vanishes on the object. -/
theorem app_rightAdjoint_eq_zero {D D' : Type*} [Category* D] [Category* D'] [HasZeroMorphisms D]
    [HasZeroMorphisms D'] {L : D ⥤ D'} {R : D' ⥤ D} [L.PreservesZeroMorphisms] (adj : L ⊣ R)
    {F G : D ⥤ D} {F' G' : D' ⥤ D'} {σ : F ⟶ G} {σ' : F' ⟶ G'} (e : F ⋙ L ≅ L ⋙ F')
    (i : G ⋙ L ≅ L ⋙ G') (h : ∀ X, L.map (σ.app X) ≫ i.hom.app X = e.hom.app X ≫ σ'.app (L.obj X))
    (δ : G ≅ 𝟭 D) (δ' : G' ≅ 𝟭 D') {N : D'} (hN : σ'.app N = 0) : σ.app (R.obj N) = 0 := by
  let a : L ≅ L := Functor.isoWhiskerRight δ.symm L ≪≫ i ≪≫ Functor.isoWhiskerLeft L δ'
  let x : F.obj (R.obj N) ⟶ R.obj N := σ.app (R.obj N) ≫ δ.hom.app (R.obj N)
  have h₁ : L.map (σ.app (R.obj N)) ≫ i.hom.app (R.obj N) ≫ G'.map (adj.counit.app N) = 0 := by
    rw [← Category.assoc, h, Category.assoc]
    refine (congrArg (_ ≫ ·) ((σ'.naturality (adj.counit.app N)).symm.trans
      ((congrArg (_ ≫ ·) hN).trans comp_zero))).trans comp_zero
  have h₂ : L.map (δ.hom.app (R.obj N)) ≫ a.hom.app (R.obj N) =
      i.hom.app (R.obj N) ≫ δ'.hom.app (L.obj (R.obj N)) := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans (Category.id_comp _))
    exact (L.map_comp _ _).symm.trans ((congrArg L.map (δ.hom_inv_id_app _)).trans (L.map_id _))
  have h₃ : a.hom.app _ ≫ L.map x ≫ adj.counit.app N = 0 := by
    have key {X Y Z W U V T M : D'} {p : X ⟶ Y} {q : X ⟶ Z} {r : Y ⟶ W} {s : Z ⟶ W} {c : W ⟶ U}
        {f : X ⟶ V} {g : V ⟶ Z} {j : V ⟶ T} {d : T ⟶ W} {l : T ⟶ M} {m : M ⟶ U} (h₁ : f ≫ j ≫ l = 0)
        (h₂ : g ≫ s = j ≫ d) (h₃ : q ≫ s = p ≫ r) (h₄ : q = f ≫ g) (h₅ : l ≫ m = d ≫ c) :
        p ≫ r ≫ c = 0 := by
      rw [← reassoc_of% h₃, h₄, Category.assoc, reassoc_of% h₂, ← h₅, ← Category.assoc j,
        ← Category.assoc, h₁, zero_comp]
    exact key h₁ h₂ (a.hom.naturality x) (L.map_comp _ _) (δ'.hom.naturality (adj.counit.app N))
  have h₄ : x = 0 := (adj.homEquiv _ _).symm.injective <| by
    rw [adj.homEquiv_counit, adj.homEquiv_counit, L.map_zero, zero_comp]
    exact (cancel_epi (a.hom.app _)).1 (h₃.trans comp_zero.symm)
  exact (cancel_mono (δ.hom.app (R.obj N))).1 (h₄.trans zero_comp.symm)

section Killed

variable {C D : Type 1} [Category.{0} C] [Category.{0} D] [EssentiallySmall.{0} C]
  [EssentiallySmall.{0} D] {J : GrothendieckTopology C} {K : GrothendieckTopology D} {ℓ : ℕ}
  [Fact ℓ.Prime] [HasDerivedCategory (Sheaf J (ModuleCat.{0} ℤ_[ℓ]))]
  [HasDerivedCategory (Sheaf K (ModuleCat.{0} ℤ_[ℓ]))]
  {I : Cᵒᵖ ⥤ ModuleCat.{0} ℤ} [IsTorsionFree ℓ I] {σ : I ⟶ (Functor.const _).obj (.of ℤ ℤ)}
  {I' : Dᵒᵖ ⥤ ModuleCat.{0} ℤ} [IsTorsionFree ℓ I'] {σ' : I' ⟶ (Functor.const _).obj (.of ℤ ℤ)}
  {H : Sheaf J (ModuleCat.{0} ℤ_[ℓ]) ⥤ Sheaf K (ModuleCat.{0} ℤ_[ℓ])} [H.Additive]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  (e : H ⋙ (groupTensor K ℓ).obj I' ≅ (groupTensor J ℓ).obj I ⋙ H)
  (i : H ⋙ (groupTensor K ℓ).obj _ ≅ (groupTensor J ℓ).obj _ ⋙ H)
  (h : ∀ N, ((groupTensor K ℓ).map σ').app (H.obj N) ≫ i.hom.app N =
    e.hom.app N ≫ H.map (((groupTensor J ℓ).map σ).app N))

include h

theorem map_groupTensor_app (X : Plus (Sheaf J (ModuleCat.{0} ℤ_[ℓ]))) :
    H.mapDerivedPlus.map ((NatTrans.mapDerivedPlus ((groupTensor J ℓ).map σ)).app X) ≫
        (Functor.mapDerivedPlusSquare _ _ _ _ i.symm).hom.app X =
      (Functor.mapDerivedPlusSquare _ _ _ _ e.symm).hom.app X ≫
        (NatTrans.mapDerivedPlus ((groupTensor K ℓ).map σ')).app (H.mapDerivedPlus.obj X) :=
  map_mapDerivedPlus_app e.symm i.symm (fun X ↦ (Iso.comp_inv_eq (i.app X)).2
    (Eq.trans ((Iso.eq_inv_comp (e.app X)).2 (h X).symm) (Category.assoc _ _ _).symm)) X

/-- An exact functor that is compatible with the tensor products preserves killed complexes. -/
theorem IsKilled.map {N : Plus (Sheaf J (ModuleCat.{0} ℤ_[ℓ]))} (hN : IsKilled J ℓ σ N) :
    IsKilled K ℓ σ' (H.mapDerivedPlus.obj N) := by
  refine (cancel_epi ((Functor.mapDerivedPlusSquare _ _ _ _ e.symm).hom.app N)).1 ?_
  refine (map_groupTensor_app e i h N).symm.trans (Eq.trans ?_ comp_zero.symm)
  exact (congrArg (· ≫ _) ((congrArg H.mapDerivedPlus.map hN).trans (Functor.map_zero _ _ _))).trans
    zero_comp

/-- So does the derived functor of a right adjoint of such a functor. -/
theorem IsKilled.rightAdjoint {V : Sheaf K (ModuleCat.{0} ℤ_[ℓ]) ⥤ Sheaf J (ModuleCat.{0} ℤ_[ℓ])}
    [V.Additive] (adj : H ⊣ V) {N : Plus (Sheaf K (ModuleCat.{0} ℤ_[ℓ]))}
    (hN : IsKilled K ℓ σ' N) : IsKilled J ℓ σ (V.rightDerivedFunctorPlus.obj N) :=
  app_rightAdjoint_eq_zero adj.derivedPlus _ _ (map_groupTensor_app e i h)
    (NatIso.mapDerivedPlus (exists_groupTensor_const_iso J ℓ).choose ≪≫ Functor.mapDerivedPlusId _)
    (NatIso.mapDerivedPlus (exists_groupTensor_const_iso K ℓ).choose ≪≫ Functor.mapDerivedPlusId _)
    hN

end Killed

/-- A transformation of exact functors that vanishes on an object, on complexes. -/
theorem mapDerivedPlus_app_single_eq_zero {A B : Type*} [Category* A] [Category* B] [Abelian A]
    [Abelian B] [HasDerivedCategory A] [HasDerivedCategory B] {F G : A ⥤ B} [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] {α : F ⟶ G} {V : A} (h : α.app V = 0) :
    (NatTrans.mapDerivedPlus α).app ((Plus.singleFunctor A 0).obj V) = 0 := by
  refine (cancel_mono ((singlePlusIso G).hom.app V)).1 ?_
  refine (mapDerivedPlus_app_comp_singlePlusIso V α).trans (Eq.trans ?_ zero_comp.symm)
  rw [h, Functor.map_zero, comp_zero]

variable {k F : Type} [Field k] [Fintype k] [Field F] [Algebra k F] [Algebra.IsAlgebraic k F]
  {S T : QuotientStack k} {ℓ : ℕ} [Fact ℓ.Prime]

/-- The sheaves that `ℓ ^ m` kills on charts of level `m`. -/
theorem isLevelTorsion_singleFunctor {M : WeilSheaf S F ℤ_[ℓ]}
    (hM : ∀ p (n : M.obj.obj p), (ℓ : ℤ_[ℓ]) ^ p.unop.level • n = 0) :
    IsLevelTorsion ℓ ((Plus.singleFunctor _ 0).obj M) := by
  refine mapDerivedPlus_app_single_eq_zero ?_
  obtain ⟨e, he⟩ := exists_groupTensor_const_iso (etaleTopology S F) ℓ
  refine (cancel_mono (e.hom.app M)).1 (Eq.trans (groupTensor_hom_ext (g := 0) fun p i n ↦ ?_)
    zero_comp.symm)
  let m : ℤ := (levelIdealι F S ℓ).app p i
  have h : (m : ℤ_[ℓ]) • n = 0 := by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 i.2
    rw [show m = c * ℓ ^ p.unop.level from hc.symm, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
      mul_smul, hM, smul_zero]
  exact (congrArg ((e.hom.app M).hom.app p) (groupTensor_map_groupSection (N := M)
    (levelIdealι F S ℓ) i n)).trans ((he M p m n).trans h)

section InverseImage

variable {φ : Map T S} (hφ : φ.IsSmooth)

/-- The inverse image of a tensor product with a presheaf of groups. -/
def inverseImageTensorIso (M : (Chart S F)ᵒᵖ ⥤ ModuleCat.{0} ℤ) :
    inverseImage hφ ℤ_[ℓ] ⋙ (groupTensor (etaleTopology T F) ℓ).obj ((chartMap hφ).op ⋙ M) ≅
      (groupTensor (etaleTopology S F) ℓ).obj M ⋙ inverseImage hφ ℤ_[ℓ] :=
  pulledTensorIso _ _ (chartMap hφ) (M ⋙ ModuleCat.extendScalars (Int.castRingHom ℤ_[ℓ]))

theorem map_comp_inverseImageTensorIso {M M' : (Chart S F)ᵒᵖ ⥤ ModuleCat.{0} ℤ} (f : M ⟶ M')
    (N : WeilSheaf S F ℤ_[ℓ]) :
    ((groupTensor (etaleTopology T F) ℓ).map (Functor.whiskerLeft (chartMap hφ).op f)).app
        ((inverseImage hφ ℤ_[ℓ]).obj N) ≫ (inverseImageTensorIso hφ M').hom.app N =
      (inverseImageTensorIso hφ M).hom.app N ≫
        (inverseImage hφ ℤ_[ℓ]).map (((groupTensor (etaleTopology S F) ℓ).map f).app N) :=
  map_comp_pulledTensorIso (chartMap hφ)
    (Functor.whiskerRight f (ModuleCat.extendScalars (Int.castRingHom ℤ_[ℓ]))) N

end InverseImage

variable {N N' : WeilComplex S F ℓ} (hN : IsLevelTorsion ℓ N)

include hN

theorem IsLevelTorsion.of_iso (e : N ≅ N') : IsLevelTorsion ℓ N' := by
  let σ := NatTrans.mapDerivedPlus ((groupTensor (etaleTopology S F) ℓ).map (levelIdealι F S ℓ))
  exact (cancel_mono (((groupTensor (etaleTopology S F) ℓ).obj _).mapDerivedPlus.map e.inv)).1
    ((σ.naturality e.inv).symm.trans ((congrArg (_ ≫ ·) hN).trans
      (comp_zero.trans zero_comp.symm)))

theorem IsLevelTorsion.shift (n : ℤ) : IsLevelTorsion ℓ (N⟦n⟧) := by
  let σ := NatTrans.mapDerivedPlus ((groupTensor (etaleTopology S F) ℓ).map (levelIdealι F S ℓ))
  refine (cancel_mono ((((groupTensor (etaleTopology S F) ℓ).obj _).mapDerivedPlus.commShiftIso
    n).hom.app N)).1 ((NatTrans.shift_app_comm σ n N).symm.trans ?_)
  exact (congrArg (_ ≫ ·) ((congrArg (shiftFunctor _ n).map hN).trans
    (Functor.map_zero _ _ _))).trans (comp_zero.trans zero_comp.symm)

theorem IsLevelTorsion.unitTwist (u : ℤ_[ℓ]ˣ) :
    IsLevelTorsion ℓ ((Charts.unitTwist S F u).mapDerivedPlus.obj N) :=
  hN.map (tensorTwistIso _ u) (tensorTwistIso _ u) fun _ ↦ map_comp_tensorTwistIso u _

theorem IsLevelTorsion.sheafTensor (Q : (Chart S F)ᵒᵖ ⥤ ModuleCat.{0} ℤ_[ℓ])
    [∀ X, Module.Flat ℤ_[ℓ] (Q.obj X)] : IsLevelTorsion ℓ
      (((WebsterWilliamson.sheafTensor (etaleTopology S F) ℤ_[ℓ]).obj Q).mapDerivedPlus.obj N) :=
  hN.map (sheafTensorComm _ Q _) (sheafTensorComm _ Q _) (map_comp_sheafTensorComm Q _)

theorem IsLevelTorsion.inverseImage {φ : Map T S} (hφ : φ.IsSmooth) :
    IsLevelTorsion ℓ ((QuotientStack.inverseImage (F := F) hφ ℤ_[ℓ]).mapDerivedPlus.obj N) :=
  hN.map (σ' := levelIdealι F T ℓ) (inverseImageTensorIso hφ (levelIdeal F S ℓ))
    (inverseImageTensorIso hφ ((Functor.const _).obj (.of ℤ ℤ)))
    (map_comp_inverseImageTensorIso hφ (levelIdealι F S ℓ))

theorem IsLevelTorsion.directImage {φ : Map S T} (hφ : φ.IsSmooth) :
    IsLevelTorsion ℓ ((QuotientStack.inverseImage
      (F := F) hφ ℤ_[ℓ]).rightAdjoint.rightDerivedFunctorPlus.obj N) :=
  IsKilled.rightAdjoint (σ' := levelIdealι F S ℓ) (inverseImageTensorIso hφ (levelIdeal F T ℓ))
    (inverseImageTensorIso hφ ((Functor.const _).obj (.of ℤ ℤ)))
    (map_comp_inverseImageTensorIso hφ (levelIdealι F T ℓ)) (Adjunction.ofIsLeftAdjoint _) hN

end WebsterWilliamson
