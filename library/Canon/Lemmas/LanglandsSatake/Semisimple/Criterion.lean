/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CategoryTheory.FibreFunctor.Antipode
import Canon.Lemmas.CategoryTheory.FibreFunctor.InfinitesimalAutomorphism
import Canon.Lemmas.CategoryTheory.FibreFunctor.MonoidalComparison
import Canon.Lemmas.CategoryTheory.FibreFunctor.Neutral
import Canon.Lemmas.CategoryTheory.FibreFunctor.Symmetry
import Canon.Lemmas.CategoryTheory.FibreFunctor.TorusMap
import Canon.Lemmas.LanglandsSatake.Semisimple.Connected
import Canon.Lemmas.LanglandsSatake.Semisimple.Dominance
import Canon.Lemmas.LanglandsSatake.Semisimple.FiniteLength
import Canon.Lemmas.LanglandsSatake.Semisimple.SemisimpleQuotient
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Semisimplicity from a graded fibre functor

A category with the data of `LanglandsSatake.GradedFibreData` is semisimple. Its Tannakian group is
connected, so by Chevalley's theorem its semisimple representations are those of a reductive
quotient; there a simple object whose highest weight lies in the cone is a constituent of
`ᘁW ⊗ W` for some simple `W`, and `W` has no self-extensions.

## Main results

* `LanglandsSatake.GradedFibreData.exists_torus`: the torus of the weights, and connectedness.
* `LanglandsSatake.GradedFibreData.exists_ne_zero_tensor`: the constituent.
* `LanglandsSatake.GradedFibreData.isSemisimpleCategory`: the criterion.
-/

noncomputable section

universe w v u

open CategoryTheory MonoidalCategory Limits CategoryTheory.FibreFunctor

namespace LanglandsSatake

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type w} [Field k] [CharZero k] [IsAlgClosed k]
  {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  {X : Type w} [AddCommGroup X] [DecidableEq X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {I : Type w} {S : WeightSystem I X} {F : C ⥤ ModuleCat.{w} k} [F.Additive] [F.Linear k]
  [F.Faithful] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [∀ Y, Module.Finite k (F.obj Y)]

section Rigid

variable [BraidedCategory C] [RightRigidCategory C] [F.Braided]

omit [Module.Finite ℤ X] in
/-- **The torus of the weights.** The Tannakian group is connected, as only the unit is a simple
object of weight zero alone. -/
theorem GradedFibreData.exists_torus (D : GradedFibreData S F) :
    ∃ φ : CoendCoalgebra F →ₐc[k] AddMonoidAlgebra k X,
      (∀ (Y : C) (a : X), FDComod.weightSpace φ (comoduleObj F Y) a = D.weight Y a) ∧
        ∀ e : CoendCoalgebra F, IsIdempotentElem e → e = 0 ∨ e = 1 := by
  let T := toComodule F
  have : T.IsEquivalence := toComodule_isEquivalence F
  obtain ⟨φ, hφ⟩ := exists_torusMap F D.weight D.isInternal D.map_mem D.tensor_mem D.unit_mem
  have hwt : ∀ (Y : C) (a : X), FDComod.weightSpace φ (comoduleObj F Y) a = D.weight Y a :=
    fun Y a => FDComod.weightSpace_eq_of_isInternal φ (comoduleObj F Y) (D.weight Y)
      (D.isInternal Y) (fun c v hv => hφ Y c v hv) a
  have hFone : Module.finrank k (F.obj (𝟙_ C)) = 1 := by
    rw [← (unitImageEquiv F).finrank_eq]
    exact Module.finrank_self k
  have hsimple1 : Simple (𝟙_ C) := by
    have : Simple (T.obj (𝟙_ C)) :=
      FDComod.simple_of_finrank_eq_one (comoduleObj F (𝟙_ C)) hFone
    exact (CategoryTheory.simple_obj_iff T _).1 this
  -- only the unit is a simple object of weight zero alone, so the group is connected
  have hspan : ∀ Y : C, D.weight Y 0 = ⊤ → ∀ χ, D.weight Y χ ≠ ⊥ → χ = 0 := by
    intro Y hY χ hχ
    by_contra hne
    exact hχ (disjoint_top.1 (hY ▸
      (D.isInternal Y).submodule_iSupIndep.pairwiseDisjoint hne))
  have hone0 : D.weight (𝟙_ C) 0 = ⊤ := eq_top_iff.2 fun x _ => by
    rw [eq_unitDual_smul F x]
    exact Submodule.smul_mem _ _ D.unit_mem
  have hzero : ∀ Y : C, Simple Y → D.weight Y 0 = ⊤ → Nonempty (Y ≅ D.simpleObject 0) := by
    intro Y _ hY0
    obtain ⟨μ, hμ, ⟨i⟩⟩ := D.exists_iso Y inferInstance
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (D.weight_top μ hμ)
    have hnz : (F.map i.inv).hom x ≠ 0 := fun h => hx0 <| by
      have hid := congrArg (fun q => (ModuleCat.Hom.hom (F.map q)) x) i.inv_hom_id
      simp only [F.map_comp, F.map_id] at hid
      refine hid.symm.trans ?_
      change (F.map i.hom).hom ((F.map i.inv).hom x) = 0
      rw [h, map_zero]
    obtain rfl :=
      hspan Y hY0 μ ((Submodule.ne_bot_iff _).2 ⟨_, D.map_mem _ _ i.inv μ x hx, hnz⟩)
    exact ⟨i⟩
  have htriv : ∀ Z : FDComod k (CoendCoalgebra F), Simple Z →
      FDComod.weightSpace φ Z 0 = ⊤ → ∀ z : Z, Z.coact z = z ⊗ₜ[k] 1 := by
    intro Z hZ hZ0 z
    let e := T.objObjPreimageIso Z
    have : Simple (T.obj (T.objPreimage Z)) := Simple.of_iso e
    have hY := (CategoryTheory.simple_obj_iff T _).1 this
    have htopY : D.weight (T.objPreimage Z) 0 = ⊤ := eq_top_iff.2 fun x _ => by
      have hid : FDComod.Hom.toLinearMap e.inv (FDComod.Hom.toLinearMap e.hom x) = x := by
        have h := congrArg FDComod.Hom.toLinearMap e.hom_inv_id
        rw [FDComod.toLinearMap_comp, FDComod.toLinearMap_id] at h
        exact LinearMap.congr_fun h x
      rw [← hwt]
      exact hid ▸ SatakeCategory.map_mem_weightSpace φ e.inv
        (hZ0.symm ▸ (Submodule.mem_top : FDComod.Hom.toLinearMap e.hom x ∈ ⊤))
    obtain ⟨i⟩ := hzero _ hY htopY
    obtain ⟨j⟩ := hzero _ hsimple1 hone0
    let g : Z ≅ FDComod.unitObj k (CoendCoalgebra F) :=
      e.symm ≪≫ T.mapIso (i ≪≫ j.symm) ≪≫ (toComoduleUnitIso F).symm
    have hz : FDComod.Hom.toLinearMap g.inv (FDComod.Hom.toLinearMap g.hom z) = z := by
      rw [← LinearMap.comp_apply, ← FDComod.toLinearMap_comp, g.hom_inv_id,
        FDComod.toLinearMap_id, LinearMap.id_apply]
    conv_lhs => rw [← hz]
    rw [FDComod.Hom.comm_apply, FDComod.unitObj_coact_apply, LinearMap.rTensor_tmul, hz]
  have : UniqueSums X :=
    (Module.Free.chooseBasis ℤ X).repr.toAddEquiv.uniqueSums_iff.mpr inferInstance
  exact ⟨φ, hwt, eq_zero_or_one_of_torus φ htriv⟩

/-- **A simple object whose highest weight lies in the cone is a constituent of `ᘁW ⊗ W`** for
some simple `W`. -/
theorem GradedFibreData.exists_ne_zero_tensor [Fintype I] (D : GradedFibreData S F) {m : X}
    (hm : m ∈ S.dominant) (hmc : m ∈ S.cone) :
    ∃ a ∈ S.dominant, ∃ p : D.simpleObject a ⊗ D.simpleObject m ⟶ D.simpleObject a, p ≠ 0 := by
  classical
  have := monoidalPreadditive_of_faithful F
  let T := toComodule F
  have : T.IsEquivalence := toComodule_isEquivalence F
  obtain ⟨φ, hwt, hH⟩ := D.exists_torus
  obtain ⟨l, hl, hlN⟩ :=
    exists_lieAlgebra_act_eq F D.derivation D.derivation_natural D.derivation_tensor
  have hmapwt : ∀ {M N : FDComod k (CoendCoalgebra F)} (g : M ⟶ N) {a : X} {x : M},
      x ∈ FDComod.weightSpace φ M a → FDComod.Hom.toLinearMap g x ∈ FDComod.weightSpace φ N a :=
    fun g _ _ hx => SatakeCategory.map_mem_weightSpace φ g hx
  have hdegH : ∀ (M : FDComod k (CoendCoalgebra F)) (a : X), ∀ x ∈ FDComod.weightSpace φ M a,
      FDComod.act l.ofConv M x ∈
        ⨆ (c : X) (_ : D.degree c = D.degree a + 2), FDComod.weightSpace φ M c := by
    intro M a x hx
    let e := T.objObjPreimageIso M
    let Y := T.objPreimage M
    let g := FDComod.Hom.toLinearMap e.hom
    obtain ⟨x₀, rfl⟩ := ((FDComod.isIso_iff_bijective_toLinearMap e.hom).1 inferInstance).2 x
    have hx₀ : x₀ ∈ D.weight Y a := by
      have h := hmapwt e.inv hx
      have hid := congrArg (fun q => FDComod.Hom.toLinearMap q x₀) e.hom_inv_id
      simp only [FDComod.toLinearMap_comp, FDComod.toLinearMap_id, LinearMap.comp_apply,
        LinearMap.id_apply] at hid
      rw [hid] at h
      exact (hwt Y a).le h
    have hc : FDComod.act l.ofConv M (g x₀) = g (D.derivation Y x₀) :=
      ((LinearMap.congr_fun (FDComod.act_comm l.ofConv e.hom) x₀).symm).trans
        (congrArg g (hlN Y x₀))
    refine (congrArg (· ∈ _) hc).mpr ?_
    have hle : (⨆ (c : X) (_ : D.degree c = D.degree a + 2), D.weight Y c) ≤ Submodule.comap g
        (⨆ (c : X) (_ : D.degree c = D.degree a + 2), FDComod.weightSpace φ M c) :=
      iSup₂_le fun c hc y hy => Submodule.mem_iSup_of_mem c
        (Submodule.mem_iSup_of_mem hc (hmapwt e.hom ((hwt Y c).ge hy)))
    exact hle (D.derivation_degree Y a x₀ hx₀)
  -- the semisimple quotient
  obtain ⟨A, _, _, f, hf, hss, hlift⟩ := exists_semisimple_quotientGroup (k := k) hH
  let K := FDComod.corestrict f.toCoalgHom
  let φA : A →ₐc[k] AddMonoidAlgebra k X := φ.comp f
  have hwA : ∀ (M : FDComod k A) (a : X),
      FDComod.weightSpace φA M a = FDComod.weightSpace φ (K.obj M) a := fun M a => by
    refine SetLike.ext fun x => ?_
    refine Iff.trans FDComod.mem_weightSpace (Iff.trans ?_ FDComod.mem_weightSpace.symm)
    change _ ↔
      φ.toCoalgHom.toLinearMap.lTensor M (f.toCoalgHom.toLinearMap.lTensor M (M.coact x)) = _
    rw [← LinearMap.lTensor_comp_apply]
    rfl
  have hex : ∀ μ, ∃ Z : FDComod k A,
      μ ∈ S.dominant → Simple Z ∧ Nonempty (K.obj Z ≅ T.obj (D.simpleObject μ)) := by
    intro μ
    by_cases hμ : μ ∈ S.dominant
    · have := D.simple μ hμ
      obtain ⟨Z, hZ, hiso⟩ := hlift _ (CategoryTheory.simple_obj T (D.simpleObject μ))
      exact ⟨Z, fun _ => ⟨hZ, hiso⟩⟩
    · exact ⟨FDComod.unitObj k A, fun h => absurd h hμ⟩
  choose L hL using hex
  have hiso : ∀ μ, μ ∈ S.dominant → Iso (K.obj (L μ)) (T.obj (D.simpleObject μ)) :=
    fun μ hμ => (hL μ hμ).2.some
  have hne : ∀ μ (hμ : μ ∈ S.dominant) χ, FDComod.weightSpace φA (L μ) χ ≠ ⊥ ↔
      D.weight (D.simpleObject μ) χ ≠ ⊥ := fun μ hμ χ => by
    rw [hwA, ← hwt]
    exact ⟨FDComod.weightSpace_ne_bot_of_iso φ (hiso μ hμ),
      FDComod.weightSpace_ne_bot_of_iso φ (hiso μ hμ).symm⟩
  have : K.Full := full_corestrict _ hf
  have : K.Faithful := faithful_corestrict _
  have hall : ∀ Z : FDComod k A, Simple Z → ∃ μ ∈ S.dominant, Nonempty (Z ≅ L μ) := by
    intro Z hZ
    have : Simple (K.obj Z) := simple_corestrictObj_of_injective f.toCoalgHom hf Z
    let e := T.objObjPreimageIso (K.obj Z)
    have : Simple (T.obj (T.objPreimage (K.obj Z))) := Simple.of_iso e
    obtain ⟨μ, hμ, ⟨e'⟩⟩ := D.exists_iso _ ((CategoryTheory.simple_obj_iff T _).1 this)
    exact ⟨μ, hμ, ⟨K.preimageIso (e.symm ≪≫ T.mapIso e' ≪≫ (hiso μ hμ).symm)⟩⟩
  obtain ⟨a, ha, q, hq⟩ := exists_ne_zero_tensor_of_highestWeights S φA hss L
    (fun μ hμ => (hL μ hμ).1) hall
    (fun μ hμ => (hne μ hμ μ).2 (D.weight_top μ hμ))
    (fun μ hμ χ h => D.weight_le μ hμ χ ((hne μ hμ χ).1 h))
    (l.ofConv ∘ₗ f.toCoalgHom.toLinearMap)
    (fun x y => by
      change l.ofConv (f (x * y)) = _
      rw [map_mul]
      refine (hl (f x) (f y)).trans ?_
      rw [CoalgHomClass.counit_comp_apply f x, CoalgHomClass.counit_comp_apply f y]
      exact add_comm _ _)
    D.degree D.degree_root
    (fun M χ x hx => by
      rw [hwA] at hx
      rw [← FDComod.act_corestrictObj]
      simp only [hwA]
      exact hdegH (K.obj M) χ x hx)
    (fun i => by
      obtain ⟨μ, hμ, a, x, hx, hne0⟩ := D.exists_component i
      let g := FDComod.Hom.toLinearMap (hiso μ hμ).inv
      refine ⟨L μ, a, g x, ?_, ?_⟩
      · rw [hwA]
        exact hmapwt _ ((hwt _ a).ge hx)
      · rw [show FDComod.weightFunctional φA (a + S.root i) =
          FDComod.weightFunctional φ (a + S.root i) ∘ₗ f.toCoalgHom.toLinearMap from rfl,
          ← FDComod.act_corestrictObj, ← FDComod.act_corestrictObj]
        intro h
        refine hne0 ?_
        have hproj : ∀ y : F.obj (D.simpleObject μ),
            FDComod.act (FDComod.weightFunctional φ (a + S.root i))
              (comoduleObj F (D.simpleObject μ)) y =
              gradingProj (D.weight _) (D.isInternal _) (a + S.root i) y := by
          refine LinearMap.congr_fun (f := FDComod.act (FDComod.weightFunctional φ _)
            (comoduleObj F (D.simpleObject μ))) (ext_of_isInternal (D.isInternal _)
              fun c y hy => ?_)
          exact (FDComod.act_weightFunctional_eq φ (comoduleObj F (D.simpleObject μ))
            ((hwt _ c).ge hy) _).trans (gradingProj_of_mem _ (D.isInternal _) hy).symm
        rw [← hproj, ← hlN]
        have h1 := LinearMap.congr_fun (FDComod.act_comm l.ofConv (hiso μ hμ).inv) x
        have h2 := LinearMap.congr_fun (FDComod.act_comm
          (FDComod.weightFunctional φ (a + S.root i)) (hiso μ hμ).inv)
          (FDComod.act l.ofConv (comoduleObj F (D.simpleObject μ)) x)
        refine ((FDComod.isIso_iff_bijective_toLinearMap (hiso μ hμ).inv).1 inferInstance).1
          (Eq.trans ?_ (map_zero _).symm)
        refine Eq.trans h2 (Eq.trans ?_ h)
        exact congrArg (FDComod.act _ (K.obj (L μ))) h1)
    hm hmc
  let j : T.obj (D.simpleObject a ⊗ D.simpleObject m) ≅ K.obj (FDComod.tensorObj (L a) (L m)) :=
    (toComoduleTensorIso F _ _).symm ≪≫ ((hiso a ha).symm ⊗ᵢ (hiso m hm).symm) ≪≫
      FDComod.corestrictμIso f (L a) (L m)
  refine ⟨a, ha, T.preimage (j.hom ≫ K.map q ≫ (hiso a ha).hom), fun hp => hq ?_⟩
  have h0 : j.hom ≫ K.map q ≫ (hiso a ha).hom = 0 := by
    rw [← T.map_preimage (j.hom ≫ K.map q ≫ (hiso a ha).hom), hp, T.map_zero]
  have hz : K.map q = 0 := by
    rw [← cancel_epi j.hom, ← cancel_mono (hiso a ha).hom]
    simpa using h0
  exact FDComod.hom_ext ((FDComod.toLinearMap_corestrict_map f.toCoalgHom q).symm.trans
    (congrArg FDComod.Hom.toLinearMap hz))

end Rigid

/-- **A category with a graded fibre functor with highest weights is semisimple.** -/
theorem GradedFibreData.isSemisimpleCategory [Fintype I] [F.Monoidal] (D : GradedFibreData S F) :
    IsSemisimpleCategory C := by
  obtain ⟨⟨hbr, hbrμ, -⟩, hsymm⟩ := existsUnique_symmetric_braiding F D.swap
  let : SymmetricCategory C := { hbr with symmetry := hsymm hbr hbrμ }
  let : F.Braided := { braided := hbrμ }
  obtain ⟨hrig⟩ := nonempty_rightRigidCategory F D.line
  let := hrig
  let : RigidCategory C := BraidedCategory.rigidCategoryOfRightRigidCategory
  have := monoidalPreadditive_of_faithful F
  let T := toComodule F
  have : T.IsEquivalence := toComodule_isEquivalence F
  have hE : ∀ Y Z : C, Nonempty (T.obj (Y ⊗ Z) ≅ FDComod.tensorObj (T.obj Y) (T.obj Z)) :=
    fun Y Z => ⟨(toComoduleTensorIso F Y Z).symm⟩
  obtain ⟨-, -, hH⟩ := D.exists_torus
  refine SatakeCategory.isSemisimpleCategory_of_internalEnd (hasFiniteLength_of_faithful F)
    fun V hV => ?_
  obtain ⟨m, hm, ⟨eV⟩⟩ := D.exists_iso V hV
  by_cases hmc : m ∈ S.cone
  swap
  · refine Or.inl fun Y f g w hS => ?_
    have w' : (eV.inv ≫ f) ≫ g = 0 := by rw [Category.assoc, w, comp_zero]
    obtain ⟨r, hr⟩ := D.split_unit m hm hmc Y (eV.inv ≫ f) g w'
      (ShortComplex.shortExact_of_iso
        (ShortComplex.isoMk (S₁ := ShortComplex.mk f g w)
          (S₂ := ShortComplex.mk (eV.inv ≫ f) g w')
          eV (Iso.refl _) (Iso.refl _) (by simp) (by simp)) hS)
    refine ⟨r ≫ eV.inv, ?_⟩
    rw [← cancel_epi eV.inv, ← Category.assoc, ← Category.assoc, hr, Category.id_comp,
      Category.comp_id]
  refine Or.inr ?_
  obtain ⟨a, ha, q, hq⟩ := D.exists_ne_zero_tensor hm hmc
  let W := D.simpleObject a
  have hW : Simple W := D.simple a ha
  refine ⟨W, D.split_self a ha, ?_⟩
  have hp : W ◁ eV.hom ≫ q ≠ 0 := fun h =>
    hq ((cancel_epi (W ◁ eV.hom)).1 (h.trans comp_zero.symm))
  have : Simple (ᘁW : C) := TensorCat.simple_of_simple_rightDual (ᘁW : C) W
    (fun Z => ⟨Zᘁ, ⟨inferInstance⟩⟩) (fun Z => ⟨(ᘁZ : C), ⟨inferInstance⟩⟩)
  exact SatakeCategory.nonempty_retract_internalEnd
    (fun g _ => SatakeCategory.exists_retraction_tensor T hH hE g) hp

end LanglandsSatake

end
