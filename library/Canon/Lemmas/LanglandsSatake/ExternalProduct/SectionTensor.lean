import Canon.LanglandsSatake.SectionTensor
import Canon.Lemmas.DerivedGeometry.VectorFields

/-!
# Tensors of sections of two D-modules

The section `m ⊗ n` of two sections commutes with restriction, functions move out of either
factor and vector fields obey the Leibniz rule, so two maps of D-modules out of `M` and `N` into
modules on one scheme give a pairing.

## Main definitions

* `LanglandsSatake.pairingOfMaps`: the pairing of two maps of D-modules.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  HomologicalComplex ClassicalLanglands TensorProduct

attribute [local instance 50] AddSubgroupClass.sub ZeroMemClass.zero OneMemClass.one MulMemClass.mul
  AddMemClass.add NegMemClass.neg

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {Z : Over (Spec (CommRingCat.of k))}
  (M N : SheafOfModules.{u} (differentialOperatorSheaf Z))

variable {M N} {W W' : Z.left.Opens}

theorem sectionTensor_apply (m : DSections M W) (n : DSections N W) :
    sectionTensor M N W m n =
      tensorOfPair M N W (singleSection M W m ⊗ₜ[k] singleSection N W n) :=
  rfl

theorem singleSection_restrict (h : W' ≤ W) (m : DSections M W) :
    singleSection M W' (restrictDSection M h m) =
      (linearRestrict h).app _ (singleSection M W m) :=
  PresheafOfModules.naturality_apply (singleObjXSelf (ComplexShape.up ℤ) 0 M).inv.val
    (homOfLE h).op m

theorem singleSection_smul (P : differentialOperatorsOn Z W) (m : DSections M W) :
    singleSection M W (operatorSMul M P m) =
      (linearOperator (show (differentialOperatorSheaf Z).obj.obj (op W) from P)).app _
        (singleSection M W m) :=
  map_smul ((singleObjXSelf (ComplexShape.up ℤ) 0 M).inv.val.app (op W)).hom
    (show (differentialOperatorSheaf Z).obj.obj (op W) from P) (show M.val.obj (op W) from m)

/-- The operator `1` changes no section. -/
private theorem operatorSMul_one_section (M : SheafOfModules.{u} (differentialOperatorSheaf Z))
    (m : DSections M W) : operatorSMul M (1 : differentialOperatorsOn Z W) m = m :=
  one_smul ((differentialOperatorSheaf Z).obj.obj (op W)) (show M.val.obj (op W) from m)

/-- Multiplication restricts to multiplication. -/
theorem res_bimoduleSection_mul (h : W' ≤ W) :
    (bidifferentialBimodule Z).res (homOfLE h) (bimoduleSection (bidifferentialMul Z W)) =
      bimoduleSection (bidifferentialMul Z W') :=
  (ConcreteCategory.congr_hom ((toBidifferentialSheaf Z).naturality (homOfLE h).op)
    (bidifferentialMul Z W)).symm.trans
      (congrArg bimoduleSection (Bidifferential.ext fun _ _ _ => rfl))

/-- The unit of sheafification commutes with restriction. -/
private theorem restrict_toSheafTensor (P : PresheafOfModules.{u} (biOperatorSheaf Z).obj)
    (h : W' ≤ W) (t : (bidifferentialBimodule Z).TensorObj P W) :
    restrictDSection ((bidifferentialBimodule Z).sheafTensor.obj P) h (toSheafTensor P W t) =
      toSheafTensor P W' ((((bidifferentialBimodule Z).tensor.obj P).map (homOfLE h).op).hom t) :=
  (PresheafOfModules.naturality_apply ((PresheafOfModules.sheafificationAdjunction
    (𝟙 (differentialOperatorSheaf Z).obj)).unit.app ((bidifferentialBimodule Z).tensor.obj P))
    (homOfLE h).op t).symm

/-- Tensoring with multiplication commutes with restriction. -/
theorem restrict_mulTensor (P : PresheafOfModules.{u} (biOperatorSheaf Z).obj) (h : W' ≤ W)
    (p : P.obj (op W)) :
    restrictDSection ((bidifferentialBimodule Z).sheafTensor.obj P) h
        (mulTensor P (le_refl W) p) =
      mulTensor P (le_refl W') (P.map (homOfLE h).op p) := by
  refine (restrict_toSheafTensor P h _).trans (congrArg (toSheafTensor P W') ?_)
  refine ((bidifferentialBimodule Z).restrict_tmul (M := P) (homOfLE h)
    (⟨W, le_rfl⟩ : RelativeBimodule.Nhds _ W) _ p).trans ?_
  change _ = (bidifferentialBimodule Z).tmul (M := P)
    (⟨W', le_rfl⟩ : RelativeBimodule.Nhds _ W') ((bidifferentialBimodule Z).res
      (homOfLE (le_refl W')) (bimoduleSection (bidifferentialMul Z W'))) (P.map (homOfLE h).op p)
  rw [res_bimoduleSection_mul, res_bimoduleSection_mul, res_bimoduleSection_mul]
  exact ((bidifferentialBimodule Z).tmul_map (M := P) (V := RelativeBimodule.nhdsMap (homOfLE h)
    (⟨W, le_rfl⟩ : RelativeBimodule.Nhds _ W))
    (V' := ⟨W', le_rfl⟩) (homOfLE h) _ p).symm

/-- Tensors of sections commute with restriction. -/
theorem sectionTensor_restrict (h : W' ≤ W) (m : DSections M W) (n : DSections N W) :
    sectionTensor M N W' (restrictDSection M h m) (restrictDSection N h n) =
      restrictDSection _ h (sectionTensor M N W m n) := by
  rw [sectionTensor_apply, singleSection_restrict, singleSection_restrict]
  refine Eq.trans ?_ (restrict_mulTensor _ h _).symm
  exact congrArg (mulTensor (externalModuleOfPair M N).val (le_refl W'))
    (externalPairSection_restrict (singlePair M N).1 (singlePair M N).2 h
      (singleSection M W m ⊗ₜ[k] singleSection N W n))

/-- An operator after multiplication is a sum of pairs of operators before it. -/
theorem operatorSMul_sectionTensor {Q : differentialOperatorsOn Z W} {r : ℕ}
    (P P' : Fin r → differentialOperatorsOn Z W)
    (hQ : mulPrecomp W (∑ i, P i ⊗ₜ[k] P' i) =
      bidifferentialPostcomp Q (bidifferentialMul Z W))
    (m : DSections M W) (n : DSections N W) :
    operatorSMul _ Q (sectionTensor M N W m n) =
      ∑ i, sectionTensor M N W (operatorSMul M (P i) m) (operatorSMul N (P' i) n) := by
  let K := (singlePair M N).1
  let L := (singlePair M N).2
  let z : sectionsPair K L W := singleSection M W m ⊗ₜ[k] singleSection N W n
  have e : ∀ i, sectionTensor M N W (operatorSMul M (P i) m) (operatorSMul N (P' i) n) =
      tensorOfPair M N W (pairOperator K L (P i) (P' i) z) := fun i => by
    rw [sectionTensor_apply, singleSection_smul, singleSection_smul]
    rfl
  rw [Finset.sum_congr rfl fun i _ => e i, ← map_sum]
  have h := mulTensor_smul (P := (externalModuleOfPair M N).val) (le_refl W) hQ
    (externalPairSection K L W z)
  rw [show (homOfLE (le_refl W)).op = 𝟙 (op W) from rfl, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id] at h
  refine h.symm.trans (congrArg (mulTensor (externalModuleOfPair M N).val (le_refl W)) ?_)
  refine (externalPairSection_action K L _ z _ ?_).symm
  rw [map_sum, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => (pairSummand_pairOperator K L (P i) (P' i) z).symm

/-- Functions move out of the first factor. -/
theorem sectionTensor_functionSMul_left (a : Γ(Z.left, W)) (m : DSections M W)
    (n : DSections N W) :
    sectionTensor M N W (functionSMul M a m) n = functionSMul _ a (sectionTensor M N W m n) := by
  refine ((operatorSMul_sectionTensor (r := 1) (fun _ => mulOn Z W a) (fun _ => 1) ?_ m n).trans
    ?_).symm
  · rw [Fin.sum_univ_one]
    refine Bidifferential.ext fun V x y => (mulPrecomp_tmul_apply _ _ V x y).trans ?_
    exact mul_assoc (restrictSections Z V.2 a) x y
  · rw [Fin.sum_univ_one]
    exact congrArg (sectionTensor M N W _) (operatorSMul_one_section N n)

/-- Functions move out of the second factor. -/
theorem sectionTensor_functionSMul_right (a : Γ(Z.left, W)) (m : DSections M W)
    (n : DSections N W) :
    sectionTensor M N W m (functionSMul N a n) = functionSMul _ a (sectionTensor M N W m n) := by
  refine ((operatorSMul_sectionTensor (r := 1) (fun _ => 1) (fun _ => mulOn Z W a) ?_ m n).trans
    ?_).symm
  · rw [Fin.sum_univ_one]
    refine Bidifferential.ext fun V x y => (mulPrecomp_tmul_apply _ _ V x y).trans ?_
    exact mul_left_comm x (restrictSections Z V.2 a) y
  · rw [Fin.sum_univ_one]
    exact congrArg (fun q => sectionTensor M N W q _) (operatorSMul_one_section M m)

/-- **The Leibniz rule for tensors of sections.** -/
theorem operatorSMul_sectionTensor_of_isVectorField {v : differentialOperatorsOn Z W}
    (hv : IsVectorField v) (m : DSections M W) (n : DSections N W) :
    operatorSMul _ v (sectionTensor M N W m n) =
      sectionTensor M N W (operatorSMul M v m) n + sectionTensor M N W m (operatorSMul N v n) := by
  refine (operatorSMul_sectionTensor ![v, 1] ![1, v] ?_ m n).trans ?_
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [map_add]
    refine Bidifferential.ext fun V x y => ?_
    refine (congrArg₂ (· + ·) (mulPrecomp_tmul_apply v 1 V x y)
      (mulPrecomp_tmul_apply 1 v V x y)).trans ?_
    refine Eq.trans ?_ (hv V x y).symm
    change v.1 V x * y + x * v.1 V y = _
    ring
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact congrArg₂ (· + ·)
      (congrArg (sectionTensor M N W _) (operatorSMul_one_section N n))
      (congrArg (fun q => sectionTensor M N W q _) (operatorSMul_one_section M m))

omit M N in
/-- Restriction commutes with multiplication by functions. -/
theorem restrictDSection_mulOn (M : SheafOfModules.{u} (differentialOperatorSheaf Z)) (h : W' ≤ W)
    (a : Γ(Z.left, W)) (m : DSections M W) :
    restrictDSection M h (functionSMul M a m) =
      functionSMul M (restrictSections Z h a) (restrictDSection M h m) :=
  (restrictDSection_operatorSMul h _ m).trans
    (congrArg (fun P => operatorSMul M P (restrictDSection M h m)) (restrictOperators_mulOn h a))

/-- The tensor of two restricted sections restricts to the tensor of their restrictions. -/
private theorem restrict_sectionTensor_restrict {U V : Z.left.Opens} (h : W' ≤ W) (hU : W ≤ U)
    (hV : W ≤ V) (m : DSections M U) (n : DSections N V) :
    restrictDSection _ h
        (sectionTensor M N W (restrictDSection M hU m) (restrictDSection N hV n)) =
      sectionTensor M N W' (restrictDSection M (h.trans hU) m)
        (restrictDSection N (h.trans hV) n) := by
  rw [← sectionTensor_restrict, restrictDSection_restrictDSection,
    restrictDSection_restrictDSection]

variable {X Y : Over (Spec (CommRingCat.of k))} {p : Z ⟶ X} {q : Z ⟶ Y}
  {M₀ : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {N₀ : SheafOfModules.{u} (differentialOperatorSheaf Y)}

/-- **The pairing of two maps of D-modules**: `(m, n) ↦ φ m ⊗ ψ n`. -/
def pairingOfMaps (φ : DModuleMap p M₀ M) (ψ : DModuleMap q N₀ N) :
    DModulePairing p q M₀ N₀
      ((bidifferentialBimodule Z).sheafTensorOnSheaves.obj (externalModuleOfPair M N)) where
  app U V := AddMonoidHom.mk' (fun m => ((sectionTensor M N _
      (restrictDSection M inf_le_left (φ.app U m))).comp
        ((restrictDSection N inf_le_right).comp (ψ.app V))))
    fun m m' => AddMonoidHom.ext fun n => by
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.add_apply, map_add]
  app_restrict {U U' V V'} h h' m n := by
    simp only [AddMonoidHom.mk'_apply, AddMonoidHom.comp_apply]
    rw [φ.app_restrict h, ψ.app_restrict h', restrictDSection_restrictDSection,
      restrictDSection_restrictDSection, restrict_sectionTensor_restrict]
  app_smul_left U V a m n := by
    simp only [AddMonoidHom.mk'_apply, AddMonoidHom.comp_apply]
    rw [φ.app_smul, restrictDSection_mulOn, sectionTensor_functionSMul_left]
  app_smul_right U V b m n := by
    simp only [AddMonoidHom.mk'_apply, AddMonoidHom.comp_apply]
    rw [ψ.app_smul, restrictDSection_mulOn, sectionTensor_functionSMul_right]
  app_derivative U V m n {r s} a m' b n' hm hn := by
    intro T hT v hv
    simp only [AddMonoidHom.mk'_apply, AddMonoidHom.comp_apply]
    have hm' := φ.app_derivative U m a m' hm T (hT.trans inf_le_left) v hv
    have hn' := ψ.app_derivative V n b n' hn T (hT.trans inf_le_right) v hv
    refine (congrArg (operatorSMul _ v) (restrict_sectionTensor_restrict hT _ _ _ _)).trans ?_
    refine (operatorSMul_sectionTensor_of_isVectorField hv _ _).trans ?_
    refine Eq.trans ?_ (Fin.sum_univ_add _).symm
    refine congrArg₂ (· + ·)
      ((congrArg (fun x => sectionTensor M N T x _) hm').trans ?_)
      ((congrArg (sectionTensor M N T _) hn').trans ((map_sum _ _ _).trans
        (Finset.sum_congr rfl fun j _ => ?_)))
    · rw [map_sum, AddMonoidHom.finsetSum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fin.append_left]
      rw [sectionTensor_functionSMul_left, restrictSections_restrictSections,
        restrict_sectionTensor_restrict]
    · simp only [Fin.append_right]
      rw [sectionTensor_functionSMul_right, restrictSections_restrictSections,
        restrict_sectionTensor_restrict]

end LanglandsSatake

end
