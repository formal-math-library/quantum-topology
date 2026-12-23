/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Sheaf
import Canon.Lemmas.ClassicalLanglands.LogDerivative
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenExtension
import Canon.Lemmas.LanglandsSatake.ExteriorProduct.TensorStalk
import Canon.Lemmas.LanglandsSatake.Pinning.TransferPullbackStalk
import Canon.ClassicalLanglands.ChernClass
import Mathlib.RingTheory.Flat.Localization

/-!
# The functions with poles on the zeros of a function

For a function `s` on a scheme `T` over a field the functions where `s` is invertible, extended to
`T`, are `O[1/s]`: their stalks are localisations of the local rings, so flat. The logarithmic
derivative of `s` is a D-linear map to them from the operators that kill `1`.

## Main definitions

* `LanglandsSatake.localFunctions`: `O[1/s]`.
* `LanglandsSatake.localFunctionsUnit`: `O ⟶ O[1/s]`.
* `LanglandsSatake.logLocal`: `P ↦ P (log s)`.

## Main results

* `LanglandsSatake.isLocalizedModule_stalk_localFunctions`, `LanglandsSatake.flat_localFunctions`
* `LanglandsSatake.restrict_logLocal`: its values on affine opens.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsStatement SheafOfModules

open ClassicalLanglands.DerivedTensor (moduleGerm)

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra stalkFunctionModule sectionOperatorsRing

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} (s : Γ(X.left, ⊤))

/-- **The functions with poles on the zeros of `s`.** -/
def localFunctions : SheafOfModules.{u} (differentialOperatorSheaf X) :=
  (extendFromOpen (X.left.basicOpen s) (differentialOperatorSheaf X)).obj (structureModule X)

/-- `O ⟶ O[1/s]`. -/
def localFunctionsUnit : structureModule X ⟶ localFunctions s :=
  (extendFromOpenUnit (X.left.basicOpen s) (differentialOperatorSheaf X)).app _

/-- A section of `O[1/s]` as a function where `s` is invertible. -/
abbrev localValue {W : X.left.Opens} (g : (localFunctions s).val.obj (op W)) :
    Γ(X.left, X.left.basicOpen s ⊓ W) := g

/-- A function acts on `O[1/s]` by multiplication. -/
theorem functionOperator_smul_localFunctions {W : X.left.Opens} (a : Γ(X.left, W))
    (g : (localFunctions s).val.obj (op W)) :
    localValue s (functionOperator a • g) =
      restrictSections X (inf_le_right : X.left.basicOpen s ⊓ W ≤ W) a * localValue s g :=
  rfl

/-- `s` is invertible where it is. -/
theorem isUnit_restrictSections_basicOpen {V : X.left.Opens} (h : V ≤ X.left.basicOpen s) :
    IsUnit (restrictSections X (le_top : V ≤ ⊤) s) := by
  have h1 := (RingedSpace.isUnit_res_basicOpen X.left.toRingedSpace s).map
    (restrictSections X h)
  exact (restrictSections_restrictSections X (X.left.basicOpen_le s) h s).subst h1

/-- The germ of `s` at a point. -/
abbrev cutGerm (x : X.left) : X.left.presheaf.stalk x :=
  X.left.presheaf.germ ⊤ x trivial s

theorem pow_cutGerm_smul {W : X.left.Opens} {x : X.left} (hx : x ∈ W) (n : ℕ)
    (g : (localFunctions s).val.obj (op W)) :
    cutGerm s x ^ n • (show StalkModule X (localFunctions s) x from
        moduleGerm (localFunctions s).val W x hx g) =
      moduleGerm (localFunctions s).val W x hx
        (functionOperator (restrictSections X (le_top : W ≤ ⊤) s ^ n) • g) := by
  refine Eq.trans ?_ (germ_smul_moduleGerm (localFunctions s) hx _ g)
  rw [map_pow]
  exact congrArg (fun a => a ^ n • _)
    (TopCat.Presheaf.germ_res_apply X.left.presheaf (homOfLE (le_top : W ≤ ⊤)) x hx s).symm

/-- **The stalks of `O[1/s]` are the localisations of those of the functions at `s`.** -/
theorem isLocalizedModule_stalk_localFunctions (x : X.left) :
    IsLocalizedModule (Submonoid.powers (cutGerm s x))
      ((stalkFunctionMap (localFunctionsUnit s) x) ∘ₗ (stalkStructureEquiv X x).toLinearMap) := by
  let D := X.left.basicOpen s
  let sW := fun W : X.left.Opens => restrictSections X (le_top : W ≤ ⊤) s
  have hu : ∀ (W : X.left.Opens) (n : ℕ),
      IsUnit (restrictSections X (inf_le_right : D ⊓ W ≤ W) (sW W ^ n)) := fun W n => by
    rw [map_pow, restrictSections_restrictSections]
    exact (isUnit_restrictSections_basicOpen s inf_le_left).pow n
  have hι : ∀ (W : X.left.Opens) (hx : x ∈ W) (a : Γ(X.left, W)),
      ((stalkFunctionMap (localFunctionsUnit s) x) ∘ₗ (stalkStructureEquiv X x).toLinearMap)
          (X.left.presheaf.germ W x hx a) =
        moduleGerm (localFunctions s).val W x hx
          (restrictSections X (inf_le_right : D ⊓ W ≤ W) a : Γ(X.left, D ⊓ W)) := fun W hx a =>
    (congrArg (stalkFunctionMap (localFunctionsUnit s) x)
      (stalkCoeff_smul_stalkOne X x hx a)).trans
      (stalkAb_map_stalkGerm (localFunctionsUnit s) W x hx a)
  have hloc : ∀ (W : X.left.Opens) (hW : IsAffineOpen W),
      @IsLocalization.Away _ _ (sW W) Γ(X.left, D ⊓ W) _
        (X.left.presheaf.map (homOfLE (inf_le_right : D ⊓ W ≤ W)).op).hom.toAlgebra := fun W hW =>
    hW.isLocalization_of_eq_basicOpen (sW W) (homOfLE inf_le_right)
      ((inf_comm _ _).trans (X.left.basicOpen_res s (homOfLE (le_top : W ≤ ⊤)).op).symm)
  refine ⟨fun ⟨_, n, hn⟩ => ?_, fun y => ?_, fun {a b} hab => ?_⟩
  · subst hn
    rw [Module.End.isUnit_iff]
    refine ⟨fun y z hyz => ?_, fun y => ?_⟩
    · obtain ⟨W, hx, g, g', -, rfl, rfl, -⟩ :=
        exists_two_germs (localFunctions s) (localFunctions s) y z 0
      change cutGerm s x ^ n • (show StalkModule X (localFunctions s) x from
          moduleGerm (localFunctions s).val W x hx g) =
        cutGerm s x ^ n • (show StalkModule X (localFunctions s) x from
          moduleGerm (localFunctions s).val W x hx g') at hyz
      rw [pow_cutGerm_smul, pow_cutGerm_smul] at hyz
      obtain ⟨V, hxV, i, j, hV⟩ :=
        TopCat.Presheaf.germ_eq (localFunctions s).val.presheaf x hx hx _ _ hyz
      rw [Subsingleton.elim j i] at hV
      have hV' : functionOperator (restrictSections X i.le (sW W ^ n)) •
            (show (localFunctions s).val.obj (op V) from (localFunctions s).val.map i.op g) =
          functionOperator (restrictSections X i.le (sW W ^ n)) •
            (show (localFunctions s).val.obj (op V) from (localFunctions s).val.map i.op g') := by
        refine (Eq.trans ?_ hV).trans ?_
        · refine Eq.trans ?_ ((localFunctions s).val.map_smul i.op _ g).symm
          exact congrArg (fun P : (differentialOperatorSheaf X).obj.obj (op V) => P • _)
            (restrictOperators_mulOn i.le _).symm
        · refine ((localFunctions s).val.map_smul i.op _ g').trans ?_
          exact congrArg (fun P : (differentialOperatorSheaf X).obj.obj (op V) => P • _)
            (restrictOperators_mulOn i.le _)
      have hu' : IsUnit (restrictSections X (inf_le_right : D ⊓ V ≤ V)
          (restrictSections X i.le (sW W ^ n))) := by
        rw [map_pow, map_pow, restrictSections_restrictSections, restrictSections_restrictSections]
        exact (isUnit_restrictSections_basicOpen s inf_le_left).pow n
      refine (DerivedTensor.moduleGerm_res i.le hxV g).symm.trans (Eq.trans ?_
        (DerivedTensor.moduleGerm_res i.le hxV g'))
      exact congrArg _ (hu'.mul_left_cancel
        ((functionOperator_smul_localFunctions s _ _).symm.trans
          ((congrArg (localValue s) hV').trans (functionOperator_smul_localFunctions s _ _))))
    · obtain ⟨W, hx, g, rfl⟩ := DerivedTensor.exists_moduleGerm_eq (M := (localFunctions s).val) y
      obtain ⟨v, hv⟩ := hu W n
      refine ⟨moduleGerm (localFunctions s).val W x hx
        (show Γ(X.left, D ⊓ W) from ↑v⁻¹ * localValue s g), ?_⟩
      refine (pow_cutGerm_smul s hx n _).trans (congrArg _ ?_)
      refine (functionOperator_smul_localFunctions s (sW W ^ n) _).trans ?_
      change _ * (↑v⁻¹ * localValue s g) = localValue s g
      rw [← hv, ← mul_assoc, v.mul_inv, one_mul]
  · obtain ⟨W₀, hx₀, g₀, rfl⟩ :=
      DerivedTensor.exists_moduleGerm_eq (M := (localFunctions s).val) y
    obtain ⟨W, hW, hxW, hle⟩ := Opens.isBasis_iff_nbhd.1 X.left.isBasis_affineOpens hx₀
    rw [← DerivedTensor.moduleGerm_res hle hxW g₀]
    let g : (localFunctions s).val.obj (op W) := (localFunctions s).val.map (homOfLE hle).op g₀
    let := (X.left.presheaf.map (homOfLE (inf_le_right : D ⊓ W ≤ W)).op).hom.toAlgebra
    have := hloc W hW
    obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, ha⟩ :=
      IsLocalization.surj (Submonoid.powers (sW W)) (localValue s g)
    refine ⟨(X.left.presheaf.germ W x hxW a, ⟨_, n, rfl⟩), ?_⟩
    refine (pow_cutGerm_smul s hxW n g).trans ((congrArg _ ?_).trans (hι W hxW a).symm)
    refine (functionOperator_smul_localFunctions s (sW W ^ n) g).trans ?_
    exact (mul_comm _ _).trans ha
  · obtain ⟨W₁, h₁, a, rfl⟩ := TopCat.Presheaf.exists_germ_eq X.left.presheaf a
    obtain ⟨W₂, h₂, b, rfl⟩ := TopCat.Presheaf.exists_germ_eq X.left.presheaf b
    rw [hι W₁ h₁ a, hι W₂ h₂ b] at hab
    obtain ⟨V, hxV, i, j, hV⟩ :=
      TopCat.Presheaf.germ_eq (localFunctions s).val.presheaf x h₁ h₂ _ _ hab
    obtain ⟨W, hW, hxW, hle⟩ := Opens.isBasis_iff_nbhd.1 X.left.isBasis_affineOpens hxV
    let := (X.left.presheaf.map (homOfLE (inf_le_right : D ⊓ W ≤ W)).op).hom.toAlgebra
    have := hloc W hW
    have hW' : algebraMap Γ(X.left, W) Γ(X.left, D ⊓ W) (restrictSections X (hle.trans i.le) a) =
        algebraMap Γ(X.left, W) Γ(X.left, D ⊓ W) (restrictSections X (hle.trans j.le) b) := by
      have hV' : restrictSections X (inf_le_inf_left D i.le)
            (restrictSections X (inf_le_right : D ⊓ W₁ ≤ W₁) a) =
          restrictSections X (inf_le_inf_left D j.le)
            (restrictSections X (inf_le_right : D ⊓ W₂ ≤ W₂) b) := hV
      have := congrArg (restrictSections X (inf_le_inf_left D hle)) hV'
      simp only [restrictSections_restrictSections] at this
      refine Eq.trans ?_ (this.trans ?_)
      · exact restrictSections_restrictSections X _ (inf_le_right : D ⊓ W ≤ W) a
      · exact (restrictSections_restrictSections X _ (inf_le_right : D ⊓ W ≤ W) b).symm
    obtain ⟨⟨_, n, rfl⟩, hc⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers (sW W)) hW'
    refine ⟨⟨_, n, rfl⟩, ?_⟩
    rw [← TopCat.Presheaf.germ_res_apply X.left.presheaf (homOfLE (hle.trans i.le)) x hxW a,
      ← TopCat.Presheaf.germ_res_apply X.left.presheaf (homOfLE (hle.trans j.le)) x hxW b]
    change cutGerm s x ^ n * _ = cutGerm s x ^ n * _
    rw [cutGerm, ← TopCat.Presheaf.germ_res_apply X.left.presheaf (homOfLE (le_top : W ≤ ⊤)) x hxW s,
      ← map_pow, ← map_mul, ← map_mul]
    exact congrArg _ hc

/-- **`O[1/s]` has flat stalks.** -/
theorem flat_localFunctions (x : X.left) :
    Module.Flat (X.left.presheaf.stalk x) (StalkModule X (localFunctions s) x) := by
  have := isLocalizedModule_stalk_localFunctions s x
  let S := Submonoid.powers (cutGerm s x)
  have := IsLocalization.flat (Localization S) S
  exact Module.Flat.of_linearEquiv (IsLocalizedModule.linearEquiv S
    ((stalkFunctionMap (localFunctionsUnit s) x) ∘ₗ (stalkStructureEquiv X x).toLinearMap)
    (Algebra.linearMap (X.left.presheaf.stalk x) (Localization S)))

section Log

variable [CharZero k]

/-- `s` as a unit on an affine open where it is invertible. -/
def cutUnit {V : X.left.Opens} (h : V ≤ X.left.basicOpen s) : Γ(X.left, V)ˣ :=
  (isUnit_restrictSections_basicOpen s h).unit

/-- `P (log s)` on an affine open where `s` is invertible. -/
def logValue {W : X.left.Opens} (P : differentialOperatorsOn X W) (V : X.left.affineOpens)
    (h : V.1 ≤ X.left.basicOpen s ⊓ W) : Γ(X.left, V.1) :=
  logDerivative (cutUnit s (h.trans inf_le_left)) (operatorAt P V (h.trans inf_le_right))

omit [CharZero k] in
theorem restrict_logValue {W : X.left.Opens} (P : differentialOperatorsOn X W)
    {V V' : X.left.affineOpens} (h : V.1 ≤ X.left.basicOpen s ⊓ W) (hV : V'.1 ≤ V.1) :
    restrictSections X hV (logValue s P V h) = logValue s P V' (hV.trans h) := by
  refine (map_logDerivative (restrictSections X hV) _ _
    (operatorAt P V' ((hV.trans h).trans inf_le_right)) fun a =>
      P.2.1 ⟨V.1, h.trans inf_le_right⟩ ⟨V'.1, (hV.trans h).trans inf_le_right⟩ hV a).trans ?_
  exact congrArg (fun g => logDerivative g (operatorAt P V' ((hV.trans h).trans inf_le_right)))
    (Units.ext (restrictSections_restrictSections X le_top hV s))

theorem existsUnique_logValue {W : X.left.Opens} (P : differentialOperatorsOn X W) :
    ∃! g : Γ(X.left, X.left.basicOpen s ⊓ W),
      ∀ V : {V : X.left.affineOpens // V.1 ≤ X.left.basicOpen s ⊓ W},
        restrictSections X V.2 g = logValue s P V.1 V.2 := by
  let I := {V : X.left.affineOpens // V.1 ≤ X.left.basicOpen s ⊓ W}
  refine X.left.sheaf.existsUnique_gluing' (fun V : I => V.1.1) _ (fun V => homOfLE V.2)
    (fun x hx => ?_) (fun V => logValue s P V.1 V.2) fun V V' => ?_
  · obtain ⟨T, hT, hxT, hle⟩ := Opens.isBasis_iff_nbhd.1 X.left.isBasis_affineOpens hx
    exact Opens.mem_iSup.2 ⟨⟨⟨T, hT⟩, hle⟩, hxT⟩
  · refine sections_ext_nhds X fun x hx => ?_
    obtain ⟨T, hT, hxT, hle⟩ := Opens.isBasis_iff_nbhd.1 X.left.isBasis_affineOpens hx
    refine ⟨T, hle, hxT, ?_⟩
    have e : ∀ (A : I) (h : T ≤ A.1.1), restrictSections X h (logValue s P A.1 A.2) =
        logValue s P ⟨T, hT⟩ (h.trans A.2) := fun A h => restrict_logValue s P A.2 (V' := ⟨T, hT⟩) h
    refine (restrictSections_restrictSections X _ hle _).trans ((e V _).trans ?_)
    exact ((restrictSections_restrictSections X _ hle _).trans (e V' _)).symm

/-- `P (log s)` on an open. -/
def logSection {W : X.left.Opens} (P : differentialOperatorsOn X W) :
    Γ(X.left, X.left.basicOpen s ⊓ W) :=
  (existsUnique_logValue s P).exists.choose

theorem restrict_logSection {W : X.left.Opens} (P : differentialOperatorsOn X W)
    (V : X.left.affineOpens) (h : V.1 ≤ X.left.basicOpen s ⊓ W) :
    restrictSections X h (logSection s P) = logValue s P V h :=
  (existsUnique_logValue s P).exists.choose_spec ⟨V, h⟩

omit [CharZero k] in
/-- Functions where `s` is invertible agree if they agree on affine opens. -/
theorem eq_of_restrict_affine {W : X.left.Opens} {a b : Γ(X.left, W)}
    (h : ∀ (V : X.left.affineOpens) (hV : V.1 ≤ W),
      restrictSections X hV a = restrictSections X hV b) : a = b :=
  sections_ext_nhds X fun _ hx =>
    let ⟨T, hT, hxT, hle⟩ := Opens.isBasis_iff_nbhd.1 X.left.isBasis_affineOpens hx
    ⟨T, hle, hxT, h ⟨T, hT⟩ hle⟩

/-- **The logarithmic derivative of `s`**, from the operators that kill `1` to `O[1/s]`. -/
def logLocal : augmentationIdeal X ⟶ localFunctions s :=
  homOfApp (M := augmentationIdeal X) (N := localFunctions s)
    (fun W => AddMonoidHom.mk'
      (fun P : augmentationSections X W =>
        (logSection s P.1 : (localFunctions s).val.obj (op W)))
      fun P Q => eq_of_restrict_affine (W := X.left.basicOpen s ⊓ _) fun V hV => by
        change restrictSections X hV (logSection s (P.1 + Q.1)) =
          restrictSections X hV (logSection s P.1 + logSection s Q.1)
        rw [map_add, restrict_logSection, restrict_logSection, restrict_logSection]
        exact map_add (logDerivative _) (operatorAt P.1 V (hV.trans inf_le_right))
          (operatorAt Q.1 V (hV.trans inf_le_right)))
    (fun {W W'} h (P : augmentationSections X W) => eq_of_restrict_affine (W := X.left.basicOpen s ⊓ _) fun V hV => by
      change restrictSections X hV (logSection s (restrictOperators X h P.1)) =
        restrictSections X hV (restrictSections X (inf_le_inf_left _ h) (logSection s P.1))
      rw [restrictSections_restrictSections, restrict_logSection, restrict_logSection]
      rfl)
    fun W Q (P : augmentationSections X W) => eq_of_restrict_affine (W := X.left.basicOpen s ⊓ _) fun V hV => by
      change restrictSections X hV (logSection s ((show differentialOperatorsOn X W from Q) * P.1)) =
        restrictSections X hV
          ((show differentialOperatorsOn X W from Q).1 ⟨_, inf_le_right⟩ (logSection s P.1))
      rw [restrict_logSection, (show differentialOperatorsOn X W from Q).2.1 ⟨_, inf_le_right⟩
        ⟨V.1, hV.trans inf_le_right⟩ hV, restrict_logSection]
      exact logDerivative_mul_of_apply_one_eq_zero _
        (operatorAt (show differentialOperatorsOn X W from Q) V (hV.trans inf_le_right))
        (operatorAt P.1 V (hV.trans inf_le_right)) (P.2 ⟨V.1, hV.trans inf_le_right⟩)

/-- The values of `logLocal` on affine opens where `s` is invertible. -/
theorem restrict_logLocal {W : X.left.Opens} (P : augmentationSections X W)
    (V : X.left.affineOpens) (h : V.1 ≤ X.left.basicOpen s ⊓ W) :
    restrictSections X h (localValue s ((logLocal s).val.app (op W) P)) = logValue s P.1 V h :=
  restrict_logSection s P.1 V h

end Log

end LanglandsSatake

end
