import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Localization
import Canon.Lemmas.ClassicalLanglands.DModule.Coherent
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.ChartCover
import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# Localising on basic opens

A module localising on an affine open localises on its basic opens. So a chart module is one on
every basic open of the chart.

## Main results

* `AlgebraicGeometry.Scheme.Modules.IsLocalizingOn.basicOpen`.
* `LanglandsStatement.IsChartModule.basicOpen`.
-/

universe u

open CategoryTheory Opposite

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {M : X.Modules} {U : X.Opens}

/-- A module localising on an affine open localises on its basic opens. -/
theorem IsLocalizingOn.basicOpen (hU : IsAffineOpen U) (h : M.IsLocalizingOn U) (g : Γ(X, U)) :
    M.IsLocalizingOn (X.basicOpen g) := by
  have hV : IsAffineOpen (X.basicOpen g) := hU.basicOpen g
  have hVU := X.basicOpen_le g
  refine ⟨fun f s => ?_, fun f t ht => ?_⟩
  · have hWV := X.basicOpen_le f
    obtain ⟨f', hf'⟩ := hU.basicOpen_basicOpen_is_basicOpen g f
    obtain ⟨n, t, htn⟩ := h.exists_lift f' (M.res hf'.le s)
    let := (X.presheaf.map (homOfLE hWV).op).hom.toAlgebra
    have : IsLocalization.Away f Γ(X, X.basicOpen f) := hV.isLocalization_basicOpen f
    have hu : IsUnit (X.presheaf.map (homOfLE (hWV.trans hVU)).op f') := by
      rw [show homOfLE (hWV.trans hVU) = homOfLE hf'.ge ≫ homOfLE (X.basicOpen_le f') from rfl,
        op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
      exact (X.toRingedSpace.isUnit_res_basicOpen f').map _
    obtain ⟨⟨a, _, m, rfl⟩, ha⟩ := IsLocalization.surj (Submonoid.powers f)
      ((↑(hu.pow n).unit⁻¹ : Γ(X, X.basicOpen f)))
    refine ⟨m, a • M.res hVU t, ?_⟩
    have e := congrArg (M.res hf'.ge) htn
    rw [res_res, res_smul, res_res, res_self, map_pow, ← ConcreteCategory.comp_apply,
      ← Functor.map_comp, ← op_comp, homOfLE_comp] at e
    rw [res_smul, res_res, e, smul_smul]
    refine congrArg (· • s) ?_
    change algebraMap Γ(X, X.basicOpen g) Γ(X, X.basicOpen f) a *
      X.presheaf.map (homOfLE (hWV.trans hVU)).op f' ^ n =
        algebraMap Γ(X, X.basicOpen g) Γ(X, X.basicOpen f) f ^ m
    rw [← map_pow (algebraMap Γ(X, X.basicOpen g) Γ(X, X.basicOpen f)), ← ha, mul_right_comm,
      IsUnit.val_inv_mul, one_mul]
  · have hWV := X.basicOpen_le f
    obtain ⟨f', hf'⟩ := hU.basicOpen_basicOpen_is_basicOpen g f
    obtain ⟨j, t₀, hj⟩ := h.exists_lift g t
    obtain ⟨n, hn⟩ := h.exists_torsion f' t₀ (by
      refine res_injective_of_le hf'.ge hf'.le ?_
      rw [res_res, ← res_res hVU hWV, hj, res_smul, ht]
      simp [res])
    let := (X.presheaf.map (homOfLE hWV).op).hom.toAlgebra
    have : IsLocalization.Away f Γ(X, X.basicOpen f) := hV.isLocalization_basicOpen f
    let c : Γ(X, X.basicOpen g) :=
      X.presheaf.map (homOfLE hVU).op f' ^ n * X.presheaf.map (homOfLE hVU).op g ^ j
    have hc : c • t = 0 := by
      rw [show c = X.presheaf.map (homOfLE hVU).op (f' ^ n) *
        X.presheaf.map (homOfLE hVU).op g ^ j by rw [map_pow], mul_smul, ← hj, ← res_smul, hn]
      simp [res]
    have hu : IsUnit (algebraMap _ Γ(X, X.basicOpen f) c) := by
      rw [map_mul, map_pow, map_pow]
      refine (IsUnit.pow _ ?_).mul (IsUnit.pow _ ?_)
      · change IsUnit (X.presheaf.map (homOfLE hWV).op (X.presheaf.map (homOfLE hVU).op f'))
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp,
          show homOfLE (hWV.trans hVU) = homOfLE hf'.ge ≫ homOfLE (X.basicOpen_le f') from rfl,
          op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
        exact (X.toRingedSpace.isUnit_res_basicOpen f').map _
      · exact (X.toRingedSpace.isUnit_res_basicOpen g).map _
    obtain ⟨⟨a, _, m, rfl⟩, ha⟩ := IsLocalization.surj (Submonoid.powers f)
      ((↑hu.unit⁻¹ : Γ(X, X.basicOpen f)))
    have e : algebraMap _ Γ(X, X.basicOpen f) (c * a) = algebraMap _ _ (f ^ m) := by
      rw [map_mul, ← ha, ← mul_assoc, IsUnit.mul_val_inv, one_mul]
    obtain ⟨⟨_, p, rfl⟩, hp⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers f) _).1 e
    refine ⟨p + m, ?_⟩
    rw [pow_add, ← hp, ← mul_assoc, mul_comm (f ^ p) c, mul_assoc, mul_comm c, mul_smul, hc,
      smul_zero]

end AlgebraicGeometry.Scheme.Modules

namespace LanglandsStatement

open AlgebraicGeometry TopologicalSpace DerivedGeometry ClassicalLanglands

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {U : X.left.Opens} {N : SheafOfModules.{u} (differentialOperatorSheaf X)}

omit [CharZero k] in
/-- Sections on a basic open are fractions of sections on the chart. -/
theorem IsChartModule.exists_eq_smul_restrictModule (hN : IsChartModule U N)
    (hU : IsAffineOpen U) (g : Γ(X.left, U)) (y : sectionsModule X N (X.left.basicOpen g)) :
    ∃ (a : Γ(X.left, X.left.basicOpen g)) (t : sectionsModule X N U),
      y = mulOn X _ a • restrictModule X N (X.left.basicOpen_le g) t := by
  obtain ⟨j, t, ht⟩ := hN.1.exists_lift g y
  obtain ⟨a, ha⟩ := exists_mul_pow_restrictSections_eq_one hU g j
  refine ⟨a, t, ?_⟩
  rw [show restrictModule X N (X.left.basicOpen_le g) t =
    mulOn X _ (restrictSections X (X.left.basicOpen_le g) g ^ j) • y from ht,
    mulOn_smul_smul, ha, map_one, one_smul]

omit [CharZero k] in
/-- A chart module is one on every basic open of the chart. -/
theorem IsChartModule.basicOpen (hN : IsChartModule U N) (hU : IsAffineOpen U)
    (g : Γ(X.left, U)) : IsChartModule (X.left.basicOpen g) N := by
  refine ⟨hN.1.basicOpen hU g, ?_⟩
  classical
  let res := restrictModule X N (X.left.basicOpen_le g)
  obtain ⟨T, hT⟩ := hN.2.fg_top
  refine ⟨⟨T.image res, eq_top_iff.2 fun y hy => ?_⟩⟩
  obtain ⟨a, t, rfl⟩ := hN.exists_eq_smul_restrictModule hU g y
  refine Submodule.smul_mem _ _ ?_
  have ht : t ∈ Submodule.span (differentialOperatorsOn X U) (T : Set (sectionsModule X N U)) :=
    hT ▸ Submodule.mem_top
  clear hy
  induction ht using Submodule.span_induction with
  | mem z hz => exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hz))
  | zero => rw [map_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | smul P z _ hz => rw [restrictModule_smul]; exact Submodule.smul_mem _ _ hz

end LanglandsStatement
