import Canon.Lemmas.ClassicalLanglands.LocalFrame.Frame
import Canon.Lemmas.LanglandsStatement.Semipurity.FrameExt
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.Double
import Mathlib.Algebra.Homology.HomotopyCategory.KProjective
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.SingleHomology

/-!
# The de Rham resolution of the functions of a chart

Over the differential operators of an algebra with one coordinate, right multiplication by the
coordinate derivation resolves the functions by two free modules.  So maps from this resolution to
the functions placed in a degree are, up to homotopy, the cohomology of `∂ : R ⟶ R`: the
horizontal functions and the forms modulo derivatives.

Original citation: Hotta, Takeuchi, Tanisaki, D-modules, perverse sheaves, and representation theory.
See more: Schnell, Algebraic D-modules, Lecture 17 (Spencer complex, before Example 17.7); Etingof,
Introduction to algebraic D-modules.

## Main definitions

* `LanglandsSpectral.CurveClasses.resolutionAt c h`, with `augmentationAt c h` and `formMap c ω`.

## Main results

* `quasiIso_augmentationAt`, `isKProjective_resolutionAt`
* `exists_formMap_eq`, `nonempty_homotopy_formMap_zero_iff`
-/

noncomputable section

universe u

open CategoryTheory Limits DerivedGeometry ComplexShape

namespace LanglandsSpectral.CurveClasses

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]

/-- The functions as a module over the operators. -/
abbrev functionsObj (k R : Type u) [Field k] [CommRing R] [Algebra k R] :
    ModuleCat.{u} (differentialOperators k R) :=
  ModuleCat.of (differentialOperators k R) R

/-- The operators as a module over themselves. -/
abbrev operatorsObj (k R : Type u) [Field k] [CommRing R] [Algebra k R] :
    ModuleCat.{u} (differentialOperators k R) :=
  ModuleCat.of (differentialOperators k R) (differentialOperators k R)

/-- The functions placed in a degree. -/
abbrev functionsAt (k R : Type u) [Field k] [CommRing R] [Algebra k R] (n : ℤ) :
    CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ :=
  (HomologicalComplex.single _ (up ℤ) n).obj (functionsObj k R)

variable [CharZero k] (c : CoordinateSystem k R (Fin 1))

/-- Right multiplication by the coordinate derivation. -/
abbrev mulDeriv : operatorsObj k R ⟶ operatorsObj k R :=
  Semipurity.rightMul c.differentialFrame 0

/-- The degree minus one comes before the degree zero. -/
theorem rel_neg_one_zero : (up ℤ).Rel (-1 : ℤ) 0 := by simp

/-- The two-term complex resolving the functions placed in degree `n`. -/
abbrev resolutionAt {m n : ℤ} (h : (up ℤ).Rel m n) :
    CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ :=
  HomologicalComplex.double (mulDeriv c) h

/-- The two-term complex resolving the functions. -/
abbrev resolution : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ :=
  resolutionAt c rel_neg_one_zero

/-- The lift of the frame acts by the coordinate derivation. -/
theorem op_smul (f : R) : (c.differentialFrame.op 0 • f : R) = c.deriv 0 f :=
  rfl

/-- Functions act on functions by multiplication. -/
theorem coeff_smul (r f : R) : (c.differentialFrame.coeff r • f : R) = r * f :=
  rfl

/-- The derivative of one is zero. -/
theorem op_smul_one : (c.differentialFrame.op 0 • (1 : R) : R) = 0 :=
  (op_smul c 1).trans (Derivation.map_one_eq_zero _)

/-- The value at the identity operator of the composite with right multiplication. -/
theorem mulDeriv_comp_apply_one {M : ModuleCat.{u} (differentialOperators k R)}
    (φ : operatorsObj k R ⟶ M) :
    (mulDeriv c ≫ φ).hom (1 : differentialOperators k R) =
      c.differentialFrame.op 0 • φ.hom (1 : differentialOperators k R) := by
  change φ.hom ((mulDeriv c).hom (1 : differentialOperators k R)) = _
  rw [Semipurity.rightMul_apply, one_mul, ← map_smul, smul_eq_mul, mul_one]

omit [CharZero k] in
/-- Maps out of the operators are known at the identity. -/
theorem operators_hom_ext {M : ModuleCat.{u} (differentialOperators k R)}
    {φ ψ : operatorsObj k R ⟶ M}
    (h : φ.hom (1 : differentialOperators k R) = ψ.hom (1 : differentialOperators k R)) : φ = ψ :=
  ModuleCat.hom_ext (LinearMap.ext_ring h)

/-- The map from the operators given by a function. -/
abbrev evalAt (a : R) : operatorsObj k R ⟶ functionsObj k R :=
  Semipurity.toTrivial (N := functionsObj k R) a

omit [CharZero k] in
/-- The value at the identity operator. -/
theorem evalAt_apply_one (a : R) :
    (evalAt (k := k) a).hom (1 : differentialOperators k R) = a :=
  one_smul (differentialOperators k R) a

/-- The augmentation to the functions. -/
def augmentationAt {m n : ℤ} (h : (up ℤ).Rel m n) : resolutionAt c h ⟶ functionsAt k R n :=
  HomologicalComplex.mkHomFromDouble _ (by have := h; simp at this; omega) 0
    (evalAt 1 ≫ (HomologicalComplex.singleObjXSelf (up ℤ) n _).inv)
    (by
      rw [zero_comp, ← Category.assoc, show mulDeriv c ≫ evalAt 1 = 0 from
        operators_hom_ext ((mulDeriv_comp_apply_one c _).trans
          ((congrArg _ (evalAt_apply_one 1)).trans (op_smul_one c))), zero_comp])
    (fun j _ => by simp)

/-- **The map of a form**: the form at the identity of the free module in degree minus one. -/
def formMap (ω : R) : resolution c ⟶ functionsAt k R (-1) :=
  HomologicalComplex.mkHomFromDouble _ (by decide)
    (evalAt ω ≫ (HomologicalComplex.singleObjXSelf (up ℤ) (-1) _).inv) 0 (by simp) (by simp)

/-- The map of a form in degree minus one. -/
theorem formMap_f (ω : R) :
    (formMap c ω).f (-1) = (HomologicalComplex.doubleXIso₀ _ _).hom ≫ evalAt ω ≫
      (HomologicalComplex.singleObjXSelf (up ℤ) (-1) _).inv := by
  simp [formMap]

/-- Every map to the functions in degree minus one is that of a form. -/
theorem exists_formMap_eq (φ : resolution c ⟶ functionsAt k R (-1)) :
    ∃ ω, formMap c ω = φ := by
  let ψ : operatorsObj k R ⟶ functionsObj k R :=
    (HomologicalComplex.doubleXIso₀ _ _).inv ≫ φ.f (-1) ≫
      (HomologicalComplex.singleObjXSelf (up ℤ) (-1) _).hom
  have hψ : evalAt (ψ.hom (1 : differentialOperators k R)) = ψ :=
    operators_hom_ext (evalAt_apply_one _)
  refine ⟨ψ.hom (1 : differentialOperators k R), HomologicalComplex.from_double_hom_ext ?_ ?_⟩
  · rw [formMap_f, hψ]
    simp [ψ]
  · exact (HomologicalComplex.isZero_single_obj_X (up ℤ) (-1) _ 0 (by decide)).eq_of_tgt _ _

/-- The map of a form is additive. -/
theorem formMap_add (a b : R) : formMap c (a + b) = formMap c a + formMap c b := by
  have h : evalAt (k := k) (a + b) = evalAt a + evalAt b := operators_hom_ext (by
    change (evalAt (k := k) (a + b)).hom _ = (evalAt a).hom _ + (evalAt b).hom _
    rw [evalAt_apply_one, evalAt_apply_one, evalAt_apply_one])
  refine HomologicalComplex.from_double_hom_ext ?_
    ((HomologicalComplex.isZero_single_obj_X (up ℤ) (-1) _ 0 (by decide)).eq_of_tgt _ _)
  rw [HomologicalComplex.add_f_apply, formMap_f, formMap_f, formMap_f, h, Preadditive.add_comp,
    Preadditive.comp_add]

/-- **The map of a form is null homotopic exactly when the form is a derivative.** -/
theorem nonempty_homotopy_formMap_zero_iff (ω : R) :
    Nonempty (Homotopy (formMap c ω) 0) ↔ ∃ g, c.deriv 0 g = ω := by
  have hd : (resolution c).d (-1) 0 = (HomologicalComplex.doubleXIso₀ _ _).hom ≫ mulDeriv c ≫
      (HomologicalComplex.doubleXIso₁ _ _ (by decide)).inv :=
    HomologicalComplex.double_d _ _ (by decide)
  let e := HomologicalComplex.singleObjXSelf (up ℤ) (-1) (functionsObj k R)
  constructor
  · rintro ⟨h⟩
    have h' := h.comm (-1)
    rw [dNext_eq _ (show (up ℤ).Rel (-1) 0 by simp), HomologicalComplex.zero_f, add_zero,
      show prevD (-1) h.hom = 0 from (prevD_eq _ (show (up ℤ).Rel (-2) (-1) by simp)).trans
        (by rw [HomologicalComplex.single_obj_d, comp_zero]), add_zero, hd, formMap_f,
      Category.assoc, Category.assoc, cancel_epi] at h'
    let ψ : operatorsObj k R ⟶ functionsObj k R :=
      (HomologicalComplex.doubleXIso₁ _ _ (by decide)).inv ≫ h.hom 0 (-1) ≫ e.hom
    have h₂ : evalAt ω = mulDeriv c ≫ ψ := by
      rw [← cancel_mono e.inv, h']
      simp [ψ, e]
    refine ⟨ψ.hom (1 : differentialOperators k R), ?_⟩
    have h₃ := congrArg (fun φ => φ.hom (1 : differentialOperators k R)) h₂
    exact ((evalAt_apply_one ω).symm.trans (h₃.trans (mulDeriv_comp_apply_one c ψ))).symm
  · rintro ⟨g, hg⟩
    have h₂ : evalAt ω = mulDeriv c ≫ evalAt g := operators_hom_ext
      ((evalAt_apply_one ω).trans ((hg.symm.trans ((congrArg _ (evalAt_apply_one g)).trans
        (op_smul c g)).symm).trans (mulDeriv_comp_apply_one c _).symm))
    refine ⟨{
      hom := fun i j => if h : i = 0 ∧ j = -1 then
        eqToHom (congrArg (resolution c).X h.1) ≫
          (HomologicalComplex.doubleXIso₁ (mulDeriv c) _ (by decide)).hom ≫
          evalAt g ≫ e.inv ≫ eqToHom (congrArg (functionsAt k R (-1)).X h.2.symm) else 0
      zero := fun i j hij => dif_neg fun h => hij (by simp [h.1, h.2])
      comm := fun n => ?_ }⟩
    by_cases hn : n = -1
    · subst hn
      rw [dNext_eq _ (show (up ℤ).Rel (-1) 0 by simp), HomologicalComplex.zero_f, add_zero,
        prevD_eq _ (show (up ℤ).Rel (-2) (-1) by simp), HomologicalComplex.single_obj_d, comp_zero,
        add_zero, hd, formMap_f, h₂]
      simp [e]
    · exact (HomologicalComplex.isZero_single_obj_X (up ℤ) (-1) _ n hn).eq_of_tgt _ _

omit [CharZero k] in
/-- A complex in two degrees mapping to an object in the upper one, with short exact rows, maps by
a quasi-isomorphism. -/
theorem quasiIso_of_shortExact {C : Type*} [Category* C] [Abelian C] {K : CochainComplex C ℤ}
    {N : C} {m n : ℤ} (h : (up ℤ).Rel m n) (hK : ∀ j, j ≠ m → j ≠ n → IsZero (K.X j))
    (φ : K ⟶ (HomologicalComplex.single C (up ℤ) n).obj N)
    (w : K.d m n ≫ φ.f n ≫ (HomologicalComplex.singleObjXSelf (up ℤ) n N).hom = 0)
    (hS : (ShortComplex.mk _ _ w).ShortExact) : QuasiIso φ := by
  have hmn : m + 1 = n := h
  have := hS.mono_f
  have hepi := hS.epi_g
  dsimp at this hepi
  refine ⟨fun j => ?_⟩
  by_cases hj : j = n
  · subst j
    rw [quasiIsoAt_iff' _ m n (n + 1) (by simp [← hmn]) (by simp),
      ShortComplex.quasiIso_iff_of_zeros' _
        ((hK (n + 1) (by omega) (by omega)).eq_of_tgt _ _)
        (HomologicalComplex.single_obj_d (up ℤ) n N m n)
        (HomologicalComplex.single_obj_d (up ℤ) n N n (n + 1))]
    refine ⟨(ShortComplex.exact_iff_of_iso ?_).2 hS.exact, ?_⟩
    · exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
        (HomologicalComplex.singleObjXSelf (up ℤ) n N)
        ((Category.id_comp _).trans (Category.comp_id _).symm) (Category.id_comp _)
    · change Epi (φ.f n)
      have h₂ : φ.f n = (φ.f n ≫ (HomologicalComplex.singleObjXSelf (up ℤ) n N).hom) ≫
          (HomologicalComplex.singleObjXSelf (up ℤ) n N).inv := by simp
      rw [h₂]
      infer_instance
  · rw [quasiIsoAt_iff_exactAt' _ _ (HomologicalComplex.exactAt_single_obj _ _ _ _ hj)]
    by_cases hj' : j = m
    · subst j
      rw [HomologicalComplex.exactAt_iff' _ (m - 1) m n (by simp) (by simp [hmn])]
      refine (ShortComplex.exact_iff_mono _
        ((hK (m - 1) (by omega) (by omega)).eq_of_src _ _)).2 ?_
      exact this
    · rw [HomologicalComplex.exactAt_iff]
      exact ShortComplex.exact_of_isZero_X₂ _ (hK j hj' hj)

/-- The resolution of the functions, a short exact sequence. -/
theorem shortExact_evalAt_one :
    (ShortComplex.mk (mulDeriv c) (evalAt (1 : R)) (operators_hom_ext
      ((mulDeriv_comp_apply_one c _).trans
        ((congrArg _ (evalAt_apply_one 1)).trans (op_smul_one c))))).ShortExact := by
  have hgen : Function.Bijective fun r : R =>
      (c.differentialFrame.coeff r • (1 : R) : functionsObj k R) := by
    simp only [coeff_smul, mul_one]
    exact Function.bijective_id
  obtain ⟨hs, hk, hinj⟩ := Semipurity.isRegularFamily_rightMul c.differentialFrame
    (N := functionsObj k R) (ν := (1 : R)) hgen
    (fun i => (congrArg (fun j => c.differentialFrame.op j • (1 : R)) (Fin.fin_one_eq_zero i)).trans
      (op_smul_one c)) (Equiv.refl _)
  rw [iSup_unique] at hk
  have hi : Function.Injective (mulDeriv c).hom := fun P Q h => sub_eq_zero.1 (by
    have h' := hinj 0 (P - Q) (by
      have : (mulDeriv c).hom (P - Q) = 0 :=
        ((mulDeriv c).hom.map_sub P Q).trans (sub_eq_zero.2 h)
      exact this ▸ zero_mem _)
    have : IsEmpty {i : Fin 1 // i < 0} := ⟨fun i => Fin.not_lt_zero _ i.2⟩
    rwa [iSup_of_empty, Submodule.mem_bot] at h')
  exact
    { exact := (ShortComplex.moduleCat_exact_iff _).2 fun x hx => hk.le hx
      mono_f := (ModuleCat.mono_iff_injective _).2 hi
      epi_g := (ModuleCat.epi_iff_surjective _).2 hs }

/-- **The functions are resolved by the two-term complex.** -/
theorem quasiIso_augmentationAt {m n : ℤ} (h : (up ℤ).Rel m n) :
    QuasiIso (augmentationAt c h) := by
  have hne : m ≠ n := fun e => by simp [e] at h
  have hd : (resolutionAt c h).d m n = (HomologicalComplex.doubleXIso₀ _ h).hom ≫ mulDeriv c ≫
      (HomologicalComplex.doubleXIso₁ _ h hne).inv := HomologicalComplex.double_d _ _ hne
  have hf : (augmentationAt c h).f n ≫ (HomologicalComplex.singleObjXSelf (up ℤ) n _).hom =
      (HomologicalComplex.doubleXIso₁ _ h hne).hom ≫ evalAt 1 :=
    (congrArg (fun q => q ≫ (HomologicalComplex.singleObjXSelf (up ℤ) n (functionsObj k R)).hom)
      (HomologicalComplex.mkHomFromDouble_f₁ h hne _ _ _ _)).trans ((Category.assoc _ _ _).trans
        (congrArg (CategoryStruct.comp _) ((Category.assoc _ _ _).trans
          ((congrArg (CategoryStruct.comp _) (Iso.inv_hom_id _)).trans (Category.comp_id _)))))
  refine quasiIso_of_shortExact h (HomologicalComplex.isZero_double_X (mulDeriv c) h) _ ?_ ?_
  · have w : mulDeriv c ≫ evalAt 1 = 0 := operators_hom_ext ((mulDeriv_comp_apply_one c _).trans
      ((congrArg _ (evalAt_apply_one 1)).trans (op_smul_one c)))
    rw [hf, hd, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, w, comp_zero]
  · refine ShortComplex.shortExact_of_iso ?_ (shortExact_evalAt_one c)
    refine ShortComplex.isoMk (HomologicalComplex.doubleXIso₀ (mulDeriv c) h).symm
      (HomologicalComplex.doubleXIso₁ (mulDeriv c) h hne).symm (Iso.refl _) ?_ ?_
    · dsimp
      rw [hd, Iso.inv_hom_id_assoc]
    · dsimp
      rw [hf, Iso.inv_hom_id_assoc, Category.comp_id]

/-- **The two-term complex is K-projective.** -/
theorem isKProjective_resolutionAt {m n : ℤ} (h : (up ℤ).Rel m n) :
    (resolutionAt c h).IsKProjective := by
  have hmn : m + 1 = n := h
  have hne : m ≠ n := by omega
  have : (resolutionAt c h).IsStrictlyLE n := by
    rw [CochainComplex.isStrictlyLE_iff]
    exact fun i hi =>
      HomologicalComplex.isZero_double_X (mulDeriv c) h i
        (by omega) (by omega)
  have : Projective (operatorsObj k R) :=
    (IsProjective.iff_projective (R := differentialOperators k R) _).1 inferInstance
  have : ∀ i, Projective ((resolutionAt c h).X i) := fun i => by
    by_cases h₀ : i = m
    · subst h₀
      exact Projective.of_iso (HomologicalComplex.doubleXIso₀ _ _).symm inferInstance
    by_cases h₁ : i = n
    · subst h₁
      exact Projective.of_iso (HomologicalComplex.doubleXIso₁ _ _ (by omega)).symm inferInstance
    exact (HomologicalComplex.isZero_double_X (mulDeriv c)
      h i h₀ h₁).projective
  exact CochainComplex.isKProjective_of_projective _ n

end LanglandsSpectral.CurveClasses

end
