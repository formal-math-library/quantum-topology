import Canon.Lemmas.ClassicalLanglands.DifferentialOperators.AffineOpen
import Canon.Lemmas.LanglandsSatake.Fibre.KunnethExternal
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.SectionsGenerator
import Canon.Lemmas.SatakeTheory.ExternalProducts.ProductEvaluation

/-!
# Natural pairings into external products

A pairing of all D-modules on `X` and `Y` into their external products that is natural in both
modules is fixed by its value on the generators of the free modules over affine opens with
coordinates. That value is the product of the generators times an operator, and since the pairing is
linear over the functions of both factors and obeys the Leibniz rule, the operator is a locally
constant function. So the pairing is the canonical one as soon as it takes `1` and `1` to `1`.

## Main results

* `LanglandsSatake.exists_functionSMul_externalPairing`: a natural pairing is the canonical one
  times a locally constant function.
* `LanglandsSatake.eq_externalPairing_of_natural`: it is the canonical one if `1 ⊠ 1` goes to `1`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands SatakeTheory SheafOfModules

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra smooth_prod

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))} {U : X.left.Opens}
  {V : Y.left.Opens}

section Commute

/-- A differential operator that commutes with a function takes it out. -/
theorem apply_mul_of_commute {W : X.left.Opens} {D : differentialOperatorsOn X W} {f : Γ(X.left, W)}
    (h : Commute D (mulOn X W f)) (g : Γ(X.left, W)) :
    D.1 ⟨W, le_rfl⟩ (f * g) = f * D.1 ⟨W, le_rfl⟩ g := by
  simpa [mulOn] using LinearMap.congr_fun (congrFun (congrArg Subtype.val h.eq) ⟨W, le_rfl⟩) g

/-- Two operators commute if they commute on a section that no operator kills. -/
theorem commute_of_operatorSMul {W : X.left.Opens}
    {E : SheafOfModules.{u} (differentialOperatorSheaf X)} {z : DSections E W}
    (hz : Function.Injective fun D : differentialOperatorsOn X W => operatorSMul E D z)
    {D D' : differentialOperatorsOn X W}
    (h : operatorSMul E D (operatorSMul E D' z) = operatorSMul E D' (operatorSMul E D z)) :
    Commute D D' :=
  hz ((mul_smul (α := (differentialOperatorSheaf X).obj.obj (op W)) D D' z).trans
    (h.trans (mul_smul (α := (differentialOperatorSheaf X).obj.obj (op W)) D' D z).symm))

variable {Z : Over (Spec (CommRingCat.of k))} {p : Z ⟶ X} {q : Z ⟶ Y}
  (H : IsPullback p.left q.left X.hom Y.hom)

include H in
/-- A differential operator on a product of affine opens that commutes with the functions of both
factors is a function. -/
theorem eq_mulOn_of_commute (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    {D : differentialOperatorsOn Z (prodOpen p q U V)}
    (hp : ∀ a, Commute D (mulOn Z _ (pullbackSections p inf_le_left a)))
    (hq : ∀ b, Commute D (mulOn Z _ (pullbackSections q inf_le_right b))) :
    D = mulOn Z _ (D.1 ⟨_, le_rfl⟩ 1) := by
  refine differentialOperatorsOn_ext (isAffineOpen_prodOpen H hU hV) (LinearMap.ext fun g => ?_)
  let := pullAlgebra p (inf_le_left : prodOpen p q U V ≤ _)
  let := pullAlgebra q (inf_le_right : prodOpen p q U V ≤ _)
  have := pullAlgebra_isScalarTower p (inf_le_left : prodOpen p q U V ≤ _)
  have := pullAlgebra_isScalarTower q (inf_le_right : prodOpen p q U V ≤ _)
  have hg : D.1 ⟨_, le_rfl⟩ g = g * D.1 ⟨_, le_rfl⟩ 1 := by
    refine (isPushout_prod_sections H hU hV).out.inductionOn g (fun g => D.1 ⟨_, le_rfl⟩ g = g * _)
      (by simp) (fun b => ?_) (fun a g h => ?_) fun g g' h h' => by simp [add_mul, h, h']
    · exact (congrArg _ (mul_one _).symm).trans (apply_mul_of_commute (hq b) 1)
    · rw [Algebra.smul_def, mul_assoc, ← h]
      exact apply_mul_of_commute (hp a) g
  rw [hg, mul_comm]
  simp [mulOn]

variable {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {N : SheafOfModules.{u} (differentialOperatorSheaf Y)}
  {E : SheafOfModules.{u} (differentialOperatorSheaf Z)} (φ : DModulePairing p q M N E)

theorem app_functionSMul_left (a : Γ(X.left, U)) (m : DSections M U) (n : DSections N V) :
    φ.app U V (functionSMul M a m) n =
      functionSMul E (pullbackSections p inf_le_left a) (φ.app U V m n) := by
  refine (φ.app_smul_left U V a m n).trans (congrArg (functionSMul E · _) ?_)
  rw [Scheme.Hom.app_eq_appLE]
  exact restrict_pullbackSections p le_rfl inf_le_left a

theorem app_functionSMul_right (b : Γ(Y.left, V)) (m : DSections M U) (n : DSections N V) :
    φ.app U V m (functionSMul N b n) =
      functionSMul E (pullbackSections q inf_le_right b) (φ.app U V m n) := by
  refine (φ.app_smul_right U V b m n).trans (congrArg (functionSMul E · _) ?_)
  rw [Scheme.Hom.app_eq_appLE]
  exact restrict_pullbackSections q le_rfl inf_le_right b

variable {φ} {ψ : DModulePairing p q M N E} {D : differentialOperatorsOn Z (prodOpen p q U V)}
  {σ : DSections M U} {τ : DSections N V}

include H in
/-- Two pairings that differ by an operator differ by a locally constant function. -/
theorem exists_eq_mulOn [CharZero k] [Smooth Y.hom] (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    {r s : ℕ} (c : CoordinateSystem k Γ(X.left, U) (Fin r))
    (e : CoordinateSystem k Γ(Y.left, V) (Fin s))
    (hψ : ∀ m n, ψ.app U V m n = operatorSMul E D (φ.app U V m n))
    (hz : Function.Injective fun D : differentialOperatorsOn Z (prodOpen p q U V) =>
      operatorSMul E D (φ.app U V σ τ)) :
    ∃ f, KaehlerDifferential.D k _ f = 0 ∧ D = mulOn Z _ f := by
  obtain ⟨f, rfl⟩ : ∃ f, D = mulOn Z _ f := by
    refine ⟨_, eq_mulOn_of_commute H hU hV (fun a => commute_of_operatorSMul hz ?_) fun b =>
      commute_of_operatorSMul hz ?_⟩
    · exact (congrArg (operatorSMul E D) (app_functionSMul_left φ a σ τ)).symm.trans
        ((hψ _ _).symm.trans ((app_functionSMul_left ψ a σ τ).trans (congrArg _ (hψ σ τ))))
    · exact (congrArg (operatorSMul E D) (app_functionSMul_right φ b σ τ)).symm.trans
        ((hψ _ _).symm.trans ((app_functionSMul_right ψ b σ τ).trans (congrArg _ (hψ σ τ))))
  have hW := isAffineOpen_prodOpen H hU hV
  let c' := prodCoordinates H hU hV c e
  refine ⟨f, c'.basis.repr.injective (Finsupp.ext fun l => ?_), rfl⟩
  have h (χ : DModulePairing p q M N E) := operatorSMul_op_pairing χ hU hV hW c e c'
    (prodCoordinates_coord H hU hV c e) le_rfl le_rfl l σ τ
  have hl := commute_of_operatorSMul hz (((congrArg (operatorSMul E (mulOn Z _ f)) (h φ)).trans
    ?_).trans ((h ψ).symm.trans (congrArg (operatorSMul E _) (hψ σ τ))))
  · have h₁ := apply_mul_of_commute hl.symm 1
    have h₂ := differentialFrameOn_op_apply Z hW c' l
    refine (h₂ f).symm.trans ((congrArg _ (mul_one f).symm).trans (h₁.trans ?_))
    exact (congrArg (f * ·) ((h₂ 1).trans (c'.deriv l).map_one_eq_zero)).trans ((mul_zero f).trans
      (DFunLike.congr_fun (map_zero c'.basis.repr) l).symm)
  · induction l using Fin.addCases with
    | left i => simpa only [Fin.addCases_left] using (hψ _ τ).symm
    | right j => simpa only [Fin.addCases_right] using (hψ σ _).symm

end Commute

variable [CharZero k] [Smooth X.hom] [Smooth Y.hom]

section Coordinates

variable (hU : IsAffineOpen U) (hV : IsAffineOpen V) {r s : ℕ}
  (c : CoordinateSystem k Γ(X.left, U) (Fin r)) (e : CoordinateSystem k Γ(Y.left, V) (Fin s))

include hU hV c e in
/-- Over a product of affine opens with coordinates the product of the generators of the free
modules generates their external product freely. -/
theorem bijective_operatorSMul_externalPairing :
    Function.Bijective fun D : differentialOperatorsOn (X ⨯ Y)
        (prodOpen (prod.fst : X ⨯ Y ⟶ X) (prod.snd : X ⨯ Y ⟶ Y) U V) =>
      operatorSMul _ D ((externalPairing X Y (freeOn (differentialOperatorSheaf X) U) (freeOn
        (differentialOperatorSheaf Y) V)).app U V (freeOnSection _ U) (freeOnSection _ V)) := by
  have := isIso_freePairingHom_externalProduct hU hV c e
  let W := prodOpen (prod.fst : X ⨯ Y ⟶ X) (prod.snd : X ⨯ Y ⟶ Y) U V
  let θ := freePairingHom (externalPairing X Y (freeOn (differentialOperatorSheaf X) U)
    (freeOn (differentialOperatorSheaf Y) V))
  have hθ : Function.Bijective (θ.val.app (op W)) := (ConcreteCategory.isIso_iff_bijective
    ((SheafOfModules.forget _ ⋙ PresheafOfModules.evaluation _ (op W)).map θ)).1 inferInstance
  have h := hθ.comp (LanglandsStatement.bijective_smul_freeOnSection
    (R := differentialOperatorSheaf (X ⨯ Y)) W)
  have e (D : differentialOperatorsOn (X ⨯ Y) W) := (map_smul (θ.val.app (op W)).hom
    (show (differentialOperatorSheaf (X ⨯ Y)).obj.obj (op W) from D) _).trans
      (congrArg (operatorSMul _ D) (freePairingHom_app _))
  exact ⟨fun D D' hD => h.1 ((e D).trans (hD.trans (e D').symm)),
    fun z => let ⟨D, hD⟩ := h.2 z; ⟨D, (e D).symm.trans hD⟩⟩

variable (ψ : ∀ (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (N : SheafOfModules.{u} (differentialOperatorSheaf Y)), DModulePairing (prod.fst : X ⨯ Y ⟶ X)
      (prod.snd : X ⨯ Y ⟶ Y) M N (((externalProduct X Y).obj M).obj N))
  (hψ : ∀ {M M' : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {N N' : SheafOfModules.{u} (differentialOperatorSheaf Y)} (a : M ⟶ M') (b : N ⟶ N')
    (m : DSections M U) (n : DSections N V),
    (((externalProduct X Y).map a).app N ≫ ((externalProduct X Y).obj M').map b).val.app
      (op (prodOpen (prod.fst : X ⨯ Y ⟶ X) (prod.snd : X ⨯ Y ⟶ Y) U V))
        ((ψ M N).app U V m n) = (ψ M' N').app U V (a.val.app (op U) m) (b.val.app (op V) n))

include hψ in
/-- A natural pairing is fixed by its value on the generators of the free modules. -/
theorem eq_operatorSMul_externalPairing {D : differentialOperatorsOn (X ⨯ Y) (prodOpen _ _ U V)}
    (hD : operatorSMul _ D ((externalPairing X Y (freeOn (differentialOperatorSheaf X) U)
        (freeOn (differentialOperatorSheaf Y) V)).app U V (freeOnSection _ U) (freeOnSection _ V)) =
      (ψ _ _).app U V (freeOnSection _ U) (freeOnSection _ V))
    (M N) (m : DSections M U) (n : DSections N V) :
    (ψ M N).app U V m n = operatorSMul _ D ((externalPairing X Y M N).app U V m n) := by
  let a := (freeOnEquiv U M).symm m
  let b := (freeOnEquiv V N).symm n
  have ha := (app_freeOnSection a).trans ((freeOnEquiv U M).apply_symm_apply m)
  have hb := (app_freeOnSection b).trans ((freeOnEquiv V N).apply_symm_apply n)
  have h := hψ a b (freeOnSection _ U) (freeOnSection _ V)
  have h' := externalProduct_map_externalPairing a b U V (freeOnSection _ U) (freeOnSection _ V)
  rw [ha, hb] at h h'
  refine h.symm.trans ((congrArg _ hD.symm).trans ?_)
  exact (map_smul (ModuleCat.Hom.hom _)
    (show (differentialOperatorSheaf (X ⨯ Y)).obj.obj (op _) from D) _).trans
      (congrArg (operatorSMul _ D) h')

include hU hV c e hψ in
/-- **Natural pairings.** Over a product of affine opens with coordinates a pairing of all modules
into their external products that is natural in both modules is the canonical one times a locally
constant function. -/
theorem exists_functionSMul_externalPairing :
    ∃ f, KaehlerDifferential.D k _ f = 0 ∧ ∀ M N m n, (ψ M N).app U V m n =
      functionSMul _ f ((externalPairing X Y M N).app U V m n) := by
  have hb := bijective_operatorSMul_externalPairing hU hV c e
  obtain ⟨D, hD⟩ := hb.2 ((ψ _ _).app U V (freeOnSection _ U) (freeOnSection _ V))
  have key := eq_operatorSMul_externalPairing ψ hψ hD
  obtain ⟨f, hf, h⟩ := exists_eq_mulOn (isPullback_prod_left X Y) hU hV c e (key _ _) hb.1
  exact ⟨f, hf, fun M N m n => (key M N m n).trans (congrArg (operatorSMul _ · _) h)⟩

end Coordinates

/-- **Uniqueness.** A pairing of all modules into their external products that is natural in both
modules and takes `1` and `1` to `1` is the canonical one. -/
theorem eq_externalPairing_of_natural
    (ψ : ∀ (M : SheafOfModules.{u} (differentialOperatorSheaf X))
      (N : SheafOfModules.{u} (differentialOperatorSheaf Y)), DModulePairing (prod.fst : X ⨯ Y ⟶ X)
        (prod.snd : X ⨯ Y ⟶ Y) M N (((externalProduct X Y).obj M).obj N))
    (hψ : ∀ {M M' : SheafOfModules.{u} (differentialOperatorSheaf X)}
      {N N' : SheafOfModules.{u} (differentialOperatorSheaf Y)} (a : M ⟶ M') (b : N ⟶ N')
      (U : X.left.Opens) (V : Y.left.Opens) (m : DSections M U) (n : DSections N V),
      (((externalProduct X Y).map a).app N ≫ ((externalProduct X Y).obj M').map b).val.app
        (op (prodOpen (prod.fst : X ⨯ Y ⟶ X) (prod.snd : X ⨯ Y ⟶ Y) U V))
          ((ψ M N).app U V m n) = (ψ M' N').app U V (a.val.app (op U) m) (b.val.app (op V) n))
    (h1 : ∀ (U : X.left.Opens) (V : Y.left.Opens), (productEvaluation X Y).val.app
      (op (prodOpen (prod.fst : X ⨯ Y ⟶ X) (prod.snd : X ⨯ Y ⟶ Y) U V))
        ((ψ (structureModule X) (structureModule Y)).app U V (1 : Γ(X.left, U))
          (1 : Γ(Y.left, V))) = (1 : Γ((X ⨯ Y).left, prodOpen prod.fst prod.snd U V)))
    (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (N : SheafOfModules.{u} (differentialOperatorSheaf Y)) : ψ M N = externalPairing X Y M N := by
  refine DModulePairing.ext (funext fun U => funext fun V => AddMonoidHom.ext fun m =>
    AddMonoidHom.ext fun n => dSections_ext_nhds fun z hz => ?_)
  obtain ⟨U', hx, hU', hU, r, ⟨c⟩⟩ := exists_coordinateSystem_le (V := U) hz.1
  obtain ⟨V', hy, hV', hV, s, ⟨e⟩⟩ := exists_coordinateSystem_le (V := V) hz.2
  refine ⟨prodOpen prod.fst prod.snd U' V', inf_le_inf (fun _ h => hU' h) (fun _ h => hV' h),
    ⟨hx, hy⟩, ?_⟩
  refine ((ψ M N).app_restrict hU' hV' m n).symm.trans (Eq.trans ?_
    ((externalPairing X Y M N).app_restrict hU' hV' m n))
  obtain ⟨f, -, hf⟩ := exists_functionSMul_externalPairing hU hV c e ψ fun a b => hψ a b U' V'
  let W := prodOpen (prod.fst : X ⨯ Y ⟶ X) (prod.snd : X ⨯ Y ⟶ Y) U' V'
  have h₁ : functionSMul (structureModule (X ⨯ Y)) f
      (show DSections (structureModule (X ⨯ Y)) W from (1 : Γ((X ⨯ Y).left, W))) = f := by
    show restrictSections (X ⨯ Y) le_rfl f * 1 = f
    rw [restrictSections_self, mul_one]
  have h₂ := (productEvaluation_pairing X Y _ (externalPairing_heq _ _) U' V' 1 1).trans
    ((congrArg₂ (· * ·) (map_one _) (map_one _)).trans
      (one_mul (1 : Γ((X ⨯ Y).left, W))))
  obtain rfl : f = 1 := h₁.symm.trans ((congrArg (functionSMul _ f) h₂.symm).trans
    ((map_smul (ModuleCat.Hom.hom _) (show (differentialOperatorSheaf (X ⨯ Y)).obj.obj (op W)
      from mulOn _ _ f) _).symm.trans ((congrArg _ (hf _ _ _ _).symm).trans (h1 U' V'))))
  refine (hf M N _ _).trans ?_
  rw [functionSMul, map_one]
  exact one_smul ((differentialOperatorSheaf (X ⨯ Y)).obj.obj (op _)) _

end LanglandsSatake

end
