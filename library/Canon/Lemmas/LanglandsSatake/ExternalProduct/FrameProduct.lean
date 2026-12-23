import Canon.ClassicalLanglands.DModule.ExternalProduct
import Canon.Lemmas.ClassicalLanglands.SixOperations.StalkFrameModule
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferCompose
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.InverseImageTensor.CoordinateFields
import Canon.Lemmas.LanglandsSatake.Convolution.GeneratingSections
import Canon.Lemmas.SatakeCategory.CoordinateVectorFields

/-!
# The product frame on the values of a pairing

When the coordinates of two affine opens together are coordinates of the open over both, the
derivations of the product frame act on the germs of `m ⊠ n` through the factor they come from,
and so do their monomials.

## Main results

* `LanglandsSatake.stalkOp_germPairing`
* `LanglandsSatake.opMonomial_smul_germPairing`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry ClassicalLanglands

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra stalkFunctionModule

variable {k : Type u} [Field k] [CharZero k] {X Y Z : Over (Spec (CommRingCat.of k))}

/-- On a smaller open the coordinate derivations still give the derivative. -/
theorem representsDerivative_restrict_coord
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) {U U' : X.left.Opens}
    (hU : IsAffineOpen U) {r : ℕ} (c : CoordinateSystem k Γ(X.left, U) (Fin r)) (h : U' ≤ U)
    (m : DSections M U') :
    RepresentsDerivative M U' m (fun i => restrictSections X h (c.coord i))
      fun i => operatorSMul M (restrictOperators X h ((differentialFrameOn X hU c).op i)) m := by
  intro T hT w hw
  refine (congrArg (fun Q => operatorSMul M Q (restrictDSection M hT m))
    (vectorField_eq_sum hU c (hT.trans h) hw)).trans ?_
  refine (Finset.sum_smul (R := (differentialOperatorSheaf X).obj.obj (op T))).trans
    (Finset.sum_congr rfl fun i _ => ?_)
  refine (mul_smul (α := (differentialOperatorSheaf X).obj.obj (op T)) _ _ _).trans ?_
  refine (congrArg (functionSMul M _) ?_).trans
    (congrArg (fun q => functionSMul M (w.1 ⟨T, le_rfl⟩ q) _)
      (restrictSections_restrictSections X h hT _).symm)
  refine (congrArg (fun Q => operatorSMul M Q (restrictDSection M hT m)) ?_).trans
    (restrictDSection_operatorSMul hT
      (restrictOperators X h ((differentialFrameOn X hU c).op i)) m).symm
  rfl

/-- A coordinate derivation on a restricted coordinate. -/
theorem restrictOperators_op_coord {U U' : X.left.Opens} (hU : IsAffineOpen U) {r : ℕ}
    (c : CoordinateSystem k Γ(X.left, U) (Fin r)) (h : U' ≤ U) (i j : Fin r) :
    (restrictOperators X h ((differentialFrameOn X hU c).op i)).1 ⟨U', le_rfl⟩
        (restrictSections X h (c.coord j)) = if i = j then 1 else 0 := by
  refine (((differentialFrameOn X hU c).op i).2.1 ⟨U, le_rfl⟩ ⟨U', h⟩ h (c.coord j)).symm.trans ?_
  refine (congrArg (restrictSections X h)
    (differentialFrameOn_op_apply X hU c i (c.coord j))).trans ?_
  rw [CoordinateSystem.deriv_coord, apply_ite (restrictSections X h), map_one, map_zero]

variable {p : Z ⟶ X} {q : Z ⟶ Y} {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {N : SheafOfModules.{u} (differentialOperatorSheaf Y)}
  {E : SheafOfModules.{u} (differentialOperatorSheaf Z)} (φ : DModulePairing p q M N E)
  {U : X.left.Opens} {V : Y.left.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
  (hW : IsAffineOpen (p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V)) {r s : ℕ}
  (c : CoordinateSystem k Γ(X.left, U) (Fin r)) (e : CoordinateSystem k Γ(Y.left, V) (Fin s))
  (c' : CoordinateSystem k Γ(Z.left, p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V) (Fin (r + s)))
  (hc' : c'.coord = Fin.append (fun i => pullbackSections p inf_le_left (c.coord i))
    fun j => pullbackSections q inf_le_right (e.coord j))

include hc' in
/-- A derivation of the product frame on `m ⊠ n`, by the Leibniz rule. -/
theorem operatorSMul_op_pairing {U' : X.left.Opens} {V' : Y.left.Opens} (hU' : U' ≤ U)
    (hV' : V' ≤ V) (l : Fin (r + s)) (m : DSections M U') (n : DSections N V') :
    operatorSMul E (restrictOperators Z
        (inf_le_inf (p.left.preimage_mono hU') (q.left.preimage_mono hV'))
        ((differentialFrameOn Z hW c').op l)) (φ.app U' V' m n) =
      Fin.addCases
        (fun i => φ.app U' V'
          (operatorSMul M (restrictOperators X hU' ((differentialFrameOn X hU c).op i)) m) n)
        (fun j => φ.app U' V' m
          (operatorSMul N (restrictOperators Y hV' ((differentialFrameOn Y hV e).op j)) n)) l := by
  classical
  have hle := inf_le_inf (p.left.preimage_mono hU') (q.left.preimage_mono hV')
  have hv : IsVectorField (restrictOperators Z hle ((differentialFrameOn Z hW c').op l)) :=
    isVectorField_restrictOperators_op hW c' hle l
  have h := φ.app_derivative U' V' m n _ _ _ _ (representsDerivative_restrict_coord M hU c hU' m)
    (representsDerivative_restrict_coord N hV e hV' n) _ le_rfl _ hv
  have hres : ∀ {T : Over (Spec (CommRingCat.of k))} (P : SheafOfModules.{u}
      (differentialOperatorSheaf T)) {S : T.left.Opens} (t : DSections P S),
      restrictDSection P (le_refl S) t = t := fun P S t =>
    ConcreteCategory.congr_hom (P.val.presheaf.map_id _) t
  rw [hres] at h
  refine h.trans ?_
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, hres, restrictSections_self]
  have hp : ∀ i, restrictSections Z (inf_le_left : p.left ⁻¹ᵁ U' ⊓ q.left ⁻¹ᵁ V' ≤ _)
      ((p.left.app U').hom (restrictSections X hU' (c.coord i))) =
        restrictSections Z hle (c'.coord (Fin.castAdd s i)) := fun i => by
    rw [hc', Fin.append_left, Scheme.Hom.app_eq_appLE]
    exact ((restrict_pullbackSections p le_rfl inf_le_left _).trans
      (pullbackSections_restrict p inf_le_left hU' _).symm).trans
        (restrict_pullbackSections p inf_le_left hle _).symm
  have hq : ∀ j, restrictSections Z (inf_le_right : p.left ⁻¹ᵁ U' ⊓ q.left ⁻¹ᵁ V' ≤ _)
      ((q.left.app V').hom (restrictSections Y hV' (e.coord j))) =
        restrictSections Z hle (c'.coord (Fin.natAdd r j)) := fun j => by
    rw [hc', Fin.append_right, Scheme.Hom.app_eq_appLE]
    exact ((restrict_pullbackSections q le_rfl inf_le_right _).trans
      (pullbackSections_restrict q inf_le_right hV' _).symm).trans
        (restrict_pullbackSections q inf_le_right hle _).symm
  have h0 : ∀ z : DSections E (p.left ⁻¹ᵁ U' ⊓ q.left ⁻¹ᵁ V'), functionSMul E 0 z = 0 := fun z => by
    rw [functionSMul, map_zero]
    exact zero_smul ((differentialOperatorSheaf Z).obj.obj (op _)) _
  have h1 : ∀ z : DSections E (p.left ⁻¹ᵁ U' ⊓ q.left ⁻¹ᵁ V'), functionSMul E 1 z = z := fun z => by
    rw [functionSMul, map_one]
    exact one_smul ((differentialOperatorSheaf Z).obj.obj (op _)) _
  have hite : ∀ (P : Prop) [Decidable P] (z : DSections E (p.left ⁻¹ᵁ U' ⊓ q.left ⁻¹ᵁ V')),
      functionSMul E (if P then 1 else 0) z = if P then z else 0 := fun P _ z => by
    split_ifs
    exacts [h1 z, h0 z]
  have hne : ∀ (i : Fin r) (j : Fin s), Fin.castAdd s i ≠ Fin.natAdd r j := fun i j h =>
    absurd (congrArg Fin.val h) (by simp; omega)
  simp only [hp, hq, restrictOperators_op_coord hW c' hle, hite]
  induction l using Fin.addCases with
  | left i =>
    simp only [Fin.addCases_left, Fin.castAdd_inj, if_neg (hne _ _), Finset.sum_const_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, add_zero]
  | right i =>
    simp only [Fin.addCases_right, Fin.natAdd_inj, if_neg (hne _ _).symm, Finset.sum_const_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, zero_add]

variable {z : Z.left} (hx : p.left z ∈ U) (hy : q.left z ∈ V)

include hc' in
/-- **A derivation of the product frame on a product of germs.** -/
theorem stalkOp_germPairing (l : Fin (r + s))
    (a : StalkModule X M (p.left z)) (b : StalkModule Y N (q.left z)) :
    stalkOp Z hW c' (show z ∈ p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V from ⟨hx, hy⟩) l •
        germPairing φ z a b =
      Fin.addCases (fun i => germPairing φ z (stalkOp X hU c hx i • a) b)
        (fun j => germPairing φ z a (stalkOp Y hV e hy j • b)) l := by
  obtain ⟨U₁, h₁, m₁, ha⟩ := TopCat.Presheaf.exists_germ_eq M.val.presheaf a
  obtain ⟨V₁, g₁, n₁, hb⟩ := TopCat.Presheaf.exists_germ_eq N.val.presheaf b
  let m := restrictDSection M (inf_le_left : U₁ ⊓ U ≤ U₁) m₁
  let n := restrictDSection N (inf_le_left : V₁ ⊓ V ≤ V₁) n₁
  have hU₀ : p.left z ∈ U₁ ⊓ U := ⟨h₁, hx⟩
  have hV₀ : q.left z ∈ V₁ ⊓ V := ⟨g₁, hy⟩
  have ea : a = DerivedGeometry.moduleGerm X M _ hU₀ m :=
    ha.symm.trans (TopCat.Presheaf.germ_res_apply M.val.presheaf _ _ hU₀ m₁).symm
  have eb : b = DerivedGeometry.moduleGerm Y N _ hV₀ n :=
    hb.symm.trans (TopCat.Presheaf.germ_res_apply N.val.presheaf _ _ hV₀ n₁).symm
  have hz : z ∈ p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V := ⟨hx, hy⟩
  have hz₀ : z ∈ p.left ⁻¹ᵁ (U₁ ⊓ U) ⊓ q.left ⁻¹ᵁ (V₁ ⊓ V) := ⟨hU₀, hV₀⟩
  have hL : stalkOp Z hW c' hz l • germPairing φ z a b =
      DerivedGeometry.moduleGerm Z E z hz₀
        (operatorSMul E (restrictOperators Z
          (inf_le_inf (p.left.preimage_mono inf_le_right) (q.left.preimage_mono inf_le_right))
          ((differentialFrameOn Z hW c').op l)) (φ.app (U₁ ⊓ U) (V₁ ⊓ V) m n)) := by
    refine Eq.trans ?_ (DerivedGeometry.moduleGerm_smul Z E z hz₀ _ _).symm
    refine congrArg₂ (fun (P : OperatorStalk Z z) (v : StalkModule Z E z) => P • v)
      (operatorGerm_restrict Z z hz _ hz₀ _).symm ?_
    exact (congrArg₂ (germPairing φ z) ea eb).trans (germPairing_germ φ hU₀ hV₀ m n)
  refine hL.trans ((congrArg (DerivedGeometry.moduleGerm Z E z hz₀)
    (operatorSMul_op_pairing φ hU hV hW c e c' hc' inf_le_right inf_le_right l m n)).trans ?_)
  induction l using Fin.addCases with
  | left i =>
    rw [Fin.addCases_left, Fin.addCases_left]
    refine (germPairing_germ φ hU₀ hV₀ _ _).symm.trans (congrArg₂ (germPairing φ z) ?_ eb.symm)
    refine (DerivedGeometry.moduleGerm_smul X M _ hU₀ _ _).trans ?_
    exact congrArg₂ (fun (P : OperatorStalk X (p.left z)) (v : StalkModule X M (p.left z)) =>
      P • v) (operatorGerm_restrict X _ hx _ hU₀ _) ea.symm
  | right i =>
    rw [Fin.addCases_right, Fin.addCases_right]
    refine (germPairing_germ φ hU₀ hV₀ _ _).symm.trans (congrArg₂ (germPairing φ z) ea.symm ?_)
    refine (DerivedGeometry.moduleGerm_smul Y N _ hV₀ _ _).trans ?_
    exact congrArg₂ (fun (P : OperatorStalk Y (q.left z)) (v : StalkModule Y N (q.left z)) =>
      P • v) (operatorGerm_restrict Y _ hy _ hV₀ _) eb.symm

/-- An exponent of the product as a pair of exponents of the factors. -/
def splitExponent (r s : ℕ) : (Fin (r + s) →₀ ℕ) ≃+ (Fin r →₀ ℕ) × (Fin s →₀ ℕ) :=
  (Finsupp.domCongr finSumFinEquiv.symm).trans Finsupp.sumFinsuppAddEquivProdFinsupp

theorem splitExponent_single_castAdd (i : Fin r) :
    splitExponent r s (Finsupp.single (Fin.castAdd s i) 1) = (Finsupp.single i 1, 0) := by
  classical
  refine Prod.ext (Finsupp.ext fun j => ?_) (Finsupp.ext fun j => ?_) <;>
    simp [splitExponent, Finsupp.single_apply, Fin.ext_iff]

theorem splitExponent_single_natAdd (i : Fin s) :
    splitExponent r s (Finsupp.single (Fin.natAdd r i) 1) = (0, Finsupp.single i 1) := by
  classical
  refine Prod.ext (Finsupp.ext fun j => ?_) (Finsupp.ext fun j => ?_) <;>
    simp [splitExponent, Finsupp.single_apply, Fin.ext_iff]

include hc' in
/-- **A monomial of the product frame on a product of germs.** -/
theorem opMonomial_smul_germPairing (γ : Fin (r + s) →₀ ℕ)
    (a : StalkModule X M (p.left z)) (b : StalkModule Y N (q.left z)) :
    (stalkFrame Z hW c' (show z ∈ p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V from ⟨hx, hy⟩)).opMonomial γ •
        germPairing φ z a b =
      germPairing φ z ((stalkFrame X hU c hx).opMonomial (splitExponent r s γ).1 • a)
        ((stalkFrame Y hV e hy).opMonomial (splitExponent r s γ).2 • b) := by
  induction γ using Finsupp.induction_linear generalizing a b with
  | zero => simp only [map_zero, Prod.fst_zero, Prod.snd_zero, DifferentialFrame.opMonomial_zero,
      one_smul]
  | add γ δ hγ hδ =>
    simp only [map_add, Prod.fst_add, Prod.snd_add, DifferentialFrame.opMonomial_add, mul_smul,
      hδ, hγ]
  | single l k =>
    induction k generalizing a b with
    | zero => simp only [Finsupp.single_zero, map_zero, Prod.fst_zero, Prod.snd_zero,
        DifferentialFrame.opMonomial_zero, one_smul]
    | succ k ih =>
      rw [add_comm k 1, Finsupp.single_add, map_add, Prod.fst_add,
        Prod.snd_add, DifferentialFrame.opMonomial_add, mul_smul, ih,
        DifferentialFrame.opMonomial_single]
      refine (stalkOp_germPairing φ hU hV hW c e c' hc' hx hy l _ _).trans ?_
      induction l using Fin.addCases with
      | left i =>
        simp only [Fin.addCases_left, splitExponent_single_castAdd, mul_smul,
          DifferentialFrame.opMonomial_add, DifferentialFrame.opMonomial_single, zero_add]
        rfl
      | right i =>
        simp only [Fin.addCases_right, splitExponent_single_natAdd, mul_smul,
          DifferentialFrame.opMonomial_add, DifferentialFrame.opMonomial_single, zero_add]
        rfl

end LanglandsSatake

end
