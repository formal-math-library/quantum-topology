import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferFormLinear
import Canon.Lemmas.SatakeTheory.DModuleFoundations.DeltaTransfer
import Canon.Lemmas.SatakeTheory.DModuleFoundations.LineSymbols
import Canon.Lemmas.SatakeTheory.DModuleFoundations.PointTransfer

/-!
# The transfer bimodules to and from a point

For the map `p` of a smooth scheme `Y` to the point the module `D_{pt←Y}` is the canonical bundle
of `Y`, on which the differential operators act from the right through their transposes. At a
rational point of the affine line the module `D_{𝔸¹←pt}` is `k[∂] δ`.

## Main results

* `ClassicalLanglands.exists_equiv_topForm`, `ClassicalLanglands.exists_bimodule_equiv_topForm`
* `ClassicalLanglands.exists_delta_at`, `ClassicalLanglands.exists_bimodule_delta_at`,
  `ClassicalLanglands.exists_delta_line`
-/

universe u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory DerivedGeometry Opposite TopologicalSpace

attribute [local instance] sectionsAlgebra

open Point

section Actions

variable {k : Type u} [Field k] {Y Y' : Over (Spec (CommRingCat.of k))} (f : Y ⟶ Y')

/-- The operator between the top forms of two opens given by a section of `D_{Y'←Y}`. -/
def transferValue {U : Y.left.Opens} (φ : (formSetting f).operators U)
    (p : OperatorIndex f.left.base U) : TopForm Y' p.1.1 →ₗ[k] TopForm Y p.1.2 :=
  φ.1 p

variable [CharZero k]

/-- An operator acts from the right by its transpose on the values. -/
theorem transferValue_formPostcompose [Smooth Y.hom] {U V : Y.left.Opens} (h : U ≤ V)
    (Q : differentialOperatorsOn Y V) (φ : (formSetting f).operators U)
    (p : OperatorIndex f.left.base U) (η : TopForm Y' p.1.1) :
    transferValue f (formPostcompose f (transposeOn h Q) φ) p η =
      (transpose Y V Q).unop.1 ⟨p.1.2, p.2.1.trans h⟩ (transferValue f φ p η) :=
  rfl

variable [Smooth Y'.hom]

/-- The right action of an operator is composition with its transpose. -/
theorem formRightAction_eq [Smooth Y.hom] {U V : Y.left.Opens} (h : U ≤ V)
    (Q : differentialOperatorsOn Y V) (φ : (formRelativeAction f).carrier.obj (op U)) :
    formRightAction f h (MulOpposite.op Q) φ = formPostcompose f (transposeOn h Q) φ :=
  transferBimoduleLeft_act_eq h Q φ

/-- The transpose of a constant multiplies forms. -/
theorem transpose_constant {V : Y'.left.Opens} (c : k) (W : {W : Y'.left.Opens // W ≤ V})
    (η : TopForm Y' W.1) :
    (transpose Y' V (mulOn Y' V (algebraMap k _ c))).unop.1 W η = c • η := by
  rw [transpose_mulOn, smul_eq_algebraMap_smul]
  exact congrArg (fun a : Γ(Y'.left, W.1) => a • η) (AlgHom.commutes (restrictSections Y' W.2) c)

/-- An operator acts from the left by its transpose on the arguments. -/
theorem transferValue_formPrecompose {U : Y.left.Opens} {V : Y'.left.Opens} (h : U ≤ f.left ⁻¹ᵁ V)
    (P : differentialOperatorsOn Y' V) (φ : (formSetting f).operators U)
    (p : OperatorIndex f.left.base U) (η : TopForm Y' p.1.1) :
    transferValue f (formPrecompose f h P φ) p η = transferValue f φ (OperatorSetting.shrink h p)
      ((transpose Y' V P).unop.1 ⟨p.1.1 ⊓ V, inf_le_right⟩ (TopForm.restrict inf_le_left η)) :=
  rfl

/-- Constants act on the operators between top forms by multiplication. -/
theorem transferValue_constant {U : Y.left.Opens} {V : Y'.left.Opens} (h : U ≤ f.left ⁻¹ᵁ V)
    (c : k) (φ : (formSetting f).operators U) (p : OperatorIndex f.left.base U)
    (η : TopForm Y' p.1.1) :
    transferValue f (formPrecompose f h (mulOn Y' V (algebraMap k _ c)) φ) p η =
      c • transferValue f φ p η := by
  rw [transferValue_formPrecompose, transpose_constant]
  exact (map_smul (transferValue f φ (OperatorSetting.shrink h p)) c _).trans
    (congrArg (c • ·) (OperatorSetting.apply_shrink φ h p η fun _ => rfl))

end Actions

variable {k : Type u} [Field k] [CharZero k]

local instance : Smooth (point k).hom := inferInstanceAs (Smooth (𝟙 _))

section Forms

variable {Y : Over (Spec (CommRingCat.of k))} [Smooth Y.hom] (p : Y ⟶ point k)

/-- The value of a section of `D_{pt←Y}` on the form one of the point. -/
def evalUnitForm (U : Y.left.Opens) : (formRelativeAction p).carrier.obj (op U) →+ TopForm Y U :=
  AddMonoidHom.mk' (fun φ => transferValue p φ ⟨(⊤, U), le_rfl, le_top⟩ (unitForm ⊤)) fun _ _ => rfl

theorem evalUnitForm_formRightAction {U V : Y.left.Opens} (h : U ≤ V)
    (Q : differentialOperatorsOn Y V) (φ : (formRelativeAction p).carrier.obj (op U)) :
    evalUnitForm p U (formRightAction p h (MulOpposite.op Q) φ) =
      (transpose Y V Q).unop.1 ⟨U, h⟩ (evalUnitForm p U φ) :=
  (congrArg (evalUnitForm p U) (formRightAction_eq p h Q φ)).trans
    (transferValue_formPostcompose p h Q φ ⟨(⊤, U), le_rfl, le_top⟩ (unitForm ⊤))

theorem evalUnitForm_constant {U : Y.left.Opens} (c : k)
    (φ : (formRelativeAction p).carrier.obj (op U)) :
    evalUnitForm p U ((formRelativeAction p).act (V := ⊤) le_top
      (mulOn (point k) ⊤ (algebraMap k _ c)) φ) = c • evalUnitForm p U φ :=
  transferValue_constant p le_top c φ ⟨(⊤, U), le_rfl, le_top⟩ (unitForm ⊤)

/-- For the map of a smooth scheme `Y` to the point, `D_{pt←Y}` is the canonical bundle of `Y`: an
operator of `Y` acts through its transpose and a constant by multiplication. -/
theorem exists_equiv_topForm (U : Y.left.Opens) :
    ∃ e : (formRelativeAction p).carrier.obj (op U) ≃+ TopForm Y U,
      (∀ (V : Y.left.Opens) (h : U ≤ V) (Q : differentialOperatorsOn Y V)
          (φ : (formRelativeAction p).carrier.obj (op U)),
        e (formRightAction p h (MulOpposite.op Q) φ) = (transpose Y V Q).unop.1 ⟨U, h⟩ (e φ)) ∧
      ∀ (c : k) (φ : (formRelativeAction p).carrier.obj (op U)),
        e ((formRelativeAction p).act (V := ⊤) le_top (mulOn (point k) ⊤ (algebraMap k _ c)) φ) =
          c • e φ :=
  ⟨AddEquiv.ofBijective (evalUnitForm p U) (bijective_formOperators_unitForm p U),
    fun _ h Q φ => evalUnitForm_formRightAction p h Q φ, fun c φ => evalUnitForm_constant p c φ⟩

/-- For the map of a smooth scheme `Y` to the point the bimodule `D_{pt←Y}` is the canonical bundle
of `Y`, with the right action of the operators of `Y` through their transposes. -/
theorem exists_bimodule_equiv_topForm (U : Y.left.Opens) :
    ∃ e : (transferBimoduleLeft p).carrier.obj (op U) ≃+ TopForm Y U,
      ∀ (V : Y.left.Opens) (h : U ≤ V) (Q : differentialOperatorsOn Y V)
        (t : (transferBimoduleLeft p).carrier.obj (op U)),
        e ((transferBimoduleLeft p).act (U := U) (V := V) h (MulOpposite.op Q) t) =
          (transpose Y V Q).unop.1 ⟨U, h⟩ (e t) :=
  ⟨AddEquiv.ofBijective (evalUnitForm p U) (bijective_formOperators_unitForm p U),
    fun _ h Q φ => evalUnitForm_formRightAction p h Q φ⟩

end Forms

section Line

open Polynomial

omit [CharZero k] in
/-- A constant is the operator which multiplies by it. -/
theorem algebraMap_eq_mulOn {X : Over (Spec (CommRingCat.of k))} (U : X.left.Opens) (c : k) :
    algebraMap k (differentialOperatorsOn X U) c = mulOn X U (algebraMap k _ c) :=
  Subtype.ext (funext fun W => LinearMap.ext fun s => by
    refine (Algebra.smul_def c s).trans (congrArg (· * s) ?_)
    exact (AlgHom.commutes (restrictSections X W.2) c).symm)

variable {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom] (o : point k ⟶ X)
  (e : MvPolynomial (Fin 1) k ≃+ (formRelativeAction o).carrier.obj (op ⊤))

/-- Powers of an operator which acts as a multiplication. -/
theorem act_pow {d : (differentialOperatorSheaf X).obj.obj (op ⊤)}
    (hd : ∀ q, (formRelativeAction o).act (V := ⊤) le_top d (e q) = e (q * MvPolynomial.X 0))
    (n : ℕ) (q : MvPolynomial (Fin 1) k) :
    (formRelativeAction o).act (V := ⊤) le_top (d ^ n) (e q) = e (q * MvPolynomial.X 0 ^ n) := by
  induction n generalizing q with
  | zero => rw [pow_zero, map_one, pow_zero, mul_one]; rfl
  | succ n ih =>
    rw [pow_succ, map_mul]
    refine (congrArg ((formRelativeAction o).act (V := ⊤) le_top (d ^ n)) (hd q)).trans ?_
    rw [ih, mul_assoc, ← pow_succ']

/-- Polynomials in an operator applied to a generator on which it acts as a multiplication. -/
theorem act_aeval {d : differentialOperatorsOn X ⊤}
    (hd : ∀ q, (formRelativeAction o).act (V := ⊤) le_top d (e q) = e (q * MvPolynomial.X 0))
    (hc : ∀ c : k, (formRelativeAction o).act (V := ⊤) le_top
      (mulOn X ⊤ (algebraMap k _ c)) (e 1) = e (MvPolynomial.C c)) (q : k[X]) :
    (formRelativeAction o).act (V := ⊤) le_top (aeval d q) (e 1) =
      e (aeval (MvPolynomial.X 0) q) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add (aeval (MvPolynomial.X 0)), map_add e, ← hp, ← hq, map_add (aeval d)]
    exact DFunLike.congr_fun (map_add ((formRelativeAction o).act (V := ⊤) le_top) _ _) (e 1)
  | monomial n c =>
    have h : aeval d (monomial n c) = d ^ n * mulOn X ⊤ (algebraMap k _ c) := by
      rw [aeval_monomial, Algebra.commutes, algebraMap_eq_mulOn]
    rw [h, aeval_monomial]
    refine (DFunLike.congr_fun (map_mul ((formRelativeAction o).act (V := ⊤) le_top) _ _)
      (e 1)).trans ?_
    refine (congrArg ((formRelativeAction o).act (V := ⊤) le_top (d ^ n)) (hc c)).trans ?_
    exact act_pow o e hd n _

omit [CharZero k] in
/-- Polynomials in one variable, written with one index. -/
theorem bijective_aeval_X : Function.Bijective (aeval (MvPolynomial.X 0) :
    k[X] →ₐ[k] MvPolynomial (Fin 1) k) := by
  have h₁ : (MvPolynomial.aeval fun _ : Fin 1 => (X : k[X])).comp
      (aeval (MvPolynomial.X 0)) = AlgHom.id k k[X] := by ext; simp
  have h₂ : (aeval (MvPolynomial.X 0)).comp (MvPolynomial.aeval fun _ : Fin 1 => (X : k[X])) =
      AlgHom.id k (MvPolynomial (Fin 1) k) :=
    MvPolynomial.algHom_ext fun i => by simp [Subsingleton.elim i 0]
  exact Function.bijective_iff_has_inverse.2 ⟨MvPolynomial.aeval fun _ => X,
    fun q => AlgHom.congr_fun h₁ q, fun q => AlgHom.congr_fun h₂ q⟩

/-- At a rational point of an affine curve with a coordinate `x` that vanishes there the module
`D_{X←pt}` is `k[∂] δ`. -/
theorem exists_delta_of_coordinate (hU : IsAffineOpen (⊤ : X.left.Opens))
    (c : CoordinateSystem k Γ(X.left, ⊤) (Fin 1)) (hd : ⊤ ≤ dimensionLocus X 1) :
    ∃ (x : Γ(X.left, ⊤)) (d : vectorFields X ⊤) (δ : (formRelativeAction o).carrier.obj (op ⊤)),
      vectorFieldApply d x = 1 ∧
        (formRelativeAction o).act (V := ⊤) le_top (mulOn _ ⊤ x) δ = 0 ∧
        Function.Bijective fun q : k[X] =>
          (formRelativeAction o).act (V := ⊤) le_top (aeval d.1 q) δ := by
  obtain ⟨e, h₁, h₂, -⟩ := exists_deltaEquiv o hU c hd le_top
  obtain ⟨r, hr⟩ := algebraMap_top_bijective.2 (pullbackSections o le_top (c.coord 0))
  let d := (vectorFieldsEquivDerivation hU).symm (c.deriv 0)
  have hd : d.1 = (differentialFrameOn _ hU c).op 0 := coe_vectorField_deriv hU c 0
  refine ⟨c.coord 0 - algebraMap k _ r, d, e 1, ?_, ?_, ?_⟩
  · have h : vectorFieldApply d (algebraMap k _ r) = 0 := by
      rw [← toDerivation_apply, Derivation.map_algebraMap]
    rw [map_sub, h, sub_zero]
    exact vectorFieldApply_deriv_coord hU c 0
  · have hx : (pullbackSections o le_top (c.coord 0 - algebraMap k _ r) :
        Γ((point k).left, ⊤)) = algebraMap k _ 0 := by
      rw [map_sub, AlgHom.commutes, hr, sub_self, map_zero]
    exact (h₂ _ 0 hx).trans ((congrArg e (map_zero _)).trans (map_zero e))
  · have hd' (q) : (formRelativeAction o).act (V := ⊤) le_top d.1 (e q) =
        e (q * MvPolynomial.X 0) :=
      (congrArg (fun P => (formRelativeAction o).act (V := ⊤) le_top P (e q)) hd).trans (h₁ 0 q)
    have h := act_aeval o e hd' fun c => h₂ _ c (AlgHom.commutes _ c)
    exact (congrArg Function.Bijective (funext h)).mpr (e.bijective.comp bijective_aeval_X)

variable (k) in
/-- At a rational point of the affine line the module `D_{𝔸¹←pt}` is `k[∂] δ`: for the coordinate
`x` that vanishes at the point and its derivation `∂` there is a section `δ` with `x δ = 0`, and
every section is `q(∂) δ` for exactly one polynomial `q`. -/
theorem exists_delta_at [Smooth (affineSpaceOver k 1).hom] (o : point k ⟶ affineSpaceOver k 1) :
    ∃ (x : Γ((affineSpaceOver k 1).left, ⊤)) (d : vectorFields (affineSpaceOver k 1) ⊤)
      (δ : (formRelativeAction o).carrier.obj (op ⊤)), vectorFieldApply d x = 1 ∧
        (formRelativeAction o).act (V := ⊤) le_top (mulOn _ ⊤ x) δ = 0 ∧
        Function.Bijective fun q : k[X] =>
          (formRelativeAction o).act (V := ⊤) le_top (aeval d.1 q) δ :=
  exists_delta_of_coordinate o (isAffineOpen_top (Spec _)) (affineSpaceCoordinates k 1)
    (LanglandsStatement.dimensionLocus_eq_top _ 1).ge

variable (k) in
/-- The bimodule `D_{𝔸¹←pt}` at a rational point of the affine line is `k[∂] δ`, over the operators
of the line near the point. -/
theorem exists_bimodule_delta_at [Smooth (affineSpaceOver k 1).hom]
    (o : point k ⟶ affineSpaceOver k 1) :
    ∃ (x : Γ((affineSpaceOver k 1).left, ⊤)) (d : vectorFields (affineSpaceOver k 1) ⊤)
      (δ : (transferBimoduleLeft o).carrier.obj (op ⊤)), vectorFieldApply d x = 1 ∧
        (show (inverseImageRing o.left.base (differentialOperatorSheaf _).obj).obj.obj (op ⊤) from
          toGerms (V := ⊤) le_top (mulOn _ ⊤ x)) • δ = 0 ∧
        Function.Bijective fun q : k[X] =>
          (show (inverseImageRing o.left.base (differentialOperatorSheaf _).obj).obj.obj (op ⊤) from
            toGerms (V := ⊤) le_top (aeval d.1 q)) • δ := by
  obtain ⟨x, d, δ, h₁, h₂, h₃⟩ := exists_delta_at k o
  refine ⟨x, d, δ, h₁, ((formRelativeAction o).smul_toGerms _ _ δ).trans h₂, ?_⟩
  exact (congrArg Function.Bijective (funext fun q =>
    (formRelativeAction o).smul_toGerms _ _ δ)).mpr h₃

omit [CharZero k] in
variable (k) in
/-- The affine line has a rational point. -/
theorem nonempty_point_hom_line : Nonempty (point k ⟶ affineSpaceOver k 1) :=
  ⟨Over.homMk (Spec.map (CommRingCat.ofHom (MvPolynomial.eval fun _ : Fin 1 => (0 : k))))
    ((Spec.map_comp _ _).symm.trans ((congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a =>
      MvPolynomial.eval_C a))).trans (Spec.map_id _)))⟩

variable (k) in
/-- On the affine line there are a rational point `o`, a coordinate `x` with its derivation `∂` and
a section `δ` of `D_{𝔸¹←pt}` with `x δ = 0` such that every section is `q(∂) δ` for exactly one
polynomial `q`. -/
theorem exists_delta_line : ∃ (X : Over (Spec (CommRingCat.of k))) (_ : Smooth X.hom)
    (o : point k ⟶ X) (x : Γ(X.left, ⊤)) (d : vectorFields X ⊤)
    (δ : (formRelativeAction o).carrier.obj (op ⊤)), vectorFieldApply d x = 1 ∧
      (formRelativeAction o).act (V := ⊤) le_top (mulOn X ⊤ x) δ = 0 ∧
      Function.Bijective fun q : k[X] =>
        (formRelativeAction o).act (V := ⊤) le_top (aeval d.1 q) δ := by
  have : Smooth (affineSpaceOver k 1).hom := SmoothOfRelativeDimension.smooth 1 _
  obtain ⟨o⟩ := nonempty_point_hom_line k
  exact ⟨_, this, o, exists_delta_at k o⟩

end Line

end ClassicalLanglands
