import Canon.Lemmas.FurtherNotions.DModuleExamples.PairAcyclic
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExteriorProduct.TensorSection

/-!
# The stalks of pairs of operators

The sheaf of rings `D ⊗ D` over the base field `k` has at a point `x` the stalk `D_x ⊗ D_x`.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  HomologicalComplex TensorProduct

open ClassicalLanglands.DerivedTensor (stalkObj moduleGerm ringGerm)

open SatakePackage.LanglandsSatake

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra stalkFunctionModule

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} (x : X.left)

/-- The constants near a point. -/
@[implicit_reducible]
def stalkConstants : Algebra k (X.left.presheaf.stalk x) :=
  ((X.left.presheaf.germ ⊤ x trivial).hom.comp (algebraMap k Γ(X.left, ⊤))).toAlgebra

attribute [local instance] stalkConstants

variable {x} in
theorem germ_algebraMap {U : X.left.Opens} (hx : x ∈ U) (c : k) :
    X.left.presheaf.germ U x hx (algebraMap k Γ(X.left, U) c) =
      algebraMap k (X.left.presheaf.stalk x) c :=
  (congrArg (X.left.presheaf.germ U x hx)
    ((restrictSections X (le_top : U ≤ ⊤)).commutes c).symm).trans
    (TopCat.Presheaf.germ_res_apply X.left.presheaf (homOfLE le_top) x hx _)

/-- The germ of an operator on the first factor. -/
def firstGerm : OperatorStalk X x →+* biStalk X x :=
  ((TopCat.Presheaf.stalkFunctor RingCat.{u} x).map (firstFactor X).hom).hom

/-- The germ of an operator on the second factor. -/
def secondGerm : OperatorStalk X x →+* biStalk X x :=
  ((TopCat.Presheaf.stalkFunctor RingCat.{u} x).map (secondFactor X).hom).hom

variable {x} in
theorem firstGerm_operatorGerm {U : X.left.Opens} (hx : x ∈ U) (P : differentialOperatorsOn X U) :
    firstGerm x (operatorGerm X x hx P) = biGerm x U hx (P ⊗ₜ 1) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx (firstFactor X).hom P

variable {x} in
theorem secondGerm_operatorGerm {U : X.left.Opens} (hx : x ∈ U) (P : differentialOperatorsOn X U) :
    secondGerm x (operatorGerm X x hx P) = biGerm x U hx (1 ⊗ₜ P) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx (secondFactor X).hom P

variable {x} in
/-- The germ of a pair of operators. -/
theorem biGerm_tmul {U : X.left.Opens} (hx : x ∈ U) (P Q : differentialOperatorsOn X U) :
    biGerm x U hx (P ⊗ₜ Q) =
      firstGerm x (operatorGerm X x hx P) * secondGerm x (operatorGerm X x hx Q) := by
  rw [firstGerm_operatorGerm, secondGerm_operatorGerm, ← map_mul]
  exact congrArg (biGerm x U hx) (by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one])

/-- Two germs of operators have representatives on one open. -/
theorem exists_operatorGerm_pair (P Q : OperatorStalk X x) :
    ∃ (U : X.left.Opens) (hx : x ∈ U) (P' Q' : differentialOperatorsOn X U),
      operatorGerm X x hx P' = P ∧ operatorGerm X x hx Q' = Q := by
  obtain ⟨U, hU, P, rfl⟩ := exists_operatorGerm_eq X x P
  obtain ⟨V, hV, Q, rfl⟩ := exists_operatorGerm_eq X x Q
  exact ⟨U ⊓ V, ⟨hU, hV⟩, restrictOperators X inf_le_left P, restrictOperators X inf_le_right Q,
    operatorGerm_restrict X x hU inf_le_left _ P, operatorGerm_restrict X x hV inf_le_right _ Q⟩

/-- Operators on the two factors commute. -/
theorem commute_firstGerm_secondGerm (P Q : OperatorStalk X x) :
    Commute (firstGerm x P) (secondGerm x Q) := by
  obtain ⟨U, hx, P, Q, rfl, rfl⟩ := exists_operatorGerm_pair x P Q
  rw [firstGerm_operatorGerm, secondGerm_operatorGerm]
  exact Commute.map (tmul_one_mul_one_tmul X _ _) (biGerm x U hx)

/-- The germs of operators as a module over those of functions. -/
@[implicit_reducible]
def operatorFunctionModule : Module (X.left.presheaf.stalk x) (OperatorStalk X x) :=
  Module.compHom _ (stalkCoeff X x)

attribute [local instance] operatorFunctionModule

/-- The germs of operators as a vector space. -/
@[implicit_reducible]
def operatorScalarModule : Module k (OperatorStalk X x) :=
  Module.compHom _ (algebraMap k (X.left.presheaf.stalk x))

attribute [local instance] operatorScalarModule

instance : IsScalarTower k (X.left.presheaf.stalk x) (OperatorStalk X x) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

variable {x} in
/-- The germs of operators, linearly over the constants. -/
def operatorGermLinear {U : X.left.Opens} (hx : x ∈ U) :
    differentialOperatorsOn X U →ₗ[k] OperatorStalk X x where
  toFun := operatorGerm X x hx
  map_add' := map_add _
  map_smul' c P := by
    change _ = stalkCoeff X x (algebraMap k (X.left.presheaf.stalk x) c) * operatorGerm X x hx P
    rw [← germ_algebraMap hx, stalkCoeff_germ, ← map_mul, mulOn_algebraMap]
    exact congrArg _ (Algebra.smul_def c P)

variable {x} in
/-- A pair of operators with zero germ vanishes near the point. -/
theorem exists_restrictBiOperators_eq_zero {U : X.left.Opens} (hx : x ∈ U) {E : BiOperators X U}
    (hE : biGerm x U hx E = 0) :
    ∃ (W : X.left.Opens) (h : W ≤ U), x ∈ W ∧ restrictBiOperators X h E = 0 := by
  obtain ⟨W₁, hxW₁, i₁, j₁, e₁⟩ := TopCat.Presheaf.germ_eq (C := RingCat.{u})
    (biOperatorSheaf X).obj x hx hx ((toBiOperatorSheaf X).app (op U) E) 0
    (hE.trans (map_zero (ringGerm _ x U hx)).symm)
  have e₂ : (toBiOperatorSheaf X).app (op W₁) (restrictBiOperators X i₁.le E) =
      (toBiOperatorSheaf X).app (op W₁) 0 :=
    (ConcreteCategory.congr_hom ((toBiOperatorSheaf X).naturality i₁.op) E).trans
      (e₁.trans ((map_zero _).trans (map_zero _).symm))
  obtain ⟨W₂, i₂, hW₂, hxW₂⟩ := Presheaf.equalizerSieve_mem (Opens.grothendieckTopology X.left)
    (toBiOperatorSheaf X) _ _ e₂ x hxW₁
  refine ⟨W₂, i₂.le.trans i₁.le, hxW₂, ?_⟩
  refine Eq.trans ?_ (hW₂.trans (map_zero _))
  exact ConcreteCategory.congr_hom ((biOperatorPresheaf X).map_comp i₁.op i₂.op) E

variable {x} in
/-- Restriction does not change germs of pairs. -/
theorem map_operatorGermLinear_restrict {U W : X.left.Opens} (h : W ≤ U) (hx : x ∈ W)
    (E : BiOperators X U) :
    TensorProduct.map (operatorGermLinear hx) (operatorGermLinear hx) (restrictBiOperators X h E) =
      TensorProduct.map (operatorGermLinear (h hx)) (operatorGermLinear (h hx)) E := by
  induction E using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add E F hE hF => simp only [map_add, hE, hF]
  | tmul P Q =>
    rw [restrictBiOperators_tmul]
    exact congrArg₂ (· ⊗ₜ[k] ·) (operatorGerm_restrict X x (h hx) h hx P)
      (operatorGerm_restrict X x (h hx) h hx Q)

/-- Restriction keeps the germs that come from an open. -/
theorem range_operatorGermLinear_le {U W : X.left.Opens} (h : W ≤ U) (hx : x ∈ W) :
    LinearMap.range (operatorGermLinear (h hx)) ≤ LinearMap.range (operatorGermLinear hx) := by
  rintro _ ⟨P, rfl⟩
  exact ⟨restrictOperators X h P, operatorGerm_restrict X x (h hx) h hx P⟩

/-- The germs of pairs of operators, on tensors. -/
def biGermHom {U : X.left.Opens} (hx : x ∈ U) :
    differentialOperatorsOn X U ⊗[k] differentialOperatorsOn X U →+ biStalk X x :=
  AddMonoidHom.mk' (fun E : BiOperators X U => biGerm x U hx E) (map_add (biGerm x U hx))

/-- A pair of operators with zero germ has a zero pair of germs. -/
theorem map_operatorGermLinear_eq_zero {U : X.left.Opens} (hx : x ∈ U)
    {E : differentialOperatorsOn X U ⊗[k] differentialOperatorsOn X U}
    (hE : biGermHom x hx E = 0) :
    TensorProduct.map (operatorGermLinear hx) (operatorGermLinear hx) E = 0 := by
  obtain ⟨W, h, hxW, hW⟩ := exists_restrictBiOperators_eq_zero hx (E := E) hE
  exact (map_operatorGermLinear_restrict h hxW E).symm.trans
    ((congrArg (TensorProduct.map (operatorGermLinear hxW) (operatorGermLinear hxW)) hW).trans
      (LinearMap.map_zero _))

/-- Germs of operators have sections. -/
theorem exists_operatorGermLinear_eq (P : OperatorStalk X x) :
    ∃ (U : {U : X.left.Opens // x ∈ U}) (Q : differentialOperatorsOn X U.1),
      operatorGermLinear (k := k) U.2 Q = P := by
  obtain ⟨W, hxW, Q, hQ⟩ := exists_operatorGerm_eq X x P
  exact ⟨⟨W, hxW⟩, Q, hQ⟩

/-- Germs of pairs of operators have sections. -/
theorem exists_biGermHom_eq (y : biStalk X x) :
    ∃ (U : {U : X.left.Opens // x ∈ U})
      (E : differentialOperatorsOn X U.1 ⊗[k] differentialOperatorsOn X U.1),
      biGermHom x U.2 E = y := by
  obtain ⟨V, -, hxV, E, hE⟩ := exists_biGerm_eq (Opens.mem_top x) y
  exact ⟨⟨V, hxV⟩, E, hE⟩

theorem directed_range_operatorGermLinear : Directed (· ≤ ·) fun U : {U : X.left.Opens // x ∈ U} =>
    (LinearMap.range (operatorGermLinear (k := k) U.2),
      LinearMap.range (operatorGermLinear (k := k) U.2)) := fun U V =>
  ⟨⟨U.1 ⊓ V.1, U.2, V.2⟩,
    ⟨range_operatorGermLinear_le x inf_le_left _, range_operatorGermLinear_le x inf_le_left _⟩,
    ⟨range_operatorGermLinear_le x inf_le_right _, range_operatorGermLinear_le x inf_le_right _⟩⟩

/-- **The germs of pairs of operators are the pairs of germs.** -/
theorem exists_biStalk_equiv : ∃ e : OperatorStalk X x ⊗[k] OperatorStalk X x ≃+ biStalk X x,
    ∀ P Q, e (P ⊗ₜ Q) = firstGerm x P * secondGerm x Q := by
  obtain ⟨e, he⟩ := exists_addEquiv_of_germs (k := k) (ι := {U : X.left.Opens // x ∈ U})
    (F := fun U => .of k (differentialOperatorsOn X U.1))
    (G := fun U => .of k (differentialOperatorsOn X U.1))
    (f := fun U => operatorGermLinear U.2) (g := fun U => operatorGermLinear U.2)
    (h := fun U => biGermHom x U.2) (directed_range_operatorGermLinear x)
    (exists_operatorGermLinear_eq x) (exists_operatorGermLinear_eq x)
    (fun U V m m' n n' hm hn => (biGerm_tmul U.2 m n).trans
      ((congrArg₂ (fun P Q => firstGerm x P * secondGerm x Q) hm hn).trans
        (biGerm_tmul V.2 m' n').symm))
    (fun U z hz => map_operatorGermLinear_eq_zero x U.2 hz) (exists_biGermHom_eq x)
  refine ⟨e, fun P Q => ?_⟩
  obtain ⟨U, hx, P, Q, rfl, rfl⟩ := exists_operatorGerm_pair x P Q
  exact (he ⟨U, hx⟩ (P ⊗ₜ Q)).trans (biGerm_tmul hx P Q)

end ClassicalLanglands
