import Canon.Lemmas.FurtherNotions.DModuleExamples.PairSections

/-!
# Pairs of D-modules have no higher Tor with the bidifferential operators

Let `X` be smooth over a field of characteristic zero. Where one of two D-modules has stalks flat
over the functions, their tensor product over the base field has no higher Tor with the bimodule of
bidifferential operators.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  HomologicalComplex TensorProduct

open ClassicalLanglands.DerivedTensor (stalkObj moduleGerm ringGerm)

open SatakePackage.LanglandsSatake

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra stalkFunctionModule stalkConstants stalkScalarModule
  operatorFunctionModule operatorScalarModule

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} (x : X.left)

/-- The constants of the two factors agree. -/
theorem firstGerm_algebraMap (c : k) :
    firstGerm x (stalkCoeff X x (algebraMap k (X.left.presheaf.stalk x) c)) =
      secondGerm x (stalkCoeff X x (algebraMap k (X.left.presheaf.stalk x) c)) := by
  rw [← germ_algebraMap (Opens.mem_top x) c, stalkCoeff_germ, mulOn_algebraMap,
    firstGerm_operatorGerm, secondGerm_operatorGerm]
  exact congrArg (biGerm x ⊤ (Opens.mem_top x))
    ((Algebra.TensorProduct.algebraMap_apply (S := k) c).symm.trans
      (Algebra.TensorProduct.algebraMap_apply' (A := differentialOperatorsOn X ⊤)
        (B := differentialOperatorsOn X ⊤) c))

/-- Pairs of functions near a point are pairs of operators. -/
theorem exists_functionPairs :
    ∃ α : X.left.presheaf.stalk x ⊗[k] X.left.presheaf.stalk x →+* biStalk X x, ∀ r s,
      α (r ⊗ₜ s) = firstGerm x (stalkCoeff X x r) * secondGerm x (stalkCoeff X x s) := by
  obtain ⟨α, ⟨h₁, h₂⟩, -⟩ := Algebra.TensorProduct.existsUnique_ringHom (k := k)
    ((firstGerm x).comp (stalkCoeff X x)) ((secondGerm x).comp (stalkCoeff X x))
    (fun r s => commute_firstGerm_secondGerm x _ _) (firstGerm_algebraMap x)
  refine ⟨α, fun r s => ?_⟩
  have e : r ⊗ₜ[k] s = (r ⊗ₜ 1) * (1 ⊗ₜ s) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  rw [e, map_mul]
  exact congrArg₂ (· * ·) (RingHom.congr_fun h₁ r) (RingHom.congr_fun h₂ s)

/-- Pairs of functions near a point, as pairs of operators. -/
def functionPairs : X.left.presheaf.stalk x ⊗[k] X.left.presheaf.stalk x →+* biStalk X x :=
  (exists_functionPairs x).choose

theorem functionPairs_tmul (r s : X.left.presheaf.stalk x) :
    functionPairs x (r ⊗ₜ[k] s) = firstGerm x (stalkCoeff X x r) * secondGerm x (stalkCoeff X x s) :=
  (exists_functionPairs x).choose_spec r s

/-- A pair of functions acts on the germs of pairs of operators factor by factor. -/
theorem functionPairs_mul (r s : X.left.presheaf.stalk x) (P Q : OperatorStalk X x) :
    functionPairs x (r ⊗ₜ[k] s) * (firstGerm x P * secondGerm x Q) =
      firstGerm x (r • P) * secondGerm x (s • Q) := by
  have h := (commute_firstGerm_secondGerm x P (stalkCoeff X x s)).symm.eq
  rw [functionPairs_tmul, show r • P = stalkCoeff X x r * P from rfl,
    show s • Q = stalkCoeff X x s * Q from rfl, map_mul, map_mul, mul_assoc, mul_assoc,
    ← mul_assoc (secondGerm x _) (firstGerm x P), h, mul_assoc]

section Flat

variable [CharZero k]

/-- The germs of operators are flat over the functions. -/
theorem flat_operatorStalk [Smooth X.hom] :
    Module.Flat (X.left.presheaf.stalk x) (OperatorStalk X x) := by
  obtain ⟨U, hx, hU, n, ⟨c⟩⟩ := exists_isAffineOpen_coordinateSystem (X := X) x
  exact (stalkFrame X hU c hx).isFlatLeft_self

/-- The germs of pairs of operators are flat over the pairs of functions. -/
theorem flat_biStalk [Smooth X.hom] :
    letI := Module.compHom (biStalk X x) (functionPairs x)
    Module.Flat (X.left.presheaf.stalk x ⊗[k] X.left.presheaf.stalk x) (biStalk X x) := by
  let _ := Module.compHom (biStalk X x) (functionPairs x)
  have := flat_operatorStalk x
  obtain ⟨e, he⟩ := exists_biStalk_equiv x
  refine flat_of_pair e fun r s P Q => ?_
  rw [he, he]
  exact functionPairs_mul x r s P Q

end Flat

/-- The multiplication of functions near a point. -/
@[implicit_reducible]
def diagonalAlgebra : Algebra (X.left.presheaf.stalk x ⊗[k] X.left.presheaf.stalk x)
    (X.left.presheaf.stalk x) :=
  (Algebra.TensorProduct.lmul' k (S := X.left.presheaf.stalk x)).toRingHom.toAlgebra

attribute [local instance] diagonalAlgebra

variable {x} in
/-- The difference of the two copies of a function, as a pair of operators. -/
theorem functionPairs_sub {U : X.left.Opens} (hx : x ∈ U) (f : Γ(X.left, U)) :
    functionPairs x (X.left.presheaf.germ U x hx f ⊗ₜ[k] 1 - 1 ⊗ₜ X.left.presheaf.germ U x hx f) =
      biGerm x U hx (mulOn X U f ⊗ₜ[k] 1 - 1 ⊗ₜ[k] mulOn X U f) := by
  have h₁ : functionPairs x (X.left.presheaf.germ U x hx f ⊗ₜ[k] 1) =
      biGerm x U hx (mulOn X U f ⊗ₜ 1) := by
    rw [functionPairs_tmul, map_one, map_one, mul_one, stalkCoeff_germ, firstGerm_operatorGerm]
  have h₂ : functionPairs x (1 ⊗ₜ[k] X.left.presheaf.germ U x hx f) =
      biGerm x U hx (1 ⊗ₜ mulOn X U f) := by
    rw [functionPairs_tmul, map_one, map_one, one_mul, stalkCoeff_germ, secondGerm_operatorGerm]
  refine ((functionPairs x).map_sub _ _).trans ((congrArg₂ (· - ·) h₁ h₂).trans ?_)
  exact ((biGermHom x hx).map_sub (mulOn X U f ⊗ₜ[k] 1) (1 ⊗ₜ[k] mulOn X U f)).symm

variable {x} in
/-- Multiplication has the same germ from every open. -/
theorem mulGerm_restrict {U V : X.left.Opens} (h : V ≤ U) (hx : x ∈ V) :
    mulGerm x V hx = mulGerm x U (h hx) :=
  rightGerm_bimoduleSection_res h hx (bidifferentialMul X U)

/-- A function on either factor acts on multiplication in the same way. -/
theorem op_functionPairs_sub_smul {U : X.left.Opens} (hx : x ∈ U) (s : X.left.presheaf.stalk x) :
    MulOpposite.op (functionPairs x (s ⊗ₜ[k] 1 - 1 ⊗ₜ s)) • mulGerm x U hx = 0 := by
  obtain ⟨V, hV, f, rfl⟩ := TopCat.Presheaf.exists_germ_eq X.left.presheaf s
  have hW : x ∈ U ⊓ V := ⟨hx, hV⟩
  rw [functionPairs_sub, ← mulGerm_restrict inf_le_left hW, mulGerm_restrict inf_le_right hW]
  exact op_smul_mulGerm_mulOn_sub hV f

theorem isDiagonalGenerator_mulGerm [CharZero k] {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, U) (Fin n)) (hx : x ∈ U) :
    IsDiagonalGenerator (X.left.presheaf.stalk x) (functionPairs x) (mulGerm x U hx) where
  surjective r := ⟨r ⊗ₜ 1, (Algebra.TensorProduct.lmul'_apply_tmul r 1).trans (mul_one r)⟩
  exists_eq := exists_eq_smul_mulGerm hU c hx
  smul_eq_zero {a} ha := by
    replace ha : a ∈ KaehlerDifferential.ideal k (X.left.presheaf.stalk x) := ha
    rw [← KaehlerDifferential.span_range_eq_ideal] at ha
    induction ha using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨s, rfl⟩ := h
      change MulOpposite.op (functionPairs x (1 ⊗ₜ[k] s - s ⊗ₜ 1)) • _ = _
      rw [← neg_sub, map_neg, MulOpposite.op_neg, neg_smul, op_functionPairs_sub_smul x hx s,
        neg_zero]
    | zero => rw [map_zero, MulOpposite.op_zero, zero_smul]
    | add a b _ _ ha hb => rw [map_add, MulOpposite.op_add, add_smul, ha, hb, add_zero]
    | smul a b _ hb =>
      rw [smul_eq_mul, mul_comm, map_mul, MulOpposite.op_mul, mul_smul, hb, smul_zero]
  mem {r} hr := by
    refine (iSup_le fun f => ?_ : diagonalGerms x U hx ≤ _) (mem_of_smul_mulGerm_eq_zero hU c hx r hr)
    rw [← functionPairs_sub]
    refine le_iSup (fun a : RingHom.ker (algebraMap (X.left.presheaf.stalk x ⊗[k]
      X.left.presheaf.stalk x) (X.left.presheaf.stalk x)) =>
        (AddMonoidHom.mulLeft (functionPairs x a)).range) ⟨_, ?_⟩
    change Algebra.TensorProduct.lmul' k (_ - _) = 0
    rw [map_sub, Algebra.TensorProduct.lmul'_apply_tmul, Algebra.TensorProduct.lmul'_apply_tmul,
      mul_one, one_mul, sub_self]

variable (K L : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ)

/-- The stalk of the tensor product over `k`, over the germs of pairs of operators. -/
abbrev pairStalk : ModuleCat.{u} (biStalk X x) :=
  (DerivedTensor.moduleStalk (biOperatorSheaf X).obj
    ((𝟙 X.left.toTopCat : X.left.toTopCat ⟶ X.left.toTopCat) x)).obj (pairs K L).val

/-- The germ of a tensor of sections. -/
abbrev pairGerm {U : X.left.Opens} (hx : x ∈ U) : sectionsPair K L U →+ pairStalk x K L :=
  externalPairGerm K L hx

variable {x} {U : X.left.Opens} (hx : x ∈ U)

/-- A pair of operators acts on the germs of tensors. -/
theorem biGerm_smul_pairGerm (E : BiOperators X U) {z w : sectionsPair K L U}
    (h : externalAction K L U 0 E (pairSummand K L U z) = pairSummand K L U w) :
    biGerm x U hx E • pairGerm x K L hx z = pairGerm x K L hx w :=
  ((DerivedTensor.moduleGerm_smul (M := (pairs K L).val) hx _ _).symm.trans
    (congrArg (moduleGerm (pairs K L).val U x hx) (externalPairSection_action K L E z w h).symm))

/-- A function on the first factor acts on the germ of a tensor. -/
theorem functionPairs_smul_left (f : Γ(X.left, U))
    (m : (linearSections X U).obj (K.X 0)) (n : (linearSections X U).obj (L.X 0)) :
    functionPairs x (X.left.presheaf.germ U x hx f ⊗ₜ[k] 1) • pairGerm x K L hx (m ⊗ₜ n) =
      pairGerm x K L hx ((show (linearSections X U).obj (K.X 0) from functionOperator f •
        (show (K.X 0).val.obj (op U) from m)) ⊗ₜ n) := by
  rw [functionPairs_tmul, map_one, map_one, mul_one, stalkCoeff_germ, firstGerm_operatorGerm]
  exact biGerm_smul_pairGerm K L hx _ (externalAction_functionTmulOne K L f m n)

/-- A function on the second factor acts on the germ of a tensor. -/
theorem functionPairs_smul_right (f : Γ(X.left, U))
    (m : (linearSections X U).obj (K.X 0)) (n : (linearSections X U).obj (L.X 0)) :
    functionPairs x (1 ⊗ₜ[k] X.left.presheaf.germ U x hx f) • pairGerm x K L hx (m ⊗ₜ n) =
      pairGerm x K L hx (m ⊗ₜ (show (linearSections X U).obj (L.X 0) from functionOperator f •
        (show (L.X 0).val.obj (op U) from n))) := by
  rw [functionPairs_tmul, map_one, map_one, one_mul, stalkCoeff_germ, secondGerm_operatorGerm]
  exact biGerm_smul_pairGerm K L hx _ (externalAction_oneTmulFunction K L f m n)

variable (x) (hK : ∀ p : ℤ, p ≠ 0 → IsZero (K.X p))

include hK in
/-- **The stalk of the tensor product over `k`, over the pairs of functions.** -/
theorem exists_pairStalk_linear :
    ∃ e : ↑(TopCat.Presheaf.stalk (K.X 0).val.presheaf x) ⊗[k]
        ↑(TopCat.Presheaf.stalk (L.X 0).val.presheaf x) ≃+ pairStalk x K L,
      ∀ (r s : X.left.presheaf.stalk x) m n,
        functionPairs x (r ⊗ₜ[k] s) • e (m ⊗ₜ n) = e ((r • m) ⊗ₜ (s • n)) := by
  obtain ⟨e, he⟩ : ∃ e : ↑(TopCat.Presheaf.stalk (K.X 0).val.presheaf x) ⊗[k]
        ↑(TopCat.Presheaf.stalk (L.X 0).val.presheaf x) ≃+ pairStalk x K L,
      ∀ (U : X.left.Opens) (hx : x ∈ U) (z : sectionsPair K L U),
        e (TensorProduct.map (moduleGermLinear (K.X 0) hx) (moduleGermLinear (L.X 0) hx) z) =
          pairGerm x K L hx z := exists_pairStalk_equiv x K L hK
  have h₁ : ∀ (r : X.left.presheaf.stalk x) m n,
      functionPairs x (r ⊗ₜ[k] 1) • e (m ⊗ₜ n) = e ((r • m) ⊗ₜ n) := fun r m n => by
    obtain ⟨U, hx, m, n, f, rfl, rfl, rfl⟩ := exists_two_germs (K.X 0) (L.X 0) m n r
    refine (congrArg (fun q : pairStalk x K L => functionPairs x _ • q) (he U hx (m ⊗ₜ n))).trans
      ((functionPairs_smul_left K L hx f m n).trans ((he U hx _).symm.trans ?_))
    exact congrArg (fun q => e (q ⊗ₜ _)) (germ_smul_moduleGerm (K.X 0) hx f m).symm
  have h₂ : ∀ (s : X.left.presheaf.stalk x) m n,
      functionPairs x (1 ⊗ₜ[k] s) • e (m ⊗ₜ n) = e (m ⊗ₜ (s • n)) := fun s m n => by
    obtain ⟨U, hx, m, n, f, rfl, rfl, rfl⟩ := exists_two_germs (K.X 0) (L.X 0) m n s
    refine (congrArg (fun q : pairStalk x K L => functionPairs x _ • q) (he U hx (m ⊗ₜ n))).trans
      ((functionPairs_smul_right K L hx f m n).trans ((he U hx _).symm.trans ?_))
    exact congrArg (fun q => e (_ ⊗ₜ q)) (germ_smul_moduleGerm (L.X 0) hx f n).symm
  refine ⟨e, fun r s m n => ?_⟩
  rw [← h₂, ← h₁, smul_smul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

include hK in
/-- **Pairs with one factor flat have no higher Tor with the bidifferential operators.** -/
theorem isTorAcyclicAt_pairs [CharZero k] [Smooth X.hom]
    (h : Module.Flat (X.left.presheaf.stalk x) ↑(TopCat.Presheaf.stalk (K.X 0).val.presheaf x) ∨
      Module.Flat (X.left.presheaf.stalk x) ↑(TopCat.Presheaf.stalk (L.X 0).val.presheaf x)) :
    (bidifferentialBimodule X).IsTorAcyclicAt x (pairStalk x K L) := by
  let O := X.left.presheaf.stalk x
  obtain ⟨U, hx, hU, n, ⟨c⟩⟩ := exists_isAffineOpen_coordinateSystem (X := X) x
  refine (bidifferentialBimodule X).isTorAcyclicAt_of_exact _ fun Pr i => ?_
  let M := fun j => (Pr.augmentedX j : Type u)
  let _ : ∀ j, Module (O ⊗[k] O) (M j) := fun j => Module.compHom (M j) (functionPairs x)
  have : ∀ j, Module.Flat (O ⊗[k] O) (M (j + 1)) := fun j =>
    have := Pr.projective_augmentedX j
    flat_of_projective (functionPairs x) (flat_biStalk x) (M (j + 1))
  let d : ∀ j, M (j + 1) →ₗ[O ⊗[k] O] M j := fun j =>
    { toFun := Pr.augmentedD j
      map_add' := map_add (Pr.augmentedD j)
      map_smul' := fun r m => (Pr.augmentedD j).map_smul _ m }
  refine (isDiagonalGenerator_mulGerm x hU c hx).exact_map (fun _ _ => rfl) (fun _ _ => rfl)
    (f' := d (i + 1)) (g' := d i) (fun _ => rfl) (fun _ => rfl) ?_
  obtain ⟨e, he⟩ := exists_pairStalk_linear x K L hK
  rcases h with h | h
  · exact exact_lTensor_of_pair_right (d := d) Pr.augmentedD_zero_surjective Pr.exact_augmentedD e he
      (fun s c => congrArg (· * c) ((Algebra.TensorProduct.lmul'_apply_tmul 1 s).trans (one_mul s))) i
  · exact exact_lTensor_of_pair_left (d := d) Pr.augmentedD_zero_surjective Pr.exact_augmentedD e he
      (fun r c => congrArg (· * c) ((Algebra.TensorProduct.lmul'_apply_tmul r 1).trans (mul_one r))) i

end ClassicalLanglands
