import Canon.Lemmas.ClassicalLanglands.DModule.DirectImageHolonomic
import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageProjectionStalk
import Canon.Lemmas.ClassicalLanglands.SixOperations.TensorPreservationExternalStalk
import Canon.Lemmas.ClassicalLanglands.SixOperations.TensorPreservationPairing

/-!
# The stalks of the tensor product of D-modules over the functions

For complexes of D-modules in degree zero with terms `M` and `N`, the stalk at `x` of the tensor
product of the module of pairs with the bidifferential operators is `M_x ⊗_{O_x} N_x`: the germs of
`m ⊗ n` generate, and they satisfy no relation but those of the tensor product.

## Main results

* `LanglandsSatake.bijective_stalkTensorMap`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  HomologicalComplex ClassicalLanglands TensorProduct

open ClassicalLanglands.DerivedTensor (stalkObj moduleGerm ringGerm)

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra stalkFunctionModule

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- The tensor product over the functions of two stalks. -/
abbrev StalkProduct (M N : SheafOfModules.{u} (differentialOperatorSheaf X)) (x : X.left) :
    Type u :=
  ↑(TopCat.Presheaf.stalk M.val.presheaf x) ⊗[X.left.presheaf.stalk x]
    ↑(TopCat.Presheaf.stalk N.val.presheaf x)

variable (K L : OperatorComplex X) {U V : X.left.Opens} {x : X.left}

/-- Germs of functions act through the operators of order zero. -/
theorem germ_smul_moduleGerm (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (hx : x ∈ U)
    (a : Γ(X.left, U)) (m : M.val.obj (op U)) :
    X.left.presheaf.germ U x hx a •
        (show ↑(TopCat.Presheaf.stalk M.val.presheaf x) from moduleGerm M.val U x hx m) =
      moduleGerm M.val U x hx (functionOperator a • m) :=
  (congrArg (fun P : OperatorStalk X x => P • (show ↑(TopCat.Presheaf.stalk M.val.presheaf x) from
      moduleGerm M.val U x hx m)) (stalkCoeff_germ X x hx a)).trans
    (DerivedTensor.moduleGerm_smul hx _ m).symm

/-- `a ⊗ b ↦ a_x ⊗ b_x` on the sections over an open. -/
def sectionProduct (hx : x ∈ U) : sectionsPair K L U →+ StalkProduct (K.X 0) (L.X 0) x :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun a => AddMonoidHom.mk'
        (fun b => (show ↑(TopCat.Presheaf.stalk (K.X 0).val.presheaf x) from
            moduleGerm (K.X 0).val U x hx a) ⊗ₜ[X.left.presheaf.stalk x]
          (show ↑(TopCat.Presheaf.stalk (L.X 0).val.presheaf x) from
            moduleGerm (L.X 0).val U x hx b))
        fun b b' => by rw [← TensorProduct.tmul_add]; exact congrArg _ (map_add _ _ _))
      fun a a' => AddMonoidHom.ext fun b => by
        simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply]
        rw [← TensorProduct.add_tmul]
        exact congrArg (· ⊗ₜ[X.left.presheaf.stalk x] _) (map_add _ _ _))
    fun c a b => by
      simp only [AddMonoidHom.mk'_apply]
      have e : ∀ (M : SheafOfModules.{u} (differentialOperatorSheaf X))
          (m : (linearSections X U).obj M),
          (show ↑(TopCat.Presheaf.stalk M.val.presheaf x) from
              moduleGerm M.val U x hx (c • m : (linearSections X U).obj M)) =
            X.left.presheaf.germ U x hx (algebraMap k Γ(X.left, U) c) •
              (show ↑(TopCat.Presheaf.stalk M.val.presheaf x) from moduleGerm M.val U x hx m) :=
        fun M m => Eq.trans (congrArg (fun P : (differentialOperatorSheaf X).obj.obj (op U) =>
            moduleGerm M.val U x hx (P • (show M.val.obj (op U) from m)))
          (ClassicalLanglands.mulOn_algebraMap U c).symm) (germ_smul_moduleGerm M hx _ _).symm
      refine (congrArg (fun p : ↑(TopCat.Presheaf.stalk (K.X 0).val.presheaf x) =>
        (p ⊗ₜ[X.left.presheaf.stalk x] _ : StalkProduct (K.X 0) (L.X 0) x)) (e (K.X 0) a)).trans ?_
      refine (TensorProduct.smul_tmul _ _ _).trans ?_
      exact congrArg (fun q : ↑(TopCat.Presheaf.stalk (L.X 0).val.presheaf x) =>
        (_ ⊗ₜ[X.left.presheaf.stalk x] q : StalkProduct (K.X 0) (L.X 0) x)) (e (L.X 0) b).symm

theorem sectionProduct_restrict (h : V ≤ U) (hx : x ∈ V) (z : sectionsPair K L U) :
    sectionProduct K L hx (restrictSectionsPair K L h z) = sectionProduct K L (h hx) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b =>
    exact congrArg₂ (fun p q => (p ⊗ₜ[X.left.presheaf.stalk x] q : StalkProduct (K.X 0) (L.X 0) x))
      (DerivedTensor.moduleGerm_res h hx _) (DerivedTensor.moduleGerm_res h hx _)

/-- A map out of the stalk of a presheaf of modules over pairs of operators is one out of the stalk
of its sheafification. -/
theorem exists_extend_sheafify (M : PresheafOfModules.{u} (biOperatorPresheaf X)) {A : Type u}
    [AddCommGroup A] (φ : ↑(TopCat.Presheaf.stalk
      (M.presheaf : TopCat.Presheaf AddCommGrpCat.{u} X.left.toTopCat) x) →+ A) :
    ∃ θ : stalkObj ((biModuleSheafify X).obj M).val x →+ A,
      ∀ (U : X.left.Opens) (hx : x ∈ U) (s : M.presheaf.obj (op U)),
        θ (moduleGerm ((biModuleSheafify X).obj M).val U x hx
          ((toSheafify (Opens.grothendieckTopology X.left) M.presheaf).app (op U) s)) =
          φ (TopCat.Presheaf.germ (M.presheaf : TopCat.Presheaf AddCommGrpCat.{u} X.left.toTopCat)
            U x hx s) := by
  let P : TopCat.Presheaf AddCommGrpCat.{u} X.left.toTopCat := M.presheaf
  let η := (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
    (toSheafify (Opens.grothendieckTopology X.left) P)
  have : IsIso η := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat.{u} P
  refine ⟨φ.comp (inv η).hom, fun U hx s => congrArg φ ?_⟩
  refine (congrArg (inv η) (TopCat.Presheaf.stalkFunctor_map_germ_apply (F := P) U x hx
    (toSheafify (Opens.grothendieckTopology X.left) P) s).symm).trans ?_
  exact ConcreteCategory.congr_hom (IsIso.hom_inv_id η) _

/-- Every germ of a sheafification is that of a section of the presheaf. -/
private theorem exists_moduleGerm_toSheafify (M : PresheafOfModules.{u} (biOperatorPresheaf X))
    (hx : x ∈ U) (y : stalkObj ((biModuleSheafify X).obj M).val x) :
    ∃ (V : X.left.Opens) (_ : V ≤ U) (hxV : x ∈ V) (s : M.presheaf.obj (op V)),
      moduleGerm ((biModuleSheafify X).obj M).val V x hxV
        ((toSheafify (Opens.grothendieckTopology X.left) M.presheaf).app (op V) s) = y := by
  obtain ⟨V₀, hV₀, s, rfl⟩ := DerivedTensor.exists_moduleGerm_eq y
  obtain ⟨W, i, ⟨w, hw⟩, hxW⟩ := Presheaf.imageSieve_mem (Opens.grothendieckTopology X.left)
    (toSheafify (Opens.grothendieckTopology X.left) M.presheaf) s x hV₀
  have h : W ⊓ U ≤ W := inf_le_left
  have hx' : x ∈ W ⊓ U := ⟨hxW, hx⟩
  refine ⟨W ⊓ U, inf_le_right, hx', M.presheaf.map (homOfLE h).op w, ?_⟩
  rw [← DerivedTensor.moduleGerm_res (h.trans i.le) hx' s]
  refine congrArg (DerivedTensor.moduleGerm _ _ x hx') ?_
  refine (ConcreteCategory.congr_hom ((toSheafify (Opens.grothendieckTopology X.left)
      M.presheaf).naturality (homOfLE h).op) w).trans ?_
  exact (congrArg _ hw).trans
    (((biModuleSheafify X).obj M).val.map_comp_apply i.op (homOfLE h).op s).symm

variable (hK : ∀ p : ℤ, p ≠ 0 → IsZero (K.X p))

/-- The module of pairs in degree zero. -/
abbrev pairs : SheafOfModules.{u} (biOperatorSheaf X) :=
  ((externalTensor X).obj (K, L)).X 0

include hK in
set_option maxHeartbeats 800000 in
-- the sheaf of pairs unfolds to a sheafification
/-- There is a map back from the stalk of the module of pairs to the tensor product of stalks. -/
theorem exists_pairProductHom (x : X.left) :
    ∃ θ : stalkObj (pairs K L).val x →+ StalkProduct (K.X 0) (L.X 0) x,
      ∀ (U : X.left.Opens) (hx : x ∈ U) (z : sectionsPair K L U),
        θ (externalPairGerm K L hx z) = sectionProduct K L hx z := by
  let e := fun U => AddEquiv.ofBijective (pairSummand K L U).toAddMonoidHom
    (bijective_pairSummand K L hK U)
  let P : TopCat.Presheaf AddCommGrpCat.{u} X.left.toTopCat := externalPresheaf K L 0
  let φ : ↑(TopCat.Presheaf.stalk P x) →+ StalkProduct (K.X 0) (L.X 0) x :=
    DerivedTensor.stalkDesc (P := P)
      (fun U hx => (sectionProduct K L hx).comp (e U).symm.toAddMonoidHom)
      fun U U' hx hx' h s => by
        obtain ⟨z, rfl⟩ := (e U).surjective s
        have h' : (e U') (restrictSectionsPair K L h z) =
            P.map (homOfLE h).op (e U z) :=
          pairSummand_restrictSectionsPair K L h z
        exact ((congrArg (sectionProduct K L hx') ((AddEquiv.symm_apply_eq _).2 h'.symm)).trans
          (sectionProduct_restrict K L h hx' z)).trans
            (congrArg (sectionProduct K L hx) ((e U).symm_apply_apply z).symm)
  obtain ⟨θ, hθ⟩ := exists_extend_sheafify (externalObj K L 0) φ
  refine ⟨θ, fun U hx z => ?_⟩
  refine (hθ U hx (pairSummand K L U z)).trans ?_
  refine (DerivedTensor.stalkDesc_germ (P := P) _ _ U hx _).trans ?_
  exact congrArg (sectionProduct K L hx) ((e U).symm_apply_apply z)

include hK in
/-- Every germ of the module of pairs is that of a tensor of sections. -/
theorem exists_externalPairGerm_eq (hx : x ∈ U) (y : stalkObj (pairs K L).val x) :
    ∃ (V : X.left.Opens) (_ : V ≤ U) (hxV : x ∈ V) (z : sectionsPair K L V),
      externalPairGerm K L hxV z = y := by
  obtain ⟨V, h, hxV, s, hs⟩ := exists_moduleGerm_toSheafify (externalObj K L 0) hx y
  obtain ⟨z, rfl⟩ := (bijective_pairSummand K L hK V).2 s
  exact ⟨V, h, hxV, z, hs⟩

omit hK in
/-- Multiplication on a smaller open gives the same map on stalks. -/
theorem mulTensorStalk_eq (P : PresheafOfModules.{u} (biOperatorSheaf X).obj) (h : V ≤ U)
    (hx : x ∈ V) (q : stalkObj P x) :
    mulTensorStalk P hx q = mulTensorStalk P (h hx) q := by
  refine congrArg (fun t => ((bidifferentialBimodule X).sheafTensorStalkEquiv x P).symm
    ((bidifferentialBimodule X).stalkTmul (N := stalkObj P
      ((𝟙 X.left.toTopCat : X.left.toTopCat ⟶ X.left.toTopCat) x)) t q)) ?_
  exact (congrArg _ (congrArg bimoduleSection (Bidifferential.ext fun _ _ _ => rfl))).trans
    (rightGerm_bimoduleSection_res h hx (bidifferentialMul X U))

/-- The stalk at `x` of the tensor product over the functions. -/
abbrev TensorStalk (x : X.left) : Type u :=
  stalkObj ((bidifferentialBimodule X).sheafTensor.obj (pairs K L).val).val x

/-- The germ of `mul ⊗ (a ⊗ b)`. -/
abbrev tensorPairGerm (hx : x ∈ U) : sectionsPair K L U →+ TensorStalk K L x :=
  (mulTensorStalk (pairs K L).val hx).comp (externalPairGerm K L hx)

theorem tensorPairGerm_restrict (h : V ≤ U) (hx : x ∈ V) (z : sectionsPair K L U) :
    tensorPairGerm K L hx (restrictSectionsPair K L h z) = tensorPairGerm K L (h hx) z := by
  refine (mulTensorStalk_eq (pairs K L).val h hx _).trans (congrArg _ ?_)
  exact (congrArg (DerivedTensor.moduleGerm _ V x hx)
    (externalPairSection_restrict K L h z)).trans (DerivedTensor.moduleGerm_res h hx _)

/-- `(a, b) ↦` the germ of `mul ⊗ (a ⊗ b)`. -/
def tensorTmul (hx : x ∈ U) :
    DSections (K.X 0) U →+ DSections (L.X 0) U →+ TensorStalk K L x :=
  AddMonoidHom.mk' (fun a => (tensorPairGerm K L hx).comp
      ((TensorProduct.mk k ((linearSections X U).obj (K.X 0)) ((linearSections X U).obj (L.X 0))
        a).toAddMonoidHom))
    fun a a' => AddMonoidHom.ext fun b =>
      (congrArg (tensorPairGerm K L hx) (TensorProduct.add_tmul
        (show (linearSections X U).obj (K.X 0) from a) a'
        (show (linearSections X U).obj (L.X 0) from b))).trans (map_add _ _ _)

theorem tensorTmul_apply (hx : x ∈ U) (a : DSections (K.X 0) U) (b : DSections (L.X 0) U) :
    tensorTmul K L hx a b =
      tensorPairGerm K L hx ((show (linearSections X U).obj (K.X 0) from a) ⊗ₜ[k]
        (show (linearSections X U).obj (L.X 0) from b)) :=
  rfl

theorem tensorTmul_restrict (h : V ≤ U) (hx : x ∈ V) (a : DSections (K.X 0) U)
    (b : DSections (L.X 0) U) :
    tensorTmul K L hx (restrictDSection (K.X 0) h a) (restrictDSection (L.X 0) h b) =
      tensorTmul K L (h hx) a b :=
  tensorPairGerm_restrict K L h hx ((show (linearSections X U).obj (K.X 0) from a) ⊗ₜ[k]
    (show (linearSections X U).obj (L.X 0) from b))

/-- Functions pass from one factor to the other. -/
theorem tensorTmul_balanced (hx : x ∈ U) (f : Γ(X.left, U))
    (a : (K.X 0).val.obj (op U)) (b : (L.X 0).val.obj (op U)) :
    tensorTmul K L hx (functionOperator f • a) b = tensorTmul K L hx a (functionOperator f • b) := by
  rw [tensorTmul_apply, tensorTmul_apply, ← sub_eq_zero, ← map_sub]
  let ab : sectionsPair K L U := (show (linearSections X U).obj (K.X 0) from a) ⊗ₜ[k]
    (show (linearSections X U).obj (L.X 0) from b)
  let E : BiOperators X U := mulOn X U f ⊗ₜ[k] 1 - 1 ⊗ₜ[k] mulOn X U f
  have hE : externalAction K L U 0 E (pairSummand K L U ab) = pairSummand K L U
      ((show (linearSections X U).obj (K.X 0) from functionOperator f • a) ⊗ₜ[k]
          (show (linearSections X U).obj (L.X 0) from b) -
        (show (linearSections X U).obj (K.X 0) from a) ⊗ₜ[k]
          (show (linearSections X U).obj (L.X 0) from functionOperator f • b)) := by
    rw [map_sub, map_sub, LinearMap.sub_apply]
    refine congrArg₂ (· - ·) ?_ ?_
    · rw [← pairSummand_pairOperator]
      exact congrArg (fun q => pairSummand K L U
          ((show (linearSections X U).obj (K.X 0) from functionOperator f • a) ⊗ₜ[k] q))
        (one_smul ((differentialOperatorSheaf X).obj.obj (op U)) b)
    · rw [← pairSummand_pairOperator]
      exact congrArg (fun p => pairSummand K L U
          (p ⊗ₜ[k] (show (linearSections X U).obj (L.X 0) from functionOperator f • b)))
        (one_smul ((differentialOperatorSheaf X).obj.obj (op U)) a)
  have hz := externalPairSection_action K L E ab _ hE
  refine (congrArg (fun s => mulTensorStalk (pairs K L).val hx
    (DerivedTensor.moduleGerm _ U x hx s)) hz).trans ?_
  refine (congrArg (mulTensorStalk (pairs K L).val hx)
    (DerivedTensor.moduleGerm_smul hx _ _)).trans ?_
  refine (mulTensorStalk_smul hx (Q := 0) ?_ _).trans
    ((congrArg (· • _) (map_zero _)).trans (zero_smul _ _))
  rw [mulPrecomp_mulOn_sub, map_zero, LinearMap.zero_apply]

/-- The germ of `mul ⊗ (a ⊗ b)` for fixed `b`, as a map out of the stalk of the first factor. -/
def leftStalkHom (V : X.left.Opens) (hx : x ∈ V) (b : DSections (L.X 0) V) :
    ↑(TopCat.Presheaf.stalk (K.X 0).val.presheaf x) →+ TensorStalk K L x :=
  DerivedTensor.stalkDesc (P := (K.X 0).val.presheaf)
    (fun U hU => ((tensorTmul K L (U := U ⊓ V) ⟨hU, hx⟩).flip
      (restrictDSection (L.X 0) inf_le_right b)).comp
        (restrictDSection (K.X 0) (inf_le_left : U ⊓ V ≤ U)))
    fun U U' hU hU' h a => by
      change tensorTmul K L _ (restrictDSection (K.X 0) inf_le_left (restrictDSection (K.X 0) h a))
          (restrictDSection (L.X 0) inf_le_right b) =
        tensorTmul K L _ (restrictDSection (K.X 0) inf_le_left a)
          (restrictDSection (L.X 0) inf_le_right b)
      rw [← tensorTmul_restrict K L (inf_le_inf_right V h) ⟨hU', hx⟩,
        restrictDSection_restrictDSection, restrictDSection_restrictDSection,
        restrictDSection_restrictDSection]

theorem leftStalkHom_germ {W : X.left.Opens} (hx : x ∈ V) (hW : x ∈ W) (b : DSections (L.X 0) V)
    (a : DSections (K.X 0) W) :
    leftStalkHom K L V hx b (moduleGerm (K.X 0).val W x hW a) =
      tensorTmul K L (U := W ⊓ V) ⟨hW, hx⟩ (restrictDSection (K.X 0) inf_le_left a)
        (restrictDSection (L.X 0) inf_le_right b) :=
  DerivedTensor.stalkDesc_germ (P := (K.X 0).val.presheaf) _ _ W hW a

theorem leftStalkHom_restrict (h : V ≤ U) (hx : x ∈ V) (b : DSections (L.X 0) U) :
    leftStalkHom K L V hx (restrictDSection (L.X 0) h b) = leftStalkHom K L U (h hx) b := by
  refine DerivedTensor.stalk_addHom_ext fun W hW a =>
    (leftStalkHom_germ K L hx hW _ a).trans (Eq.trans ?_ (leftStalkHom_germ K L (h hx) hW b a).symm)
  rw [← tensorTmul_restrict K L (inf_le_inf_left W h) ⟨hW, hx⟩,
    restrictDSection_restrictDSection, restrictDSection_restrictDSection,
    restrictDSection_restrictDSection]

/-- `b ↦ (a ↦` the germ of `mul ⊗ (a ⊗ b))`. -/
def leftStalkAddHom (V : X.left.Opens) (hx : x ∈ V) :
    DSections (L.X 0) V →+
      ↑(TopCat.Presheaf.stalk (K.X 0).val.presheaf x) →+ TensorStalk K L x :=
  AddMonoidHom.mk' (leftStalkHom K L V hx) fun b b' =>
    DerivedTensor.stalk_addHom_ext fun W hW a => by
      refine (leftStalkHom_germ K L hx hW _ a).trans ?_
      refine Eq.trans ?_ (congrArg₂ (fun p q : TensorStalk K L x => p + q)
        (leftStalkHom_germ K L hx hW b a).symm (leftStalkHom_germ K L hx hW b' a).symm)
      rw [map_add, map_add]

variable (x) in
/-- The germs of `mul ⊗ (a ⊗ b)`, biadditively on the stalks. -/
def tensorGermPairing : ↑(TopCat.Presheaf.stalk (L.X 0).val.presheaf x) →+
    ↑(TopCat.Presheaf.stalk (K.X 0).val.presheaf x) →+ TensorStalk K L x :=
  DerivedTensor.stalkDesc (P := (L.X 0).val.presheaf) (leftStalkAddHom K L)
    fun _ _ _ hV' h b => leftStalkHom_restrict K L h hV' b

theorem tensorGermPairing_germ (hx : x ∈ U) (a : DSections (K.X 0) U) (b : DSections (L.X 0) U) :
    tensorGermPairing K L x (moduleGerm (L.X 0).val U x hx b) (moduleGerm (K.X 0).val U x hx a) =
      tensorTmul K L hx a b :=
  ((DFunLike.congr_fun (DerivedTensor.stalkDesc_germ (P := (L.X 0).val.presheaf)
    (leftStalkAddHom K L) _ U hx b) _).trans (leftStalkHom_germ K L hx hx b a)).trans
      (tensorTmul_restrict K L (inf_le_left : U ⊓ U ≤ U) ⟨hx, hx⟩ a b)

/-- Two germs have representatives on one open. -/
theorem exists_two_germs (M N : SheafOfModules.{u} (differentialOperatorSheaf X))
    (a : ↑(TopCat.Presheaf.stalk M.val.presheaf x)) (b : ↑(TopCat.Presheaf.stalk N.val.presheaf x))
    (r : X.left.presheaf.stalk x) :
    ∃ (U : X.left.Opens) (hx : x ∈ U) (m : M.val.obj (op U)) (n : N.val.obj (op U))
      (f : Γ(X.left, U)), moduleGerm M.val U x hx m = a ∧ moduleGerm N.val U x hx n = b ∧
        X.left.presheaf.germ U x hx f = r := by
  obtain ⟨U₁, h₁, m, rfl⟩ := DerivedTensor.exists_moduleGerm_eq (M := M.val) a
  obtain ⟨U₂, h₂, n, rfl⟩ := DerivedTensor.exists_moduleGerm_eq (M := N.val) b
  obtain ⟨U₃, h₃, f, rfl⟩ := TopCat.Presheaf.exists_germ_eq X.left.presheaf r
  let U := U₁ ⊓ U₂ ⊓ U₃
  have e₁ : U ≤ U₁ := inf_le_left.trans inf_le_left
  have e₂ : U ≤ U₂ := inf_le_left.trans inf_le_right
  have e₃ : U ≤ U₃ := inf_le_right
  exact ⟨U, ⟨⟨h₁, h₂⟩, h₃⟩, _, _, X.left.presheaf.map (homOfLE e₃).op f,
    DerivedTensor.moduleGerm_res e₁ _ m, DerivedTensor.moduleGerm_res e₂ _ n,
    TopCat.Presheaf.germ_res_apply X.left.presheaf (homOfLE e₃) x _ f⟩

variable (x) in
/-- `a_x ⊗ b_x ↦` the germ of `mul ⊗ (a ⊗ b)`. -/
def stalkTensorMap : StalkProduct (K.X 0) (L.X 0) x →+ TensorStalk K L x :=
  TensorProduct.liftAddHom (tensorGermPairing K L x).flip fun r a b => by
    obtain ⟨U, hx, m, n, f, rfl, rfl, rfl⟩ := exists_two_germs (K.X 0) (L.X 0) a b r
    change tensorGermPairing K L x _ _ = tensorGermPairing K L x _ _
    refine (congrArg (tensorGermPairing K L x (moduleGerm (L.X 0).val U x hx n))
      (germ_smul_moduleGerm (K.X 0) hx f m)).trans ?_
    refine Eq.trans ?_ (congrArg (fun q => tensorGermPairing K L x q
      (moduleGerm (K.X 0).val U x hx m)) (germ_smul_moduleGerm (L.X 0) hx f n)).symm
    rw [tensorGermPairing_germ, tensorGermPairing_germ]
    exact tensorTmul_balanced K L hx f m n

theorem stalkTensorMap_sectionProduct (hx : x ∈ U) (z : sectionsPair K L U) :
    stalkTensorMap K L x (sectionProduct K L hx z) = tensorPairGerm K L hx z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b => exact tensorGermPairing_germ K L hx a b

/-- A map to the tensor product of stalks that is that of the factors on tensors of sections
kills `f ⊗ 1 - 1 ⊗ f`. -/
theorem map_biGerm_sub_smul {θ : stalkObj (pairs K L).val x →+ StalkProduct (K.X 0) (L.X 0) x}
    (hθ : ∀ (U : X.left.Opens) (hx : x ∈ U) (z : sectionsPair K L U),
      θ (externalPairGerm K L hx z) = sectionProduct K L hx z)
    (h : V ≤ U) (hx : x ∈ V) (f : Γ(X.left, U)) (z : sectionsPair K L V) :
    θ ((show DerivedTensor.ringStalk (biOperatorSheaf X).obj x from
        biGerm x U (h hx) (mulOn X U f ⊗ₜ[k] 1 - 1 ⊗ₜ[k] mulOn X U f)) •
      externalPairGerm K L hx z) = 0 := by
  rw [← biGerm_res h hx, restrictBiOperators_mulOn_sub]
  let g : Γ(X.left, V) := restrictSections X h f
  let D := (differentialOperatorSheaf X).obj.obj (op V)
  let w : sectionsPair K L V := pairOperator K L (mulOn X V g : D) (1 : D) z -
    pairOperator K L (1 : D) (mulOn X V g : D) z
  have hw : externalAction K L V 0 (mulOn X V g ⊗ₜ[k] 1 - 1 ⊗ₜ[k] mulOn X V g)
      (pairSummand K L V z) = pairSummand K L V w := by
    rw [map_sub, LinearMap.sub_apply, map_sub]
    exact congrArg₂ (· - ·) (pairSummand_pairOperator K L _ _ z).symm
      (pairSummand_pairOperator K L _ _ z).symm
  have e := externalPairSection_action K L _ z w hw
  refine (congrArg θ ((DerivedTensor.moduleGerm_smul hx _ _).symm.trans
    (congrArg (DerivedTensor.moduleGerm _ V x hx) e.symm))).trans ((hθ V hx w).trans ?_)
  rw [map_sub, sub_eq_zero]
  clear e hw w
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b =>
    have h1 : ∀ (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (m : M.val.obj (op V)),
        moduleGerm M.val V x hx ((1 : D) • m) = moduleGerm M.val V x hx m :=
      fun M m => congrArg _ (one_smul D m)
    refine (congrArg₂ (fun p q => (p ⊗ₜ[X.left.presheaf.stalk x] q :
        StalkProduct (K.X 0) (L.X 0) x))
      (germ_smul_moduleGerm (K.X 0) hx g a).symm (h1 (L.X 0) b)).trans ?_
    refine (TensorProduct.smul_tmul _ _ _).trans ?_
    exact congrArg₂ (fun p q => (p ⊗ₜ[X.left.presheaf.stalk x] q :
        StalkProduct (K.X 0) (L.X 0) x))
      (h1 (K.X 0) a).symm (germ_smul_moduleGerm (L.X 0) hx g b)

variable [CharZero k]

include hK in
/-- **The stalk of the tensor product over the functions is the tensor product of the stalks.** -/
theorem bijective_stalkTensorMap (hU : IsAffineOpen U) {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, U) (Fin n)) (hx : x ∈ U) :
    Function.Bijective (stalkTensorMap K L x) := by
  obtain ⟨θ, hθ⟩ := exists_pairProductHom K L hK x
  have key : ∀ q, stalkTensorMap K L x (θ q) = mulTensorStalk (pairs K L).val hx q := fun q => by
    obtain ⟨V, h, hxV, z, rfl⟩ := exists_externalPairGerm_eq K L hK hx q
    rw [hθ, stalkTensorMap_sectionProduct]
    exact mulTensorStalk_eq (pairs K L).val h hxV _
  have hsurj : Function.Surjective θ := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | add s t hs ht =>
      obtain ⟨p, rfl⟩ := hs
      obtain ⟨q, rfl⟩ := ht
      exact ⟨p + q, map_add _ _ _⟩
    | tmul a b =>
      obtain ⟨W, hxW, m, n, -, rfl, rfl, -⟩ := exists_two_germs (K.X 0) (L.X 0) a b 0
      exact ⟨_, hθ W hxW ((show (linearSections X W).obj (K.X 0) from m) ⊗ₜ[k]
        (show (linearSections X W).obj (L.X 0) from n))⟩
  refine ⟨(injective_iff_map_eq_zero _).2 fun t ht => ?_, fun y => ?_⟩
  · obtain ⟨q, rfl⟩ := hsurj t
    have hq := mem_of_mulTensorStalk_eq_zero hU c hx (pairs K L).val q ((key q).symm.trans ht)
    clear ht
    induction hq using AddSubgroup.iSup_induction' with
    | hp f q hq =>
      obtain ⟨q, rfl⟩ := hq
      obtain ⟨V, h, hxV, z, rfl⟩ := exists_externalPairGerm_eq K L hK hx q
      exact map_biGerm_sub_smul K L hθ h hxV f z
    | h1 => exact map_zero _
    | hadd p q _ _ hp hq => rw [map_add, hp, hq, add_zero]
  · obtain ⟨q, rfl⟩ := surjective_mulTensorStalk hU c hx (pairs K L).val y
    exact ⟨θ q, key q⟩

end LanglandsSatake

end
