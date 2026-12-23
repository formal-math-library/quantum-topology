import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageProjectionStalk
import Canon.Lemmas.LanglandsSatake.InverseImage.PullbackHomExt
import Canon.Lemmas.LanglandsSatake.InverseImage.StalkHom
import Canon.Lemmas.SatakeCategory.InverseImageStalk

/-!
# The universal property of the inverse image without quasi-coherence

A map of D-modules over `f : X ⟶ Y` out of any module `M` factors through `D_{X→Y} ⊗ f⁻¹M`, by
one map only: on stalks it is the base change, which is linear over the operators. If the base
changes are bijective it is an isomorphism.

## Main results

* `LanglandsSatake.exists_transferLift`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands
open scoped TensorProduct

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra stalkFunctionModule

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)
  [Smooth Y.hom] {M : SheafOfModules.{u} (differentialOperatorSheaf Y)}
  {N : SheafOfModules.{u} (differentialOperatorSheaf X)}

omit [CharZero k] [Smooth Y.hom] in
/-- The germ of a function times a section. -/
theorem moduleGerm_functionSMul (P : SheafOfModules.{u} (differentialOperatorSheaf X))
    {W : X.left.Opens} {x : X.left} (hx : x ∈ W) (a : Γ(X.left, W)) (s : DSections P W) :
    DerivedTensor.moduleGerm P.val W x hx (functionSMul P a s) =
      stalkCoeff X x (X.left.presheaf.germ W x hx a) • DerivedTensor.moduleGerm P.val W x hx s :=
  (DerivedTensor.moduleGerm_smul hx _ s).trans
    (congrArg (fun r : OperatorStalk X x => r • DerivedTensor.moduleGerm P.val W x hx s)
      (stalkCoeff_germ X x hx a).symm)

omit [CharZero k] [Smooth Y.hom] in
/-- The base change on stalks is linear over the functions. -/
theorem stalkBaseChange_smul (φ : DModuleMap f M N) (x : X.left) :
    letI := (f.left.stalkMap x).hom.toAlgebra
    ∀ (b : X.left.presheaf.stalk x) (w : X.left.presheaf.stalk x ⊗[Y.left.presheaf.stalk (f.left x)]
      ↑(TopCat.Presheaf.stalk M.val.presheaf (f.left x))),
      φ.stalkBaseChange x (b • w) = stalkCoeff X x b • φ.stalkBaseChange x w := fun b w => by
  let := (f.left.stalkMap x).hom.toAlgebra
  induction w using TensorProduct.induction_on with
  | zero => simp only [smul_zero, map_zero]
  | add w w' hw hw' => simp only [smul_add, map_add, hw, hw']
  | tmul b' y =>
    rw [TensorProduct.smul_tmul', smul_eq_mul, DModuleMap.stalkBaseChange_tmul,
      DModuleMap.stalkBaseChange_tmul, map_mul, mul_smul]

omit [CharZero k] [Smooth Y.hom] in
/-- The germ of a restricted image under a map over `f`. -/
theorem moduleGerm_restrict_app (φ : DModuleMap f M N) {W : X.left.Opens} {V : Y.left.Opens}
    (h : W ≤ f.left ⁻¹ᵁ V) {x : X.left} (hx : x ∈ W) (m : DSections M V) :
    DerivedTensor.moduleGerm N.val W x hx (restrictDSection N h (φ.app V m)) =
      φ.stalkHom x (DerivedTensor.moduleGerm M.val V (f.left x) (h hx) m) :=
  (DerivedTensor.moduleGerm_res h hx _).trans (φ.stalkHom_germ x (h hx) m).symm

/-- The germ of `1 ⊗ m`. -/
theorem moduleGerm_transferUnitOn {W : X.left.Opens} {V : Y.left.Opens} (h : W ≤ f.left ⁻¹ᵁ V)
    {x : X.left} (hx : x ∈ W) (m : DSections M V) :
    DerivedTensor.moduleGerm (transferPullback f M).val W x hx (transferUnitOn f M h m) =
      (transferUnit f M).stalkHom x (DerivedTensor.moduleGerm M.val V (f.left x) (h hx) m) := by
  rw [← restrict_transferUnitOn f M le_rfl h m]
  exact moduleGerm_restrict_app f (transferUnit f M) h hx m

variable [Smooth X.hom]

/-- **A map over `f` factors through the inverse image**, by an isomorphism if its base changes on
stalks are bijective. -/
theorem exists_transferLift (φ : DModuleMap f M N) :
    ∃ g : transferPullback f M ⟶ N, (∀ {W : X.left.Opens} {V : Y.left.Opens}
        (h : W ≤ f.left ⁻¹ᵁ V) (m : DSections M V),
      g.val.app (op W) (transferUnitOn f M h m) = restrictDSection N h (φ.app V m)) ∧
      ((∀ x, letI := (f.left.stalkMap x).hom.toAlgebra
        Function.Bijective (φ.stalkBaseChange x)) → IsIso g) := by
  let T := transferPullback f M
  have hbij := fun x => bijective_stalkBaseChange_transferUnit f M x
  let θ (x : X.left) : DerivedTensor.stalkObj T.val x →+ DerivedTensor.stalkObj N.val x :=
    letI := (f.left.stalkMap x).hom.toAlgebra
    (φ.stalkBaseChange x).comp (AddEquiv.ofBijective _ (hbij x)).symm.toAddMonoidHom
  have hθ : ∀ x w, θ x ((transferUnit f M).stalkBaseChange x w) = φ.stalkBaseChange x w :=
    fun x w => congrArg (φ.stalkBaseChange x) ((AddEquiv.ofBijective _ (hbij x)).symm_apply_apply w)
  have hlin : ∀ x (r : OperatorStalk X x) (q : DerivedTensor.stalkObj T.val x),
      θ x (r • q) = r • θ x q := fun x r q => by
    obtain ⟨w, rfl⟩ := (hbij x).2 q
    obtain ⟨V, hxV, hV, n, ⟨c⟩⟩ := exists_isAffineOpen_coordinateSystem (X := Y) (f.left x)
    obtain ⟨W, hxW, hW, m, ⟨e⟩⟩ := exists_isAffineOpen_coordinateSystem (X := X) x
    let := (f.left.stalkMap x).hom.toAlgebra
    let := inverseImageStalkModule f hV c hW e hxW hxV M
    rw [← (transferUnit f M).stalkBaseChange_operator_smul f hV c hW e hxW hxV r w, hθ, hθ]
    exact φ.stalkBaseChange_operator_smul f hV c hW e hxW hxV r w
  have hloc : ∀ x (q : DerivedTensor.stalkObj T.val x), ∃ (W : X.left.Opens) (hx : x ∈ W)
      (a : DSections T W) (b : DSections N W), DerivedTensor.moduleGerm T.val W x hx a = q ∧
        ∀ z (hz : z ∈ W), DerivedTensor.moduleGerm N.val W z hz b =
          θ z (DerivedTensor.moduleGerm T.val W z hz a) := fun x q => by
    let := (f.left.stalkMap x).hom.toAlgebra
    obtain ⟨w, rfl⟩ := (hbij x).2 q
    induction w using TensorProduct.induction_on with
    | zero =>
      exact ⟨⊤, trivial, 0, 0, (map_zero _).trans (map_zero _).symm, fun z hz => by
        rw [map_zero, map_zero, map_zero]⟩
    | add w w' hw hw' =>
      obtain ⟨W₁, h₁, a, b, ha, hb⟩ := hw
      obtain ⟨W₂, h₂, a', b', ha', hb'⟩ := hw'
      refine ⟨W₁ ⊓ W₂, ⟨h₁, h₂⟩,
        restrictDSection T inf_le_left a + restrictDSection T inf_le_right a',
        restrictDSection N inf_le_left b + restrictDSection N inf_le_right b', ?_, fun z hz => ?_⟩
      · rw [map_add, map_add]
        exact congrArg₂ (· + ·) ((DerivedTensor.moduleGerm_res inf_le_left _ a).trans ha)
          ((DerivedTensor.moduleGerm_res inf_le_right _ a').trans ha')
      · rw [map_add, map_add, map_add]
        exact congrArg₂ (· + ·) (((DerivedTensor.moduleGerm_res inf_le_left hz b).trans
            (hb z hz.1)).trans
              (congrArg (θ z) (DerivedTensor.moduleGerm_res inf_le_left hz a).symm))
          (((DerivedTensor.moduleGerm_res inf_le_right hz b').trans
            (hb' z hz.2)).trans
              (congrArg (θ z) (DerivedTensor.moduleGerm_res inf_le_right hz a').symm))
    | tmul r y =>
      obtain ⟨V, hV, m, rfl⟩ := DerivedTensor.exists_moduleGerm_eq (M := M.val) y
      obtain ⟨W₀, hW₀, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq X.left.presheaf r
      let W : X.left.Opens := W₀ ⊓ f.left ⁻¹ᵁ V
      let s' : Γ(X.left, W) := restrictSections X (inf_le_left : W ≤ W₀) s
      have key : ∀ (P : SheafOfModules.{u} (differentialOperatorSheaf X)) (ψ : DModuleMap f M P)
          (z : X.left) (hz : z ∈ W),
          DerivedTensor.moduleGerm P.val W z hz
              (functionSMul P s' (restrictDSection P inf_le_right (ψ.app V m))) =
            (letI := (f.left.stalkMap z).hom.toAlgebra
            ψ.stalkBaseChange z (X.left.presheaf.germ W₀ z hz.1 s ⊗ₜ
              DerivedTensor.moduleGerm M.val V (f.left z) hz.2 m)) := fun P ψ z hz => by
        rw [moduleGerm_functionSMul, moduleGerm_restrict_app]
        exact congrArg (fun r => stalkCoeff X z r • _)
          (TopCat.Presheaf.germ_res_apply X.left.presheaf (homOfLE inf_le_left) z hz s)
      refine ⟨W, ⟨hW₀, hV⟩, functionSMul T s' (restrictDSection T inf_le_right
          ((transferUnit f M).app V m)),
        functionSMul N s' (restrictDSection N inf_le_right (φ.app V m)),
        key T (transferUnit f M) x _, fun z hz => ?_⟩
      rw [key N φ z hz, key T (transferUnit f M) z hz, hθ]
  obtain ⟨g, hg⟩ := SheafOfModules.exists_hom_of_stalkMaps θ hlin hloc
  refine ⟨g, fun {W V} h m => SheafOfModules.eq_of_moduleGerm_eq fun x hx => ?_, fun hφ =>
    SheafOfModules.isIso_of_bijective_stalkMaps g θ hg fun x =>
      (hφ x).comp (AddEquiv.ofBijective _ (hbij x)).symm.bijective⟩
  let := (f.left.stalkMap x).hom.toAlgebra
  rw [hg W x hx, moduleGerm_transferUnitOn f h hx m, moduleGerm_restrict_app f φ h hx m]
  have e : ∀ (ψ : DModuleMap f M T) y, ψ.stalkBaseChange x (1 ⊗ₜ y) = ψ.stalkHom x y :=
    fun ψ y => by rw [DModuleMap.stalkBaseChange_tmul, map_one, one_smul]
  rw [← e, hθ, DModuleMap.stalkBaseChange_tmul, map_one, one_smul]

end LanglandsSatake
