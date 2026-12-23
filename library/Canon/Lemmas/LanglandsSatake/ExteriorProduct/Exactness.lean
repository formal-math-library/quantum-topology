import Canon.Lemmas.LanglandsSatake.ExteriorProduct.TensorSection
import Canon.Lemmas.LanglandsSatake.Fibre.TensorFunctions

/-!
# Tensor products of inverse images from two factors are exact

For a cartesian square `p : Z → X`, `q : Z → Y` over a field of characteristic zero, with `X`,
`Y` and `Z` smooth, the functor `(M, N) ↦ p^*M ⊗_O q^*N` of D-modules is linear and exact in each
variable, for all D-modules: at a point `z` over `x` and `y` its stalk is
`(O_z ⊗ M_x) ⊗ (O_z ⊗ N_y)` over `O_z`, and `O_z ⊗ N_y` is flat over `O_x`.

## Main results

* `LanglandsSatake.exact_pullbackTensor_left`, `LanglandsSatake.exact_pullbackTensor_right`
* `LanglandsSatake.linear_tensorFunctor`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsStatement TensorProduct

open ClassicalLanglands.DerivedTensor (stalkObj moduleGerm)

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra stalkFunctionModule

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {X Y Z : Over (Spec (CommRingCat.of k))}

/-- A constant in the local ring at a point. -/
def stalkConstant (z : Z.left) : k →+* Z.left.presheaf.stalk z :=
  (Z.left.presheaf.germ ⊤ z trivial).hom.comp (algebraMap k Γ(Z.left, ⊤))

theorem stalkConstant_eq_germ {U : Z.left.Opens} {z : Z.left} (hz : z ∈ U) (c : k) :
    stalkConstant z c = Z.left.presheaf.germ U z hz (algebraMap k Γ(Z.left, U) c) := by
  rw [← (restrictSections Z (le_top : U ≤ ⊤)).commutes c]
  exact (TopCat.Presheaf.germ_res_apply Z.left.presheaf (homOfLE le_top) z hz _).symm

theorem stalkLinearMap_smul {M N : SheafOfModules.{u} (differentialOperatorSheaf Z)} (c : k)
    (f : M ⟶ N) (z : Z.left) :
    stalkLinearMap (c • f) z = stalkConstant z c • stalkLinearMap f z := by
  refine LinearMap.ext fun t => ?_
  obtain ⟨U, hz, m, rfl⟩ := DerivedTensor.exists_moduleGerm_eq t
  rw [LinearMap.smul_apply, stalkConstant_eq_germ hz]
  refine (stalkLinearMap_germ _ hz m).trans (Eq.trans ?_
    (congrArg (_ • ·) (stalkLinearMap_germ f hz m)).symm)
  refine Eq.trans ?_ (germ_smul_moduleGerm N hz _ _).symm
  exact congrArg (fun P : (differentialOperatorSheaf Z).obj.obj (op U) =>
    moduleGerm N.val U z hz (P • f.val.app (op U) m)) (mulOn_algebraMap U c).symm

variable [CharZero k] [Smooth X.hom] [Smooth Y.hom] [Smooth Z.hom]

omit [Smooth X.hom] [Smooth Y.hom] in
/-- The stalks of the tensor product are identified linearly over the functions. -/
theorem tensorStalkEquiv_smul (M N : SheafOfModules.{u} (differentialOperatorSheaf Z)) (z : Z.left)
    (r : Z.left.presheaf.stalk z)
    (t : StalkModule Z M z ⊗[Z.left.presheaf.stalk z] StalkModule Z N z) :
    tensorStalkEquiv M N z (r • t) = stalkCoeff Z z r • tensorStalkMap M N z t :=
  tensorStalkMap_smul M N z r t

omit [Smooth X.hom] [Smooth Y.hom] in
/-- Constants pass through the tensor product in either factor. -/
theorem linear_tensorFunctor (M : SheafOfModules.{u} (differentialOperatorSheaf Z)) :
    ((tensorFunctor Z).obj M).Linear k ∧ ((tensorFunctor Z).flip.obj M).Linear k := by
  refine ⟨⟨fun {N N'} g c => ?_⟩, ⟨fun {N N'} g c => ?_⟩⟩ <;>
    refine SheafOfModules.hom_ext_stalkAb fun z => ConcreteCategory.hom_ext _ _ fun t => ?_
  · obtain ⟨t, rfl⟩ := (tensorStalkEquiv M N z).surjective t
    refine (tensorStalkEquiv_map_right M (c • g) z t).trans ?_
    refine Eq.trans ?_ (LinearMap.congr_fun
      (stalkLinearMap_smul c (((tensorFunctor Z).obj M).map g) z) _).symm
    rw [stalkLinearMap_smul, LinearMap.lTensor_smul, LinearMap.smul_apply]
    refine (tensorStalkEquiv_smul _ _ z _ _).trans (congrArg (_ • ·) ?_)
    exact (tensorStalkEquiv_map_right M g z t).symm
  · obtain ⟨t, rfl⟩ := (tensorStalkEquiv N M z).surjective t
    refine (tensorStalkEquiv_map_left (c • g) M z t).trans ?_
    refine Eq.trans ?_ (LinearMap.congr_fun
      (stalkLinearMap_smul c (((tensorFunctor Z).flip.obj M).map g) z) _).symm
    rw [stalkLinearMap_smul, LinearMap.rTensor_smul, LinearMap.smul_apply]
    refine (tensorStalkEquiv_smul _ _ z _ _).trans (congrArg (_ • ·) ?_)
    exact (tensorStalkEquiv_map_left g M z t).symm

variable (p : Z ⟶ X) (q : Z ⟶ Y)

/-- **The stalks of `p^*M ⊗ q^*N`, naturally in both modules.** -/
theorem exists_pullbackTensorStalkEquiv (z : Z.left) :
    letI := (p.left.stalkMap z).hom.toAlgebra
    letI := (q.left.stalkMap z).hom.toAlgebra
    ∃ E : ∀ (M : SheafOfModules.{u} (differentialOperatorSheaf X))
        (N : SheafOfModules.{u} (differentialOperatorSheaf Y)),
        (Z.left.presheaf.stalk z ⊗[X.left.presheaf.stalk (p.left z)]
            stalkObj M.val (p.left z)) ⊗[Z.left.presheaf.stalk z]
          (Z.left.presheaf.stalk z ⊗[Y.left.presheaf.stalk (q.left z)]
            stalkObj N.val (q.left z)) ≃+
          (SheafOfModules.stalkAb (differentialOperatorSheaf Z) z).obj
            (((tensorFunctor Z).obj ((transferBimodule p).sheafTensorOnSheaves.obj M)).obj
              ((transferBimodule q).sheafTensorOnSheaves.obj N)),
      (∀ (M M' : SheafOfModules.{u} (differentialOperatorSheaf X))
        (N : SheafOfModules.{u} (differentialOperatorSheaf Y)) (f : M ⟶ M') t,
        (SheafOfModules.stalkAb (differentialOperatorSheaf Z) z).map
            (((transferBimodule p).sheafTensorOnSheaves ⋙ (tensorFunctor Z).flip.obj
              ((transferBimodule q).sheafTensorOnSheaves.obj N)).map f) (E M N t) =
          E M' N (((stalkLinearMap f (p.left z)).baseChange _).rTensor _ t)) ∧
      ∀ (M : SheafOfModules.{u} (differentialOperatorSheaf X))
        (N N' : SheafOfModules.{u} (differentialOperatorSheaf Y)) (g : N ⟶ N') t,
        (SheafOfModules.stalkAb (differentialOperatorSheaf Z) z).map
            (((transferBimodule q).sheafTensorOnSheaves ⋙ (tensorFunctor Z).obj
              ((transferBimodule p).sheafTensorOnSheaves.obj M)).map g) (E M N t) =
          E M N' (((stalkLinearMap g (q.left z)).baseChange _).lTensor _ t) := by
  let := (p.left.stalkMap z).hom.toAlgebra
  let := (q.left.stalkMap z).hom.toAlgebra
  obtain ⟨eM, heM⟩ := exists_transferStalkEquiv p z
  obtain ⟨eN, heN⟩ := exists_transferStalkEquiv q z
  refine ⟨fun M N => (TensorProduct.congr (eM M) (eN N)).toAddEquiv.trans
    (tensorStalkEquiv (transferPullback p M) (transferPullback q N) z),
    fun M M' N f t => ?_, fun M N N' g t => ?_⟩
  · refine (tensorStalkEquiv_map_left _ _ z _).trans (congrArg _ ?_)
    change (stalkLinearMap ((transferBimodule p).sheafTensorOnSheaves.map f) z).rTensor _
        (TensorProduct.congr (eM M) (eN N) t) =
      TensorProduct.congr (eM M') (eN N) (((stalkLinearMap f (p.left z)).baseChange _).rTensor _ t)
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b =>
      exact congrArg (· ⊗ₜ[Z.left.presheaf.stalk z] eN N b) (heM M M' f a).symm
  · refine (tensorStalkEquiv_map_right _ _ z _).trans (congrArg _ ?_)
    change (stalkLinearMap ((transferBimodule q).sheafTensorOnSheaves.map g) z).lTensor _
        (TensorProduct.congr (eM M) (eN N) t) =
      TensorProduct.congr (eM M) (eN N') (((stalkLinearMap g (q.left z)).baseChange _).lTensor _ t)
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b =>
      exact congrArg (eM M a ⊗ₜ[Z.left.presheaf.stalk z] ·) (heN N N' g b).symm

variable {p q} (H : IsPullback p.left q.left X.hom Y.hom)
include H

/-- **`p^*(-) ⊗ q^*N` is exact.** -/
theorem exact_pullbackTensor_left (N : SheafOfModules.{u} (differentialOperatorSheaf Y)) :
    PreservesFiniteLimits ((transferBimodule p).sheafTensorOnSheaves ⋙
        (tensorFunctor Z).flip.obj ((transferBimodule q).sheafTensorOnSheaves.obj N)) ∧
      PreservesFiniteColimits ((transferBimodule p).sheafTensorOnSheaves ⋙
        (tensorFunctor Z).flip.obj ((transferBimodule q).sheafTensorOnSheaves.obj N)) := by
  let F := (transferBimodule p).sheafTensorOnSheaves ⋙
    (tensorFunctor Z).flip.obj ((transferBimodule q).sheafTensorOnSheaves.obj N)
  refine (F.exact_tfae.out 0 3).1 fun S hS =>
    (SheafOfModules.shortExact_iff_stalkAb _).2 fun z => ?_
  let := (p.left.stalkMap z).hom.toAlgebra
  let := (q.left.stalkMap z).hom.toAlgebra
  let C := Z.left.presheaf.stalk z
  let R := X.left.presheaf.stalk (p.left z)
  let P := C ⊗[Y.left.presheaf.stalk (q.left z)] stalkObj N.val (q.left z)
  have : Module.Flat R P := flat_stalk_baseChange_snd H z _
  obtain ⟨E, nat, -⟩ := exists_pullbackTensorStalkEquiv p q z
  have hx := (SheafOfModules.shortExact_iff_stalkAb S).1 hS (p.left z)
  obtain ⟨h₁, h₂, h₃⟩ := baseChange_rTensor_exact (C := C) P
    (stalkLinearMap S.f (p.left z)) (stalkLinearMap S.g (p.left z))
    ((AddCommGrpCat.mono_iff_injective _).1 hx.mono_f)
    ((AddCommGrpCat.epi_iff_surjective _).1 hx.epi_g)
    ((ShortComplex.ab_exact_iff_function_exact _).1 hx.exact)
  exact shortExact_of_addEquiv (A := (C ⊗[R] stalkObj S.X₁.val (p.left z)) ⊗[C] P)
    (B := (C ⊗[R] stalkObj S.X₂.val (p.left z)) ⊗[C] P)
    (C := (C ⊗[R] stalkObj S.X₃.val (p.left z)) ⊗[C] P) (E S.X₁ N) (E S.X₂ N) (E S.X₃ N)
    (f := (((stalkLinearMap S.f (p.left z)).baseChange C).rTensor P).toAddMonoidHom)
    (g := (((stalkLinearMap S.g (p.left z)).baseChange C).rTensor P).toAddMonoidHom)
    (nat _ _ N S.f) (nat _ _ N S.g) h₁ h₃ h₂

/-- **`p^*M ⊗ q^*(-)` is exact.** -/
theorem exact_pullbackTensor_right (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    PreservesFiniteLimits ((transferBimodule q).sheafTensorOnSheaves ⋙
        (tensorFunctor Z).obj ((transferBimodule p).sheafTensorOnSheaves.obj M)) ∧
      PreservesFiniteColimits ((transferBimodule q).sheafTensorOnSheaves ⋙
        (tensorFunctor Z).obj ((transferBimodule p).sheafTensorOnSheaves.obj M)) := by
  let F := (transferBimodule q).sheafTensorOnSheaves ⋙
    (tensorFunctor Z).obj ((transferBimodule p).sheafTensorOnSheaves.obj M)
  refine (F.exact_tfae.out 0 3).1 fun S hS =>
    (SheafOfModules.shortExact_iff_stalkAb _).2 fun z => ?_
  let := (p.left.stalkMap z).hom.toAlgebra
  let := (q.left.stalkMap z).hom.toAlgebra
  let C := Z.left.presheaf.stalk z
  let R := Y.left.presheaf.stalk (q.left z)
  let P := C ⊗[X.left.presheaf.stalk (p.left z)] stalkObj M.val (p.left z)
  have : Module.Flat R P := flat_stalk_baseChange_snd H.flip z _
  obtain ⟨E, -, nat⟩ := exists_pullbackTensorStalkEquiv p q z
  have hx := (SheafOfModules.shortExact_iff_stalkAb S).1 hS (q.left z)
  obtain ⟨h₁, h₂, h₃⟩ := baseChange_rTensor_exact (C := C) P
    (stalkLinearMap S.f (q.left z)) (stalkLinearMap S.g (q.left z))
    ((AddCommGrpCat.mono_iff_injective _).1 hx.mono_f)
    ((AddCommGrpCat.epi_iff_surjective _).1 hx.epi_g)
    ((ShortComplex.ab_exact_iff_function_exact _).1 hx.exact)
  let τ := fun N : SheafOfModules.{u} (differentialOperatorSheaf Y) =>
    (TensorProduct.comm C (C ⊗[R] stalkObj N.val (q.left z)) P).toAddEquiv.trans (E M N)
  refine shortExact_of_addEquiv (A := (C ⊗[R] stalkObj S.X₁.val (q.left z)) ⊗[C] P)
    (B := (C ⊗[R] stalkObj S.X₂.val (q.left z)) ⊗[C] P)
    (C := (C ⊗[R] stalkObj S.X₃.val (q.left z)) ⊗[C] P) (τ S.X₁) (τ S.X₂) (τ S.X₃)
    (f := (((stalkLinearMap S.f (q.left z)).baseChange C).rTensor P).toAddMonoidHom)
    (g := (((stalkLinearMap S.g (q.left z)).baseChange C).rTensor P).toAddMonoidHom)
    (fun t => (nat M _ _ S.f _).trans (congrArg (E M S.X₂)
      (LinearMap.lTensor_comm _ t)))
    (fun t => (nat M _ _ S.g _).trans (congrArg (E M S.X₃)
      (LinearMap.lTensor_comm _ t))) h₁ h₃ h₂

end LanglandsSatake

end
