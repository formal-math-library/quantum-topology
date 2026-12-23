/-
The complexes of functors of a resolution of a bimodule.
-/
import Canon.Lemmas.FloerLinks.Webster.Moves.BimoduleHom
import Canon.Lemmas.FloerLinks.Webster.Moves.BimoduleResolution
import Mathlib.Algebra.Homology.Single
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.RingTheory.Finiteness.Projective

/-!
# The complexes of functors of a resolution of a bimodule

A complex `W` of graded `A`-`B`-bimodules, finite-dimensional in each degree, gives the complexes
`M ⊗ W` and `Hom_B(W, N)`, whose terms are adjoint and whose differentials correspond up to the
sign `(-1)^p`. An augmentation of `W` to a bimodule `G` gives one of the first to `M ⊗ G`. If `W`
resolves `G`, the augmented complex is exact for projective `M`, and so is the coaugmented
`M → Hom_B(W, M ⊗ G)` when `Hom_B(W, G)` resolves `A`.

## Main definitions

* `FloerLinks.Webster.tensorComplexFunctor`, `FloerLinks.Webster.homComplexFunctor`
* `FloerLinks.Webster.resolutionEquiv`: the adjunctions of the terms.
* `FloerLinks.Webster.tensorAugmentation`: the augmentation.

## Main results

* `FloerLinks.Webster.exact_tensor_of_projective`
* `FloerLinks.Webster.exists_hom_lift_of_projective`
-/

universe u v

open CategoryTheory Limits MulOpposite ComplexShape
open RightGradedModuleCat RightGradedModuleCat.GradedBimodule

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster

variable {k : Type v} [Field k] {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {ℬ : ℤ → Submodule k B} [GradedAlgebra ℬ]
  (φ : A →ₐ[k] Aᵐᵒᵖ) (hφ : ∀ n, ∀ a ∈ 𝒜 n, unop (φ a) ∈ 𝒜 n)
  (ψ : B →ₐ[k] Bᵐᵒᵖ) (hψ : ∀ n, ∀ b ∈ ℬ n, unop (ψ b) ∈ ℬ n)
  (hφinv : ∀ a, unop (φ (unop (φ a))) = a) (hψinv : ∀ b, unop (ψ (unop (ψ b))) = b)

/-- A pair of maps of bimodules with zero composite gives one of maps out of them. -/
theorem bimoduleHomMap_comp_eq_zero {P P' P'' : GradedBimodule 𝒜 ℬ ℤ}
    [Module.Finite k (RestrictScalars k A P.carrier)]
    [Module.Finite k (RestrictScalars k A P'.carrier)]
    [Module.Finite k (RestrictScalars k A P''.carrier)] (w : P ⟶ P') (w' : P' ⟶ P'')
    (h : ∀ x, w'.1 (w.1 x) = 0)
    (N : (GradedModuleCatB.isFiniteDimensional k ℬ).FullSubcategory) :
    (bimoduleHomMap φ hφ ψ hψ w').app N ≫ (bimoduleHomMap φ hφ ψ hψ w).app N = 0 :=
  hom_bimoduleHom_ext φ hφ ψ hψ P fun f x =>
    (congrArg (asHomMap f) (h x)).trans (map_zero (asHomMap f))

/-- A zero map of bimodules gives zero on maps out of them. -/
theorem bimoduleHomMap_eq_zero {P P' : GradedBimodule 𝒜 ℬ ℤ}
    [Module.Finite k (RestrictScalars k A P.carrier)]
    [Module.Finite k (RestrictScalars k A P'.carrier)] (w : P ⟶ P') (h : ∀ x, w.1 x = 0)
    (N : (GradedModuleCatB.isFiniteDimensional k ℬ).FullSubcategory) :
    (bimoduleHomMap φ hφ ψ hψ w).app N = 0 :=
  hom_bimoduleHom_ext φ hφ ψ hψ P fun f x =>
    (congrArg (asHomMap f) (h x)).trans (map_zero (asHomMap f))

/-- Signs pass through composites. -/
theorem units_smul_comp_eq_zero {C : Type*} [Category C] [Preadditive C] {X Y Z : C} (a b : ℤˣ)
    {f : X ⟶ Y} {g : Y ⟶ Z} (h : f ≫ g = 0) : (a • f) ≫ (b • g) = 0 := by
  rw [Linear.units_smul_comp, Linear.comp_units_smul, h, smul_zero, smul_zero]

/-- Two opposite signs cancel in a composite. -/
theorem eq_units_smul_comp {C : Type*} [Category C] [Preadditive C] {X Y Z : C} (p : ℤ)
    {x : X ⟶ Z} {f : X ⟶ Y} {g : Y ⟶ Z} (h : x = f ≫ g) :
    x = p.negOnePow • (f ≫ ((-p).negOnePow • g)) := by
  rw [Linear.comp_units_smul, smul_smul, Int.negOnePow_neg, Int.units_mul_self, one_smul, h]

/-- A commuting square gives one of maps to single complexes. -/
theorem comp_mkHomToSingle {C : Type*} [Category C] [Preadditive C] [HasZeroObject C]
    {K K' : CochainComplex C ℤ} {X X' : C} (a : K ⟶ K') (b : X ⟶ X') {φ : K.X 0 ⟶ X}
    {φ' : K'.X 0 ⟶ X'} {hφ : ∀ i, (up ℤ).Rel i 0 → K.d i 0 ≫ φ = 0}
    {hφ' : ∀ i, (up ℤ).Rel i 0 → K'.d i 0 ≫ φ' = 0} (h : a.f 0 ≫ φ' = φ ≫ b) :
    a ≫ HomologicalComplex.mkHomToSingle φ' hφ' =
      HomologicalComplex.mkHomToSingle φ hφ ≫ (HomologicalComplex.single C (up ℤ) 0).map b :=
  HomologicalComplex.to_single_hom_ext (by
    simp only [HomologicalComplex.comp_f, HomologicalComplex.mkHomToSingle_f,
      HomologicalComplex.single_map_f_self, Category.assoc, Iso.inv_hom_id_assoc]
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h)).trans (Category.assoc _ _ _))

/-- A sign passes through a commuting square. -/
theorem units_smul_comm {C : Type*} [Category C] [Preadditive C] {X Y Z W : C} (a : ℤˣ)
    {f : X ⟶ Y} {g : Y ⟶ W} {f' : X ⟶ Z} {g' : Z ⟶ W} (h : f ≫ g = f' ≫ g') :
    f ≫ (a • g) = (a • f') ≫ g' := by
  rw [Linear.comp_units_smul, Linear.units_smul_comp, h]

section Complexes

variable (W : ChainComplex (GradedModuleCatB (Submodule.tensorGrading 𝒜 ℬ)) ℤ)

/-- A term of the complex, as a bimodule. -/
abbrev resBimodule (q : ℤ) : GradedBimodule 𝒜 ℬ ℤ := bimoduleOfLeft ψ hψ (W.X q)

/-- A differential of the complex, as a map of bimodules. -/
abbrev resMap (i j : ℤ) : resBimodule ψ hψ W i ⟶ resBimodule ψ hψ W j :=
  bimoduleMap ψ hψ (W.d i j)

variable [hW : ∀ q, Module.Finite k (RestrictScalars k A (resBimodule ψ hψ W q).carrier)]

/-- The functor `M ↦ M ⊗ W`, to cochain complexes. -/
def tensorComplexFunctor : (GradedModuleCatB.isFiniteDimensional k 𝒜).FullSubcategory ⥤
    CochainComplex (GradedModuleCatB.isFiniteDimensional k ℬ).FullSubcategory ℤ where
  obj M :=
    { X := fun p => (finiteBimoduleFunctor φ hφ ψ hψ (resBimodule ψ hψ W (-p))).obj M
      d := fun i j => (bimoduleTensorMap φ hφ ψ hψ (resMap ψ hψ W (-i) (-j))).app M
      shape := fun i j hij => tensor_hom_ext φ hφ ψ hψ _ fun m x => by
        show bimoduleTmul φ hφ ψ hψ (resBimodule ψ hψ W (-j)) M.obj m ((W.d (-i) (-j)).1 x) = 0
        rw [W.shape (-i) (-j) (fun h => hij (by change -j + 1 = -i at h; change i + 1 = j; omega))]
        exact map_zero _
      d_comp_d' := fun i j l _ _ => tensor_hom_ext φ hφ ψ hψ _ fun m x => by
        show bimoduleTmul φ hφ ψ hψ (resBimodule ψ hψ W (-l)) M.obj m
          ((W.d (-i) (-j) ≫ W.d (-j) (-l)).1 x) = 0
        rw [W.d_comp_d]
        exact map_zero _ }
  map {M N} f :=
    { f := fun p => (finiteBimoduleFunctor φ hφ ψ hψ (resBimodule ψ hψ W (-p))).map f
      comm' := fun i j _ => (bimoduleTensorMap φ hφ ψ hψ (resMap ψ hψ W (-i) (-j))).naturality f }
  map_id M := HomologicalComplex.hom_ext _ _ fun p =>
    (finiteBimoduleFunctor φ hφ ψ hψ (resBimodule ψ hψ W (-p))).map_id M
  map_comp f g := HomologicalComplex.hom_ext _ _ fun p =>
    (finiteBimoduleFunctor φ hφ ψ hψ (resBimodule ψ hψ W (-p))).map_comp f g

instance : (tensorComplexFunctor φ hφ ψ hψ W).Additive where
  map_add {_ _ _ _} := HomologicalComplex.hom_ext _ _ fun p =>
    (finiteBimoduleFunctor φ hφ ψ hψ (resBimodule ψ hψ W (-p))).map_add

/-- The functor `N ↦ Hom_B(W, N)`, to cochain complexes, with the sign `(-1)^j` on the
differential into degree `j`. -/
def homComplexFunctor : (GradedModuleCatB.isFiniteDimensional k ℬ).FullSubcategory ⥤
    CochainComplex (GradedModuleCatB.isFiniteDimensional k 𝒜).FullSubcategory ℤ where
  obj N :=
    { X := fun q => (bimoduleHomFunctor φ hφ ψ hψ (resBimodule ψ hψ W q)).obj N
      d := fun i j => j.negOnePow • (bimoduleHomMap φ hφ ψ hψ (resMap ψ hψ W j i)).app N
      shape := fun i j hij => (congrArg (j.negOnePow • ·)
        (bimoduleHomMap_eq_zero φ hφ ψ hψ (resMap ψ hψ W j i) (fun x =>
          congrArg (fun e : W.X j ⟶ W.X i => e.1 x) (W.shape j i fun h => hij h)) N)).trans
        (smul_zero _)
      d_comp_d' := fun i j l _ _ => units_smul_comp_eq_zero _ _
        (bimoduleHomMap_comp_eq_zero φ hφ ψ hψ (resMap ψ hψ W l j) (resMap ψ hψ W j i)
          (fun x => congrArg (fun e : W.X l ⟶ W.X i => e.1 x) (W.d_comp_d l j i)) N) }
  map g :=
    { f := fun q => (bimoduleHomFunctor φ hφ ψ hψ (resBimodule ψ hψ W q)).map g
      comm' := fun i j _ => units_smul_comm _
        ((bimoduleHomMap φ hφ ψ hψ (resMap ψ hψ W j i)).naturality g) }
  map_id _ := HomologicalComplex.hom_ext _ _ fun _ => rfl
  map_comp _ _ := HomologicalComplex.hom_ext _ _ fun _ => rfl

instance : (homComplexFunctor φ hφ ψ hψ W).Additive where
  map_add {_ _ _ _} := HomologicalComplex.hom_ext _ _ fun q =>
    (bimoduleHomFunctor φ hφ ψ hψ (resBimodule ψ hψ W q)).map_add

/-- The adjunction of the terms of degree `p` and `-p`. -/
def resolutionEquiv (p : ℤ) (M : (GradedModuleCatB.isFiniteDimensional k 𝒜).FullSubcategory)
    (N : (GradedModuleCatB.isFiniteDimensional k ℬ).FullSubcategory) :
    (((tensorComplexFunctor φ hφ ψ hψ W).obj M).X p ⟶ N) ≃+
      (M ⟶ ((homComplexFunctor φ hφ ψ hψ W).obj N).X (-p)) :=
  bimoduleHomEquiv φ hφ ψ hψ (resBimodule ψ hψ W (-p)) hφinv hψinv M N

/-- The adjunctions are natural on the left. -/
theorem resolutionEquiv_naturality_left (p : ℤ) {M M' : (GradedModuleCatB.isFiniteDimensional k
    𝒜).FullSubcategory} (N : (GradedModuleCatB.isFiniteDimensional k ℬ).FullSubcategory)
      (a : M ⟶ M')
    (g : ((tensorComplexFunctor φ hφ ψ hψ W).obj M').X p ⟶ N) :
    resolutionEquiv φ hφ ψ hψ hφinv hψinv W p M N
        (((tensorComplexFunctor φ hφ ψ hψ W).map a).f p ≫ g) =
      a ≫ resolutionEquiv φ hφ ψ hψ hφinv hψinv W p M' N g :=
  hom_bimoduleHom_ext φ hφ ψ hψ _ fun m x =>
    (bimoduleHomEquiv_apply φ hφ ψ hψ _ hφinv hψinv _ m x).trans
      (bimoduleHomEquiv_apply φ hφ ψ hψ _ hφinv hψinv g (a.hom.1 m) x).symm

/-- The adjunctions are natural on the right. -/
theorem resolutionEquiv_naturality_right (p : ℤ) (M : (GradedModuleCatB.isFiniteDimensional k
    𝒜).FullSubcategory) {N N' : (GradedModuleCatB.isFiniteDimensional k ℬ).FullSubcategory}
    (g : ((tensorComplexFunctor φ hφ ψ hψ W).obj M).X p ⟶ N) (b : N ⟶ N') :
    resolutionEquiv φ hφ ψ hψ hφinv hψinv W p M N' (g ≫ b) =
      resolutionEquiv φ hφ ψ hψ hφinv hψinv W p M N g ≫
        ((homComplexFunctor φ hφ ψ hψ W).map b).f (-p) :=
  hom_bimoduleHom_ext φ hφ ψ hψ _ fun m x =>
    (bimoduleHomEquiv_apply φ hφ ψ hψ _ hφinv hψinv _ m x).trans
      (congrArg b.hom.1 (bimoduleHomEquiv_apply φ hφ ψ hψ _ hφinv hψinv g m x).symm)

/-- The differentials correspond up to the sign `(-1)^p`. -/
theorem resolutionEquiv_d (p : ℤ) (M : (GradedModuleCatB.isFiniteDimensional k 𝒜).FullSubcategory)
    (N : (GradedModuleCatB.isFiniteDimensional k ℬ).FullSubcategory)
    (g : ((tensorComplexFunctor φ hφ ψ hψ W).obj M).X (p + 1) ⟶ N) :
    resolutionEquiv φ hφ ψ hψ hφinv hψinv W p M N
        (((tensorComplexFunctor φ hφ ψ hψ W).obj M).d p (p + 1) ≫ g) =
      p.negOnePow • (resolutionEquiv φ hφ ψ hψ hφinv hψinv W (p + 1) M N g ≫
        ((homComplexFunctor φ hφ ψ hψ W).obj N).d (-(p + 1)) (-p)) := by
  exact eq_units_smul_comp p (bimoduleHomEquiv_naturality_bimodule φ hφ ψ hψ hφinv hψinv
    (resMap ψ hψ W (-p) (-(p + 1))) M N g)

variable [HasZeroObject (GradedModuleCatB.isFiniteDimensional k ℬ).FullSubcategory]
  (G : GradedBimodule 𝒜 ℬ ℤ)
  [Module.Finite k (RestrictScalars k A G.carrier)] (u : resBimodule ψ hψ W 0 ⟶ G)
  (hu : ∀ x, u.1 ((W.d 1 0).1 x) = 0)

/-- The augmentation `M ⊗ W → M ⊗ G`. -/
def tensorAugmentation : tensorComplexFunctor φ hφ ψ hψ W ⟶
    finiteBimoduleFunctor φ hφ ψ hψ G ⋙ HomologicalComplex.single
      (GradedModuleCatB.isFiniteDimensional k ℬ).FullSubcategory (up ℤ) 0 where
  app M := HomologicalComplex.mkHomToSingle
    (K := (tensorComplexFunctor φ hφ ψ hψ W).obj M) (j := 0)
    ((bimoduleTensorMap φ hφ ψ hψ u).app M) fun i hi => by
      obtain rfl : i = -1 := by change i + 1 = 0 at hi; omega
      exact tensor_hom_ext φ hφ ψ hψ _ fun m x =>
        (congrArg (bimoduleTmul φ hφ ψ hψ G M.obj m) (hu x)).trans (map_zero _)
  naturality _ _ f := comp_mkHomToSingle _ _ ((bimoduleTensorMap φ hφ ψ hψ u).naturality f)

/-- The augmentation in degree `0`. -/
theorem tensorAugmentation_f_zero (M : (GradedModuleCatB.isFiniteDimensional k 𝒜).FullSubcategory) :
    ((tensorAugmentation φ hφ ψ hψ W G u hu).app M).f 0 =
      (bimoduleTensorMap φ hφ ψ hψ u).app M ≫
        (HomologicalComplex.singleObjXSelf (up ℤ) 0
          ((finiteBimoduleFunctor φ hφ ψ hψ G).obj M)).inv := by
  simp only [tensorAugmentation]
  exact HomologicalComplex.mkHomToSingle_f _ _

end Complexes

/-- Tensoring with a zero bimodule gives zero. -/
theorem isZero_finiteBimoduleFunctor_obj (P : GradedBimodule 𝒜 ℬ ℤ)
    [Module.Finite k (RestrictScalars k A P.carrier)] [Subsingleton P.carrier]
      (M : (GradedModuleCatB.isFiniteDimensional k 𝒜).FullSubcategory) :
    IsZero ((finiteBimoduleFunctor φ hφ ψ hψ P).obj M) :=
  (IsZero.iff_id_eq_zero _).2 (tensor_hom_ext φ hφ ψ hψ P fun m p => by
    rw [Subsingleton.elim p 0]
    show bimoduleTmul φ hφ ψ hψ P M.obj m 0 = 0
    exact map_zero _)

/-- The maps out of a zero bimodule are zero. -/
theorem isZero_bimoduleHomFunctor_obj (P : GradedBimodule 𝒜 ℬ ℤ)
    [Module.Finite k (RestrictScalars k A P.carrier)] [Subsingleton P.carrier]
      (N : (GradedModuleCatB.isFiniteDimensional k ℬ).FullSubcategory) :
    IsZero ((bimoduleHomFunctor φ hφ ψ hψ P).obj N) :=
  (IsZero.iff_id_eq_zero _).2 (hom_bimoduleHom_ext φ hφ ψ hψ P fun m p => by
    rw [Subsingleton.elim p 0, map_zero, map_zero])

section Projective

include hφinv in
/-- A module read on the other side through a reflection stays finitely generated. -/
theorem finite_toRight (M : GradedModuleCatB 𝒜) [hM : Module.Finite A M] :
    Module.Finite Aᵐᵒᵖ ((FoamCat.Webster.toRight φ hφ).obj M : Type u) := by
  obtain ⟨S, hS⟩ := hM.fg_top
  let M' := ((FoamCat.Webster.toRight φ hφ).obj M : Type u)
  let T : Finset M' := S
  refine ⟨⟨T, top_unique fun x _ => ?_⟩⟩
  have hx : (show M from x) ∈ Submodule.span A (S : Set M) := hS ▸ Submodule.mem_top
  suffices h : ∀ y ∈ Submodule.span A (S : Set M),
      (show M' from y) ∈ Submodule.span Aᵐᵒᵖ (T : Set M') from h _ hx
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y h => exact Submodule.subset_span h
  | zero => exact Submodule.zero_mem _
  | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
  | smul a y _ hy =>
    have h := Submodule.smul_mem _ (op (unop (φ a))) hy
    have he : (show M' from a • y) = op (unop (φ a)) • (show M' from y) :=
      (congrArg (· • y) (hφinv a)).symm
    rw [he]
    exact h

variable (M : (GradedModuleCatB.isFiniteDimensional k 𝒜).FullSubcategory)
  [Module.Projective Aᵐᵒᵖ ((FoamCat.Webster.toRight φ hφ).obj M.obj : Type u)]
  [Module.Finite Aᵐᵒᵖ ((FoamCat.Webster.toRight φ hφ).obj M.obj : Type u)]

/-- A finitely generated projective module is a retract of the sum of copies of the algebra. -/
theorem exists_dualBasis : ∃ (n : ℕ) (m : Fin n → ((FoamCat.Webster.toRight φ hφ).obj M.obj : Type
    u))
    (c : Fin n → (((FoamCat.Webster.toRight φ hφ).obj M.obj : Type u) →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ)),
    ∀ x, ∑ i, c i x • m i = x := by
  obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective Aᵐᵒᵖ
    ((FoamCat.Webster.toRight φ hφ).obj M.obj : Type u)
  refine ⟨n, fun i => f (Pi.single i 1), fun i => (LinearMap.proj i).comp g, fun x => ?_⟩
  conv_rhs => rw [← LinearMap.id_apply (R := Aᵐᵒᵖ) x, ← hfg, LinearMap.comp_apply,
    pi_eq_sum_univ' (g x)]
  simp

/-- The coordinate `m ⊗ p ↦ c(m) p`. -/
def tensorCoord (P : GradedBimodule 𝒜 ℬ ℤ)
    (c : ((FoamCat.Webster.toRight φ hφ).obj M.obj : Type u) →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ) :
    BalancedTensorProduct A ((FoamCat.Webster.toRight φ hφ).obj M.obj : Type u) P.carrier →+
      P.carrier :=
  BalancedTensorProduct.lift
    (AddMonoidHom.mk' (fun x => DistribSMul.toAddMonoidHom P.carrier (unop (c x)))
      fun x y => AddMonoidHom.ext fun p => by
        show unop (c (x + y)) • p = unop (c x) • p + unop (c y) • p
        rw [map_add, MulOpposite.unop_add, add_smul])
    fun x a p => by
      show unop (c (op a • x)) • p = unop (c x) • a • p
      rw [map_smul, smul_eq_mul, MulOpposite.unop_mul, unop_op, mul_smul]

omit [GradedAlgebra ℬ] [Module.Projective Aᵐᵒᵖ ((FoamCat.Webster.toRight φ hφ).obj M.obj : Type u)]
  [Module.Finite Aᵐᵒᵖ ((FoamCat.Webster.toRight φ hφ).obj M.obj : Type u)] in
/-- The coordinates give back every tensor. -/
theorem sum_tmul_tensorCoord (P : GradedBimodule 𝒜 ℬ ℤ) {n : ℕ}
    {m : Fin n → ((FoamCat.Webster.toRight φ hφ).obj M.obj : Type u)}
    {c : Fin n → (((FoamCat.Webster.toRight φ hφ).obj M.obj : Type u) →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ)}
    (hc : ∀ x, ∑ i, c i x • m i = x)
    (z : BalancedTensorProduct A ((FoamCat.Webster.toRight φ hφ).obj M.obj : Type u) P.carrier) :
    ∑ i, tmulHom (m i) (tensorCoord φ hφ M P (c i) z) = z := by
  induction z using tmulHom_induction with
  | zero => simp
  | add y z hy hz => simp only [map_add, Finset.sum_add_distrib, hy, hz]
  | tmul x p =>
    show ∑ i, tmulHom (m i) (unop (c i x) • p) = tmulHom x p
    simp only [← tmulHom_smul, op_unop]
    rw [← AddMonoidHom.finsetSum_apply, ← map_sum, hc]

variable {P P' P'' G : GradedBimodule 𝒜 ℬ ℤ}
  [Module.Finite k (RestrictScalars k A P.carrier)]
  [Module.Finite k (RestrictScalars k A P'.carrier)]
  [Module.Finite k (RestrictScalars k A P''.carrier)]
  [Module.Finite k (RestrictScalars k A G.carrier)]

omit [Module.Projective Aᵐᵒᵖ ((FoamCat.Webster.toRight φ hφ).obj M.obj : Type u)]
  [Module.Finite Aᵐᵒᵖ ((FoamCat.Webster.toRight φ hφ).obj M.obj : Type u)]
  [Module.Finite k (RestrictScalars k A P''.carrier)]
  [Module.Finite k (RestrictScalars k A G.carrier)] in
/-- Tensoring keeps surjections. -/
theorem surjective_tensor {w : P ⟶ P'} (hw : Function.Surjective w.1) :
    Function.Surjective ((bimoduleTensorMap φ hφ ψ hψ w).app M).hom.1 := fun z => by
  let F := ((bimoduleTensorMap φ hφ ψ hψ w).app M).hom.1
  induction z using tmulHom_induction (A := A)
      (X := ((FoamCat.Webster.toRight φ hφ).obj M.obj : Type u)) (Y := P'.carrier) with
  | zero => exact ⟨0, map_zero F⟩
  | tmul x p =>
    obtain ⟨p', rfl⟩ := hw p
    exact ⟨bimoduleTmul φ hφ ψ hψ P M.obj x p', rfl⟩
  | add y z hy hz =>
    obtain ⟨y', hy'⟩ := hy
    obtain ⟨z', hz'⟩ := hz
    exact ⟨y' + z', (map_add F y' z').trans (congrArg₂ (· + ·) hy' hz')⟩

omit [Module.Finite k (RestrictScalars k A G.carrier)] in
/-- Tensoring with a finitely generated projective module keeps exact pairs. -/
theorem exact_tensor_of_projective {w : P ⟶ P'} {w' : P' ⟶ P''}
    (h : ∀ y, w'.1 y = 0 → ∃ x, w.1 x = y)
    (z : ((finiteBimoduleFunctor φ hφ ψ hψ P').obj M).obj)
    (hz : ((bimoduleTensorMap φ hφ ψ hψ w').app M).hom.1 z = 0) :
    ∃ y, ((bimoduleTensorMap φ hφ ψ hψ w).app M).hom.1 y = z := by
  obtain ⟨n, m, c, hc⟩ := exists_dualBasis φ hφ M
  let z' : BalancedTensorProduct A ((FoamCat.Webster.toRight φ hφ).obj M.obj : Type u) P'.carrier :=
    z
  have hcomm : ∀ i, w'.1 (tensorCoord φ hφ M P' (c i) z') =
      tensorCoord φ hφ M P'' (c i) (tensorMapFun ((FoamCat.Webster.toRight φ hφ).obj M.obj) w' z')
        :=
    fun i => DFunLike.congr_fun (balanced_ext
      (f := w'.1.comp (tensorCoord φ hφ M P' (c i)))
      (g := (tensorCoord φ hφ M P'' (c i)).comp
        (tensorMapFun ((FoamCat.Webster.toRight φ hφ).obj M.obj) w'))
      fun x p => w'.2.1 (unop (c i x)) p) z'
  choose x hx using fun i => h (tensorCoord φ hφ M P' (c i) z')
    ((hcomm i).trans ((congrArg _ hz).trans (map_zero _)))
  let F := ((bimoduleTensorMap φ hφ ψ hψ w).app M).hom.1
  refine ⟨∑ i, bimoduleTmul φ hφ ψ hψ P M.obj (m i) (x i), (map_sum F _ _).trans ?_⟩
  exact (Finset.sum_congr rfl fun i _ => congrArg (tmulHom (m i)) (hx i)).trans
    (sum_tmul_tensorCoord φ hφ M P' hc z')

variable (G) in
include hψinv in
omit [Module.Projective Aᵐᵒᵖ ((FoamCat.Webster.toRight φ hφ).obj M.obj : Type u)]
  [Module.Finite Aᵐᵒᵖ ((FoamCat.Webster.toRight φ hφ).obj M.obj : Type u)] in
/-- The right action on a value of the tensor product, read twice through the reflection. -/
theorem smul_tensor_asRight (b : Bᵐᵒᵖ)
    (z : ((FoamCat.Webster.toRight ψ hψ).obj
      ((finiteBimoduleFunctor φ hφ ψ hψ G).obj M).obj : Type u)) :
    b • z = (rightAct b (show BalancedTensorProduct A
      ((FoamCat.Webster.toRight φ hφ).obj M.obj : Type u) G.carrier from z) :
        BalancedTensorProduct A ((FoamCat.Webster.toRight φ hφ).obj M.obj : Type u) G.carrier) := by
  show rightAct (ψ (AlgHom.opComm ψ b)) _ = _
  rw [show ψ (AlgHom.opComm ψ b) = b from unop_injective (hψinv (unop b))]

include hψinv in
omit [Module.Finite k (RestrictScalars k A P''.carrier)] in
/-- If every map of right modules `P' → G` that kills `w` is of a given form, the maps to `M ⊗ G`
that kill `w` are sums of tensors with maps of that form. -/
theorem exists_hom_components {w : P ⟶ P'}
    {S : Set (P'.carrier →ₗ[Bᵐᵒᵖ] G.carrier)}
    (h : ∀ f : P'.carrier →ₗ[Bᵐᵒᵖ] G.carrier, f.comp (toRightHom w).1 = 0 → f ∈ S)
    (f : ((bimoduleHomFunctor φ hφ ψ hψ P').obj
      ((finiteBimoduleFunctor φ hφ ψ hψ G).obj M)).obj)
    (hf : ((bimoduleHomMap φ hφ ψ hψ w).app _).hom.1 f = 0) :
    ∃ (n : ℕ) (m : Fin n → ((FoamCat.Webster.toRight φ hφ).obj M.obj : Type u))
      (g : Fin n → (P'.carrier →ₗ[Bᵐᵒᵖ] G.carrier)), (∀ i, g i ∈ S) ∧
        ∀ x, asHomMap f x = ∑ i, bimoduleTmul φ hφ ψ hψ G M.obj (m i) (g i x) := by
  obtain ⟨n, m, c, hc⟩ := exists_dualBasis φ hφ M
  let g : Fin n → (P'.carrier →ₗ[Bᵐᵒᵖ] G.carrier) := fun i =>
    { toFun := fun x => tensorCoord φ hφ M G (c i) (asHomMap f x)
      map_add' := fun x y => (congrArg _ (map_add (asHomMap f) x y)).trans (map_add _ _ _)
      map_smul' := fun b x => by
        refine (congrArg (tensorCoord φ hφ M G (c i)) ((map_smul (asHomMap f) b x).trans
          (smul_tensor_asRight φ hφ ψ hψ hψinv M G b _))).trans ?_
        exact DFunLike.congr_fun (balanced_ext
          (f := (tensorCoord φ hφ M G (c i)).comp (rightAct b))
          (g := (DistribSMul.toAddMonoidHom G.carrier b).comp (tensorCoord φ hφ M G (c i)))
          fun y p => smul_comm (unop (c i y)) b p) _ }
  refine ⟨n, m, g, fun i => h _ (LinearMap.ext fun x => ?_),
    fun x => (sum_tmul_tensorCoord φ hφ M G hc _).symm⟩
  exact (congrArg (tensorCoord φ hφ M G (c i)) (LinearMap.congr_fun
    (f := (asHomMap f).comp (toRightHom w).1) (g := 0) hf x)).trans (map_zero _)

include hψinv in
/-- Maps into `M ⊗ G` lift along `w'` if maps into `G` do, for projective `M`. -/
theorem exists_hom_lift_of_projective {w : P ⟶ P'} {w' : P' ⟶ P''}
    (h : ∀ f : P'.carrier →ₗ[Bᵐᵒᵖ] G.carrier, f.comp (toRightHom w).1 = 0 →
      ∃ g : P''.carrier →ₗ[Bᵐᵒᵖ] G.carrier, g.comp (toRightHom w').1 = f)
    (f : ((bimoduleHomFunctor φ hφ ψ hψ P').obj
      ((finiteBimoduleFunctor φ hφ ψ hψ G).obj M)).obj)
    (hf : ((bimoduleHomMap φ hφ ψ hψ w).app _).hom.1 f = 0) :
    ∃ g, ((bimoduleHomMap φ hφ ψ hψ w').app _).hom.1 g = f := by
  obtain ⟨n, m, g, hg, hfg⟩ := exists_hom_components φ hφ ψ hψ hψinv M
    (S := {f' | ∃ g : P''.carrier →ₗ[Bᵐᵒᵖ] G.carrier, g.comp (toRightHom w').1 = f'}) h f hf
  choose g' hg' using hg
  let t := bimoduleTmul φ hφ ψ hψ G M.obj
  let T : Fin n → (P''.carrier →ₗ[Bᵐᵒᵖ] ((FoamCat.Webster.toRight ψ hψ).obj
      ((finiteBimoduleFunctor φ hφ ψ hψ G).obj M).obj : Type u)) := fun i =>
    { toFun := fun y => t (m i) (g' i y)
      map_add' := fun y y' => (congrArg _ (map_add (g' i) y y')).trans (map_add _ _ _)
      map_smul' := fun b y => ((congrArg (t (m i)) (map_smul (g' i) b y)).trans
        (rightAct_tmul _ _ _).symm).trans
          (smul_tensor_asRight φ hφ ψ hψ hψinv M G b (t (m i) (g' i y))).symm }
  refine ⟨(∑ i, T i : P''.carrier →ₗ[Bᵐᵒᵖ] _), LinearMap.ext fun x => ?_⟩
  show (∑ i, T i) (w'.1 x) = asHomMap f x
  rw [LinearMap.sum_apply]
  refine Eq.trans ?_ (hfg x).symm
  exact Finset.sum_congr rfl fun i _ => congrArg (t (m i)) (LinearMap.congr_fun (hg' i) x)

include hψinv in
omit [Module.Finite k (RestrictScalars k A P''.carrier)] in
/-- A map to `M ⊗ G` that kills `w` comes from an element of `M` if those to `G` come from
elements of `A`, for projective `M`. -/
theorem exists_tmul_eq_of_projective {w : P ⟶ P'} (u : P' ⟶ G)
    (h : ∀ f : P'.carrier →ₗ[Bᵐᵒᵖ] G.carrier, f.comp (toRightHom w).1 = 0 →
      ∃ a : A, ∀ x, f x = a • u.1 x)
    (f : ((bimoduleHomFunctor φ hφ ψ hψ P').obj
      ((finiteBimoduleFunctor φ hφ ψ hψ G).obj M)).obj)
    (hf : ((bimoduleHomMap φ hφ ψ hψ w).app _).hom.1 f = 0) :
    ∃ m, ∀ x, asHomMap f x = bimoduleTmul φ hφ ψ hψ G M.obj m (u.1 x) := by
  obtain ⟨n, m, g, hg, hfg⟩ := exists_hom_components φ hφ ψ hψ hψinv M
    (S := {f' | ∃ a : A, ∀ x, f' x = a • u.1 x}) h f hf
  choose a ha using hg
  refine ⟨∑ i, op (a i) • m i, fun x => (hfg x).trans ?_⟩
  rw [map_sum, AddMonoidHom.finsetSum_apply]
  exact Finset.sum_congr rfl fun i _ =>
    (congrArg _ (ha i x)).trans (tmulHom_smul (m i) (a i) (u.1 x)).symm

omit [Module.Finite k (RestrictScalars k A P.carrier)]
  [Module.Finite k (RestrictScalars k A P'.carrier)]
  [Module.Finite k (RestrictScalars k A P''.carrier)]
  [Module.Finite k (RestrictScalars k A G.carrier)] in
/-- An element of a projective module whose tensors with a faithful bimodule vanish is zero. -/
theorem eq_zero_of_tmul_eq_zero (hG : ∀ a : A, (∀ p : G.carrier, a • p = 0) → a = 0)
    (m : ((FoamCat.Webster.toRight φ hφ).obj M.obj : Type u))
    (hm : ∀ p, bimoduleTmul φ hφ ψ hψ G M.obj m p = 0) : m = 0 := by
  obtain ⟨n, m', c, hc⟩ := exists_dualBasis φ hφ M
  rw [← hc m]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h0 : unop (c i m) = 0 := hG _ fun p =>
    ((congrArg (tensorCoord φ hφ M G (c i)) (hm p)).trans (map_zero _))
  rw [show c i m = 0 from unop_injective h0, zero_smul]

end Projective

end FloerLinks.Webster

end
