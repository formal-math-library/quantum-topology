/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.DimensionRegrading
import Canon.Lemmas.LanglandsSatake.Fibre.KunnethExternal
import Canon.Lemmas.LanglandsSatake.Fibre.WeightDetection
import Canon.Lemmas.LanglandsSatake.Semisimple.GysinWeight

/-!
# Detection of the weights of products on pairs of levels

A class of weight `l` is detected by its pairings with the classes out of its restriction to the
closure of the semi-infinite orbit of `l`, which vanish on the other weights. By the Künneth
formula the products of such tests detect the products of weights `l` and `m` among the classes of
an external product.

## Main results

* `LanglandsSatake.sectionsSupportedInι_comp_classesEquiv`: the components of classes.
* `LanglandsSatake.levelClasses`: the classes of a level as families.
* `LanglandsSatake.mem_iSup_weights_of_pairing_eq_zero`: the detection.
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement
open scoped TensorProduct DirectSum

namespace LanglandsSatake

attribute [local instance] SheafOfModules.hasExt

section Components

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
  [QuasiCompact X.hom] {M : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- The component of degree `e` on the part of dimension `n`. -/
def componentPart (n : ℕ) (e : ℤ) (l : { l : ℕ // (l : ℤ) = (n : ℤ) + e }) :
    ((totalPointPushforward X).obj M : Type u) →ₗ[k] Ext (structureModuleOfDim X n) M l.1 :=
  LinearMap.proj l ∘ₗ LinearMap.proj n ∘ₗ DirectSum.component k ℤ (fun e => ∀ n : ℕ,
    IntExt (structureModuleOfDim X n) M ((n : ℤ) + e)) e

omit [QuasiCompact X.hom] in
/-- The component of a class of one degree. -/
theorem componentPart_lof (n : ℕ) (e : ℤ) (l : { l : ℕ // (l : ℤ) = (n : ℤ) + e })
    (y : (pointPushforward X e).obj M) :
    componentPart X n e l
      (DirectSum.lof k ℤ (fun e => ((pointPushforward X e).obj M : Type u)) e y) = y n l :=
  congrFun (congrFun (DirectSum.component.lof_self k (M := fun e => ∀ n : ℕ,
    IntExt (structureModuleOfDim X n) M ((n : ℤ) + e)) e y) n) l

omit [QuasiCompact X.hom] in
/-- The other components of a class of one degree vanish. -/
theorem componentPart_lof_of_ne (n : ℕ) {e e' : ℤ} (h : e' ≠ e)
    (l : { l : ℕ // (l : ℤ) = (n : ℤ) + e }) (y : (pointPushforward X e').obj M) :
    componentPart X n e l
      (DirectSum.lof k ℤ (fun e => ((pointPushforward X e).obj M : Type u)) e' y) = 0 :=
  congrFun (congrFun (DFinsupp.single_eq_of_ne (β := fun e => ∀ n : ℕ,
    IntExt (structureModuleOfDim X n) M ((n : ℤ) + e)) (b := y) (Ne.symm h)) n) l

set_option maxHeartbeats 400000 in
-- the total pushforward is unfolded into its components
/-- **The component in the dimension `n` of a class**: the class out of that part. -/
theorem sectionsSupportedInι_comp_classesEquiv (z : (totalPointPushforward X).obj M) (n : ℕ)
    (e : ℤ) (l : { l : ℕ // (l : ℤ) = (n : ℤ) + e }) :
    (Ext.mk₀ (sectionsSupportedInι (structureModule X) (dimensionLocus X n))).comp
        (DirectSum.component k ℕ (fun p => Ext (structureModule X) M p) l.1 (classesEquiv X M z))
        (zero_add l.1) = componentPart X n e l z := by
  let f := (Ext.mk₀ (sectionsSupportedInι (structureModule X) (dimensionLocus X n))).precompOfLinear
    k M (zero_add l.1)
  suffices h : f ∘ₗ DirectSum.component k ℕ (fun p => Ext (structureModule X) M p) l.1 ∘ₗ
      (classesEquiv X M).toLinearMap = componentPart X n e l from LinearMap.congr_fun h z
  refine totalPointPushforward_linearMap_ext X fun m e' p hp x => ?_
  refine (congrArg
    (fun w => f (DirectSum.component k ℕ (fun p => Ext (structureModule X) M p) l.1 w))
    (classesEquiv_ofPart X M hp x)).trans ?_
  rw [DirectSum.component.of]
  by_cases he : e' = e
  · subst he
    refine Eq.trans ?_ (componentPart_lof X n e' l (Pi.single (M := fun n : ℕ =>
      IntExt (structureModuleOfDim X n) M ((n : ℤ) + e')) m x)).symm
    rcases eq_or_ne m n with rfl | hmn
    · obtain rfl : p = l.1 := by have := l.2; omega
      rw [dif_pos rfl, Pi.single_eq_same]
      change (Ext.mk₀ _).comp ((Ext.mk₀ _).comp _ (zero_add l.1)) (zero_add l.1) = _
      simp [Ext.mk₀_comp_mk₀_assoc, sectionsSupportedInι_retraction_self]
    · rw [dif_neg (fun h => hmn (by have := l.2; omega)), map_zero,
        Pi.single_eq_of_ne hmn.symm]
      rfl
  · refine Eq.trans ?_ (componentPart_lof_of_ne X n he l (Pi.single (M := fun n : ℕ =>
      IntExt (structureModuleOfDim X n) M ((n : ℤ) + e')) m x)).symm
    by_cases hpl : p = l.1
    · subst hpl
      have hmn : n ≠ m := fun h => he (by subst h; have := l.2; omega)
      rw [dif_pos rfl]
      change (Ext.mk₀ _).comp ((Ext.mk₀ _).comp _ (zero_add l.1)) (zero_add l.1) = _
      rw [Ext.mk₀_comp_mk₀_assoc, sectionsSupportedInι_retraction_of_ne hmn, Ext.mk₀_zero,
        Ext.zero_comp]
    · rw [dif_neg hpl, map_zero]

/-- The classes out of the functions, in each degree, of the total pushforward. -/
def levelClasses : (totalPointPushforward X).obj M →ₗ[k] ∀ p, Ext (structureModule X) M p :=
  LinearMap.pi fun p =>
    DirectSum.component k ℕ (fun p => Ext (structureModule X) M p) p ∘ₗ
      (classesEquiv X M).toLinearMap

end Components

/-- A product of two maps into products vanishes when the products of their components do. -/
theorem map_pi_pi_eq_zero {K : Type*} [Field K] {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {ι κ : Type*} {V' : ι → Type*} [∀ i, AddCommGroup (V' i)]
    [∀ i, Module K (V' i)] {W' : κ → Type*} [∀ j, AddCommGroup (W' j)] [∀ j, Module K (W' j)]
    (f : ∀ i, V →ₗ[K] V' i) (g : ∀ j, W →ₗ[K] W' j) (z : V ⊗[K] W)
    (h : ∀ i j, TensorProduct.map (f i) (g j) z = 0) :
    TensorProduct.map (LinearMap.pi f) (LinearMap.pi g) z = 0 :=
  eq_zero_of_forall_map_proj _ fun i j => by
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.proj_pi, LinearMap.proj_pi]
    exact h i j

/-- A product of two maps vanishes where it factors through one which does. -/
theorem map_eq_zero_of_factor {K : Type*} [Field K] {V W V₁ W₁ V₂ W₂ V₃ W₃ : Type*}
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup W₁] [Module K W₁] [AddCommGroup V₂] [Module K V₂] [AddCommGroup W₂]
    [Module K W₂] [AddCommGroup V₃] [Module K V₃] [AddCommGroup W₃] [Module K W₃]
    (f : V →ₗ[K] V₃) (g : W →ₗ[K] W₃) {a : V →ₗ[K] V₁} {b : W →ₗ[K] W₁} {f' : V₁ →ₗ[K] V₂}
    {g' : W₁ →ₗ[K] W₂} (p : V₂ →ₗ[K] V₃) (q : W₂ →ₗ[K] W₃) (hf : ∀ x, f x = p (f' (a x)))
    (hg : ∀ y, g y = q (g' (b y))) {z : V ⊗[K] W}
    (h : TensorProduct.map f' g' (TensorProduct.map a b z) = 0) :
    TensorProduct.map f g z = 0 := by
  rw [show f = p ∘ₗ f' ∘ₗ a from LinearMap.ext hf, show g = q ∘ₗ g' ∘ₗ b from LinearMap.ext hg,
    TensorProduct.map_comp, TensorProduct.map_comp, LinearMap.comp_apply, LinearMap.comp_apply, h,
    map_zero]

section Tests

universe t w' v₁ v₂ v₃ u₁ u₂ u₃

variable {k : Type t} [Field k] {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [Linear k C₁]
  [HasExt.{w'} C₁] [EnoughInjectives C₁] {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂]
  [Linear k C₂] [HasExt.{w'} C₂] [EnoughInjectives C₂] {D : Type u₃} [Category.{v₃} D] [Abelian D]
  [Linear k D] [HasExt.{w'} D] (B : C₁ ⥤ C₂ ⥤ D) [∀ X, (B.obj X).Additive]
  [∀ X, (B.obj X).Linear k] [∀ X, PreservesFiniteLimits (B.obj X)]
  [∀ X, PreservesFiniteColimits (B.obj X)] [∀ Y, (B.flip.obj Y).Additive]
  [∀ Y, (B.flip.obj Y).Linear k] [∀ Y, PreservesFiniteLimits (B.flip.obj Y)]
  [∀ Y, PreservesFiniteColimits (B.flip.obj Y)] {X₁ X X' X'' : C₁} {Y₁ Y Y' Y'' : C₂}
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Products of two tests kill an element whose product of classes dies after their product, where
products of extensions are injective. -/
theorem map_tests_eq_zero (fA : V →ₗ[k] ∀ n, Ext.{w'} X X' n) (fB : W →ₗ[k] ∀ n, Ext.{w'} Y Y' n)
    (z : V ⊗[k] W) {i j r s n m : ℕ} (hn : i + r = n) (hm : j + s = m) (c : Ext.{w'} X' X'' r)
    (d : Ext.{w'} Y' Y'' s)
    (hK : ∀ N, Function.Injective (ExtExternal.product (k := k) B X'' Y Y'' X N))
    (h : (TensorProduct.lift (productClasses k B X X' Y Y') (TensorProduct.map fA fB z)
      (i + j)).comp (ExtExternal.pairing (k := k) B (rfl : r + s = r + s) c d) rfl = 0)
    (ι : X₁ ⟶ X) (κ : Y₁ ⟶ Y) (a : V →ₗ[k] Ext.{w'} X₁ X'' n) (b : W →ₗ[k] Ext.{w'} Y₁ Y'' m)
    (ha : ∀ x, a x = ((Ext.mk₀ ι).comp (fA x i) (zero_add i)).comp c hn)
    (hb : ∀ y, b y = ((Ext.mk₀ κ).comp (fB y j) (zero_add j)).comp d hm) :
    TensorProduct.map a b z = 0 := by
  refine map_eq_zero_of_factor a b
    ((Ext.mk₀ ι).precompOfLinear k X'' ((zero_add (i + r)).trans hn))
    ((Ext.mk₀ κ).precompOfLinear k Y'' ((zero_add (j + s)).trans hm)) (fun x => ?_) (fun y => ?_)
    (map_proj_eq_zero_of_productClasses_comp_eq_zero B (TensorProduct.map fA fB z) rfl rfl c d
      (hK _) h (i := i) (j := j) rfl)
  · exact (ha x).trans (Ext.comp_assoc _ _ c (zero_add i) rfl (by omega))
  · exact (hb y).trans (Ext.comp_assoc _ _ d (zero_add j) rfl (by omega))

end Tests

attribute [local instance] MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (ρ : MatrixRealisation k H)
  (P : HopfAlgebra.BorelTorus k H X) (hG : HopfAlgebra.IsReductive k H) {a : ℕ}
  {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k))}

/-- A test of weight `l`: the pairing with a class out of the restriction to its closure. -/
private def weightTestPart (l : X →+ ℤ) (A : SheafOfModules.{u}
      (differentialOperatorSheaf (ρ.latticeAmbient a k))) (n : ℕ)
    (i : {i : ℕ // (i : ℤ) = (n : ℤ) + l P.twoRho}) {j : ℕ} (hj : i.1 + j = 2 * n)
    (ψ : Ext ((extendByZero (ρ.isClosed_semiInfiniteClosure P a l).isLocallyClosed).obj A)
      (structureModuleOfDim (ρ.latticeAmbient a k) n) j) :
    ((totalPointPushforward (ρ.latticeAmbient a k)).obj A : Type u) →ₗ[k]
      Ext (structureModuleOfDim (ρ.latticeAmbient a k) n)
        (structureModuleOfDim (ρ.latticeAmbient a k) n) (2 * n) :=
  ((Ext.mk₀ (restrictToClosed A (ρ.isClosed_semiInfiniteClosure P a l))).comp ψ
      (zero_add j)).postcompOfLinear k _ hj ∘ₗ
    componentPart (ρ.latticeAmbient a k) n (l P.twoRho) i

/-- The tests of weight `l`: pairings with classes out of the restriction to its closure. -/
private def weightTest (l : X →+ ℤ) (A : SheafOfModules.{u}
      (differentialOperatorSheaf (ρ.latticeAmbient a k))) :
    ((totalPointPushforward (ρ.latticeAmbient a k)).obj A : Type u) →ₗ[k]
      ∀ t : Σ (n : ℕ) (i : {i : ℕ // (i : ℤ) = (n : ℤ) + l P.twoRho}) (j : {j // i.1 + j = 2 * n}),
          Ext ((extendByZero (ρ.isClosed_semiInfiniteClosure P a l).isLocallyClosed).obj A)
            (structureModuleOfDim (ρ.latticeAmbient a k) n) j.1,
        Ext (structureModuleOfDim (ρ.latticeAmbient a k) t.1)
          (structureModuleOfDim (ρ.latticeAmbient a k) t.1) (2 * t.1) :=
  LinearMap.pi fun t => weightTestPart ρ P l A t.1 t.2.1 t.2.2.1.2 t.2.2.2

omit [ConnectedSpace (PrimeSpectrum H)] in
private theorem weightTestPart_apply (l : X →+ ℤ) (n : ℕ)
    (i : {i : ℕ // (i : ℤ) = (n : ℤ) + l P.twoRho}) {j : ℕ} (hj : i.1 + j = 2 * n)
    (ψ : Ext ((extendByZero (ρ.isClosed_semiInfiniteClosure P a l).isLocallyClosed).obj A)
      (structureModuleOfDim (ρ.latticeAmbient a k) n) j)
    (x : (totalPointPushforward (ρ.latticeAmbient a k)).obj A) :
    weightTestPart ρ P l A n i hj ψ x =
      (componentPart (ρ.latticeAmbient a k) n (l P.twoRho) i x).comp ((Ext.mk₀
        (restrictToClosed A (ρ.isClosed_semiInfiniteClosure P a l))).comp ψ (zero_add j)) hj :=
  rfl

include hG in
private theorem eq_zero_of_deRhamRestriction_eq_zero (hA : ρ.IsSatakeModule P a A) (l : X →+ ℤ)
    (y : (pointPushforward (ρ.latticeAmbient a k) (l P.twoRho)).obj A)
    (hy : ∀ m : X →+ ℤ, m P.twoRho = l P.twoRho → ((deRhamRestriction (ρ.latticeAmbient a k)
      (ρ.isClosed_semiInfiniteClosure P a m) (l P.twoRho)).app A).hom y = 0) : y = 0 := by
  obtain ⟨-, hbij, g, hg⟩ := weightClauses hG ρ P a hA
  refine (LinearEquiv.map_eq_zero_iff (g (l P.twoRho))).1 (DFinsupp.ext fun m => ?_)
  obtain ⟨m, hm⟩ := m
  have key : ∀ (e : ℤ) (he : m P.twoRho = e)
      (y : (pointPushforward (ρ.latticeAmbient a k) e).obj A),
      ((deRhamRestriction (ρ.latticeAmbient a k) (ρ.isClosed_semiInfiniteClosure P a m)
        e).app A).hom y = 0 → g e y ⟨m, he⟩ = 0 := by
    rintro e rfl y h
    exact (map_eq_zero_iff _ (hbij m).1).1 ((hg m y).trans h)
  exact key _ hm y (hy m hm)

include hG in
private theorem eq_zero_of_weightTest_eq_zero (hA : ρ.IsSatakeModule P a A) (l : X →+ ℤ)
    {x : (totalPointPushforward (ρ.latticeAmbient a k)).obj A}
    (hx : x ∈ ρ.closureWeightsTotal P a l A) (h : weightTest ρ P l A x = 0) : x = 0 := by
  obtain ⟨y, hy, rfl⟩ := hx
  have hres : ((deRhamRestriction (ρ.latticeAmbient a k)
      (ρ.isClosed_semiInfiniteClosure P a l) (l P.twoRho)).app A).hom y = 0 :=
    funext fun n => Subtype.ext (ofExt_eq_zero_of_forall _ (y n) fun i j hij ψ => by
      have h1 : weightTestPart ρ P l A n i hij ψ _ = 0 := congrFun h ⟨n, i, ⟨j, hij⟩, ψ⟩
      exact (congrArg (fun w => Ext.comp w _ hij)
        (componentPart_lof (ρ.latticeAmbient a k) n _ i y)).symm.trans
          ((weightTestPart_apply ρ P l n i hij ψ _).symm.trans h1))
  simp only [MatrixRealisation.closureWeights, Submodule.mem_inf, Submodule.mem_iInf,
    LinearMap.mem_ker, SetLike.mem_coe] at hy
  refine (congrArg (DirectSum.lof k ℤ (fun e => ((pointPushforward (ρ.latticeAmbient a k) e).obj A :
    Type u)) (l P.twoRho))
      (eq_zero_of_deRhamRestriction_eq_zero ρ P hG hA l y fun m hm => ?_)).trans (map_zero _)
  rcases eq_or_ne m l with rfl | hml
  · exact hres
  · exact hy.2 m hml hm

omit [ConnectedSpace (PrimeSpectrum H)] in
private theorem weightTest_eq_zero_of_ne {l l' : X →+ ℤ} (hne : l' ≠ l)
    {x : (totalPointPushforward (ρ.latticeAmbient a k)).obj A}
    (hx : x ∈ ρ.closureWeightsTotal P a l' A) : weightTest ρ P l A x = 0 := by
  obtain ⟨y, hy, rfl⟩ := hx
  funext ⟨n, i, ⟨j, hij⟩, ψ⟩
  simp only [weightTest, LinearMap.pi_apply, Pi.zero_apply]
  simp only [MatrixRealisation.closureWeights, Submodule.mem_inf, Submodule.mem_iInf,
    LinearMap.mem_ker, SetLike.mem_coe] at hy
  have key : ∀ (e : ℤ) (y : (pointPushforward (ρ.latticeAmbient a k) e).obj A),
      (l P.twoRho = e → ((deRhamRestriction (ρ.latticeAmbient a k)
        (ρ.isClosed_semiInfiniteClosure P a l) e).app A).hom y = 0) →
      (componentPart (ρ.latticeAmbient a k) n (l P.twoRho) i
          (DirectSum.lof k ℤ (fun e => ((pointPushforward (ρ.latticeAmbient a k) e).obj A : Type u))
            e y)).comp
        ((Ext.mk₀ (restrictToClosed A (ρ.isClosed_semiInfiniteClosure P a l))).comp ψ
          (zero_add j)) hij = 0 := fun e y hy => by
    rcases eq_or_ne e (l P.twoRho) with rfl | hd
    · rw [componentPart_lof]
      exact comp_eq_zero_of_ofExt_eq_zero (k := k) _ (y n)
        (congrArg Subtype.val (congrFun (hy rfl) n)) i j hij ψ
    · rw [componentPart_lof_of_ne _ n hd, Ext.zero_comp]
  exact key _ y (hy.2 l hne.symm)

omit [ConnectedSpace (PrimeSpectrum H)] in
set_option maxHeartbeats 1000000 in
-- the classes of the levels and of their products are compared
/-- Products of tests of two weights kill an element whose product of classes dies after theirs. -/
private theorem map_weightTestPart_eq_zero {c : ℕ}
    {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k))}
    [Smooth (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k).hom]
    (z : (totalPointPushforward (ρ.latticeAmbient a k)).obj A ⊗[k]
      (totalPointPushforward (ρ.latticeAmbient c k)).obj B) (l m : X →+ ℤ) {n₁ n₂ j₁ j₂ : ℕ}
    (i₁ : {i : ℕ // (i : ℤ) = (n₁ : ℤ) + l P.twoRho})
    (i₂ : {i : ℕ // (i : ℤ) = (n₂ : ℤ) + m P.twoRho})
    (hj₁ : i₁.1 + j₁ = 2 * n₁) (hj₂ : i₂.1 + j₂ = 2 * n₂)
    (ψ₁ : Ext ((extendByZero (ρ.isClosed_semiInfiniteClosure P a l).isLocallyClosed).obj A)
      (structureModuleOfDim (ρ.latticeAmbient a k) n₁) j₁)
    (ψ₂ : Ext ((extendByZero (ρ.isClosed_semiInfiniteClosure P c m).isLocallyClosed).obj B)
      (structureModuleOfDim (ρ.latticeAmbient c k) n₂) j₂)
    (h : (TensorProduct.lift (productClasses k
          (externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient c k)) _ A _ B)
            (TensorProduct.map (levelClasses (k := k) (ρ.latticeAmbient a k))
            (levelClasses (k := k) (ρ.latticeAmbient c k)) z) (i₁.1 + i₂.1)).comp
        (ExtExternal.pairing (k := k)
          (externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient c k)) (rfl : j₁ + j₂ = j₁ + j₂)
          ((Ext.mk₀ (restrictToClosed A (ρ.isClosed_semiInfiniteClosure P a l))).comp ψ₁
            (zero_add j₁))
          ((Ext.mk₀ (restrictToClosed B (ρ.isClosed_semiInfiniteClosure P c m))).comp ψ₂
            (zero_add j₂))) rfl = 0) :
    TensorProduct.map (weightTestPart ρ P l A n₁ i₁ hj₁ ψ₁)
      (weightTestPart ρ P m B n₂ i₂ hj₂ ψ₂) z = 0 :=
  have := SheafOfModules.isGrothendieckAbelian
    (differentialOperatorSheaf (ρ.latticeAmbient a k))
  have := SheafOfModules.isGrothendieckAbelian
    (differentialOperatorSheaf (ρ.latticeAmbient c k))
  map_tests_eq_zero (externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient c k))
    (levelClasses (k := k) (ρ.latticeAmbient a k) (M := A))
    (levelClasses (k := k) (ρ.latticeAmbient c k) (M := B)) z hj₁ hj₂ _ _
    (fun N => (bijective_product_externalProduct
      (isHolonomicDModule_structureModuleOfDim (X := ρ.latticeAmbient a k) n₁).1.1
      (isHolonomicDModule_structureModuleOfDim (X := ρ.latticeAmbient c k) n₂).1.1 N).1)
    h _ _ _ _
    (fun x => (weightTestPart_apply ρ P l n₁ i₁ hj₁ ψ₁ x).trans
      (congrArg (fun w => Ext.comp w _ hj₁)
        (sectionsSupportedInι_comp_classesEquiv (ρ.latticeAmbient a k) x n₁ _ i₁).symm))
    (fun y => (weightTestPart_apply ρ P m n₂ i₂ hj₂ ψ₂ y).trans
      (congrArg (fun w => Ext.comp w _ hj₂)
        (sectionsSupportedInι_comp_classesEquiv (ρ.latticeAmbient c k) y n₂ _ i₂).symm))

include hG in
set_option maxHeartbeats 1000000 in
-- the classes of the levels and of their products are compared at each component
/-- **Products of tests detect the products of weights**: an element of the tensor product of the
cohomologies of two levels whose product of classes dies after the products of the tests of `l`
and `m` whenever `¬ Q l m` lies in the products of the weights with `Q l m`. -/
theorem mem_iSup_weights_of_pairing_eq_zero {c : ℕ}
    {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k))}
    (hA : ρ.IsSatakeModule P a A) (hB : ρ.IsSatakeModule P c B)
    [Smooth (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k).hom]
    (Q : (X →+ ℤ) → (X →+ ℤ) → Prop)
    (z : (totalPointPushforward (ρ.latticeAmbient a k)).obj A ⊗[k]
      (totalPointPushforward (ρ.latticeAmbient c k)).obj B)
    (h : ∀ l m, ¬ Q l m → ∀ (n₁ n₂ j₁ j₂ i : ℕ)
      (ψ₁ : Ext ((extendByZero (ρ.isClosed_semiInfiniteClosure P a l).isLocallyClosed).obj A)
        (structureModuleOfDim (ρ.latticeAmbient a k) n₁) j₁)
      (ψ₂ : Ext ((extendByZero (ρ.isClosed_semiInfiniteClosure P c m).isLocallyClosed).obj B)
        (structureModuleOfDim (ρ.latticeAmbient c k) n₂) j₂),
      (TensorProduct.lift (productClasses k
          (externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient c k)) _ A _ B)
            (TensorProduct.map (levelClasses (k := k) (ρ.latticeAmbient a k))
            (levelClasses (k := k) (ρ.latticeAmbient c k)) z) i).comp
        (ExtExternal.pairing (k := k)
          (externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient c k)) (rfl : j₁ + j₂ = j₁ + j₂)
          ((Ext.mk₀ (restrictToClosed A (ρ.isClosed_semiInfiniteClosure P a l))).comp ψ₁
            (zero_add j₁))
          ((Ext.mk₀ (restrictToClosed B (ρ.isClosed_semiInfiniteClosure P c m))).comp ψ₂
            (zero_add j₂))) rfl = 0) :
    z ∈ ⨆ (l : X →+ ℤ) (m : X →+ ℤ) (_ : Q l m), Submodule.map₂ (TensorProduct.mk k _ _)
      (ρ.closureWeightsTotal P a l A) (ρ.closureWeightsTotal P c m B) := by
  classical
  refine mem_iSup_map₂_of_detect
    (isInternal_closureWeightsTotal ρ P hG hA).submodule_iSup_eq_top
    (isInternal_closureWeightsTotal ρ P hG hB).submodule_iSup_eq_top
    (fun l => weightTest ρ P l A) (fun l x hx => eq_zero_of_weightTest_eq_zero ρ P hG hA l hx)
    (fun l l' hne x hx => weightTest_eq_zero_of_ne ρ P hne hx)
    (fun m => weightTest ρ P m B) (fun l x hx => eq_zero_of_weightTest_eq_zero ρ P hG hB l hx)
    (fun l l' hne x hx => weightTest_eq_zero_of_ne ρ P hne hx) Q z fun l m hQ => ?_
  exact map_pi_pi_eq_zero _ _ z fun t₁ t₂ => map_weightTestPart_eq_zero ρ P z l m t₁.2.1 t₂.2.1
    t₁.2.2.1.2 t₂.2.2.1.2 t₁.2.2.2 t₂.2.2.2 (h l m hQ t₁.1 t₂.1 t₁.2.2.1.1 t₂.2.2.1.1 _ _ _)

end LanglandsSatake

end
