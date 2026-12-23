/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.BottomClasses
import Canon.Lemmas.LanglandsSatake.Fibre.ClassAction

/-!
# The bottom classes one level up

For a closed immersion `g` of constant codimension the Gysin map of a class is, on the classes out
of the structure modules, the class followed by the direct image.  So the bottom classes of
cohomology at a level are those at the level before moved by the fundamental class and the
transition.

## Main results

* `LanglandsSatake.classesEquiv_totalGysinMap`: the Gysin map on classes.
* `LanglandsSatake.bottomClasses_succ`: the bottom classes one level up.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation
open scoped DirectSum

namespace LanglandsSatake

section Step

open StableSystemCat

universe t w v u'

variable {R : Type w} [CommRing R] {C : ℕ → Type u'} [∀ n, Category.{v} (C n)]
  [∀ n, Preadditive (C n)] [∀ n, Linear R (C n)] {F : ∀ n, C n ⥤ C (n + 1)}
  [∀ n, (F n).Additive] [∀ n, (F n).Linear R]
  {k : Type t} [CommRing k] (H : ∀ n, C n ⥤ ModuleCat.{t} k)
  (τ : ∀ n, H n ⟶ F n ⋙ H (n + 1))

/-- The germ of an element is that of its image at the next level. -/
theorem spreadGerm_transition (A : StableSystem F) {m : ℕ} (hm : A.start ≤ m)
    (x : (H m).obj (A.obj m)) :
    spreadGerm H τ A (m := m + 1) (hm.trans (Nat.le_add_right m 1)) ((transition H τ A m hm).hom x) =
      spreadGerm H τ A hm x := by
  refine germ_eq_iff.2 ⟨m + 1, fun n hn => ?_⟩
  change spread H τ A (m + 1) _ n = spread H τ A m x n
  induction n, hn using Nat.le_induction with
  | base => rw [spread_self, spread_succ H τ A x le_rfl hm, spread_self]
  | succ n hn ih =>
    rw [spread_succ H τ A _ hn (by omega), spread_succ H τ A x (by omega) (by omega), ih]

/-- The same, read on a composite with the descended functor. -/
theorem levelPrecomp_transition {D : Type*} [Category D] (G : D ⥤ StableSystemCat R F) (A : D)
    {m : ℕ} (hm : StableSystem.start (G.obj A) ≤ m)
    (x : (H m).obj (StableSystem.obj (G.obj A) m)) :
    levelPrecomp (R := R) H τ G A (n := m + 1) (hm.trans (Nat.le_add_right m 1))
        (((H (m + 1)).map (StableSystem.iso (G.obj A) m hm).hom).hom
          (((τ m).app (StableSystem.obj (G.obj A) m)).hom x)) =
      levelPrecomp (R := R) H τ G A hm x :=
  spreadGerm_transition H τ (G.obj A) hm x

end Step

section Shift

/-- The components of the image under a map in each degree. -/
theorem component_lmap {R : Type*} [Semiring R] {A B : ℕ → Type*} [∀ p, AddCommMonoid (A p)]
    [∀ p, Module R (A p)] [∀ p, AddCommMonoid (B p)] [∀ p, Module R (B p)]
    (f : ∀ p, A p →ₗ[R] B p) (a : ⨁ p, A p) (m : ℕ) :
    DirectSum.component R ℕ B m (DirectSum.lmap f a) = f m (a m) :=
  DirectSum.lmap_apply f a m

variable {k : Type*} [CommSemiring k] {A B : ℕ → Type*} [∀ p, AddCommMonoid (A p)]
  [∀ p, Module k (A p)] [∀ p, AddCommMonoid (B p)] [∀ p, Module k (B p)] {c : ℕ}

/-- The map of direct sums which raises the degree by `c`. -/
def shiftSum (f : ∀ p, A p →ₗ[k] B (c + p)) : (⨁ p, A p) →ₗ[k] ⨁ q, B q :=
  DirectSum.toModule k ℕ _ fun p => DirectSum.lof k ℕ B (c + p) ∘ₗ f p

theorem shiftSum_lof (f : ∀ p, A p →ₗ[k] B (c + p)) (p : ℕ) (w : A p) :
    shiftSum f (DirectSum.lof k ℕ A p w) = DirectSum.lof k ℕ B (c + p) (f p w) := by
  simp [shiftSum]

theorem shiftSum_apply_add (f : ∀ p, A p →ₗ[k] B (c + p)) (a : ⨁ p, A p) (l : ℕ) :
    shiftSum f a (c + l) = f l (a l) := by
  suffices h : DirectSum.component k ℕ B (c + l) ∘ₗ shiftSum f =
      f l ∘ₗ DirectSum.component k ℕ A l from LinearMap.congr_fun h a
  refine DirectSum.linearMap_ext k fun p => LinearMap.ext fun w => ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, shiftSum_lof]
  by_cases hp : p = l
  · subst hp
    rw [DirectSum.component.lof_self, DirectSum.component.lof_self]
  · rw [DirectSum.component.of, dif_neg (by omega), DirectSum.component.of, dif_neg hp, map_zero]

theorem shiftSum_apply_of_lt (f : ∀ p, A p →ₗ[k] B (c + p)) (a : ⨁ p, A p) {m : ℕ} (hm : m < c) :
    shiftSum f a m = 0 := by
  suffices h : DirectSum.component k ℕ B m ∘ₗ shiftSum f = 0 from LinearMap.congr_fun h a
  refine DirectSum.linearMap_ext k fun p => LinearMap.ext fun w => ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, shiftSum_lof, LinearMap.zero_apply]
  rw [DirectSum.component.of, dif_neg (by omega)]

end Shift

section Square

universe w₁ w₂

variable {C : Type*} [Category C] [Abelian C] [HasExt.{w₁} C] {D : Type*} [Category D] [Abelian D]
  [HasExt.{w₂} D] (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- A class before a map carries classes after that map along. -/
theorem comp_mapExactFunctor_mk₀_comp {O On M : C} {O' On' : D} (r : O ⟶ On) (r' : O' ⟶ On')
    {c p : ℕ} (γ : Ext O' (F.obj O) c) (γn : Ext On' (F.obj On) c)
    (h : γ.comp (Ext.mk₀ (F.map r)) (add_zero c) = (Ext.mk₀ r').comp γn (zero_add c))
    (y : Ext On M p) :
    γ.comp (((Ext.mk₀ r).comp y (zero_add p)).mapExactFunctor F) rfl =
      (Ext.mk₀ r').comp (γn.comp (y.mapExactFunctor F) rfl) (zero_add (c + p)) := by
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, ← Ext.comp_assoc_of_second_deg_zero γ, h]
  exact Ext.comp_assoc _ _ _ (zero_add c) rfl (by omega)

end Square

attribute [local instance] sectionsAlgebra SheafOfModules.hasExt

section Gysin

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] [QuasiCompact X.hom] [QuasiCompact Y.hom] (g : X ⟶ Y)
  [IsClosedImmersion g.left] [PreservesFiniteLimits (pushforwardDModule g)]
  [PreservesFiniteColimits (pushforwardDModule g)] {c : ℕ}
  (hc : ∀ n, dimensionLocus X n ≤ g.left ⁻¹ᵁ dimensionLocus Y (n + c))

include hc in
omit [QuasiCompact X.hom] [PreservesFiniteLimits (pushforwardDModule g)]
  [PreservesFiniteColimits (pushforwardDModule g)] in
/-- A class followed by the retraction to a part of the source is its component there. -/
theorem comp_retraction_eq_gysinClassPart
    (γ : Ext (structureModule Y) ((pushforwardDModule g).obj (structureModule X)) c) (n : ℕ) :
    γ.comp (Ext.mk₀ ((pushforwardDModule g).map (structureModuleRetraction X n))) (add_zero c) =
      (Ext.mk₀ (structureModuleRetraction Y (n + c))).comp (gysinClassPart γ (n + c) n)
        (zero_add c) := by
  classical
  let z := γ.comp (Ext.mk₀ ((pushforwardDModule g).map (structureModuleRetraction X n)))
    (add_zero c)
  obtain ⟨t, ht⟩ := exists_dimensionLocus_le Y
  refine (sum_mk₀_comp_eq t (dimensionProjection Y) (sum_dimensionProjection Y ht) z).symm.trans ?_
  rw [Finset.sum_eq_single (n + c)]
  · rw [← structureModuleRetraction_sectionsSupportedInι, ← Ext.mk₀_comp_mk₀_assoc]
    rfl
  · intro p _ hp
    rw [← structureModuleRetraction_sectionsSupportedInι, ← Ext.mk₀_comp_mk₀_assoc]
    exact (congrArg (fun w => Ext.comp _ w _) (gysinClassPart_eq_zero g hc γ hp)).trans
      (Ext.comp_zero ..)
  · intro h
    rw [← structureModuleRetraction_sectionsSupportedInι,
      (isZero_sectionsSupportedIn (structureModule Y) (ht _ h)).eq_of_tgt
        (structureModuleRetraction Y (n + c)) 0]
    simp

omit [QuasiCompact X.hom] [QuasiCompact Y.hom] [IsClosedImmersion g.left] in
/-- The Gysin map sends the dimension `n` to the dimension `n + c`. -/
theorem gysinPart_single
    (γ : Ext (structureModule Y) ((pushforwardDModule g).obj (structureModule X)) c)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) {n : ℕ} {e : ℤ}
    (x : IntExt (structureModuleOfDim X n) M ((n : ℤ) + e)) :
    (fun q => gysinPart γ e q M (Pi.single n x)) =
      Pi.single (n + c) (gysinPart γ e (n + c) M (Pi.single n x)) := funext fun q => by
  by_cases hq : q = n + c
  · subst hq
    rw [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hq, gysinPart]
    split_ifs with h
    · rw [LinearMap.comp_apply, LinearMap.proj_apply,
        Pi.single_eq_of_ne (show q - c ≠ n by omega), map_zero]
    · rfl

omit [QuasiCompact X.hom] [QuasiCompact Y.hom] [IsClosedImmersion g.left] in
/-- The Gysin map of the total pushforwards in one degree, spelled out. -/
theorem totalGysinMap_app_lof
    (γ : Ext (structureModule Y) ((pushforwardDModule g).obj (structureModule X)) c)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (e : ℤ)
    (w : ∀ n : ℕ, IntExt (structureModuleOfDim X n) M ((n : ℤ) + e)) :
    ((totalGysinMap γ).app M).hom (DirectSum.lof k ℤ
        (fun e => ∀ n : ℕ, IntExt (structureModuleOfDim X n) M ((n : ℤ) + e)) e w) =
      DirectSum.lof k ℤ (fun e => ∀ q : ℕ,
        IntExt (structureModuleOfDim Y q) ((pushforwardDModule g).obj M) ((q : ℤ) + e)) e
          (fun q => gysinPart γ e q M w) :=
  DirectSum.lmap_lof (fun e => ((gysinMap γ e).app M).hom) e w

omit [QuasiCompact X.hom] [QuasiCompact Y.hom] [IsClosedImmersion g.left] in
/-- The Gysin map of an element of one degree and one dimension. -/
theorem totalGysinMap_app_ofPart
    (γ : Ext (structureModule Y) ((pushforwardDModule g).obj (structureModule X)) c)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) {n : ℕ} {e : ℤ}
    (x : IntExt (structureModuleOfDim X n) M ((n : ℤ) + e)) :
    ((totalGysinMap γ).app M).hom (ofPart X M n e x) =
      ofPart Y ((pushforwardDModule g).obj M) (n + c) e
        (gysinPart γ e (n + c) M (Pi.single n x)) :=
  ((congrArg _ (ofPart_apply X M n e x)).trans (totalGysinMap_app_lof g γ M e _)).trans
    ((congrArg _ (gysinPart_single g γ M x)).trans (ofPart_apply Y _ (n + c) e _).symm)

omit [QuasiCompact X.hom] in
include hc in
/-- The Gysin map on the classes of an element of one degree and one dimension. -/
theorem classesEquiv_totalGysinMap_ofPart
    (γ : Ext (structureModule Y) ((pushforwardDModule g).obj (structureModule X)) c)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) {n p : ℕ} {e : ℤ}
    (hp : (p : ℤ) = n + e) (x : IntExt (structureModuleOfDim X n) M ((n : ℤ) + e)) :
    classesEquiv Y ((pushforwardDModule g).obj M)
        (((totalGysinMap γ).app M).hom (ofPart X M n e x)) =
      DirectSum.lof k ℕ
        (fun q => Ext (structureModule Y) ((pushforwardDModule g).obj M) q) (c + p)
        (γ.comp (((Ext.mk₀ (structureModuleRetraction X n)).comp (x ⟨p, hp⟩)
          (zero_add p)).mapExactFunctor (pushforwardDModule g)) rfl) := by
  have hq : ((c + p : ℕ) : ℤ) = ((n + c : ℕ) : ℤ) + e := by push_cast; omega
  refine ((congrArg _ (totalGysinMap_app_ofPart g γ M x)).trans
    (classesEquiv_ofPart Y ((pushforwardDModule g).obj M) hq _)).trans (congrArg _ ?_)
  rw [comp_mapExactFunctor_mk₀_comp (pushforwardDModule g) (structureModuleRetraction X n)
    (structureModuleRetraction Y (n + c)) γ (gysinClassPart γ (n + c) n)
    (comp_retraction_eq_gysinClassPart g hc γ n)]
  refine congrArg (fun y => Ext.comp _ y _)
    ((gysinMap_apply_part g γ (Pi.single n x) n ⟨c + p, hq⟩ ⟨p, hp⟩ rfl).trans ?_)
  exact congrArg (fun y => (gysinClassPart γ (n + c) n).comp
    (Ext.mapExactFunctor (pushforwardDModule g) y) rfl)
      (congrFun (Pi.single_eq_same
        (M := fun n : ℕ => IntExt (structureModuleOfDim X n) M ((n : ℤ) + e)) n x) ⟨p, hp⟩)

omit [QuasiCompact X.hom] [QuasiCompact Y.hom] [IsClosedImmersion g.left] in
/-- The class followed by the direct image, on the classes of degree `p`. -/
def gysinClasses
    (γ : Ext (structureModule Y) ((pushforwardDModule g).obj (structureModule X)) c)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (p : ℕ) :
    Ext (structureModule X) M p →ₗ[k]
      Ext (structureModule Y) ((pushforwardDModule g).obj M) (c + p) :=
  γ.precompOfLinear k ((pushforwardDModule g).obj M) (rfl : c + p = c + p) ∘ₗ
    (pushforwardDModule g).mapExtLinearMap k (structureModule X) M p

omit [QuasiCompact X.hom] [QuasiCompact Y.hom] [IsClosedImmersion g.left] in
theorem gysinClasses_apply
    (γ : Ext (structureModule Y) ((pushforwardDModule g).obj (structureModule X)) c)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (p : ℕ)
    (w : Ext (structureModule X) M p) :
    gysinClasses g γ M p w = γ.comp (w.mapExactFunctor (pushforwardDModule g)) rfl :=
  rfl

include hc in
/-- **The Gysin map on the sums of classes** raises the degree by that of the class. -/
theorem classesEquiv_comp_totalGysinMap
    (γ : Ext (structureModule Y) ((pushforwardDModule g).obj (structureModule X)) c)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (z : (totalPointPushforward X).obj M) :
    classesEquiv Y ((pushforwardDModule g).obj M) (((totalGysinMap γ).app M).hom z) =
      shiftSum (B := fun q => Ext (structureModule Y) ((pushforwardDModule g).obj M) q)
        (gysinClasses g γ M) (classesEquiv X M z) := by
  suffices h : (classesEquiv Y ((pushforwardDModule g).obj M)).toLinearMap ∘ₗ
      ((totalGysinMap γ).app M).hom =
        shiftSum (B := fun q => Ext (structureModule Y) ((pushforwardDModule g).obj M) q)
          (gysinClasses g γ M) ∘ₗ (classesEquiv X M).toLinearMap from LinearMap.congr_fun h z
  refine totalPointPushforward_linearMap_ext X fun n e p hp x => ?_
  exact (classesEquiv_totalGysinMap_ofPart g hc γ M hp x).trans
    ((congrArg (shiftSum (B := fun q => Ext (structureModule Y) ((pushforwardDModule g).obj M) q)
      (gysinClasses g γ M)) (classesEquiv_ofPart X M hp x)).trans
        (shiftSum_lof (gysinClasses g γ M) p _)).symm

include hc in
/-- **The Gysin map on classes** is the class followed by the direct image. -/
theorem classesEquiv_totalGysinMap
    (γ : Ext (structureModule Y) ((pushforwardDModule g).obj (structureModule X)) c)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (z : (totalPointPushforward X).obj M) (m : ℕ) :
    classesEquiv Y ((pushforwardDModule g).obj M) (((totalGysinMap γ).app M).hom z) m =
      gradedComp (gradedSingle γ)
        (gradedMap (pushforwardDModule g) fun l => classesEquiv X M z l) m := by
  rw [classesEquiv_comp_totalGysinMap g hc γ M z]
  by_cases hm : m < c
  · exact (shiftSum_apply_of_lt
      (B := fun q => Ext (structureModule Y) ((pushforwardDModule g).obj M) q)
      (gysinClasses g γ M) (classesEquiv X M z) hm).trans
        (gradedSingle_gradedComp_eq_zero γ
          (gradedMap (pushforwardDModule g) fun l => classesEquiv X M z l) hm).symm
  · obtain ⟨l, rfl⟩ : ∃ l, m = c + l := ⟨m - c, by omega⟩
    exact ((shiftSum_apply_add
      (B := fun q => Ext (structureModule Y) ((pushforwardDModule g).obj M) q)
      (gysinClasses g γ M) (classesEquiv X M z) l).trans
        (gysinClasses_apply g γ M l (classesEquiv X M z l))).trans
          (gradedSingle_gradedComp γ
            (gradedMap (pushforwardDModule g) fun l => classesEquiv X M z l) l).symm

include hc in
omit [QuasiCompact X.hom] in
/-- The parts of a fundamental class lie in the codimension. -/
theorem dimensionLocus_le_preimage_of_isFundamentalClass {c' : ℕ}
    {γ : Ext (structureModule Y) ((pushforwardDModule g).obj (structureModule X)) c'}
    (hγ : IsFundamentalClass γ) (n : ℕ) :
    dimensionLocus X n ≤ g.left ⁻¹ᵁ dimensionLocus Y (n + c') := by
  by_cases hn : dimensionLocus X n = ⊥
  · simp [hn]
  · exact degree_eq_of_isFundamentalClass g hc hγ hn ▸ hc n

end Gysin

section Levels

attribute [local instance] smooth_latticeAmbient isProper_latticeAmbient smooth_graphAmbient

/-- An equation between linear maps passes to the same maps into an equal functor. -/
theorem apply_eq_of_heq_linearMap {R : Type*} [Ring R] {C : Type*} [Category C]
    {K K' : C ⥤ ModuleCat R} (hK : K = K') {A : C} {M N : ModuleCat R} {l : M →ₗ[R] K.obj A}
    {l' : M →ₗ[R] K'.obj A} (hl : HEq l l') {m : N →ₗ[R] K.obj A} {m' : N →ₗ[R] K'.obj A}
    (hm : HEq m m') {x : M} {y : N} (h : l' x = m' y) : l x = m y := by
  subst hK
  rw [eq_of_heq hl, eq_of_heq hm]
  exact h

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H)
  (θ : ∀ b, (supportedModules ρ b).ι ⋙ modulePullback (graphLattice ρ 0 b) ≅
    (supportedModules ρ b).ι ⋙ graphLift ρ 0 b)
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : HopfAlgebra.BorelTorus k H X}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n))

variable {ρ} in
/-- The classes from a level are those of their images at the next. -/
theorem cohomologyLevel_transition (A : ρ.SatakeCategory P) {n : ℕ}
    (hn : StableSystem.start A.obj ≤ n)
    (y : (totalPointPushforward (ρ.latticeAmbient n k)).obj (StableSystem.obj A.obj n)) :
    cohomologyLevel γ A (n := n + 1) (hn.trans (Nat.le_add_right n 1))
        (((totalPointPushforward (ρ.latticeAmbient (n + 1) k)).map
            (StableSystem.iso A.obj n hn).hom).hom
          (((ρ.levelTransition γ n).app (StableSystem.obj A.obj n)).hom y)) =
      cohomologyLevel γ A hn y :=
  apply_eq_of_heq_linearMap (cohomology_eq_comp P ρ γ) (cohomologyLevel_heq P ρ γ A _)
    (cohomologyLevel_heq P ρ γ A hn) <| levelPrecomp_transition (R := k)
      (F := fun n => pushforwardDModule (ρ.ambientInclusion n k))
      (fun n => totalPointPushforward (ρ.latticeAmbient n k)) (ρ.levelTransition γ)
      (ρ.IsSatakeSystem P).ι A hn y

include hγ in
/-- The transition of cohomology on classes. -/
theorem classesEquiv_levelTransition (c : ℕ)
    (M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k)))
    (y : (totalPointPushforward (ρ.latticeAmbient c k)).obj M) (m : ℕ) :
    classesEquiv (ρ.latticeAmbient (c + 1) k) ((pushforwardDModule (ρ.ambientInclusion c k)).obj M)
        (((ρ.levelTransition γ c).app M).hom y) m =
      gradedComp (gradedSingle (γ c)) (gradedMap (pushforwardDModule (ρ.ambientInclusion c k))
        fun l => classesEquiv (ρ.latticeAmbient c k) M y l) m :=
  have := ρ.isClosedImmersion_ambientInclusion c k
  (congrArg (fun t : totalPointPushforward (ρ.latticeAmbient c k) ⟶
      pushforwardDModule (ρ.ambientInclusion c k) ⋙
        totalPointPushforward (ρ.latticeAmbient (c + 1) k) => classesEquiv (ρ.latticeAmbient (c + 1) k)
      ((pushforwardDModule (ρ.ambientInclusion c k)).obj M)
        ((NatTrans.app t M).hom y) m) (ρ.levelTransition_eq γ (hγ c))).trans
    (classesEquiv_totalGysinMap (ρ.ambientInclusion c k)
      (dimensionLocus_le_preimage_of_isFundamentalClass (ρ.ambientInclusion c k)
        (ρ.dimensionLocus_le_preimage_ambientInclusion c) (hγ c)) (γ c) M y m)

/-- **The bottom classes one level up**: those of the level moved by the fundamental class and the
transition. -/
theorem bottomClasses_succ {c : ℕ}
    {Z : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 (c + 1)))}
    (κ : Z ⟶ (modulePullback (graphLattice ρ 0 (c + 1))).obj
      (structureModule (ρ.latticeAmbient (c + 1) k)))
    [PreservesFiniteLimits (modulePullback (graphLattice ρ 0 (c + 1)))]
    [PreservesFiniteColimits (modulePullback (graphLattice ρ 0 (c + 1)))]
    (A : ρ.SatakeCategory P) (hA : StableSystem.start A.obj ≤ c)
    (hM : supportedModules ρ (c + 1) (StableSystem.obj A.obj (c + 1)))
    (y : (totalPointPushforward (ρ.latticeAmbient c k)).obj (StableSystem.obj A.obj c)) :
    bottomClasses ρ θ κ γ hγ A (cohomologyLevel γ A hA y) =
      gradedPre κ (gradedPost (gradedMap (modulePullback (graphLattice ρ 0 (c + 1)))
        (gradedPost (gradedComp (gradedSingle (γ c))
          (gradedMap (pushforwardDModule (ρ.ambientInclusion c k))
            fun l => classesEquiv (ρ.latticeAmbient c k) (StableSystem.obj A.obj c) y l))
          (StableSystem.iso A.obj c hA).hom)) ((θ (c + 1)).hom.app ⟨_, hM⟩)) := by
  refine (congrArg (bottomClasses ρ θ κ γ hγ A) (cohomologyLevel_transition γ A hA y).symm).trans
    ((bottomClasses_cohomologyLevel ρ θ κ γ hγ A (hA.trans (Nat.le_add_right c 1)) hM _).trans ?_)
  funext m
  refine congrArg (fun w => (Ext.mk₀ κ).comp ((Ext.mapExactFunctor
    (modulePullback (graphLattice ρ 0 (c + 1))) w).comp
      (Ext.mk₀ ((θ (c + 1)).hom.app ⟨_, hM⟩)) (add_zero m)) (zero_add m)) ?_
  refine (congrArg (DirectSum.component k ℕ _ m)
    (classesEquiv_map (ρ.latticeAmbient (c + 1) k) (StableSystem.iso A.obj c hA).hom _)).trans ?_
  refine (component_lmap _ _ m).trans ?_
  exact congrArg (fun w => Ext.comp w (Ext.mk₀ (StableSystem.iso A.obj c hA).hom) (add_zero m))
    (classesEquiv_levelTransition ρ γ hγ c (StableSystem.obj A.obj c) y m)

end Levels

end LanglandsSatake

end
