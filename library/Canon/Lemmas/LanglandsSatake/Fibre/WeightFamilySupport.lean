/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.FlagOpen
import Canon.Lemmas.LanglandsSatake.Fibre.ProductSupport
import Canon.Lemmas.LanglandsSatake.Fibre.WeightDescent
import Canon.Lemmas.LanglandsSatake.Fibre.WeightFlag

/-!
# Weights along a family of direct sums

Off the central fibre a family on the lattices of level `b` is the image by the sum of the
products of the levels `a` and `c` with the parameters. Products of classes of weights `l` and `m`
vanish off the products of their flag closures, which the sum carries into that of `l + m`; so a
class of the family that is there the image of such a product restricts to each fibre whose class
factors through a module determined there, as the central fibre and the fibres in that part do, as
a class of weight `l + m`.

## Main results

* `LanglandsSatake.weightProduct_mem_classesOutside`
* `LanglandsSatake.factorsOutside_comp_of_sumFamily`
* `LanglandsSatake.comp_comp_eq_zero_of_sumFamily`
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands HopfAlgebra LanglandsStatement

namespace LanglandsSatake

attribute [local instance] SheafOfModules.hasExt HasDerivedCategory.standard
  MatrixRealisation.smooth_latticeAmbient MatrixRealisation.isProper_latticeAmbient

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : IsReductive k H) {ρ : MatrixRealisation k H}
  {P : BorelTorus k H X} (F : ∀ i, FDComod.WeightFrame P.torus (ρ.coeff i)) {a b c : ℕ}
  [Smooth (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k).hom]

/-- The open of the pairs where a coordinate avoids its flag closure. -/
def pairFlagOpen (l m : X →+ ℤ) : (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k).left.Opens :=
  (prod.fst : ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k ⟶ _).left ⁻¹ᵁ flagOpen hG F a l ⊔
    (prod.snd : ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k ⟶ _).left ⁻¹ᵁ flagOpen hG F c m

/-- **Products of classes of weights `l` and `m` vanish off the flag closures.** -/
theorem weightProduct_mem_classesOutside
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k))}
    {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k))}
    (hA : ρ.IsSatakeModule P a A) (hB : ρ.IsSatakeModule P c B) {l m : X →+ ℤ}
    {x : (pointPushforward (ρ.latticeAmbient a k) (l P.twoRho)).obj A}
    (hx : x ∈ ρ.closureWeights P a l A)
    {y : (pointPushforward (ρ.latticeAmbient c k) (m P.twoRho)).obj B}
    (hy : y ∈ ρ.closureWeights P c m B) {n₁ n₂ : ℕ}
    (i : {i : ℕ // (i : ℤ) = (n₁ : ℤ) + l P.twoRho})
    (i' : {i : ℕ // (i : ℤ) = (n₂ : ℤ) + m P.twoRho}) {d : ℕ} (hd : i.1 + i'.1 = d)
    (ι₁ : structureModule (ρ.latticeAmbient a k) ⟶ structureModuleOfDim (ρ.latticeAmbient a k) n₁)
    (ι₂ : structureModule (ρ.latticeAmbient c k) ⟶ structureModuleOfDim (ρ.latticeAmbient c k) n₂)
    {O : SheafOfModules.{u}
      (differentialOperatorSheaf (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k))}
    (ι : O ⟶ ((externalProduct _ _).obj (structureModule (ρ.latticeAmbient a k))).obj
      (structureModule (ρ.latticeAmbient c k))) :
    (Ext.mk₀ ι).comp (ExtExternal.pairing (k := k)
        (externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient c k)) hd
        ((Ext.mk₀ ι₁).comp (x n₁ i) (zero_add i.1)) ((Ext.mk₀ ι₂).comp (y n₂ i') (zero_add i'.1)))
        (zero_add d) ∈
      classesOutside (pairFlagOpen hG F l m) O
        (((externalProduct _ _).obj A).obj B) d := by
  have key : ∀ {Y : Over (Spec (CommRingCat.of k))}
      {U : Y.left.Opens} {O' O M : SheafOfModules.{u} (differentialOperatorSheaf Y)} {j : ℕ}
      (f : O' ⟶ O) {z : Ext O M j}, z ∈ classesOutside U O M j →
        (Ext.mk₀ f).comp z (zero_add j) ∈ classesOutside U O' M j := fun f z hz => by
    rename_i Y U O' O M j
    have hz' : FactorsOutside (R := differentialOperatorSheaf Y) U z.hom := hz
    refine show FactorsOutside (R := differentialOperatorSheaf Y) U
      ((Ext.mk₀ f).comp z (zero_add j)).hom from ?_
    rw [Ext.comp_hom, ShiftedHom.comp, ← Category.assoc]
    exact ((hz'.shift _).precomp _).comp _
  exact key ι (pairing_mem_classesOutside le_rfl hd
    (key ι₁ (mem_classesOutside_flagClosure hG F hA hx n₁ i))
    (key ι₂ (mem_classesOutside_flagClosure hG F hB hy n₂ i')))

section Family

variable {R : Type u} [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
  [Smooth ((ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k) ⨯ baseOver k R).hom]
  (C : ∀ j, Matrix (ρ.Slots j a ⊕ ρ.Slots j c) (ρ.Slots j b) R)
  (hC : ∀ j, ∃ D : Matrix (ρ.Slots j b) (ρ.Slots j a ⊕ ρ.Slots j c) R, C j * D = 1)
  (hab : a + c = b) (hrow : ∀ j, IsRowwise (C j)) {l m : X →+ ℤ}
  {T V : Over (Spec (CommRingCat.of k))} [Smooth T.hom] [Smooth V.hom]
  (p : T ⟶ ρ.latticeAmbient b k) {D : T.left.Opens}
  (hD : ∀ W, IsAffineOpen W → IsAffineOpen (D ⊓ W))
  (j : V ⟶ T) [IsOpenImmersion j.left] (hj : j.left.opensRange = D)
  (σ : (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k) ⨯ baseOver k R ⟶ V)
  [IsClosedImmersion σ.left] (hσ : σ ≫ j ≫ p = familySumAmbient ρ C hC ≫ prod.fst)
  [PreservesFiniteLimits (pushforwardDModule σ)] [PreservesFiniteColimits (pushforwardDModule σ)]
  [PreservesFiniteLimits (modulePullback
    (prod.fst : _ ⨯ baseOver k R ⟶ ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k))]
  [PreservesFiniteColimits (modulePullback
    (prod.fst : _ ⨯ baseOver k R ⟶ ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k))]
  {O L K : SheafOfModules.{u} (differentialOperatorSheaf T)} (hK : isQuasicoherentDModule T K)
  [IsIso ((extendFromOpenUnit D (differentialOperatorSheaf T)).app K)]
  {O₁ M : SheafOfModules.{u}
    (differentialOperatorSheaf (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k))}
  (φ : (restrictDModules j).obj L ≅ (modulePullback prod.fst ⋙ pushforwardDModule σ).obj M)
  {d r n : ℕ} (γ : Ext ((restrictDModules j).obj O)
    ((modulePullback prod.fst ⋙ pushforwardDModule σ).obj O₁) d) (h : d + r = n)
  {z₁ : Ext O₁ M r} (hz₁ : z₁ ∈ classesOutside (pairFlagOpen hG F l m) O₁ M r) (ξ : Ext O L n)
  (hξ : (ξ.mapExactFunctor (restrictDModules j)).comp (Ext.mk₀ φ.hom) (add_zero n) =
    gysinClass (modulePullback prod.fst ⋙ pushforwardDModule σ) γ h z₁)

set_option maxHeartbeats 400000 in
-- the modules of the family and of its open part are compared
include hD hj hσ hK hab hrow hz₁ hξ in
/-- **A class which on `D` is a sum of classes vanishing off the flag closures of `l` and `m` has,
followed by a class into a module determined on `D`, support off the flag closure of `l + m`.** -/
theorem factorsOutside_comp_of_sumFamily {e q : ℕ} (c' : Ext L K e) (hq : n + e = q) :
    FactorsOutside (p.left ⁻¹ᵁ flagOpen hG F b (l + m) ⊓ D) (ξ.comp c' hq).hom := by
  let G := modulePullback (prod.fst : _ ⨯ baseOver k R ⟶
    ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k) ⋙ pushforwardDModule σ
  refine factorsOutside_comp_of_gysinClass_local j hD hj hK G
    (U' := (j ≫ p).left ⁻¹ᵁ flagOpen hG F b (l + m)) (fun N hN y hy => ?_) inf_le_right
    (fun y hy => hy.1) γ h hz₁ φ ξ hξ c' hq
  refine Semipurity.isZero_stalkAb_of_isZeroOn ((isZeroOn_pushforwardDModule_iff σ _).2
    (isZeroOn_of_isZero_stalkAb fun v hv => ?_)) hy
  have hv' : v ∈ (familySumAmbient ρ C hC ≫ prod.fst).left ⁻¹ᵁ flagOpen hG F b (l + m) := hσ ▸ hv
  exact @AddCommGrpCat.isZero_of_subsingleton _ (subsingleton_stalk_transferPullback _ N
    (AddCommGrpCat.subsingleton_of_isZero
      (hN _ (preimage_flagClosure_compl_le hG F C hC hab hrow l m hv'))))

variable (s : Γ(T.left, ⊤)) [(sliceImage p s).Additive] [PreservesFiniteLimits (sliceImage p s)]
  [PreservesFiniteColimits (sliceImage p s)] (c' : Ext L K 1)
  {O₀ A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
  (ε : K ⟶ (sliceImage p s).obj A) (γ₀ : Ext O ((sliceImage p s).obj O₀) 1) (z : Ext O₀ A n)
  (hz : gysinClass (sliceImage p s) γ₀ (add_comm 1 n) z =
    ξ.comp (c'.comp (Ext.mk₀ ε) (add_zero 1)) rfl)

include hD hj hσ hK hab hrow hz₁ hξ hz in
/-- **Such a class restricts to a slice whose class factors through a module determined on `D` as
a class killed on the closures of the other semi-infinite orbits of the degree of `l + m`.** -/
theorem comp_comp_eq_zero_of_sumFamily {N : SheafOfModules.{u}
      (differentialOperatorSheaf (ρ.latticeAmbient b k))} {i t : ℕ} (hi : n + i = t)
    (hγ₀ : Function.Injective (gysinClass (sliceImage p s) γ₀ (N := N) (rfl : 1 + t = 1 + t)))
    {q : X →+ ℤ} (hq : q ≠ l + m) (hqd : q P.twoRho = (l + m) P.twoRho)
    (ψ : Ext ((extendByZero (ρ.isClosed_semiInfiniteClosure P b q).isLocallyClosed).obj A) N i) :
    z.comp ((Ext.mk₀ (restrictToClosed A (ρ.isClosed_semiInfiniteClosure P b q))).comp ψ
      (zero_add i)) hi = 0 :=
  comp_comp_eq_zero_of_sliceClass p s hD hK c' ε γ₀
    (Ω := p.left ⁻¹ᵁ flagOpen hG F b (l + m)) le_rfl (ρ.isClosed_semiInfiniteClosure P b q)
    (fun _ hx hx' => Set.disjoint_left.1
      (disjoint_flagClosure_semiInfiniteClosure F hG hq hqd.le) hx' hx) hi hγ₀ z ξ
    (factorsOutside_comp_of_sumFamily hG F C hC hab hrow p hD j hj σ hσ hK φ γ h hz₁ ξ hξ c' rfl)
    hz ψ

end Family

end LanglandsSatake

end
