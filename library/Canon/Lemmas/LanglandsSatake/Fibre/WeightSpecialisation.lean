/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.FibreClass
import Canon.Lemmas.LanglandsSatake.ExteriorProduct.TensorSupport
import Canon.Lemmas.LanglandsSatake.Fibre.LocalisationExtension
import Canon.Lemmas.LanglandsSatake.Fibre.OpenPartClasses
import Canon.Lemmas.LanglandsSatake.Fibre.SliceFibre
import Canon.Lemmas.LanglandsSatake.Fibre.SupportedCuts
import Canon.Lemmas.LanglandsSatake.Semisimple.GysinWeight

/-!
# Supports of classes of a family specialise

Let `ξ` be a class of a family and `c` a class from its module into one that is determined on an
open `D`, as the class of a function is on the open where the function is invertible. If `ξ ≫ c`
lives outside an open containing `Ω ⊓ D`, what follows it dies on the closed subsets of `Ω`. So the
restriction of `ξ` to a fibre which factors through `c`, read through a bijective Gysin map, dies
on the closed subsets of the fibre that go into those. A class dying on the closures of all
semi-infinite orbits but one of its degree is of that weight.

## Main results

* `LanglandsSatake.comp_comp_restrictToClosed_eq_zero_of_local`: the family.
* `LanglandsSatake.comp_comp_eq_zero_of_gysinClass`: the fibre.
* `LanglandsSatake.isZero_stalkAb_sliceImage`: the supports of the slice.
* `LanglandsSatake.comp_comp_eq_zero_of_sliceClass`: the slice.
* `LanglandsSatake.mem_closureWeights_of_components`: the weight.
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsStatement

namespace LanglandsSatake

attribute [local instance] SheafOfModules.hasExt HasDerivedCategory.standard sectionsAlgebra
  stalkFunctionModule

section Local

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {D : X.left.Opens} (hD : ∀ V, IsAffineOpen V → IsAffineOpen (D ⊓ V))
  {O L K K' : SheafOfModules.{u} (differentialOperatorSheaf X)}
  (hK : isQuasicoherentDModule X K)
  [IsIso ((extendFromOpenUnit D (differentialOperatorSheaf X)).app K)]

omit [CharZero k] [Smooth X.hom] in
include hD hK in
/-- **A class into a module determined on `D`, supported off `Ω` there, dies on closed subsets
of `Ω` after every map.** -/
theorem comp_comp_restrictToClosed_eq_zero_of_local {Ω U : X.left.Opens} (hU : Ω ⊓ D ≤ U)
    {Z : Set X.left} (hZ : IsClosed Z) (hZΩ : Z ⊆ Ω) {m d n : ℕ} (ξ : Ext O L m) (c : Ext L K d)
    (hn : m + d = n) (hξ : FactorsOutside U (ξ.comp c hn).hom) (f : K ⟶ K') :
    (ξ.comp (c.comp (Ext.mk₀ f) (add_zero d)) hn).comp (Ext.mk₀ (restrictToClosed K' hZ))
      (add_zero n) = 0 := by
  have h := comp_restrictToClosed_eq_zero_of_inf (D := D) hU hZ hZΩ (ξ.comp c hn)
    (fun C hC g => eq_zero_of_supportOutside_of_isIso_unit
      (structureToDifferentialOperatorSheaf X) _ hD hK hC _ g) hξ
  rw [← Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_second_deg_zero,
    Ext.mk₀_comp_mk₀, restrictToClosed_naturality, ← Ext.mk₀_comp_mk₀,
    ← Ext.comp_assoc_of_second_deg_zero, h, Ext.zero_comp]

end Local

section Fibre

variable {T T₀ : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}
  {R₀ : Sheaf (Opens.grothendieckTopology T₀) RingCat.{u}}
  (j : SheafOfModules.{u} R₀ ⥤ SheafOfModules.{u} R) [j.Additive] [PreservesFiniteLimits j]
  [PreservesFiniteColimits j] {Z : Set T} (hZ : IsClosed Z) {Z₀ : Set T₀} (hZ₀ : IsClosed Z₀)

/-- **Classes of a fibre whose Gysin maps die on `Z` die on the closed subsets going into `Z`**:
their restrictions pair to zero with the classes into every object at which the Gysin map is
injective. -/
theorem comp_comp_eq_zero_of_gysinClass
    {O : SheafOfModules.{u} R} {O₀ M N : SheafOfModules.{u} R₀} {c m i l n r : ℕ}
    (hj : ∀ y, y ∉ Z → IsZero ((SheafOfModules.stalkAb R y).obj
      (j.obj ((extendByZero hZ₀.isLocallyClosed).obj M))))
    (γ : Ext O (j.obj O₀) c) (h : c + m = n) (hl : m + i = l) (hr : c + l = r)
    (hγ : Function.Injective (gysinClass j γ (N := N) hr)) (z : Ext O₀ M m)
    (hz : (gysinClass j γ h z).comp (Ext.mk₀ (restrictToClosed (j.obj M) hZ)) (add_zero n) = 0)
    (ψ : Ext ((extendByZero hZ₀.isLocallyClosed).obj M) N i) :
    z.comp ((Ext.mk₀ (restrictToClosed M hZ₀)).comp ψ (zero_add i)) hl = 0 := by
  let E := extendByZero (R := R) hZ.isLocallyClosed
  let E₀ := (extendByZero hZ₀.isLocallyClosed).obj M
  have := isIso_restrictToClosed (M := j.obj E₀) hZ hj
  have hθ : j.map (restrictToClosed M hZ₀) = restrictToClosed (j.obj M) hZ ≫
      E.map (j.map (restrictToClosed M hZ₀)) ≫ inv (restrictToClosed (j.obj E₀) hZ) := by
    rw [← Category.assoc, ← restrictToClosed_naturality, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  refine hγ ?_
  rw [← gysinClass_postcomp j γ h z _ hl (show n + i = r by omega), Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, ← Ext.comp_assoc _ _ _ (add_zero n) (zero_add i) (by omega), hθ,
    ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_second_deg_zero, hz, Ext.zero_comp, Ext.zero_comp]
  simp [gysinClass]

end Fibre

section Slice

variable {k : Type u} [Field k] [CharZero k] {X Z : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [Smooth Z.hom] (p : Z ⟶ X) (s : Γ(Z.left, ⊤))

/-- The slice of a module has no stalks over the points where the module has none. -/
theorem isZero_stalkAb_sliceImage {N : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {y : Z.left} (hN : IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf X) (p.left y)).obj N)) :
    IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf Z) y).obj
      ((sliceImage p s).obj N)) := by
  have : Subsingleton (StalkModule Z ((modulePullback p).obj N) y) :=
    subsingleton_stalk_transferPullback p N (AddCommGrpCat.subsingleton_of_isZero hN)
  have : Subsingleton (TensorProduct (Z.left.presheaf.stalk y)
      (StalkModule Z ((modulePullback p).obj N) y)
      (StalkModule Z (localQuotient s) y)) :=
    subsingleton_of_forall_eq 0 fun w => by
      induction w using TensorProduct.induction_on with
      | zero => rfl
      | add a b ha hb => rw [ha, hb, add_zero]
      | tmul a b => rw [Subsingleton.elim a 0, TensorProduct.zero_tmul]
  have : Subsingleton ↑((SheafOfModules.stalkAb (differentialOperatorSheaf Z) y).obj
      ((sliceImage p s).obj N)) :=
    (tensorStalkEquiv ((modulePullback p).obj N) (localQuotient s) y
      ).toEquiv.symm.subsingleton
  exact AddCommGrpCat.isZero_of_subsingleton _

/-- **A class restricted to a slice dies on `Z₀` when the class of the family is supported, on an
open determining the target of the fibre class, off what lies over `Z₀`**: it pairs to zero with
the classes into every object at which the Gysin map is injective. -/
theorem comp_comp_eq_zero_of_sliceClass [(sliceImage p s).Additive]
    [PreservesFiniteLimits (sliceImage p s)] [PreservesFiniteColimits (sliceImage p s)]
    {D : Z.left.Opens} (hD : ∀ V, IsAffineOpen V → IsAffineOpen (D ⊓ V))
    {O L K : SheafOfModules.{u} (differentialOperatorSheaf Z)} (hK : isQuasicoherentDModule Z K)
    [IsIso ((extendFromOpenUnit D (differentialOperatorSheaf Z)).app K)] (c : Ext L K 1)
    {O₀ A N : SheafOfModules.{u} (differentialOperatorSheaf X)} (ε : K ⟶ (sliceImage p s).obj A)
    (γ : Ext O ((sliceImage p s).obj O₀) 1) {Ω U : Z.left.Opens} (hU : Ω ⊓ D ≤ U)
    {Z₀ : Set X.left} (hZ₀ : IsClosed Z₀) (hΩ : p.left ⁻¹' Z₀ ⊆ Ω) {m i r : ℕ} (hi : m + i = r)
    (hγ : Function.Injective (gysinClass (sliceImage p s) γ (N := N) (rfl : 1 + r = 1 + r)))
    (z : Ext O₀ A m) (ξ : Ext O L m) (hξ : FactorsOutside U (ξ.comp c rfl).hom)
    (hz : gysinClass (sliceImage p s) γ (add_comm 1 m) z =
      ξ.comp (c.comp (Ext.mk₀ ε) (add_zero 1)) rfl)
    (ψ : Ext ((extendByZero hZ₀.isLocallyClosed).obj A) N i) :
    z.comp ((Ext.mk₀ (restrictToClosed A hZ₀)).comp ψ (zero_add i)) hi = 0 :=
  have hZ : IsClosed (p.left ⁻¹' Z₀) := hZ₀.preimage p.left.continuous
  comp_comp_eq_zero_of_gysinClass (sliceImage p s) hZ hZ₀
    (fun _ hy => isZero_stalkAb_sliceImage p s
      (isZero_stalkAb_extendByZero hZ₀.isLocallyClosed A hy)) γ (add_comm 1 m) hi rfl hγ z
    (by
      rw [hz]
      exact comp_comp_restrictToClosed_eq_zero_of_local hD hK hU hZ hΩ ξ c rfl hξ ε) ψ

end Slice

section Weight

attribute [local instance] MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X)

/-- **A class whose components die on the other closures of its degree has weight `l`** where
`F_l` maps onto the cohomology of the closure of its orbit. -/
theorem mem_closureWeights_of_comp_restrictToClosed {N : ℕ} {l : X →+ ℤ}
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (w : (pointPushforward (ρ.latticeAmbient N k) (l P.twoRho)).obj A)
    (hw : ∀ p, p ≠ l → p P.twoRho = l P.twoRho → ∀ (n : ℕ)
      (m : {m : ℕ // (m : ℤ) = (n : ℤ) + l P.twoRho}) (i : ℕ) (hmi : m.1 + i = 2 * n)
      (ψ : Ext ((extendByZero (ρ.isClosed_semiInfiniteClosure P N p).isLocallyClosed).obj A)
        (structureModuleOfDim (ρ.latticeAmbient N k) n) i),
        (w n m).comp ((Ext.mk₀ (restrictToClosed A (ρ.isClosed_semiInfiniteClosure P N p))).comp ψ
          (zero_add i)) hmi = 0)
    (hs : Function.Surjective ((ρ.weightFunctorToClosure P N l).app A).hom) :
    w ∈ ρ.closureWeights P N l A := by
  rw [ρ.closureWeights_eq_of_surjective P N l A hs]
  simp only [Submodule.mem_iInf, LinearMap.mem_ker]
  refine fun p hne he => funext fun n => Subtype.ext ?_
  exact ofExt_eq_zero_of_forall _ (w n) fun m i hmi ψ => hw p hne he n m i hmi ψ

/-- **A class whose components come from classes that die on the other closures of its degree has
weight `l`** where `F_l` maps onto the cohomology of the closure of its orbit. -/
theorem mem_closureWeights_of_components {N : ℕ} {l : X →+ ℤ}
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (w : (pointPushforward (ρ.latticeAmbient N k) (l P.twoRho)).obj A)
    (hw : ∀ (n : ℕ) (m : {m : ℕ // (m : ℤ) = (n : ℤ) + l P.twoRho}),
      ∃ z : Ext (structureModule (ρ.latticeAmbient N k)) A m.1,
        w n m = (Ext.mk₀ (sectionsSupportedInι (structureModule (ρ.latticeAmbient N k))
          (dimensionLocus (ρ.latticeAmbient N k) n))).comp z (zero_add m.1) ∧
        ∀ q, q ≠ l → q P.twoRho = l P.twoRho → ∀ (i : ℕ) (hmi : m.1 + i = 2 * n)
          (ψ : Ext ((extendByZero (ρ.isClosed_semiInfiniteClosure P N q).isLocallyClosed).obj A)
            (structureModuleOfDim (ρ.latticeAmbient N k) n) i),
          z.comp ((Ext.mk₀ (restrictToClosed A (ρ.isClosed_semiInfiniteClosure P N q))).comp ψ
            (zero_add i)) hmi = 0)
    (hs : Function.Surjective ((ρ.weightFunctorToClosure P N l).app A).hom) :
    w ∈ ρ.closureWeights P N l A := by
  refine mem_closureWeights_of_comp_restrictToClosed ρ P w (fun q hq hd n m i hmi ψ => ?_) hs
  obtain ⟨z, hzw, hz⟩ := hw n m
  exact (congrArg (fun x => Ext.comp x _ hmi) hzw).trans
    ((Ext.comp_assoc _ z _ (zero_add m.1) hmi (by omega)).trans
      ((congrArg (fun y => (Ext.mk₀ _).comp y (zero_add _)) (hz q hq hd i hmi ψ)).trans
        (Ext.comp_zero _ _ _ _ _)))

end Weight

end LanglandsSatake

end
