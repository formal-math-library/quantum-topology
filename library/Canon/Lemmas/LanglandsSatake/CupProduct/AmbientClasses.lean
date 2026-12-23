/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.LanglandsStatement.Satake.Cohomology
import Canon.Lemmas.LanglandsSatake.CupProduct.ProjectionFormula
import Canon.Lemmas.LanglandsSatake.Fibre.AmbientFundamentalClass
import Canon.Lemmas.LanglandsSatake.Fibre.CupGysin

/-!
# Classes on the ind-variety of lattices act on cohomology

A class of even degree on the ind-variety of lattices is a class on the ambient of every level, each
the inverse image of the next. By the projection formula its cup products pass the transition maps
between the cohomologies of the levels, so it acts on their colimit.

## Main results

* `LanglandsStatement.MatrixRealisation.commutesWithCup_of_even`
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry Abelian DerivedGeometry ClassicalLanglands
  LanglandsSatake

namespace LanglandsStatement.MatrixRealisation

attribute [local instance] smooth_latticeAmbient SheafOfModules.hasExt

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H)
  [∀ Z : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Z))]

section

variable (N : ℕ) [PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion N k))]
  [PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion N k))]

/-- The parts of a class from level `N + 1` to level `N` commute with those of a class of even
degree on level `N + 1` and its inverse image. -/
theorem classOfDim_comp_gysinClassPart_of_even {a : ℕ} (ha : Even a)
    {c : Ext (structureModule (ρ.latticeAmbient (N + 1) k))
      (structureModule (ρ.latticeAmbient (N + 1) k)) a}
    {c' : Ext (structureModule (ρ.latticeAmbient N k)) (structureModule (ρ.latticeAmbient N k)) a}
    (hc : ShiftedHom.map c.hom (derivedInverseImage (ρ.ambientInclusion N k)) ≫
        (derivedInverseImageStructureModuleIso (ρ.ambientInclusion N k)).hom⟦(a : ℤ)⟧' =
      (derivedInverseImageStructureModuleIso (ρ.ambientInclusion N k)).hom ≫ c'.hom) {d : ℕ}
    (γ : Ext (structureModule (ρ.latticeAmbient (N + 1) k))
      ((pushforwardDModule (ρ.ambientInclusion N k)).obj
        (structureModule (ρ.latticeAmbient N k))) d)
    (p : ℕ) (hp : d ≤ p) :
    (classOfDim (ρ.latticeAmbient (N + 1) k) c p).comp (gysinClassPart γ p (p - d))
        (rfl : a + d = a + d) =
      (gysinClassPart γ p (p - d)).comp
        ((classOfDim (ρ.latticeAmbient N k) c' (p - d)).mapExactFunctor
          (pushforwardDModule (ρ.ambientInclusion N k))) (add_comm d a) := by
  have := ρ.isClosedImmersion_ambientInclusion N k
  by_cases hd : d = ∑ i, ρ.size i * (Fintype.card (ρ.Slots i N) + ρ.size i)
  · subst hd
    have hcomm {Z : Over (Spec (CommRingCat.of k))} [Smooth Z.hom]
        (b : Ext (structureModule Z) (structureModule Z) a)
        (f : structureModule Z ⟶ structureModule Z) :
        b.comp (Ext.mk₀ f) (add_zero a) = (Ext.mk₀ f).comp b (zero_add a) := by
      rw [structureModule_comp_comm b (Ext.mk₀ f) (add_zero a)]
      simp
    refine classOfDim_comp_gysinClassPart _ γ _ _ (hcomm _) (hcomm _) ?_ p _
    rw [comp_eq_comp_mapExactFunctor_pushforward (ρ.ambientInclusion N k)
      (d := ∑ i, ρ.size i * (Fintype.card (ρ.Slots i N) + ρ.size i)) (fun q hq => ?_) hc γ rfl,
      (ha.mul_right _).neg_one_pow, one_smul]
    by_contra h
    exact hq ((inf_comm _ _).trans (preimage_inf_dimensionLocus_eq_bot _
      (ρ.dimensionLocus_le_preimage_ambientInclusion N) fun h' => h (by rw [h']; push_cast; rfl)))
  let : ∀ Z : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Z)) :=
    fun Z => HasDerivedCategory.standard _
  have h0 := subsingleton_ext_pushforward_of_isZeroOn (p := p)
    (ρ.ambientInclusion N k) (M := structureModuleOfDim (ρ.latticeAmbient N k) (p - d))
    (isZeroOn_structureModuleOfDim
      (preimage_inf_dimensionLocus_eq_bot _
        (ρ.dimensionLocus_le_preimage_ambientInclusion N) (by omega))) d
  rw [h0.elim (gysinClassPart γ p (p - d)) 0, Ext.comp_zero, Ext.zero_comp]

end

variable {d : ℕ → ℕ}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))]

/-- **A class of even degree on the ind-variety satisfies the projection formula** for every family
of classes of the inclusions of the levels. -/
theorem commutesWithCup_of_even {a : ℕ} (ha : Even a)
    {c : ∀ n, Ext (structureModule (ρ.latticeAmbient n k))
      (structureModule (ρ.latticeAmbient n k)) a}
    (hc : ∀ n, ShiftedHom.map (c (n + 1)).hom (derivedInverseImage (ρ.ambientInclusion n k)) ≫
        (derivedInverseImageStructureModuleIso (ρ.ambientInclusion n k)).hom⟦(a : ℤ)⟧' =
      (derivedInverseImageStructureModuleIso (ρ.ambientInclusion n k)).hom ≫ (c n).hom)
    (γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
      ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
      (d n)) :
    ρ.CommutesWithCup γ c := fun n => by
  obtain ⟨c', δ, -, hδ⟩ := ρ.exists_levelTransition_eq γ n
  rw [hδ]
  exact pointPushforwardCup_comp_totalGysinMap (ρ.ambientInclusion n k) δ _ _
    (ρ.classOfDim_comp_gysinClassPart_of_even n ha (hc n) δ)

end LanglandsStatement.MatrixRealisation

end
