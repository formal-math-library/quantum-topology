import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Weights.DirectSupports
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Weights.OpenBases
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
import Mathlib.CategoryTheory.ObjectProperty.Retract

/-!
# Supports in bundles of lines

Let `Q` be a quotient stack over `T` and over `T'`, where the powers of a Chern class are a basis of
extensions, as for the lines in a vector bundle. If `T` and `T'` are smooth over `S`, then the
constant sheaves on both have direct images of their sections with support in closed substacks. Let
the powers of small degree be a basis on the open part of `Q` that is missing in the support over
`T'`. Then the direct images for `T'` are made of those for `T`, by finite sums and direct summands.

## Main definitions

* `FurtherNotions.WebsterWilliamson.directSupport F ℓ hf Z`: the direct image of the sections with
  support.
* `FurtherNotions.WebsterWilliamson.localSupport F ℓ U V`: the sections with support in the complement
  of `U`, on the open part `V`.

## Main results

* `FurtherNotions.WebsterWilliamson.prop_localSupport`: a property of the complexes for `T` holds for
  those for `T'`.
-/

open CategoryTheory DerivedCategory Functor Limits Abelian WebsterWilliamson QuotientStack
open StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

universe w

noncomputable section

namespace FurtherNotions.WebsterWilliamson

/-- The members of a basis of maps from images are direct summands of the image under the right
adjoint. -/
def IsImageBasis.retract {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    {L : C ⥤ D} [L.Additive] {R : D ⥤ C} (adj : L ⊣ R) {ι : Type*} [Fintype ι] {M : ι → C} {N : D}
    {ξ : ∀ i, L.obj (M i) ⟶ N} (h : IsImageBasis L ξ) (i : ι) : Retract (M i) (R.obj N) where
  i := adj.homEquiv _ _ (ξ i)
  r := h.coefficient (adj.counit.app N) i
  retract := by
    classical
    have h₁ : L.map (adj.homEquiv _ _ (ξ i)) ≫ adj.counit.app N = ξ i :=
      (adj.homEquiv_counit ..).symm.trans (Equiv.symm_apply_apply _ _)
    rw [← h.coefficient_comp, h₁,
      h.coefficient_eq (y := fun j ↦ if h : i = j then eqToHom (h ▸ rfl) else 0)]
    · simp
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [hj.symm]
      · simp

open Charts

variable {k : Type} [Field k] [Fintype k] {Q T T' S : QuotientStack k} {F : Type} [Field F]
  [Algebra k F] [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime]

variable (F ℓ) in
/-- The direct image of the sections with support in the complement of an open substack. -/
def directSupport {f : Map T S} (hf : f.IsSmooth) (Z : OpenPart T) :
    Plus (Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])) ⥤
      Plus (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) :=
  closedPart F ℤ_[ℓ] Z true ⋙ (inverseImage hf ℤ_[ℓ]).rightAdjoint.rightDerivedFunctorPlus

section

variable {f : Map T S} (hf : f.IsSmooth) {f' : Map T' S} (hf' : f'.IsSmooth) {φ : Map Q T}
  (hφ : φ.IsSmooth) {φ' : Map Q T'} (hφ' : φ'.IsSmooth) (h : f'.comp φ' = f.comp φ)
  {Z : OpenPart T} {Z' : OpenPart T'} {D : OpenPart Q}
  (hZ : (openPreimage φ Z).1 ≤ (openPreimage φ' Z').1) (hD : D.1 ≤ (openPreimage φ' Z').1)
  (hZD : ∀ (L : Type) [Field L] [Algebra k L] (x : Q.Points L),
    x ∈ (openPreimage φ' Z').1 L → x ∈ (openPreimage φ Z).1 L ∨ x ∈ D.1 L)

include h hZ hD hZD in
/-- The direct images over `T'` and over `T`, if the supports in `Q` agree. -/
theorem nonempty_directSupport_iso (K : Plus (Sheaf (etaleTopology Q F) (ModuleCat.{0} ℤ_[ℓ]))) :
    Nonempty ((directSupport F ℓ hf' Z').obj
        ((inverseImage hφ' ℤ_[ℓ]).rightAdjoint.rightDerivedFunctorPlus.obj K) ≅
      (directSupport F ℓ hf Z).obj ((directSupport F ℓ hφ D).obj K)) := by
  obtain ⟨e₁⟩ := nonempty_derivedChartImage_closedPart_iso F @hφ' ℤ_[ℓ] Z'
  obtain ⟨e₂⟩ := nonempty_derivedChartImage_closedPart_iso F @hφ ℤ_[ℓ] Z
  obtain ⟨i₁⟩ := nonempty_directImage_comp_iso (F := F) (ℓ := ℓ) @hf' @hφ' (hf'.comp hφ') rfl
  obtain ⟨i₂⟩ := nonempty_directImage_comp_iso (F := F) (ℓ := ℓ) @hf @hφ (hf'.comp hφ') h.symm
  obtain ⟨j⟩ := nonempty_closedPart_inter_iso hZ hD hZD K
  let G := (inverseImage (F := F) hf ℤ_[ℓ]).rightAdjoint.rightDerivedFunctorPlus
  let G' := (inverseImage (F := F) hf' ℤ_[ℓ]).rightAdjoint.rightDerivedFunctorPlus
  exact ⟨G'.mapIso (e₁.app K) ≪≫ i₁.app _ ≪≫ Functor.mapIso _ j.symm ≪≫ i₂.symm.app _ ≪≫
    G.mapIso (e₂.symm.app _)⟩

end

attribute [local instance] Abelian.hasFiniteBiproducts

variable (F ℓ) in
/-- The sections with support in the complement of `U`, on the open part `V`. -/
def localSupport (U V : OpenPart S) : Plus (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) ⥤
    Plus (WeilSheaf (Weil.openSubstack V) F ℤ_[ℓ]) :=
  closedPart F ℤ_[ℓ] U true ⋙ (openRestriction F ℤ_[ℓ] V).mapDerivedPlus

variable [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) {f : Map T S} (hf : f.IsSmooth) {φ : Map Q T} (hφ : φ.IsSmooth)
  {χ : Character Q} {D : OpenPart Q} (hπ : (φ.comp D.inclusion).IsSmooth) {Z : OpenPart T}
  {U V : OpenPart S} {d r : ℕ} (hr : r ≤ d) (b : ℤ)
  (hd : ∀ (X : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])) (m : ℕ),
    IsExtBasis (inverseImage hφ ℤ_[ℓ]) (fun i : Fin d ↦ c.inverseImagePow χ hφ b i) X m)
  (h : ∀ X : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]), IsZero ((restriction F _ U).obj X) →
    IsZero ((cokernel (extensionByZeroAdjunction F _ V).counit).obj X) → ∀ m : ℕ,
      IsExtBasis (inverseImage hπ ℤ_[ℓ])
        (fun i : Fin r ↦ c.inverseImagePow (χ.pullback D.inclusion) hπ b i)
          ((cokernel (extensionByZeroAdjunction F _ Z).counit).obj
            ((inverseImage hf ℤ_[ℓ]).obj X)) m)

include hr hd h

/-- The sections on `Q` with support in the complement of `D` are a sum of constant sheaves on `T`,
for the supports where powers of small degree are a basis on `D`. -/
theorem nonempty_localSupport_iso :
    Nonempty ((localSupport F ℓ U V).obj ((directSupport F ℓ hf Z).obj
        ((directSupport F ℓ hφ D).obj (constantTwist F ℓ Q b))) ≅
      (localSupport F ℓ U V).obj ((directSupport F ℓ hf Z).obj
        (⨁ fun a : {a : Fin d // ¬ (a : ℕ) < r} ↦ constantTwist F ℓ T (b - (a : ℕ))))) := by
  have ht (i : Fin d) : b - (i : ℕ) + (i : ℕ) = b := sub_add_cancel b _
  obtain ⟨g, hg⟩ := exists_bijective_directImage (U := D) @hφ
    (isImageBasis_chernPow c ht @hφ χ hd) (fun a ↦ (a : ℕ) < r) (π := biproduct.π _)
      fun X ↦ ⟨fun g g' h ↦ biproduct.hom_ext _ _ (congrFun h),
        fun y ↦ ⟨biproduct.lift y, funext fun a ↦ biproduct.lift_π ..⟩⟩
  exact ⟨@asIso _ _ _ _ _ (isIso_closedPart_directImage_map @hf fun X hU hV ↦
    hg _ (bijective_map_inclusion c @hφ D χ @hπ hr ht (h X hU hV)))⟩

variable {f' : Map T' S} (hf' : f'.IsSmooth) {φ' : Map Q T'} (hφ' : φ'.IsSmooth) {χ' : Character Q}
  {d' : ℕ} (hd' : ∀ (X : Sheaf (etaleTopology T' F) (ModuleCat.{0} ℤ_[ℓ])) (m : ℕ),
    IsExtBasis (inverseImage hφ' ℤ_[ℓ]) (fun i : Fin (d' + 1) ↦ c.inverseImagePow χ' hφ' b i) X m)
  (h' : f'.comp φ' = f.comp φ) {Z' : OpenPart T'}
  (hZ : (openPreimage φ Z).1 ≤ (openPreimage φ' Z').1) (hD : D.1 ≤ (openPreimage φ' Z').1)
  (hZD : ∀ (L : Type) [Field L] [Algebra k L] (x : Q.Points L),
    x ∈ (openPreimage φ' Z').1 L → x ∈ (openPreimage φ Z).1 L ∨ x ∈ D.1 L)
  (P : ObjectProperty (Plus (WeilSheaf (Weil.openSubstack V) F ℤ_[ℓ]))) [P.IsStableUnderRetracts]
  [P.IsClosedUnderFiniteProducts]

include hd' h' hZ hD hZD in
/-- A property of the direct images for the twists on `T` holds for those on `T'`, if finite sums
and direct summands keep it. -/
theorem prop_localSupport (hP : ∀ b, P ((localSupport F ℓ U V).obj
      ((directSupport F ℓ hf Z).obj (constantTwist F ℓ T b)))) :
    P ((localSupport F ℓ U V).obj ((directSupport F ℓ hf' Z').obj (constantTwist F ℓ T' b))) := by
  have ht (i : Fin (d' + 1)) : b - (i : ℕ) + (i : ℕ) = b := sub_add_cancel b _
  obtain ⟨e⟩ := nonempty_directSupport_iso @hf @hf' @hφ @hφ' h' hZ hD hZD (constantTwist F ℓ Q b)
  obtain ⟨e'⟩ := nonempty_localSupport_iso c @hf @hφ @hπ hr b hd h
  have i := (isImageBasis_chernPow c ht @hφ' χ' hd').retract
    (Adjunction.ofIsLeftAdjoint (inverseImage (F := F) hφ' ℤ_[ℓ])).derivedPlus 0
  have hb : b - ((0 : Fin (d' + 1)) : ℕ) = b := by simp
  rw [hb] at i
  obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F ℤ_[ℓ] Z true
  obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F ℤ_[ℓ] U true
  have := (Adjunction.ofIsLeftAdjoint
    (inverseImage (F := F) hf ℤ_[ℓ])).derivedPlus.right_adjoint_additive
  have : (directSupport F ℓ hf Z).Additive := inferInstanceAs (_ ⋙ _).Additive
  have : (localSupport F ℓ U V).Additive := inferInstanceAs (_ ⋙ _).Additive
  refine P.prop_of_retract ((i.map (directSupport F ℓ hf' Z')).map (localSupport F ℓ U V))
    (P.prop_of_iso ((localSupport F ℓ U V).mapIso e ≪≫ e' ≪≫
      (directSupport F ℓ hf Z ⋙ localSupport F ℓ U V).mapBiproduct _).symm ?_)
  exact P.prop_of_iso (biproduct.isoProduct _).symm (P.prop_product fun a ↦ hP _)

end FurtherNotions.WebsterWilliamson
