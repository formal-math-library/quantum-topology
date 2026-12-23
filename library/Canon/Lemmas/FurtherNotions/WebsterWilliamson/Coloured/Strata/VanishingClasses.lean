import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.ZeroSections
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WebCohomology
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.SquareImage

/-!
# Classes that vanish on closed substacks

A class of the cohomology of an affine bundle that vanishes on a zero section is zero. So two smooth
maps from an affine bundle that agree on a zero section have the same inverse image.

## Main definitions

* `WebsterWilliamson.QuotientStack.vanishing F ℓ b ε U`: the classes that vanish on the complement
  of the open substack `U`.

## Main results

* `WebsterWilliamson.QuotientStack.Equations.pullSum_sub_pullSum_mem`: maps that agree on a closed
  substack.
* `WebsterWilliamson.QuotientStack.Map.IsAffineBundle.eq_zero_of_mem_vanishing`: zero sections.
* `WebsterWilliamson.QuotientStack.Map.IsAffineBundle.pullSum_eq`: homotopy invariance.
-/

universe w

open CategoryTheory Abelian Limits StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson
open scoped DirectSum

noncomputable section

namespace StatementNotions.EtaleCohomology

variable {A B : Type*} [Category* A] [Abelian A] [HasExt.{w} A] [Category* B] [Abelian B]
  [HasExt.{w} B]

theorem comp_mk₀_eq_zero_of_comp_eq {X Y Z Z' : A} {m : ℕ} {x : Ext X Y m} {s : Y ⟶ Z}
    (hx : x.comp (Ext.mk₀ s) (add_zero m) = 0) {r : Z ⟶ Z'} {t : Y ⟶ Z'} (h : s ≫ r = t) :
    x.comp (Ext.mk₀ t) (add_zero m) = 0 := by
  rw [← h, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero, hx, Ext.zero_comp]

/-- An isomorphism does not change whether the inverse image of an extension has product zero. -/
theorem extMap_comp_eq_zero_iff (R : Type*) [CommRing R] [Linear R A] [Linear R B] {V : A ⥤ B}
    [V.Additive] [V.Linear R] [PreservesFiniteLimits V] [PreservesFiniteColimits V] {X Y : A}
    {X' Y' Z' : B} {e : V.obj X ≅ X'} {f : V.obj Y ≅ Y'} {m : ℕ} (x : Ext X Y m) {t : Y' ⟶ Z'} :
    (extMap R V e f m x).comp (Ext.mk₀ t) (add_zero m) = 0 ↔
      (x.mapExactFunctor V).comp (Ext.mk₀ (f.hom ≫ t)) (add_zero m) = 0 := by
  rw [extMap_apply, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
    Ext.comp_assoc_of_third_deg_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ (congrArg ((Ext.mk₀ e.inv).comp · _) h).trans (Ext.comp_zero ..)⟩
  have h' := congrArg ((Ext.mk₀ e.hom).comp · (zero_add m)) h
  simpa using h'

end StatementNotions.EtaleCohomology

namespace WebsterWilliamson.QuotientStack

open Charts

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  {S T : QuotientStack k} {b : ℤ} {ε : ℕ} {U V : OpenPart S}

variable (F ℓ b ε U) in
/-- The classes that vanish on the complement of an open substack. -/
def vanishing : AddSubgroup (⨁ n, Piece F ℓ S b ε n) where
  carrier := {z | ∀ n, Ext.comp (z n) (Ext.mk₀ (toClosedPart (openSubstack_of_hom F U) _))
    (add_zero (2 * n + ε)) = 0}
  add_mem' h h' n := (Ext.add_comp ..).trans ((congrArg₂ (· + ·) (h n) (h' n)).trans (add_zero 0))
  zero_mem' _ := Ext.zero_comp ..
  neg_mem' h n := (Ext.neg_comp ..).trans ((congrArg Neg.neg (h n)).trans neg_zero)

/-- A class that vanishes on a closed substack vanishes on smaller ones. -/
theorem vanishing_mono (h : ∀ (A : Type) [CommRing A] [Algebra k A], U.1 A ≤ V.1 A) :
    vanishing F ℓ b ε U ≤ vanishing F ℓ b ε V := fun z hz n ↦ by
  obtain ⟨r, hr⟩ := (isOpenQuotient_toClosedPart (openSubstack_of_hom F U)
    (constantSheaf F ℓ ∅ (b + n))).exists_comp_eq (isOpenQuotient_toClosedPart
      (openSubstack_of_hom F V) (constantSheaf F ℓ ∅ (b + n))) (fun p hp ↦ h p.ring hp) (𝟙 _)
  exact comp_mk₀_eq_zero_of_comp_eq (hz n) (hr.trans (Category.id_comp _))

/-- The inverse images for two maps agree on a closed substack if the restrictions of the maps are
equal. -/
theorem Equations.pullSum_sub_pullSum_mem (E : Equations S) {φ φ' : Map S T} (hφ : φ.IsSmooth)
    (hφ' : φ'.IsSmooth) (h : φ.comp E.inclusion = φ'.comp E.inclusion)
    (h' : (φ'.comp E.inclusion).IsSmooth) (y : ⨁ n, Piece F ℓ T b ε n) :
    pullSum F ℓ hφ b ε y - pullSum F ℓ hφ' b ε y ∈ vanishing F ℓ b ε E.openPart := fun n ↦ by
  have key := E.extMap_comp_eq hφ (h ▸ h') (y := y n) hφ' h' (h ▸ .refl _)
    (isOpenQuotient_toClosedPart (openSubstack_of_hom F E.openPart) (constantSheaf F ℓ ∅ (b + n)))
  exact (map_sub ((Ext.mk₀ (toClosedPart _ _)).postcomp (regularSheaf S F ℓ) (add_zero _)) _
    _).trans (sub_eq_zero.2 key)

section ZeroSection

variable [IsAlgClosed F] {φ : Map S T} {ι : Type} [Finite ι] (hφ : φ.IsAffineBundle ι)
  {E : Equations S} (hE : (φ.comp E.inclusion).IsEquivalence)

include hφ hE

/-- A class on an affine bundle is zero if it vanishes on a zero section. -/
theorem Map.IsAffineBundle.eq_zero_of_mem_vanishing {z : ⨁ n, Piece F ℓ S b ε n}
    (hz : z ∈ vanishing F ℓ b ε E.openPart) : z = 0 := by
  obtain ⟨y, rfl⟩ := (bijective_pullSum F ℓ hφ).2 z
  refine (map_eq_zero_iff _ (bijective_pullSum F ℓ hφ).1).2 (DFinsupp.ext fun n ↦ ?_)
  have hs := isOpenQuotient_toClosedPart (openSubstack_of_hom F E.openPart)
    (constantSheaf F ℓ ∅ (b + n))
  refine (hφ.bijective_mapExactFunctor_comp hE (b + n) hs (regularSheaf T F ℓ) _).1 ?_
  refine ((extMap_comp_eq_zero_iff ℤ_[ℓ] (y n)).1 (hz n)).trans (Eq.symm ?_)
  exact (congrArg (Ext.comp · _ _) (Ext.mapExactFunctor_zero ..)).trans (Ext.zero_comp ..)

/-- **Homotopy invariance.** Maps from an affine bundle that agree on a zero section have the same
inverse image. -/
theorem Map.IsAffineBundle.pullSum_eq {U : QuotientStack k} {f f' : Map S U} (hf : f.IsSmooth)
    (hf' : f'.IsSmooth) (h : f.comp E.inclusion = f'.comp E.inclusion)
    (h' : (f'.comp E.inclusion).IsSmooth) : pullSum F ℓ hf b ε = pullSum F ℓ hf' b ε :=
  LinearMap.ext fun y ↦ sub_eq_zero.1 <| hφ.eq_zero_of_mem_vanishing hE <|
    E.pullSum_sub_pullSum_mem hf hf' h h' y

end ZeroSection

end WebsterWilliamson.QuotientStack
