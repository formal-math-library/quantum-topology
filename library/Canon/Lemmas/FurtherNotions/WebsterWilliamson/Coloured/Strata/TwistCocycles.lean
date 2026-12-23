import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Flags.Bases
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Flags.Components
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.KernelGerms
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.TorsionClasses
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.UnitSections

/-!
# Torsion cocycles of classes between Tate twists

A class between Tate twists on a quotient stack has a torsion cocycle on each chart. If the products
with some classes are a basis of the classes on the source of a smooth map over those on the target,
then their cocycles are a basis of the cohomology of the fibres over geometric points.

## Main definitions

* `FurtherNotions.WebsterWilliamson.HasCocycle J y c`: the class `y` has the torsion cocycle `c` on a
  chart.

## Main results

* `FurtherNotions.WebsterWilliamson.HasCocycle.pull`: the inverse image for a smooth map.
* `FurtherNotions.WebsterWilliamson.isTorsionBasis_of_bijective`: the basis of the cohomology of a
  fibre.
-/

universe w

open CategoryTheory Opposite Abelian WebsterWilliamson QuotientStack StatementNotions.EtaleCohomology
open _root_.StatementNotions.WebsterWilliamson Charts

noncomputable section

/-- Multiples of a morphism, composed with an extension. -/
theorem CategoryTheory.Abelian.Ext.mk₀_zsmul_comp {C : Type*} [Category* C] [Abelian C]
    [HasExt.{w} C] {X Y Z : C} (f : X ⟶ Y) {n : ℕ} (y : Ext Y Z n) (a : ℤ) :
    (Ext.mk₀ (a • f)).comp y (zero_add n) = a • (Ext.mk₀ f).comp y (zero_add n) := by
  refine .trans ?_ (map_zsmul (y.postcomp X (zero_add n)) a _)
  exact congrArg (Ext.comp · y (zero_add n)) (map_zsmul Ext.addEquiv₀.symm a f)

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F]
  [Algebra k F] [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (J : UnitsResolution.{0, 0} k) {n : ℕ} {b b' : ℤ} {p q : Chart S F}

/-- The class `y` between Tate twists has the torsion cocycle `c` on a chart. -/
def HasCocycle (y : Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))
    (constantSheaf F ℓ ∅ b') (constantSheaf F ℓ ∅ b) n) (c : J.obj n p.ring) : Prop :=
  IsClassOf J c ((Ext.mk₀ (chartUnit p b')).comp y (zero_add n))

variable {J}

theorem HasCocycle.map {y : Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))
    (constantSheaf F ℓ ∅ b') (constantSheaf F ℓ ∅ b) n} {c : J.obj n q.ring}
    (H : HasCocycle J y c) {f : p ⟶ q} (hf : f.power = 0) (hf' : p.level = q.level) :
    HasCocycle J y (J.map n f.algHom c) := by
  have h := IsClassOf.map H f hf hf'
  rwa [Ext.mk₀_comp_mk₀_assoc, freeYonedaMap_comp_chartUnit hf] at h

/-- The inverse image of a class for a smooth map. -/
theorem HasCocycle.pull {φ : Map S T} (hφ : φ.IsSmooth) {q : Chart T F}
    {y : Ext (C := Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])) (constantSheaf F ℓ ∅ b')
      (constantSheaf F ℓ ∅ b) n} {c : J.obj n q.ring} (H : HasCocycle J y c)
    {f : (chartMap hφ).obj p ⟶ q} (hf : f.power = 0) (hf' : p.level = q.level) :
    HasCocycle J (p := p) (twistMap hφ b' b n y) (J.map n f.algHom c) := by
  have h := IsClassOf.mapExactFunctor hφ (p := p) (H.map hf hf') (η := freePullback ℤ_[ℓ] (𝟙 _))
    ((AddEquiv.apply_symm_apply _ _).trans
      (ConcreteCategory.congr_hom (CategoryTheory.Functor.map_id _ _) _))
  have h₁ := freePullback_comp_map_chartUnit (ℓ := ℓ) (p := p) (hφ := hφ) (g := 𝟙 _) rfl b'
  have h₂ : (((Ext.mk₀ (chartUnit ((chartMap hφ).obj p) b')).comp y (zero_add n)).mapExactFunctor
      (inverseImage hφ ℤ_[ℓ])).comp (Ext.mk₀ (constantIso F hφ ℓ b).hom) (add_zero n) =
        (Ext.mk₀ ((inverseImage hφ ℤ_[ℓ]).map (chartUnit ((chartMap hφ).obj p) b') ≫
          (constantIso F hφ ℓ b').hom)).comp (twistMap hφ b' b n y) (zero_add n) := by
    exact (extMap_refl ..).symm.trans (extMap_mk₀_comp ℤ_[ℓ] (inverseImage hφ ℤ_[ℓ]) (e := .refl _)
      (constantIso F hφ ℓ b) (Category.id_comp _).symm y)
  refine (congrArg (IsClassOf J (p := p) (J.map n f.algHom c)) ?_).mp h
  rw [h₂, Ext.mk₀_comp_mk₀_assoc, h₁]

/-- Two torsion cocycles of the same class differ by a boundary. -/
theorem HasCocycle.isTorsionBoundary_sub {y : Ext (C := Sheaf (etaleTopology S F)
    (ModuleCat.{0} ℤ_[ℓ])) (constantSheaf F ℓ ∅ b') (constantSheaf F ℓ ∅ b) n}
    {c c' : J.obj n p.ring} (H : HasCocycle J y c) (H' : HasCocycle J y c') :
    J.IsTorsionBoundary (ℓ ^ p.level) n (c - c') := by
  have h := IsClassOf.add H (IsClassOf.zsmul H' (-1))
  rw [neg_one_zsmul, neg_one_zsmul, add_neg_cancel, ← sub_eq_add_neg] at h
  exact isClassOf_zero_iff.1 h

theorem IsClassOf.sum {Λ : Type*} {c : Λ → J.obj n p.ring} {x : Λ → Ext (Sheaf.freeYoneda
    (etaleTopology S F) p (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ])) (constantSheaf F ℓ ∅ b) n}
    (h : ∀ i, IsClassOf J (c i) (x i)) (a : Λ → ℤ) (T : Finset Λ) :
    IsClassOf J (∑ i ∈ T, a i • c i) (∑ i ∈ T, a i • x i) := by
  classical
  induction T using Finset.induction with
  | empty => exact isClassOf_zero_iff.2 .zero
  | insert i T hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ((h i).zsmul (a i)).add ih

section Basis

variable {φ : Map S T} {hφ : φ.IsSmooth} {v : Chart T F ⥤ Chart S F} (adj : chartMap hφ ⊣ v)
  {q : Chart T F} (hq : (adj.counit.app q).power = 0) {Λ : Type} {d : Λ → ℕ}
  {z : ∀ i, TwistClasses F ℓ S (d i)}

omit [IsAlgClosed F] in
include hq in
/-- The products of the classes with a constant section. -/
theorem mk₀_comp_extTerm (i : Λ) (a : ℤ) : (Ext.mk₀ (inverseImageFreeIso ℤ_[ℓ] adj q).hom).comp
    (extTerm (inverseImage hφ ℤ_[ℓ]) (fun i ↦ inverseImageClass hφ
      (z i (b - d i) b (sub_add_cancel b _))) i fun _ ↦ Classes.single (Ext.mk₀
        (a • chartUnit q (b - d i))) (b - d i) (n - 2 * d i)) (zero_add n) =
      a • (Ext.mk₀ (chartUnit (v.obj q) (b - d i))).comp ((z i).toExt b n) (zero_add n) := by
  have h : (inverseImageFreeIso ℤ_[ℓ] adj q).hom ≫ (inverseImage hφ ℤ_[ℓ]).map
      (a • chartUnit q (b - d i)) ≫ (constantIso F hφ ℓ (b - d i)).hom =
        a • chartUnit (v.obj q) (b - d i) := by
    rw [inverseImageFreeIso_hom, CategoryTheory.Functor.map_zsmul, Preadditive.zsmul_comp,
      Preadditive.comp_zsmul]
    exact congrArg (a • ·) (freePullback_comp_map_chartUnit hq _)
  have h₁ := extMap_mk₀ ℤ_[ℓ] (inverseImage hφ ℤ_[ℓ]) (e := .refl _)
    (f := constantIso F hφ ℓ (b - d i)) (u := a • chartUnit q (b - d i)) (Category.id_comp _).symm
  rw [extTerm_inverseImageClass, Classes.pull_single, h₁, Classes.product_single,
    Ext.mk₀_comp_mk₀_assoc, h, Ext.mk₀_zsmul_comp]

include hq in
/-- If the products with some classes are a basis of the classes over a geometric point, then their
cocycles are a basis of the cohomology of the fibre. -/
theorem isTorsionBasis_of_bijective [Nontrivial q.ring] (hl : (v.obj q).level = q.level)
    (h₁ : ∀ (b : ℤ) (i : ℕ) (x : Ext (Sheaf.freeYoneda (etaleTopology T F) q
      (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ])) (constantSheaf F ℓ ∅ b) (i + 1)), x = 0)
    (h₂ : ∀ (b : ℤ) (f : Sheaf.freeYoneda (etaleTopology T F) q (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ]) ⟶
      constantSheaf F ℓ ∅ b), ∃ a : ℤ, a • chartUnit q b = f) [Fintype Λ]
    (hz : Function.Bijective fun y : Λ → Classes (Sheaf.freeYoneda (etaleTopology T F) q
      (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ])) ↦ ∑ i, Classes.product (z i) (Classes.pull @hφ _ (y i)))
    {c : Λ → J.obj n (v.obj q).ring} (hc : ∀ i, HasCocycle J ((z i).toExt b n) (c i)) :
    J.IsTorsionBasis (ℓ ^ (v.obj q).level) n c {i | 2 * d i = n} := by
  let e := inverseImageFreeIso ℤ_[ℓ] adj q
  let x (i) := inverseImageClass hφ (z i (b - d i) b (sub_add_cancel b _))
  let ξ (i) :=
    (Ext.mk₀ (chartUnit (ℓ := ℓ) (v.obj q) (b - d i))).comp ((z i).toExt b n) (zero_add n)
  let Y (a : Λ → ℤ) (i) (_ : 2 * d i ≤ n) :=
    Classes.single (Ext.mk₀ (a i • chartUnit (ℓ := ℓ) q (b - d i))) (b - d i) (n - 2 * d i)
  have hb := isExtBasis_of_bijective @hφ hz b n
  have hY (a : Λ → ℤ) : (Ext.mk₀ e.hom).comp (∑ i, extTerm (inverseImage hφ ℤ_[ℓ]) x i (Y a i))
      (zero_add n) = ∑ i with 2 * d i = n, a i • ξ i := by
    rw [Ext.comp_sum]
    refine (Finset.sum_congr rfl fun i _ ↦ mk₀_comp_extTerm adj hq i (a i)).trans
      (Finset.sum_filter_of_ne fun i _ h ↦ ?_).symm
    by_contra hi
    exact h (by rw [(z i).toExt_eq_zero hi, Ext.comp_zero, smul_zero])
  constructor
  · intro w hw hw'
    obtain ⟨x₀, hx₀⟩ := exists_isClassOf_of_smul_eq_zero (b := b) hw hw'
    obtain ⟨y, hy, -⟩ := hb ((Ext.mk₀ e.inv).comp x₀ (zero_add n))
    have key (b' : ℤ) (m : ℕ) (x : Ext (Sheaf.freeYoneda (etaleTopology T F) q
        (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ])) (constantSheaf F ℓ ∅ b') m) :
        ∃ a : ℤ, Classes.single (Ext.mk₀ (a • chartUnit q b')) b' m = x := by
      cases m with
      | zero =>
        obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
        obtain ⟨a, rfl⟩ := h₂ _ f
        exact ⟨a, Classes.single_apply _⟩
      | succ m =>
        exact ⟨0, (Classes.single_apply_of_ne _ (.inr m.succ_ne_zero)).trans (h₁ _ _ x).symm⟩
    have key' (i) : ∃ a : ℤ, ∀ h, Classes.single (Ext.mk₀ (a • chartUnit q (b - d i))) (b - d i)
        (n - 2 * d i) = y i h := by
      by_cases h : 2 * d i ≤ n
      · exact (key _ _ (y i h)).imp fun a ha _ ↦ ha
      · exact ⟨0, fun h' ↦ (h h').elim⟩
    choose a ha using key'
    have hx : x₀ = ∑ i with 2 * d i = n, a i • ξ i := by
      rw [← hY, show Y a = y from funext fun i ↦ funext (ha i), hy, Ext.mk₀_comp_mk₀_assoc,
        Iso.hom_inv_id, Ext.mk₀_id_comp]
    have h := hx₀.add ((IsClassOf.sum hc a {i | 2 * d i = n}).zsmul (-1))
    rw [neg_one_zsmul, neg_one_zsmul, ← sub_eq_add_neg, ← sub_eq_add_neg] at h
    exact ⟨a, (isClassOf_zero_iff (b := b)).1
      ((congrArg (IsClassOf J _) (sub_eq_zero.2 hx)).mp h)⟩
  · intro a ha i hi
    have h₃ : ∑ i with 2 * d i = n, a i • ξ i = 0 :=
      (IsClassOf.sum hc a {i | 2 * d i = n}).unique ((isClassOf_zero_iff (b := b)).2 ha)
    have h₄ (a : Λ → ℤ) (h : ∑ i with 2 * d i = n, a i • ξ i = 0) :
        ∑ i, extTerm (inverseImage hφ ℤ_[ℓ]) x i (Y a i) = 0 := by
      have h' := congrArg (fun x ↦ (Ext.mk₀ e.inv).comp x (zero_add n)) ((hY a).trans h)
      simpa using h'
    have h₅ := (hb 0).unique (h₄ a h₃) (h₄ 0 (by simp))
    obtain rfl := (Finset.mem_filter.1 hi).2
    have h₆ (m : ℕ) (hm : m = 0) {b' : ℤ} {f g : Sheaf.freeYoneda (etaleTopology T F) q
        (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ]) ⟶ constantSheaf F ℓ ∅ b'}
        (h : Classes.single (Ext.mk₀ f) b' m = Classes.single (Ext.mk₀ g) b' m) : f = g := by
      subst hm
      rw [Classes.single_apply, Classes.single_apply] at h
      exact (Ext.mk₀_bijective _ _).1 h
    have h₇ : (a i : ℤ_[ℓ]) • unitSection (ℓ := ℓ) q (b - d i) = 0 := by
      rw [Int.cast_smul_eq_zsmul, ← sectionEquiv_chartUnit, ← map_zsmul,
        h₆ _ (Nat.sub_self _) (congrFun (congrFun h₅ i) le_rfl), Pi.zero_apply, zero_smul, map_zero]
    rw [smul_unitSection_eq_zero_iff, PadicInt.pow_p_dvd_int_iff] at h₇
    rwa [hl, Nat.cast_pow]

end Basis

end FurtherNotions.WebsterWilliamson
