import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.DirectClasses
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.UnitSections

/-!
# Bases of the stalks of higher direct images

Let `U` be an exact functor from the sheaves on the charts of a quotient stack with a right adjoint.
Extensions of the inverse images of Tate twists give global sections of the higher direct images. If
near every closed point some of them are a basis of the extensions of the inverse images of the free
sheaves of charts, then they are a basis of the stalks.

## Main definitions

* `FurtherNotions.WebsterWilliamson.unitClass`: the product with the constant section one.
* `FurtherNotions.WebsterWilliamson.IsUnitBasis`: these products are a basis near a point.

## Main result

* `FurtherNotions.WebsterWilliamson.isStalkBasis_directClass`
-/

open CategoryTheory Limits Abelian DerivedCategory Opposite WebsterWilliamson QuotientStack
open StatementNotions.EtaleCohomology
open _root_.StatementNotions.WebsterWilliamson Charts

universe w

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F]

/-- A point over a closed point specialises to a closed point over it. -/
theorem exists_isClosed_specializes {p q : Chart S F} (f : q ⟶ p) (Q : PrimeSpectrum q.ring)
    (h : IsClosed {Q.comap f.algHom.toRingHom}) :
    ∃ Q', IsClosed {Q'} ∧ Q ⤳ Q' ∧ Q'.comap f.algHom.toRingHom = Q.comap f.algHom.toRingHom := by
  have := isJacobsonRing_of_finiteType (A := F) (B := q.ring)
  obtain ⟨Q', hQ', hc⟩ := nonempty_inter_closedPoints (Z := closure {Q}) ⟨Q, subset_closure rfl⟩
    isClosed_closure.isLocallyClosed
  have h₁ : Q ⤳ Q' := specializes_iff_mem_closure.2 hQ'
  exact ⟨Q', hc, h₁, (h₁.map (PrimeSpectrum.continuous_comap f.algHom.toRingHom)).mem_closed h rfl⟩

variable {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] {B : Type*} [Category* B] [Abelian B]
  [HasExt.{w} B] {U : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]) ⥤ B} {L : B} {d : ℕ}
  {Λ : Type*} {b : Λ → ℤ} (x : ∀ i, Ext (U.obj (constantSheaf F ℓ ∅ (b i))) L d)

/-- The product of an extension with the constant section one on a chart. -/
def unitClass (i : Λ) (q : Chart S F) :
    Ext (U.obj (Sheaf.freeYoneda (etaleTopology S F) q (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ]))) L d :=
  (Ext.mk₀ (U.map (chartUnit q (b i)))).comp (x i) (zero_add d)

/-- The products with the constant section one are a basis of the extensions near a point. -/
structure IsUnitBasis (T : Finset Λ) {q : Chart S F} (Q : PrimeSpectrum q.ring) : Prop where
  exists_sum (y : Ext (U.obj (Sheaf.freeYoneda (etaleTopology S F) q (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ]))) L
    d) : ∃ (r : Chart S F) (g : r ⟶ q), Chart.IsEtale g ∧
      Q ∈ Set.range (PrimeSpectrum.comap g.algHom.toRingHom) ∧ ∃ a : Λ → ℤ,
        (Ext.mk₀ (U.map (freeYonedaMap g))).comp y (zero_add d) = ∑ i ∈ T, a i • unitClass x i r
  dvd (a : Λ → ℤ) : ∑ i ∈ T, a i • unitClass x i q = 0 → ∀ i ∈ T, (ℓ ^ q.level : ℤ) ∣ a i

variable {x} in
theorem map_comp_unitClass {p q : Chart S F} {f : q ⟶ p} (hf : f.power = 0) (i : Λ) :
    (Ext.mk₀ (U.map (freeYonedaMap f))).comp (unitClass x i p) (zero_add d) = unitClass x i q := by
  rw [unitClass, Ext.mk₀_comp_mk₀_assoc, ← U.map_comp, freeYonedaMap_comp_chartUnit hf, unitClass]

theorem map_comp_sum_unitClass {p q : Chart S F} {f : q ⟶ p} (hf : f.power = 0) (c : Λ → ℤ)
    (T : Finset Λ) : (Ext.mk₀ (U.map (freeYonedaMap f))).comp (∑ i ∈ T, c i • unitClass x i p)
      (zero_add d) = ∑ i ∈ T, c i • unitClass x i q := by
  refine (map_sum ((Ext.mk₀ (U.map (freeYonedaMap f))).precomp L (zero_add d)) _ _).trans
    (Finset.sum_congr rfl fun i _ ↦ (map_zsmul _ _ _).trans ?_)
  exact congrArg (c i • ·) (map_comp_unitClass hf i)

variable [HasDerivedCategory B] [EnoughInjectives B] [U.Additive] [PreservesFiniteLimits U]
  [PreservesFiniteColimits U] {G : B ⥤ Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])} [G.Additive]
  (adj : U ⊣ G) {s s' n : ℤ} (hn : s + n = 0) (h : s + d = s')

/-- Extensions that are bases near the closed points give a basis of the stalks of the higher direct
image. -/
theorem isStalkBasis_directClass {N : ∀ {p : Chart S F}, PrimeSpectrum p.ring → Finset Λ}
    (h₁ : ∀ {p q : Chart S F} (f : p ⟶ q) (T : PrimeSpectrum p.ring),
      N (T.comap f.algHom.toRingHom) = N T)
    (h₂ : ∀ {p : Chart S F} {Z : Set (PrimeSpectrum p.ring)}, IsClosed Z → IsIrreducible Z →
      ∃ U, IsOpen U ∧ (Z ∩ U).Nonempty ∧ ∀ P ∈ Z ∩ U, ∀ Q ∈ Z ∩ U, N P = N Q)
    (h₃ : ∀ {p : Chart S F} (T : PrimeSpectrum p.ring), IsClosed {T} →
      ∃ (q : Chart S F) (f : q ⟶ p) (Q : PrimeSpectrum q.ring), Chart.IsEtale f ∧
        Q.comap f.algHom.toRingHom = T ∧ IsUnitBasis x (N Q) Q) :
    IsStalkBasis ℓ ((Plus.homologyFunctor _ n).obj (G.rightDerivedFunctorPlus.obj
      (((Plus.singleFunctor B 0).obj L)⟦s'⟧))) (fun i ↦ (isUnit_natCard k ℓ).unit ^ (-b i))
      (fun i q ↦ (directClass adj hn h (x i)).hom.app (op q) (unitSection q (b i))) N := by
  let H := (Plus.homologyFunctor _ n).obj (G.rightDerivedFunctorPlus.obj
    (((Plus.singleFunctor B 0).obj L)⟦s'⟧))
  let σ (i) (q : Chart S F) : H.obj.obj (op q) :=
    (directClass adj hn h (x i)).hom.app (op q) (unitSection q (b i))
  have hσ (i) (q : Chart S F) : sectionEquiv (directClass adj hn h (unitClass x i q)) = σ i q := by
    rw [unitClass, ← comp_directClass, sectionEquiv_comp, sectionEquiv_chartUnit]
  have hσ' (q : Chart S F) (a : Λ → ℤ) (T : Finset Λ) :
      sectionEquiv (directClass adj hn h (∑ i ∈ T, a i • unitClass x i q)) =
        ∑ i ∈ T, (a i : ℤ_[ℓ]) • σ i q := by
    let A : _ →+ H.obj.obj (op q) := sectionEquiv.toAddMonoidHom.comp
      (AddMonoidHom.mk' (directClass adj hn h) (directClass_add adj hn h))
    refine (map_sum A _ _).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [map_zsmul, Int.cast_smul_eq_zsmul]
    exact congrArg (a i • ·) (hσ i q)
  have hmap {p q : Chart S F} (f : p ⟶ q) (i : Λ) : H.obj.map f.op (σ i q) =
      ((((isUnit_natCard k ℓ).unit ^ (-b i)) ^ f.power : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • σ i p := by
    refine (NatTrans.naturality_apply (directClass adj hn h (x i)).hom f.op _).symm.trans ?_
    rw [map_unitSection, map_smul]
  have hzero {p : Chart S F} (T : PrimeSpectrum p.ring) (i : Λ) {a : ℤ_[ℓ]}
      (ha : (ℓ : ℤ_[ℓ]) ^ p.level ∣ a) : a • σ i p = 0 := by
    have := T.nontrivial
    refine (map_smul _ a _).symm.trans ((congrArg _ ?_).trans (map_zero _))
    exact (smul_unitSection_eq_zero_iff a _).2 ha
  have hres {q r : Chart S F} (g : r ⟶ q)
      (y : Ext (U.obj (Sheaf.freeYoneda (etaleTopology S F) q (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ]))) L d) :
      H.obj.map g.op (sectionEquiv (directClass adj hn h y)) = sectionEquiv (directClass adj hn h
        ((Ext.mk₀ (U.map (freeYonedaMap g))).comp y (zero_add d))) := by
    rw [← comp_directClass, sectionEquiv_freeYonedaMap_comp]
  have hsum {p q : Chart S F} {f : p ⟶ q} (hf : f.power = 0) (a : Λ → ℤ_[ℓ]) (T : Finset Λ) :
      H.obj.map f.op (∑ i ∈ T, a i • σ i q) = ∑ i ∈ T, a i • σ i p := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul, hmap, hf, zpow_zero, Units.val_one, one_smul]
  refine isStalkBasis_of_isClosed hmap h₁ h₂ (fun {p} t T hT ↦ ?_) fun {p} a T hT ↦
    ⟨fun hv ↦ ?_, fun ha ↦ ?_⟩
  · obtain ⟨q, f, hf, ⟨Q, rfl⟩, y, hy⟩ := exists_directClass_eq adj hn h t T
    obtain ⟨Q', hQ', -, hQQ'⟩ := exists_isClosed_specializes f Q hT
    rw [← hQQ']
    obtain ⟨r, g, R, hg, rfl, hR⟩ := h₃ Q' hQ'
    obtain ⟨r', g', hg', ⟨R', rfl⟩, a, ha⟩ :=
      hR.exists_sum ((Ext.mk₀ (U.map (freeYonedaMap g))).comp y (zero_add d))
    refine ⟨fun i ↦ a i, r', g' ≫ g ≫ f, hg'.comp (hg.comp hf), ⟨R', rfl⟩, ?_⟩
    rw [h₁, h₁, map_sub, hsum (hg'.comp (hg.comp hf)).power_eq, op_comp, op_comp, Functor.map_comp,
      Functor.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ← hy, hres, hres,
      ha, hσ', sub_self]
  · choose c hc using fun i ↦ show ∃ c : ℤ, (ℓ : ℤ_[ℓ]) ^ p.level ∣ a i - c from
      ⟨(a i).appr p.level, Ideal.mem_span_singleton.1 (by
        rw [Int.cast_natCast]
        exact PadicInt.appr_spec p.level (a i))⟩
    have hac : ∑ i ∈ N T, a i • σ i p = ∑ i ∈ N T, (c i : ℤ_[ℓ]) • σ i p :=
      Finset.sum_congr rfl fun i _ ↦ sub_eq_zero.1 ((sub_smul ..).symm.trans (hzero T i (hc i)))
    rw [hac, ← hσ'] at hv
    obtain ⟨q, f, hf, ⟨Q, rfl⟩, h₀⟩ := (vanishesAt_directClass_iff adj hn h _ _).1 hv
    obtain ⟨Q', hQ', -, hQQ'⟩ := exists_isClosed_specializes f Q hT
    rw [← hQQ', h₁]
    obtain ⟨r, g, R, hg, rfl, hR⟩ := h₃ Q' hQ'
    rw [h₁]
    refine fun i hi ↦ (dvd_sub_left ?_).1 (hc i)
    have h₄ := hR.dvd c (by
      rw [← map_comp_sum_unitClass x (hg.comp hf).power_eq, freeYonedaMap_comp, U.map_comp,
        ← Ext.mk₀_comp_mk₀_assoc, ← h₁, ← h₁, hQQ', h₀, Ext.comp_zero]) i hi
    rw [(hg.comp hf).level_eq] at h₄
    exact_mod_cast map_dvd (Int.castRingHom ℤ_[ℓ]) h₄
  · have h₀ : ∑ i ∈ N T, a i • σ i p = 0 := Finset.sum_eq_zero fun i hi ↦ hzero T i (ha i hi)
    rw [h₀]
    exact (vanishing H T).zero_mem

end FurtherNotions.WebsterWilliamson
