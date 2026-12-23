import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.DirectBases
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.FibreClasses
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.TwistCocycles

/-!
# Bases of the extensions on fibre products

Extensions on the source of a smooth map belong to torsion cocycles on closed subschemes of fibre
products. If the cocycles of some extensions are a basis of the torsion cocycles near a point, up to
coboundaries, then these extensions are a basis.

## Main results

* `FurtherNotions.WebsterWilliamson.HasCocycle.isFibreClass`: the cocycles of classes on the stack of
  the fibre products.
* `FurtherNotions.WebsterWilliamson.isUnitBasis_of_isFibreClass`: the basis.
* `FurtherNotions.WebsterWilliamson.isUnitBasis_of_hasCocycle`: the basis for classes on the stack of
  the fibre products.
-/

universe w

open CategoryTheory Abelian WebsterWilliamson QuotientStack StatementNotions.EtaleCohomology
open _root_.StatementNotions.WebsterWilliamson Charts

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S S' P : QuotientStack k} {F : Type} [Field F]
  [Algebra k F] [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  {J : UnitsResolution.{0, 0} k} {t : Map S' P} {E : Equations P}
  {L : Sheaf (etaleTopology S' F) (ModuleCat.{0} ℤ_[ℓ])} {b : ℤ} {φ : Map P S} {hφ : φ.IsSmooth}
  {ht : t.IsLocalEquivalence} {f : Map S' S} {hf : f.IsSmooth} {h : φ.comp t = f}
  {v : Chart S F ⥤ Chart P F} {adj : chartMap hφ ⊣ v} {e : (inverseImage ht.isSmooth ℤ_[ℓ]).obj
    ((E.directImage F ℤ_[ℓ]).obj (constantSheaf F ℓ ∅ b)) ≅ L} {n : ℕ} {q : Chart S F}

theorem IsFibreClass.sum {Λ : Type*} {c : Λ → J.obj n ((E.closedChart F).obj (v.obj q)).ring}
    {x : Λ → Ext ((inverseImage hf ℤ_[ℓ]).obj (Sheaf.freeYoneda (etaleTopology S F) q
      (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ]))) L n} (hl : ∀ q, (v.obj q).level = q.level)
    (H : ∀ i, IsFibreClass J ht hf h adj e (c i) (x i)) (a : Λ → ℤ) (T : Finset Λ) :
    IsFibreClass J ht hf h adj e (∑ i ∈ T, a i • c i) (∑ i ∈ T, a i • x i) := by
  classical
  induction T using Finset.induction with
  | empty => exact (isFibreClass_zero_iff hl).2 .zero
  | insert i T hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ((H i).zsmul (a i)).add ih

/-- Extensions are equal, if their cocycles differ by the coboundary of a torsion element. -/
theorem IsFibreClass.eq_iff {z z' : J.obj n ((E.closedChart F).obj (v.obj q)).ring}
    {x x' : Ext ((inverseImage hf ℤ_[ℓ]).obj (Sheaf.freeYoneda (etaleTopology S F) q
      (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ]))) L n} (H : IsFibreClass J ht hf h adj e z x)
    (hl : ∀ q, (v.obj q).level = q.level) (H' : IsFibreClass J ht hf h adj e z' x') :
    x = x' ↔ J.IsTorsionBoundary (ℓ ^ q.level) n (z - z') := by
  have h₁ := H.add (H'.zsmul (-1))
  rw [neg_one_zsmul, neg_one_zsmul, ← sub_eq_add_neg, ← sub_eq_add_neg] at h₁
  rw [← sub_eq_zero,
    ← isFibreClass_zero_iff (ht := ht) (hf := hf) (h := h) (adj := adj) (e := e) hl]
  exact ⟨fun h₂ ↦ h₂ ▸ h₁, fun h₂ ↦ h₁.unique h₂⟩

/-- A class of the stack of the fibre products, restricted to a chart. -/
theorem HasCocycle.isFibreClass {d : ℕ} {z : TwistClasses F ℓ P d} {c : J.obj n (v.obj q).ring}
    (H : HasCocycle J (z.toExt b n) c) (hp : ∀ q, (adj.counit.app q).power = 0)
    {s : constantSheaf F ℓ ∅ b ⟶ L} (he : (inverseImage ht.isSmooth ℤ_[ℓ]).map
      (E.restriction F _ _) ≫ e.hom = (constantIso F ht.isSmooth ℓ b).hom ≫ s) :
    IsFibreClass J ht hf h adj e (J.map n (Ideal.Quotient.mkₐ k (E.ideal (v.obj q).point)) c)
      ((Ext.mk₀ ((inverseImage hf ℤ_[ℓ]).map (chartUnit q (b - d)) ≫
        (constantIso F hf ℓ (b - d)).hom)).comp
          (((z.pull @ht.isSmooth).toExt b n).comp (Ext.mk₀ s) (add_zero n)) (zero_add n)) := by
  refine IsClassOf.isFibreClass H hp he ?_
  have h₁ := (twistMap_apply ht.isSmooth (z.toExt b n)).symm.trans (z.twistMap_toExt @ht.isSmooth)
  rw [← h₁, Ext.mk₀_comp_mk₀_assoc, Iso.hom_inv_id, Ext.mk₀_id_comp]

/-- Extensions are a basis near a point, if their torsion cocycles on the closed subschemes of the
fibre products are a basis. -/
theorem isUnitBasis_of_isFibreClass {Λ : Type*} {b' : Λ → ℤ}
    {x : ∀ i, Ext ((inverseImage hf ℤ_[ℓ]).obj (constantSheaf F ℓ ∅ (b' i))) L n} {m : ℕ}
    {c : Λ → ∀ q : Chart S F, J.obj n ((v.obj q).ring ⧸ E.ideal (v.obj q).point)}
    (hc : ∀ i q, q.level = m → IsFibreClass J ht hf h adj e (c i q) (unitClass x i q))
    (hp : ∀ q, (adj.counit.app q).power = 0) (hl : ∀ q, (v.obj q).level = q.level) {T : Finset Λ}
    (hq : q.level = m) {Q : PrimeSpectrum q.ring}
    (h₁ : ∀ z, ℓ ^ m • z = 0 → J.d n _ z = 0 → ∃ (r : Chart S F) (g : r ⟶ q), Chart.IsEtale g ∧
      Q ∈ Set.range (PrimeSpectrum.comap g.algHom.toRingHom) ∧ ∃ a : Λ → ℤ,
        J.IsTorsionBoundary (ℓ ^ m) n (J.map n (E.closedAlgHom (v.map g)) z - ∑ i ∈ T, a i • c i r))
    (h₂ : ∀ a : Λ → ℤ, J.IsTorsionBoundary (ℓ ^ m) n (∑ i ∈ T, a i • c i q) →
      ∀ i ∈ T, ((ℓ ^ m : ℕ) : ℤ) ∣ a i) : IsUnitBasis x T Q := by
  subst hq
  refine ⟨fun y ↦ ?_, fun a ha i hi ↦ ?_⟩
  · obtain ⟨z, hz⟩ := exists_isFibreClass (J := J) (ht := ht) (h := h) (adj := adj) (e := e) y
    obtain ⟨hz₁, hz₂⟩ := hz.smul_eq_zero hl
    obtain ⟨r, g, hg, hQ, a, ha⟩ := h₁ z hz₁ hz₂
    refine ⟨r, g, hg, hQ, a, ((hz.map g hg.power_eq hg.level_eq hp hl).eq_iff hl
      (IsFibreClass.sum hl (fun i ↦ hc i r hg.level_eq) a T)).2 ?_⟩
    rw [hg.level_eq]
    exact ha
  · have H := IsFibreClass.sum hl (fun i ↦ hc i q rfl) a T
    rw [ha] at H
    exact_mod_cast h₂ a ((isFibreClass_zero_iff hl).1 H) i hi

/-- Classes between Tate twists on the source are a basis near a point, if their torsion cocycles on
the closed subschemes of the fibre products are a basis. -/
theorem isUnitBasis_of_hasCocycle (h : φ.comp t = f) {Λ : Type*} {d : Λ → ℕ}
    {z : ∀ i, TwistClasses F ℓ P (d i)} {m : ℕ} {c : Λ → ∀ q : Chart S F, J.obj n (v.obj q).ring}
    (hc : ∀ i q, q.level = m → HasCocycle J ((z i).toExt b n) (c i q))
    {s : constantSheaf F ℓ ∅ b ⟶ L} (he : (inverseImage ht.isSmooth ℤ_[ℓ]).map
      (E.restriction F _ _) ≫ e.hom = (constantIso F ht.isSmooth ℓ b).hom ≫ s)
    (hp : ∀ q, (adj.counit.app q).power = 0) (hl : ∀ q, (v.obj q).level = q.level) {T : Finset Λ}
    (hq : q.level = m) {Q : PrimeSpectrum q.ring}
    (h₁ : ∀ y, ℓ ^ m • y = 0 → J.d n _ y = 0 → ∃ (r : Chart S F) (g : r ⟶ q), Chart.IsEtale g ∧
      Q ∈ Set.range (PrimeSpectrum.comap g.algHom.toRingHom) ∧ ∃ a : Λ → ℤ,
        J.IsTorsionBoundary (ℓ ^ m) n (J.map n (E.closedAlgHom (v.map g)) y -
          ∑ i ∈ T, a i • J.map n (Ideal.Quotient.mkₐ k (E.ideal (v.obj r).point)) (c i r)))
    (h₂ : ∀ a : Λ → ℤ, J.IsTorsionBoundary (ℓ ^ m) n
      (∑ i ∈ T, a i • J.map n (Ideal.Quotient.mkₐ k (E.ideal (v.obj q).point)) (c i q)) →
        ∀ i ∈ T, ((ℓ ^ m : ℕ) : ℤ) ∣ a i) :
    IsUnitBasis (fun i ↦ (Ext.mk₀ (constantIso F hf ℓ (b - d i)).hom).comp
      ((((z i).pull @ht.isSmooth).toExt b n).comp (Ext.mk₀ s) (add_zero n)) (zero_add n)) T Q := by
  refine isUnitBasis_of_isFibreClass (ht := ht) (h := h) (e := e) (fun i q hq ↦ ?_) hp hl hq h₁ h₂
  rw [unitClass, Ext.mk₀_comp_mk₀_assoc]
  exact (hc i q hq).isFibreClass hp he

end FurtherNotions.WebsterWilliamson
