import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.FreeMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.Classes

/-!
# The constant section one on the charts

The Tate twists of the constant sheaf on the charts of a quotient stack have the constant section
one on every chart. It is a map from the free sheaf of the chart.

## Main definitions

* `FurtherNotions.WebsterWilliamson.unitSection q b`: the constant section one of the twist by `b`.
* `FurtherNotions.WebsterWilliamson.chartUnit q b`: the map from the free sheaf.
* `FurtherNotions.WebsterWilliamson.freePullback`: maps from free sheaves to inverse images of free
  sheaves.

## Main results

* `FurtherNotions.WebsterWilliamson.map_unitSection`: the restriction to another chart.
* `FurtherNotions.WebsterWilliamson.freePullback_comp_map_chartUnit`: the inverse image for a smooth
  map.
-/

open CategoryTheory Opposite WebsterWilliamson QuotientStack StatementNotions.EtaleCohomology
open _root_.StatementNotions.WebsterWilliamson Charts

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F]

section Free

variable {R : Type} [CommRing R] {φ : Map S T} {hφ : φ.IsSmooth} {p : Chart S F} {q : Chart T F}

/-- A map from the image of a chart to a chart gives a map from the free sheaf to an inverse
image. -/
def freePullback (R : Type) [CommRing R] (g : (chartMap hφ).obj p ⟶ q) :
    Sheaf.freeYoneda (etaleTopology S F) p (ModuleCat.of R R) ⟶
      (inverseImage hφ R).obj (Sheaf.freeYoneda (etaleTopology T F) q (ModuleCat.of R R)) :=
  sectionEquiv.symm ((Sheaf.freeYoneda (etaleTopology T F) q (ModuleCat.of R R)).obj.map g.op
    (sectionEquiv (𝟙 _)))

theorem sectionEquiv_freePullback_comp (g : (chartMap hφ).obj p ⟶ q)
    {G : Sheaf (etaleTopology T F) (ModuleCat.{0} R)}
    (f : Sheaf.freeYoneda (etaleTopology T F) q (ModuleCat.of R R) ⟶ G) :
    sectionEquiv (freePullback R g ≫ (inverseImage hφ R).map f) =
      G.obj.map g.op (sectionEquiv f) := by
  refine (sectionEquiv_comp _ _).trans ((congrArg (((inverseImage hφ R).map f).hom.app (op p))
    (AddEquiv.apply_symm_apply _ _)).trans ((NatTrans.naturality_apply f.hom g.op _).trans ?_))
  rw [← sectionEquiv_comp, Category.id_comp]

/-- The isomorphism for a fibre product. -/
theorem inverseImageFreeIso_hom {v : Chart T F ⥤ Chart S F} (adj : chartMap hφ ⊣ v) :
    (inverseImageFreeIso R adj q).hom = freePullback R (adj.counit.app q) := by
  let X := Sheaf.freeYoneda (etaleTopology T F) q (ModuleCat.of R R)
  let a := adjointSectionsAdjunction R adj
  have h : sectionEquiv (a.homEquiv X _ (𝟙 ((inverseImage hφ R).obj X))) =
      X.obj.map (adj.counit.app q).op (sectionEquiv (𝟙 X)) := by
    rw [Adjunction.homEquiv_id, ← Category.id_comp (a.unit.app X), sectionEquiv_comp]
    rfl
  exact congrArg sectionEquiv.symm h

end Free

variable {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] {p q : Chart S F}

/-- The constant section one. -/
def unitSection (q : Chart S F) (b : ℤ) : (constantSheaf F ℓ ∅ b).obj.obj (op q) :=
  LocallyConstant.const (q.locus ∅)
    (Submodule.Quotient.mk 1 : ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ])} ^ q.level)

/-- The Frobenius automorphism acts on the constant section one by a power of the number of elements
of the finite field. -/
theorem map_unitSection (f : p ⟶ q) (b : ℤ) :
    (constantSheaf F ℓ ∅ b).obj.map f.op (unitSection q b) =
      ((((isUnit_natCard k ℓ).unit ^ (-b)) ^ f.power : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • unitSection p b :=
  LocallyConstant.ext fun _ ↦ valueMap_scalarAut_mk f _ 1

theorem smul_unitSection_eq_zero_iff [Nontrivial q.ring] (a : ℤ_[ℓ]) (b : ℤ) :
    a • unitSection (ℓ := ℓ) q b = 0 ↔ (ℓ : ℤ_[ℓ]) ^ q.level ∣ a := by
  have h : a • (Submodule.Quotient.mk 1 : ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ])} ^ q.level) = 0 ↔
      (ℓ : ℤ_[ℓ]) ^ q.level ∣ a := by
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  refine .trans ⟨fun h' ↦ ?_, fun h' ↦ LocallyConstant.ext fun _ ↦ h'⟩ h
  obtain ⟨P⟩ : Nonempty (PrimeSpectrum q.ring) := inferInstance
  exact DFunLike.congr_fun (F := LocallyConstant (q.locus ∅) _) h' ⟨P, fun _ h ↦ h.elim⟩

/-- The constant section one, as a map from the free sheaf. -/
def chartUnit (q : Chart S F) (b : ℤ) :
    Sheaf.freeYoneda (etaleTopology S F) q (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ]) ⟶ constantSheaf F ℓ ∅ b :=
  sectionEquiv.symm (unitSection q b)

theorem sectionEquiv_chartUnit (q : Chart S F) (b : ℤ) :
    sectionEquiv (chartUnit (ℓ := ℓ) q b) = unitSection q b :=
  AddEquiv.apply_symm_apply _ _

theorem freeYonedaMap_comp_chartUnit {f : p ⟶ q} (hf : f.power = 0) (b : ℤ) :
    freeYonedaMap f ≫ chartUnit (ℓ := ℓ) q b = chartUnit p b := by
  refine sectionEquiv.injective ?_
  rw [sectionEquiv_freeYonedaMap_comp, sectionEquiv_chartUnit, sectionEquiv_chartUnit,
    map_unitSection, hf, zpow_zero, Units.val_one, one_smul]

/-- The inverse image of the constant section one for a smooth map. -/
theorem freePullback_comp_map_chartUnit {φ : Map S T} {hφ : φ.IsSmooth} {q : Chart T F}
    {g : (chartMap hφ).obj p ⟶ q} (hg : g.power = 0) (b : ℤ) :
    freePullback ℤ_[ℓ] g ≫ (inverseImage hφ ℤ_[ℓ]).map (chartUnit q b) ≫
      (constantIso F hφ ℓ b).hom = chartUnit p b := by
  refine sectionEquiv.injective ?_
  rw [← Category.assoc, sectionEquiv_comp, sectionEquiv_freePullback_comp, sectionEquiv_chartUnit,
    sectionEquiv_chartUnit, map_unitSection, hg, zpow_zero, Units.val_one, one_smul]
  rfl

end FurtherNotions.WebsterWilliamson
