import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.TorsionMap
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.TorsionUnits

/-!
# Maps of locally constant functions

Homomorphisms of the functions on charts that depend naturally on another chart induce maps of the
locally constant functions. On the roots of unity these are the maps of torsion cocycles.

## Main definitions

* `WebsterWilliamson.QuotientStack.ChartAlgHom.functionMap`: the map of locally constant functions.

## Main results

* `WebsterWilliamson.QuotientStack.ChartAlgHom.cyclesMap_comp_cocycleFunction`
-/

open CategoryTheory Opposite StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.QuotientStack

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F]

theorem cocycleFunction_rootCocycles {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] [IsAlgClosed F]
    {Z : Set (SemiInvariant S)} (J : UnitsResolution.{0, 0} k) (b : ℤ) {p : Chart S F}
    (x : PowerTorsion ℓ p.level (Additive (p.locusRing Z)ˣ)) :
    (cocycleFunction F ℓ Z J b).hom.app (op p) (rootCocycles ℓ p.level J _ x) =
      rootFunction ℓ Z p x :=
  congrArg (rootFunction ℓ Z p) (LinearEquiv.symm_apply_apply _ x)

namespace ChartAlgHom

variable {D : Type*} [Category* D] {v : D ⥤ Chart S F} {w : D ⥤ Chart T F}
  (φ : ChartAlgHom v w)

/-- The map of spectra. -/
def spectrumMap (p : D) : C((w.obj p).locus ∅, (v.obj p).locus ∅) where
  toFun P := ⟨P.1.comap (φ.algHom p).toRingHom, fun _ h ↦ h.elim⟩
  continuous_toFun :=
    ((PrimeSpectrum.continuous_comap _).comp continuous_subtype_val).subtype_mk _

theorem spectrumMap_locusMap {p q : D} (f : p ⟶ q) (P : (w.obj p).locus ∅) :
    φ.spectrumMap q (Chart.locusMap ∅ (w.map f) P) =
      Chart.locusMap ∅ (v.map f) (φ.spectrumMap p P) :=
  Subtype.ext (congrArg (fun g : _ →ₐ[k] _ ↦ P.1.comap g.toRingHom) (φ.algHom_comp f)).symm

section Function

variable {R : Type} [CommRing R] (M : ℕᵒᵖ ⥤ ModuleCat.{0} R) (θ : Aut M)

/-- The map of values. -/
abbrev levelMap (p : D) : M.obj (op (v.obj p).level) ⟶ M.obj (op (w.obj p).level) :=
  M.map (homOfLE (φ.level_eq p).le).op

theorem levelMap_valueMap {p q : D} (f : p ⟶ q) :
    φ.levelMap M q ≫ valueMap M θ (w.map f) = valueMap M θ (v.map f) ≫ φ.levelMap M p := by
  rw [valueMap, valueMap, φ.power_eq, Category.assoc, ← NatTrans.naturality,
    ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
  rfl

/-- The map of the presheaves of locally constant functions. -/
def functionMap :
    v.op ⋙ locallyConstantPresheaf F M θ ∅ ⟶ w.op ⋙ locallyConstantPresheaf F M θ ∅ where
  app p := ModuleCat.ofHom ((LocallyConstant.mapₗ R (φ.levelMap M p.unop).hom).comp
    (LocallyConstant.comapₗ R (φ.spectrumMap p.unop)))
  naturality p q f := ModuleCat.hom_ext <| LinearMap.ext fun
    (s : LocallyConstant ((v.obj p.unop).locus ∅) (M.obj (op (v.obj p.unop).level))) ↦
      LocallyConstant.ext fun P ↦ by
        refine Eq.trans ?_ (congrArg
          (fun Q ↦ valueMap M θ (w.map f.unop) (φ.levelMap M p.unop (s Q)))
            (φ.spectrumMap_locusMap f.unop P)).symm
        exact (ConcreteCategory.congr_hom (φ.levelMap_valueMap M θ f.unop) _).symm

end Function

section Roots

variable {ℓ : ℕ} [Fact ℓ.Prime] (J : UnitsResolution.{0, 0} k)

/-- The map of roots of unity. -/
abbrev rootMap (p : D) :
    PowerTorsion ℓ (v.obj p).level (Additive ((v.obj p).locusRing ∅)ˣ) →ₗ[ℤ_[ℓ]]
      PowerTorsion ℓ (w.obj p).level (Additive ((w.obj p).locusRing ∅)ˣ) :=
  PowerTorsion.map (φ.level_eq p).le (Units.map (φ.locusAlgHom p).toMonoidHom).toAdditive

theorem torsionApp_rootCocycles (p : D)
    (x : PowerTorsion ℓ (v.obj p).level (Additive ((v.obj p).locusRing ∅)ˣ)) :
    φ.torsionApp J.toFlasqueComplex 0 p (rootCocycles ℓ _ J _ x).1 =
      (rootCocycles ℓ _ J _ (φ.rootMap p x)).1 := by
  have h : (J.map 0 (φ.locusAlgHom p)).comp (J.ε _) =
      (J.ε _).comp (Units.map (φ.locusAlgHom p).toMonoidHom).toAdditive :=
    AddMonoidHom.ext fun c ↦ J.map_ε (φ.locusAlgHom p) c.toMul
  rw [coe_rootCocycles, coe_rootCocycles, torsionApp, PowerTorsion.map_map, PowerTorsion.map_map, h]

variable [NeZero (ℓ : k)] [IsAlgClosed F]
  (hφ : ∀ p (c : F), φ.algHom p (algebraMap F _ c) = algebraMap F _ c)

include hφ in
theorem rootIndex_rootMap (p : D)
    (x : PowerTorsion ℓ (v.obj p).level (Additive ((v.obj p).locusRing ∅)ˣ))
    (P : (w.obj p).locus ∅) : rootIndex P (φ.rootMap p x) =
      φ.levelMap (localCohomology.ringModIdeals (localCohomology.idealPowersDiagram
        (Ideal.span {(ℓ : ℤ_[ℓ])}))) p (rootIndex (φ.spectrumMap p P) x) := by
  obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective _ (rootIndex (φ.spectrumMap p P) x)
  rw [← hr]
  refine (rootIndex_eq_mk_iff P _ r).2 ?_
  let ρ : (v.obj p).ring ⧸ (φ.spectrumMap p P).1.asIdeal →+* (w.obj p).ring ⧸ P.1.asIdeal :=
    Ideal.quotientMap _ (φ.algHom p).toRingHom le_rfl
  have h := congrArg ρ ((rootIndex_eq_mk_iff _ x r).1 hr.symm)
  have hx : (φ.rootMap p x).val = (Units.map (φ.locusAlgHom p).toMonoidHom).toAdditive x.val := by
    rw [PowerTorsion.val_map, φ.level_eq, Nat.sub_self, pow_zero, one_smul]
  have hr' : (r • rootOfUnity k F ℓ (w.obj p).level).val =
      (r • rootOfUnity k F ℓ (v.obj p).level).val :=
    congrArg (fun m ↦ (r • rootOfUnity k F ℓ m).val) (φ.level_eq p)
  rw [hx, hr']
  refine Eq.trans ?_ (h.trans (congrArg (Ideal.Quotient.mk _) (hφ p _)))
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective x.val.toMul.val
  change Ideal.Quotient.factor _ (φ.locusAlgHom p x.val.toMul.val) = ρ _
  rw [← ha]
  rfl

include hφ in
/-- The maps of torsion cocycles and of locally constant functions agree. -/
theorem cyclesMap_comp_cocycleFunction (b : ℤ) :
    φ.cyclesMap J.toFlasqueComplex 0 ((isUnit_natCard k ℓ).unit ^ (1 - b)) ≫
        Functor.whiskerLeft w.op (cocycleFunction F ℓ ∅ J b).hom =
      Functor.whiskerLeft v.op (cocycleFunction F ℓ ∅ J b).hom ≫ φ.functionMap _ _ := by
  refine NatTrans.ext (funext fun p ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_))
  obtain ⟨x, rfl⟩ :=
    (rootCocycles ℓ (v.obj p.unop).level J ((v.obj p.unop).locusRing ∅)).surjective x
  refine (congrArg ((cocycleFunction F ℓ ∅ J b).hom.app (op (w.obj p.unop)))
    (Subtype.ext (φ.torsionApp_rootCocycles J p.unop x))).trans
      ((cocycleFunction_rootCocycles ..).trans ?_)
  refine Eq.trans ?_ (congrArg ((φ.functionMap _ (scalarAut _
    ((isUnit_natCard k ℓ).unit ^ (-b)))).app p) (cocycleFunction_rootCocycles J b x)).symm
  exact LocallyConstant.ext (φ.rootIndex_rootMap hφ p.unop x)

end Roots

end ChartAlgHom

end WebsterWilliamson.QuotientStack
