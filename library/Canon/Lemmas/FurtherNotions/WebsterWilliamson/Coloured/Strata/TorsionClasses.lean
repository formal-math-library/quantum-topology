import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.ClosedRings
import Canon.Lemmas.StatementNotions.EtaleCohomology.Cartan.TorsionValues
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.ChernClasses

/-!
# Classes of torsion cocycles on charts

The torsion elements of a resolution of the units compute the cohomology of the constant sheaf on
the charts of a quotient stack and on their closed subschemes. So each torsion cocycle has a class,
and the classes are compatible with restrictions, with inverse images for smooth maps and with the
restriction to closed substacks.

## Main definitions

* `FurtherNotions.WebsterWilliamson.IsClassOf`: the class of a torsion cocycle on a chart.
* `WebsterWilliamson.QuotientStack.Equations.IsClassOf`: the class of a torsion cocycle on the
  closed subscheme of a chart.

## Main results

* `FurtherNotions.WebsterWilliamson.isClassOf_zero_iff`, `closed_zero_iff`: the torsion cocycles with
  class zero.
* `FurtherNotions.WebsterWilliamson.IsClassOf.map`, `IsClassOf.mapExactFunctor`,
  `IsClassOf.restriction`: restriction to charts, to the source of smooth maps and to closed
  substacks.
-/

universe w

open CategoryTheory Opposite Abelian WebsterWilliamson QuotientStack StatementNotions.EtaleCohomology
open _root_.StatementNotions.WebsterWilliamson Charts

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section Value

variable {k : Type} [Field k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F] {ℓ : ℕ}
  {J : FlasqueComplex.{0, 0} k} {n : ℕ} {p : Chart S F} {q : Chart T F}

variable (J n p) in
/-- The torsion elements of a flasque complex on a chart without equations, as elements on the
chart. -/
def torsionValue : PowerTorsion ℓ p.level (J.obj n (p.locusRing ∅)) →+ J.obj n p.ring :=
  (J.map n (p.emptyEquiv.symm : _ →ₐ[k] _)).comp PowerTorsion.val

theorem map_torsionValue (s : PowerTorsion ℓ p.level (J.obj n (p.locusRing ∅))) :
    J.map n (p.emptyEquiv : _ →ₐ[k] _) (torsionValue J n p s) = s.val := by
  refine (J.map_comp ..).symm.trans ?_
  rw [AlgEquiv.comp_symm, J.map_id]

theorem injective_torsionValue : Function.Injective (torsionValue J n p (ℓ := ℓ)) := fun s t h ↦
  PowerTorsion.ext ((map_torsionValue s).symm.trans ((congrArg _ h).trans (map_torsionValue t)))

theorem exists_torsionValue_eq_iff {c : J.obj n p.ring} :
    (∃ s, torsionValue J n p (ℓ := ℓ) s = c) ↔ ℓ ^ p.level • c = 0 := by
  constructor
  · rintro ⟨s, rfl⟩
    exact (map_nsmul (J.map n _) _ _).symm.trans ((congrArg _ s.pow_smul_val).trans (map_zero _))
  · intro hc
    refine ⟨.mk (J.map n (p.emptyEquiv : _ →ₐ[k] _) c) (by rw [← map_nsmul, hc, map_zero]),
      (J.map_comp ..).symm.trans ?_⟩
    rw [AlgEquiv.symm_comp, J.map_id]

theorem d_torsionValue [Fact ℓ.Prime] (s : PowerTorsion ℓ p.level (J.obj n (p.locusRing ∅))) :
    torsionValue J (n + 1) p (PowerTorsion.map le_rfl (J.d n _) s) =
      J.d n _ (torsionValue J n p s) :=
  (congrArg (J.map (n + 1) _) (PowerTorsion.val_map_rfl _ s)).trans (J.d_map ..).symm

theorem torsionValue_eq_map {f : p.ring →ₐ[k] q.ring} {g : p.locusRing ∅ →ₐ[k] q.locusRing ∅}
    (hf : ∀ a, g (p.emptyEquiv a) = q.emptyEquiv (f a))
    {s : PowerTorsion ℓ p.level (J.obj n (p.locusRing ∅))}
    {s' : PowerTorsion ℓ q.level (J.obj n (q.locusRing ∅))} (h : s'.val = J.map n g s.val) :
    torsionValue J n q s' = J.map n f (torsionValue J n p s) := by
  have e : (q.emptyEquiv.symm : _ →ₐ[k] _).comp (g.comp (p.emptyEquiv : _ →ₐ[k] _)) = f :=
    AlgHom.ext fun a ↦ (congrArg _ (hf a)).trans (q.emptyEquiv.symm_apply_apply _)
  rw [← e, J.map_comp, J.map_comp, map_torsionValue, ← h]
  rfl

theorem torsionValue_torsionApp [Fintype k] [Algebra.IsAlgebraic k F] [Fact ℓ.Prime] {D : Type*}
    [Category* D] {v : D ⥤ Chart S F} {w : D ⥤ Chart T F} (φ : ChartAlgHom v w) {p : D}
    (s : PowerTorsion ℓ (v.obj p).level (J.obj n ((v.obj p).locusRing ∅))) :
    torsionValue J n (w.obj p) (φ.torsionApp J n p s) =
      J.map n (φ.algHom p) (torsionValue J n (v.obj p) s) :=
  torsionValue_eq_map (g := φ.locusAlgHom p) (fun _ ↦ rfl) (by
    rw [ChartAlgHom.torsionApp, PowerTorsion.val_map, φ.level_eq, Nat.sub_self, pow_zero, one_smul])

end Value

variable {k : Type} [Field k] [Fintype k] {S S' : QuotientStack k} {F : Type} [Field F]
  [Algebra k F] [Algebra.IsAlgebraic k F]

/-- The functions on the charts of the source of a smooth map, as functions on charts of the
target. -/
def chartMapHom {φ : Map S' S} (hφ : φ.IsSmooth) :
    ChartAlgHom (chartMap (F := F) hφ) (𝟭 (Chart S' F)) where
  algHom p := .id k p.ring
  level_eq _ := rfl
  power_eq _ := rfl
  algHom_comp _ := rfl

theorem chartMapHom_algebraMap {φ : Map S' S} (hφ : φ.IsSmooth) (p : Chart S' F) (c : F) :
    (chartMapHom hφ).algHom p (algebraMap F _ c) = algebraMap F _ c := rfl

variable [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] (J : UnitsResolution.{0, 0} k)
  (b : ℤ)

variable (S F ℓ) in
/-- The resolution of a twist of the constant sheaf by torsion sheaves. -/
def constantResolution : RightResolution (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))
    (constantSheaf F ℓ ∅ b) :=
  (torsionResolution S F ∅ _ J).ofIso (asIso (cocycleFunction F ℓ ∅ J b))

section Maps

variable {J b}

theorem constantResolution_ι_cocycleFunction {p : Chart S F} (x : (torsionCycles S F ∅
    ((isUnit_natCard k ℓ).unit ^ (1 - b)) J.toFlasqueComplex 0).obj.obj (op p)) :
    (constantResolution S F ℓ J b).ι.hom.app (op p) ((cocycleFunction F ℓ ∅ J b).hom.app (op p) x) =
      (kernelSheafι (torsionDifferential S F ∅ _ J.toFlasqueComplex 0)).hom.app (op p) x :=
  congr(($(IsIso.hom_inv_id_assoc (cocycleFunction F ℓ ∅ J b) (kernelSheafι _))).hom.app (op p) x)

theorem surjective_cocycleFunction (p : Chart S F) :
    Function.Surjective ((cocycleFunction F ℓ ∅ J b).hom.app (op p)) := by
  have : IsIso (cocycleFunction (S := S) F ℓ ∅ J b).hom :=
    inferInstanceAs (IsIso ((sheafToPresheaf _ _).map (cocycleFunction F ℓ ∅ J b)))
  exact ((ConcreteCategory.isIso_iff_bijective ((cocycleFunction F ℓ ∅ J b).hom.app (op p))).1
    inferInstance).2

theorem torsionApp_constantResolution_ι {D : Type*} [Category* D] {v : D ⥤ Chart S F}
    {w : D ⥤ Chart S' F} (φ : ChartAlgHom v w)
    (hφ : ∀ p (c : F), φ.algHom p (algebraMap F _ c) = algebraMap F _ c) (p : D)
    (t : (constantSheaf F ℓ ∅ b).obj.obj (op (v.obj p))) :
    φ.torsionApp J.toFlasqueComplex 0 p ((constantResolution S F ℓ J b).ι.hom.app _ t) =
      (constantResolution S' F ℓ J b).ι.hom.app (op (w.obj p)) ((φ.functionMap _
        (scalarAut _ ((isUnit_natCard k ℓ).unit ^ (-b)))).app (op p) t) := by
  obtain ⟨x, rfl⟩ := surjective_cocycleFunction (J := J) (v.obj p) t
  have h := congr($(φ.cyclesMap_comp_cocycleFunction (ℓ := ℓ) J hφ b).app (op p) x)
  refine (congrArg (φ.torsionApp J.toFlasqueComplex 0 p)
    (constantResolution_ι_cocycleFunction x)).trans ?_
  refine Eq.trans ?_ (congrArg ((constantResolution S' F ℓ J b).ι.hom.app (op (w.obj p))) h)
  exact (constantResolution_ι_cocycleFunction (F := F) (ℓ := ℓ)
    ((φ.cyclesMap J.toFlasqueComplex 0 _).app (op p) x)).symm

end Maps

/-- The values of maps from the free sheaf of a chart to the torsion sheaves. -/
def chartValues (p : Chart S F) : (constantResolution S F ℓ J b).TorsionValues
    (Sheaf.freeYoneda (etaleTopology S F) p (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ])) J.toFlasqueComplex
      (ℓ ^ p.level) p.ring where
  value n := (torsionValue J.toFlasqueComplex n p).comp sectionEquiv.toAddMonoidHom
  injective_value _ _ _ h := sectionEquiv.injective (injective_torsionValue h)
  exists_value_eq_iff {n c} := by
    refine Iff.trans ⟨?_, ?_⟩ exists_torsionValue_eq_iff
    · rintro ⟨z, hz⟩
      exact ⟨sectionEquiv z, hz⟩
    · rintro ⟨s, hs⟩
      obtain ⟨z, rfl⟩ := (sectionEquiv (X := p)
        (F := (constantResolution S F ℓ J b).X n)).surjective s
      exact ⟨z, hs⟩
  value_comp_d {n} z := (congrArg (torsionValue J.toFlasqueComplex (n + 1) p)
    (sectionEquiv_comp z _)).trans (d_torsionValue (sectionEquiv z))

/-- The values of maps from the free sheaf of a chart to the torsion sheaves of a closed
substack. -/
def _root_.WebsterWilliamson.QuotientStack.Equations.chartValues (E : Equations S) (p : Chart S F) :
    ((constantResolution E.closedStack F ℓ J b).map (E.directImage F ℤ_[ℓ])).TorsionValues
      (Sheaf.freeYoneda (etaleTopology S F) p (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ])) J.toFlasqueComplex
        (ℓ ^ p.level) ((E.closedChart F).obj p).ring where
  value n := (torsionValue J.toFlasqueComplex n ((E.closedChart F).obj p)).comp
    sectionEquiv.toAddMonoidHom
  injective_value _ _ _ h := sectionEquiv.injective
    (injective_torsionValue (p := (E.closedChart F).obj p) h)
  exists_value_eq_iff {n c} := by
    refine Iff.trans ⟨?_, ?_⟩ exists_torsionValue_eq_iff
    · rintro ⟨z, hz⟩
      exact ⟨sectionEquiv z, hz⟩
    · rintro ⟨s, hs⟩
      obtain ⟨z, rfl⟩ := (sectionEquiv (X := p) (F := (E.directImage F ℤ_[ℓ]).obj
        ((constantResolution _ F ℓ J b).X n))).surjective s
      exact ⟨z, hs⟩
  value_comp_d {n} z := (congrArg (torsionValue J.toFlasqueComplex (n + 1) _)
    (sectionEquiv_comp z _)).trans (d_torsionValue (p := (E.closedChart F).obj p) (sectionEquiv z))

variable [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  {J b} {n : ℕ} {p q : Chart S F}

variable (J) in
/-- The extension `x` belongs to the torsion cocycle `c` on the chart. -/
def IsClassOf (c : J.obj n p.ring) (x : Ext (Sheaf.freeYoneda (etaleTopology S F) p
    (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ])) (constantSheaf F ℓ ∅ b) n) : Prop :=
  (chartValues J b p).IsClass c x

variable (J) in
/-- The extension `x` belongs to the torsion cocycle `c` on the closed subscheme of the chart. -/
def _root_.WebsterWilliamson.QuotientStack.Equations.IsClassOf (E : Equations S)
    (c : J.obj n ((E.closedChart F).obj p).ring) (x : Ext (Sheaf.freeYoneda (etaleTopology S F) p
      (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ])) ((E.directImage F ℤ_[ℓ]).obj (constantSheaf F ℓ ∅ b)) n) : Prop :=
  (E.chartValues J b p).IsClass c x

variable {E : Equations S} {c c' : J.obj n p.ring} {x x' : Ext (Sheaf.freeYoneda
  (etaleTopology S F) p (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ])) (constantSheaf F ℓ ∅ b) n}
  {z z' : J.obj n ((E.closedChart F).obj p).ring} {y y' : Ext (Sheaf.freeYoneda (etaleTopology S F)
    p (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ])) ((E.directImage F ℤ_[ℓ]).obj (constantSheaf F ℓ ∅ b)) n}

theorem IsClassOf.smul_eq_zero (h : IsClassOf J c x) : ℓ ^ p.level • c = 0 ∧ J.d n _ c = 0 :=
  ⟨RightResolution.TorsionValues.IsClass.smul_eq_zero (h := chartValues J b p) h,
    RightResolution.TorsionValues.IsClass.d_eq_zero (h := chartValues J b p) h⟩

/-- A torsion cocycle has only one class. -/
theorem IsClassOf.unique (h : IsClassOf J c x) (h' : IsClassOf J c x') : x = x' :=
  RightResolution.TorsionValues.IsClass.unique (h := chartValues J b p) h h'

/-- Every torsion cocycle has a class. -/
theorem exists_isClassOf_of_smul_eq_zero (hc : ℓ ^ p.level • c = 0) (hc' : J.d n _ c = 0) :
    ∃ x : Ext (Sheaf.freeYoneda (etaleTopology S F) p (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ]))
      (constantSheaf F ℓ ∅ b) n, IsClassOf J c x :=
  RightResolution.TorsionValues.exists_isClass_of_smul_eq_zero (h := chartValues J b p) hc hc'

/-- Every extension belongs to a torsion cocycle. -/
theorem exists_isClassOf (x : Ext (Sheaf.freeYoneda (etaleTopology S F) p
    (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ])) (constantSheaf F ℓ ∅ b) n) : ∃ c, IsClassOf J c x :=
  RightResolution.TorsionValues.exists_isClass (h := chartValues J b p)
    (fun _ _ ↦ ext_freeYoneda_torsionSheaf_eq_zero) x

theorem IsClassOf.add (h : IsClassOf J c x) (h' : IsClassOf J c' x') :
    IsClassOf J (c + c') (x + x') :=
  RightResolution.TorsionValues.IsClass.add (h := chartValues J b p) h h'

theorem IsClassOf.zsmul (h : IsClassOf J c x) (m : ℤ) : IsClassOf J (m • c) (m • x) :=
  RightResolution.TorsionValues.IsClass.zsmul (h := chartValues J b p) h m

/-- The torsion cocycles with class zero are the coboundaries of torsion elements. -/
theorem isClassOf_zero_iff :
    IsClassOf J c (0 : Ext (Sheaf.freeYoneda (etaleTopology S F) p (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ]))
      (constantSheaf F ℓ ∅ b) n) ↔ J.IsTorsionBoundary (ℓ ^ p.level) n c :=
  RightResolution.TorsionValues.isClass_zero_iff (h := chartValues J b p)
    fun _ _ ↦ ext_freeYoneda_torsionSheaf_eq_zero

/-- The restriction along a morphism that keeps the scalars and the level. -/
theorem IsClassOf.map (h : IsClassOf J c x) (f : q ⟶ p) (hf : f.power = 0)
    (hf' : q.level = p.level) : IsClassOf J (J.map n f.algHom c)
      ((Ext.mk₀ (freeYonedaMap f)).comp x (zero_add n)) := by
  refine RightResolution.TorsionValues.IsClass.precomp (h := chartValues J b p) h
    (h' := chartValues J b q) fun z ↦ ?_
  refine (congrArg (torsionValue J.toFlasqueComplex n q)
    (sectionEquiv_freeYonedaMap_comp f z)).trans ?_
  exact torsionValue_eq_map (g := Chart.locusAlgHom ∅ f) (fun _ ↦ rfl)
    (val_torsionRestriction_of_power_eq J.toFlasqueComplex _ hf hf' (sectionEquiv z))

section Closed

theorem _root_.WebsterWilliamson.QuotientStack.Equations.IsClassOf.smul_eq_zero
    (h : E.IsClassOf J z y) : ℓ ^ p.level • z = 0 ∧ J.d n _ z = 0 :=
  ⟨RightResolution.TorsionValues.IsClass.smul_eq_zero (h := E.chartValues J b p) h,
    RightResolution.TorsionValues.IsClass.d_eq_zero (h := E.chartValues J b p) h⟩

theorem _root_.WebsterWilliamson.QuotientStack.Equations.IsClassOf.add (h : E.IsClassOf J z y)
    (h' : E.IsClassOf J z' y') : E.IsClassOf J (z + z') (y + y') :=
  RightResolution.TorsionValues.IsClass.add (h := E.chartValues J b p) h h'

theorem _root_.WebsterWilliamson.QuotientStack.Equations.IsClassOf.zsmul (h : E.IsClassOf J z y)
    (m : ℤ) : E.IsClassOf J (m • z) (m • y) :=
  RightResolution.TorsionValues.IsClass.zsmul (h := E.chartValues J b p) h m

/-- A torsion cocycle on the closed subscheme has only one class. -/
theorem _root_.WebsterWilliamson.QuotientStack.Equations.IsClassOf.unique (h : E.IsClassOf J z y)
    (h' : E.IsClassOf J z y') : y = y' :=
  RightResolution.TorsionValues.IsClass.unique (h := E.chartValues J b p) h h'

/-- The restriction along a morphism that keeps the scalars and the level. -/
theorem _root_.WebsterWilliamson.QuotientStack.Equations.IsClassOf.map (h : E.IsClassOf J z y)
    (f : q ⟶ p) (hf : f.power = 0) (hf' : q.level = p.level) :
    E.IsClassOf J (J.map n (E.closedAlgHom f) z)
      ((Ext.mk₀ (freeYonedaMap f)).comp y (zero_add n)) := by
  refine RightResolution.TorsionValues.IsClass.precomp (h := E.chartValues J b p) h
    (h' := E.chartValues J b q) fun z ↦ ?_
  refine (congrArg (torsionValue J.toFlasqueComplex n ((E.closedChart F).obj q))
    (sectionEquiv_freeYonedaMap_comp f z)).trans ?_
  exact torsionValue_eq_map (g := Chart.locusAlgHom ∅ ((E.closedChart F).map f)) (fun _ ↦ rfl)
    (val_torsionRestriction_of_power_eq (f := (E.closedChart F).map f) J.toFlasqueComplex _ hf hf'
      (sectionEquiv z))

variable (E)

/-- Every extension belongs to a torsion cocycle on the closed subscheme. -/
theorem exists_isClassOf_closed (y : Ext (Sheaf.freeYoneda (etaleTopology S F) p
    (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ])) ((E.directImage F ℤ_[ℓ]).obj (constantSheaf F ℓ ∅ b)) n) :
    ∃ z, E.IsClassOf J z y :=
  RightResolution.TorsionValues.exists_isClass (h := E.chartValues J b p)
    (fun _ _ ↦ E.ext_directImage_torsionSheaf_eq_zero) y

/-- The torsion cocycles with class zero on the closed subscheme are the coboundaries of torsion
elements. -/
theorem closed_zero_iff :
    E.IsClassOf J z (0 : Ext (Sheaf.freeYoneda (etaleTopology S F) p (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ]))
      ((E.directImage F ℤ_[ℓ]).obj (constantSheaf F ℓ ∅ b)) n) ↔
        J.IsTorsionBoundary (ℓ ^ p.level) n z :=
  RightResolution.TorsionValues.isClass_zero_iff (h := E.chartValues J b p)
    fun _ _ ↦ E.ext_directImage_torsionSheaf_eq_zero

/-- The restriction to a closed substack. -/
theorem IsClassOf.restriction (h : IsClassOf J c x) :
    E.IsClassOf J (p := p) (J.map n (Ideal.Quotient.mkₐ k (E.ideal p.point)) c)
      (x.comp (Ext.mk₀ (E.restriction F _ _)) (add_zero n)) := by
  let φ (n : ℕ) : (constantResolution S F ℓ J b).X n ⟶
      ((constantResolution E.closedStack F ℓ J b).map (E.directImage F ℤ_[ℓ])).X n :=
    ⟨(E.closedHom F).torsionMap J.toFlasqueComplex n _⟩
  refine RightResolution.TorsionValues.IsClass.postcomp (h := chartValues J b p) h
    (h' := E.chartValues J b p) (φ := φ) (fun n ↦ ?_) ?_ fun z ↦ ?_
  · refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦ ModuleCat.hom_ext
      (LinearMap.ext fun x ↦ ?_)))
    exact (E.closedHom F).d_torsionApp J.toFlasqueComplex n p.unop x
  · refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦ ModuleCat.hom_ext
      (LinearMap.ext fun x ↦ ?_)))
    exact torsionApp_constantResolution_ι (E.closedHom F) (fun _ _ ↦ rfl) p.unop x
  · refine (congrArg (torsionValue J.toFlasqueComplex n ((E.closedChart F).obj p))
      (sectionEquiv_comp z (φ n))).trans ?_
    exact torsionValue_torsionApp (E.closedHom F) _

end Closed

/-- The inverse image for a smooth map. -/
theorem IsClassOf.mapExactFunctor {φ : Map S' S} (hφ : φ.IsSmooth) {p : Chart S' F}
    {c : J.obj n ((chartMap hφ).obj p).ring} {x : Ext (Sheaf.freeYoneda (etaleTopology S F)
      ((chartMap hφ).obj p) (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ])) (constantSheaf F ℓ ∅ b) n}
    (h : IsClassOf J c x)
    {η : Sheaf.freeYoneda (etaleTopology S' F) p (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ]) ⟶
      (inverseImage hφ ℤ_[ℓ]).obj (Sheaf.freeYoneda (etaleTopology S F)
        ((chartMap hφ).obj p) (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ]))}
    (hη : sectionEquiv η = sectionEquiv (𝟙 (Sheaf.freeYoneda (etaleTopology S F)
        ((chartMap hφ).obj p) (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ])))) :
    IsClassOf J (p := p) c ((Ext.mk₀ η).comp ((x.mapExactFunctor (inverseImage hφ ℤ_[ℓ])).comp
      (Ext.mk₀ (constantIso F hφ ℓ b).hom) (add_zero n)) (zero_add n)) := by
  let φ (n : ℕ) : (inverseImage hφ ℤ_[ℓ]).obj ((constantResolution S F ℓ J b).X n) ⟶
      (constantResolution S' F ℓ J b).X n :=
    ⟨(chartMapHom hφ).torsionMap J.toFlasqueComplex n _⟩
  refine RightResolution.TorsionValues.IsClass.mapExactFunctor (h := chartValues J b _) h
    (h' := chartValues J b p) (φ := φ) (g := id) (fun n ↦ ?_) ?_ fun z ↦ ?_
  · refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦ ModuleCat.hom_ext
      (LinearMap.ext fun x ↦ ?_)))
    exact (chartMapHom hφ).d_torsionApp J.toFlasqueComplex n p.unop x
  · refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦ ModuleCat.hom_ext
      (LinearMap.ext fun x ↦ ?_)))
    refine (torsionApp_constantResolution_ι (chartMapHom hφ) (chartMapHom_algebraMap hφ) p.unop
      x).trans ?_
    refine congrArg ((constantResolution S' F ℓ J b).ι.hom.app p) (LocallyConstant.ext fun P ↦ ?_)
    exact ConcreteCategory.congr_hom ((localCohomology.ringModIdeals
      (localCohomology.idealPowersDiagram (Ideal.span {(ℓ : ℤ_[ℓ])}))).map_id _) _
  · have h₁ : sectionEquiv (η ≫ (inverseImage hφ ℤ_[ℓ]).map z ≫ φ n) =
        (chartMapHom hφ).torsionApp J.toFlasqueComplex n p (sectionEquiv z) := by
      refine (sectionEquiv_comp η _).trans (congrArg ((φ n).hom.app (op p)) ?_)
      refine (congrArg (z.hom.app (op ((chartMap hφ).obj p))) hη).trans ?_
      rw [← sectionEquiv_comp, Category.id_comp]
    refine (congrArg (torsionValue J.toFlasqueComplex n p) h₁).trans ?_
    exact (torsionValue_torsionApp (chartMapHom hφ) _).trans (J.map_id n _)

end FurtherNotions.WebsterWilliamson
