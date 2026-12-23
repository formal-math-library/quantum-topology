import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.FreeMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.FibreCharts
import Canon.Lemmas.StatementNotions.EtaleCohomology.Cartan.CocycleClasses

/-!
# Extensions by the kernel of the restriction to a closed substack

Let the fibre products of a map of quotient stacks with the charts of the target be products with
smooth schemes. The roots of unity on the source restrict to a closed substack that comes from the
target. Every extension of the free sheaf of a fibre product by the kernel vanishes over an étale
neighbourhood of each point of the closed substack.

## Main definitions

* `WebsterWilliamson.QuotientStack.torsionElement`: maps from free sheaves as torsion elements.
* `WebsterWilliamson.QuotientStack.Equations.closedTorsion` and
  `WebsterWilliamson.QuotientStack.Equations.closedCycles`: restriction to a closed substack.

## Main results

* `WebsterWilliamson.QuotientStack.Equations.exists_isEtale_ext_eq_zero`
-/

universe w

open CategoryTheory Limits Opposite Abelian StatementNotions.EtaleCohomology
open StatementNotions.WebsterWilliamson

noncomputable section

namespace StatementNotions.EtaleCohomology.RightResolution

variable {C : Type*} [Category* C] [Abelian C] [HasExt.{w} C] {L P : C} {K : RightResolution L}
  {n : ℕ}

/-- The class of a coboundary is zero. -/
theorem cocycleClass_eq_zero {a : P ⟶ K.X (n + 1)} {ha : a ≫ K.d (n + 1) = 0} {t : P ⟶ K.X n}
    (h : t ≫ K.d n = a) : cocycleClass (n + 1) K a ha = 0 := by
  subst h
  exact cocycleClass_comp_d t

/-- Cocycles that differ by a coboundary have the same class. -/
theorem cocycleClass_eq_of_sub_eq {a b : P ⟶ K.X (n + 1)} {ha : a ≫ K.d (n + 1) = 0}
    {hb : b ≫ K.d (n + 1) = 0} {t : P ⟶ K.X n} (h : t ≫ K.d n = a - b) :
    cocycleClass (n + 1) K a ha = cocycleClass (n + 1) K b hb := by
  obtain rfl : b + t ≫ K.d n = a := eq_sub_iff_add_eq'.1 h
  exact (cocycleClass_add hb (by rw [Category.assoc, K.d_d, comp_zero])).trans
    ((congrArg _ (cocycleClass_comp_d t)).trans (add_zero _))

end StatementNotions.EtaleCohomology.RightResolution

namespace WebsterWilliamson.QuotientStack

open Chart

section

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] {u : ℤ_[ℓ]ˣ} {J : FlasqueComplex.{0, 0} k}
  {n : ℕ}

section

variable {Z : Set (SemiInvariant S)} {p q : Chart S F}

theorem val_torsionRestriction_of_eq {f : p ⟶ q} (hp : f.power = 0) (hl : p.level = q.level)
    (x : PowerTorsion ℓ q.level (J.obj n (q.locusRing Z))) :
    (torsionRestriction Z J n u f x).val = J.map n (Chart.locusAlgHom Z f) x.val := by
  rw [torsionRestriction, hp, zpow_zero, Units.val_one, one_smul, PowerTorsion.val_map, hl,
    Nat.sub_self, pow_zero, one_smul]

/-- The torsion element that belongs to a map from a free sheaf. -/
def torsionElement : (Sheaf.freeYoneda (etaleTopology S F) p (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ]) ⟶
    torsionSheaf S F Z J n u) ≃+ PowerTorsion ℓ p.level (J.obj n (p.locusRing Z)) :=
  sectionEquiv

theorem val_torsionElement_comp (z : Sheaf.freeYoneda (etaleTopology S F) p
      (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ]) ⟶ torsionSheaf S F Z J n u) :
    (torsionElement (z ≫ torsionDifferential S F Z u J n)).val = J.d n _ (torsionElement z).val :=
  (congrArg PowerTorsion.val (sectionEquiv_comp z _)).trans (PowerTorsion.val_map_rfl _ _)

theorem val_torsionElement_freeYonedaMap_comp {f : p ⟶ q} (hp : f.power = 0)
    (hl : p.level = q.level) (z : Sheaf.freeYoneda (etaleTopology S F) q
      (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ]) ⟶ torsionSheaf S F Z J n u) :
    (torsionElement (freeYonedaMap f ≫ z)).val =
      J.map n (Chart.locusAlgHom Z f) (torsionElement z).val :=
  (congrArg PowerTorsion.val (sectionEquiv_freeYonedaMap_comp f z)).trans
    (val_torsionRestriction_of_eq hp hl _)

end

namespace Equations

variable {E : Equations S} {p q : Chart S F}

/-- The torsion element on a closed substack that belongs to a map from a free sheaf. -/
def torsionElement : (Sheaf.freeYoneda (etaleTopology S F) p (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ]) ⟶
    (E.directImage F ℤ_[ℓ]).obj (torsionSheaf E.closedStack F ∅ J n u)) ≃+
      PowerTorsion ℓ p.level (J.obj n (((E.closedChart F).obj p).locusRing ∅)) :=
  sectionEquiv

theorem val_torsionElement_comp (z : Sheaf.freeYoneda (etaleTopology S F) p
      (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ]) ⟶
        (E.directImage F ℤ_[ℓ]).obj (torsionSheaf E.closedStack F ∅ J n u)) :
    (torsionElement (z ≫ (E.directImage F ℤ_[ℓ]).map
      (torsionDifferential E.closedStack F ∅ u J n))).val = J.d n _ (torsionElement z).val :=
  (congrArg PowerTorsion.val (sectionEquiv_comp z _)).trans (PowerTorsion.val_map_rfl _ _)

theorem val_torsionElement_freeYonedaMap_comp {f : p ⟶ q} (hp : f.power = 0)
    (hl : p.level = q.level) (z : Sheaf.freeYoneda (etaleTopology S F) q
      (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ]) ⟶
        (E.directImage F ℤ_[ℓ]).obj (torsionSheaf E.closedStack F ∅ J n u)) :
    (torsionElement (freeYonedaMap f ≫ z)).val =
      J.map n (Chart.locusAlgHom ∅ ((E.closedChart F).map f)) (torsionElement z).val :=
  (congrArg PowerTorsion.val (sectionEquiv_freeYonedaMap_comp f z)).trans
    (val_torsionRestriction_of_eq (f := (E.closedChart F).map f) hp hl _)

end Equations

end

/-- The powers of an invertible natural number are not zero in an extension. -/
theorem natCast_pow_ne_zero (k F : Type*) [Field k] [Field F] [Algebra k F] (ℓ n : ℕ)
    [NeZero (ℓ : k)] : ((ℓ ^ n : ℕ) : F) ≠ 0 := by
  have := NeZero.nat_of_injective (n := ℓ) (algebraMap k F).injective
  exact Nat.cast_pow (α := F) ℓ n ▸ pow_ne_zero _ (NeZero.ne _)

namespace Equations

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] (u : ℤ_[ℓ]ˣ)

section

variable (E : Equations S) (J : FlasqueComplex.{0, 0} k)

/-- The restriction of torsion elements to a closed substack. -/
def closedTorsion (n : ℕ) : torsionSheaf S F ∅ J n u ⟶
    (E.directImage F ℤ_[ℓ]).obj (torsionSheaf E.closedStack F ∅ J n u) :=
  ⟨(E.closedHom F).torsionMap J n u⟩

/-- The restriction of torsion cocycles to a closed substack. -/
def closedCycles : torsionCycles S F ∅ u J 0 ⟶
    (E.directImage F ℤ_[ℓ]).obj (torsionCycles E.closedStack F ∅ u J 0) :=
  ⟨(E.closedHom F).cyclesMap J 0 u⟩

theorem closedTorsion_comp (n : ℕ) : E.closedTorsion (F := F) u J n ≫
    (E.directImage F ℤ_[ℓ]).map (torsionDifferential E.closedStack F ∅ u J n) =
      torsionDifferential S F ∅ u J n ≫ E.closedTorsion u J (n + 1) :=
  ObjectProperty.hom_ext _ (NatTrans.ext (funext fun q ↦ ModuleCat.hom_ext
    (LinearMap.ext fun x ↦ (E.closedHom F).d_torsionApp J n q.unop x)))

theorem val_torsionElement_comp_closedTorsion {n : ℕ} {p : Chart S F} (z : Sheaf.freeYoneda
      (etaleTopology S F) p (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ]) ⟶ torsionSheaf S F ∅ J n u) :
    (torsionElement (z ≫ E.closedTorsion u J n)).val =
      J.map n (E.closedHomApp p) (QuotientStack.torsionElement z).val :=
  (congrArg PowerTorsion.val (sectionEquiv_comp z _)).trans (PowerTorsion.val_map_rfl _ _)

theorem kernelSheafι_comp_closedTorsion :
    kernelSheafι (torsionDifferential S F ∅ u J 0) ≫ E.closedTorsion u J 0 =
      E.closedCycles u J ≫ (E.directImage F ℤ_[ℓ]).map (kernelSheafι _) := rfl

end

variable {φ : Map S T} {hφ : φ.IsSmooth} {v : Chart T F ⥤ Chart S F} {adj : chartMap hφ ⊣ v}
  {E : Equations T} (h : HasSmoothFibres adj) (hp : ∀ q, (adj.counit.app q).power = 0)
  (hl : ∀ q, (v.obj q).level = q.level)

section

variable {p q : Chart T F} {f : p ⟶ q} (hf : IsEtale f)

include hp hf in
theorem power_map : (v.map f).power = 0 := by
  have h : (v.map f).power + (adj.counit.app q).power = (adj.counit.app p).power + f.power :=
    congrArg Hom.power (adj.counit.naturality f)
  rwa [hp, hp, add_zero, zero_add, hf.power_eq] at h

include hl hf in
theorem level_map : (v.obj p).level = (v.obj q).level := by
  rw [hl, hl, hf.level_eq]

end

variable [NeZero (ℓ : k)] (J : UnitsResolution.{0, 0} k) {q : Chart T F} {P : PrimeSpectrum q.ring}
  (hP : E.ideal q.point ≤ P.asIdeal) {n : ℕ}

/-- Cocycles on a closed substack that differ by a coboundary have the same class. -/
theorem cocycleClass_eq_of_isTorsionBoundary
    [HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))] {E : Equations S} {p : Chart S F}
    {n : ℕ} {a b : Sheaf.freeYoneda (etaleTopology S F) p (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ]) ⟶
      (E.directImage F ℤ_[ℓ]).obj (torsionSheaf E.closedStack F ∅ J.toFlasqueComplex n u)}
    {ha : a ≫ (E.directImage F ℤ_[ℓ]).map (torsionDifferential _ F ∅ u _ n) = 0}
    {hb : b ≫ (E.directImage F ℤ_[ℓ]).map (torsionDifferential _ F ∅ u _ n) = 0}
    (hab : J.IsTorsionBoundary (ℓ ^ p.level) n (torsionElement (a - b)).val) :
    RightResolution.cocycleClass n
      ((torsionResolution E.closedStack F ∅ u J).map (E.directImage F ℤ_[ℓ])) a ha =
    RightResolution.cocycleClass n
      ((torsionResolution E.closedStack F ∅ u J).map (E.directImage F ℤ_[ℓ])) b hb := by
  cases n with
  | zero =>
    obtain rfl : a = b := sub_eq_zero.1 (torsionElement.injective (PowerTorsion.ext
      (hab.trans (by rw [map_zero, map_zero]))))
    rfl
  | succ n =>
    obtain ⟨t, hNt, ht⟩ := hab
    refine RightResolution.cocycleClass_eq_of_sub_eq (t := (torsionElement (u := u)).symm
      (.mk t hNt)) (torsionElement.injective (PowerTorsion.ext ?_))
    refine (val_torsionElement_comp _).trans ?_
    rw [AddEquiv.apply_symm_apply, PowerTorsion.val_mk]
    exact ht

variable [IsAlgClosed F]

include h hp hl hP

section

variable {u}

/-- A cocycle of degree zero that vanishes on the closed substack vanishes near its points. -/
theorem exists_isEtale_freeYonedaMap_comp_eq_zero
    {z : Sheaf.freeYoneda (etaleTopology S F) (v.obj q) (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ]) ⟶
      torsionSheaf S F ∅ J.toFlasqueComplex 0 u}
    (hz : z ≫ torsionDifferential S F ∅ u J.toFlasqueComplex 0 = 0)
    (hzE : z ≫ (E.comap φ).closedTorsion u J.toFlasqueComplex 0 = 0) :
    ∃ (q' : Chart T F) (g : q' ⟶ q), IsEtale g ∧
      P ∈ Set.range (PrimeSpectrum.comap g.algHom.toRingHom) ∧ freeYonedaMap (v.map g) ≫ z = 0 := by
  obtain ⟨q', g, hg, hPg, hgz⟩ := E.exists_isEtale_map_eq_zero J (natCast_pow_ne_zero k F ℓ _)
    h hP (QuotientStack.torsionElement z).pow_smul_val
      (by rw [← QuotientStack.val_torsionElement_comp, hz, map_zero, map_zero])
      (by rw [← val_torsionElement_comp_closedTorsion, hzE, map_zero, map_zero])
  refine ⟨q', g, hg, hPg, QuotientStack.torsionElement.injective (PowerTorsion.ext ?_)⟩
  rw [QuotientStack.val_torsionElement_freeYonedaMap_comp (power_map hp hg) (level_map hl hg), hgz,
    map_zero, map_zero]

/-- A cocycle that becomes a coboundary on the closed substack is a coboundary near its points. -/
theorem exists_isEtale_comp_d_eq {z : Sheaf.freeYoneda (etaleTopology S F) (v.obj q)
      (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ]) ⟶ torsionSheaf S F ∅ J.toFlasqueComplex (n + 1) u}
    {y : Sheaf.freeYoneda (etaleTopology S F) (v.obj q) (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ]) ⟶
      ((E.comap φ).directImage F ℤ_[ℓ]).obj
        (torsionSheaf (E.comap φ).closedStack F ∅ J.toFlasqueComplex n u)}
    (hz : z ≫ torsionDifferential S F ∅ u J.toFlasqueComplex (n + 1) = 0)
    (hzE : z ≫ (E.comap φ).closedTorsion u J.toFlasqueComplex (n + 1) =
      y ≫ ((E.comap φ).directImage F ℤ_[ℓ]).map (torsionDifferential _ F ∅ u _ n)) :
    ∃ (q' : Chart T F) (g : q' ⟶ q), IsEtale g ∧
      P ∈ Set.range (PrimeSpectrum.comap g.algHom.toRingHom) ∧
        ∃ w : Sheaf.freeYoneda (etaleTopology S F) (v.obj q') (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ]) ⟶
          torsionSheaf S F ∅ J.toFlasqueComplex n u,
          w ≫ torsionDifferential S F ∅ u J.toFlasqueComplex n = freeYonedaMap (v.map g) ≫ z ∧
            J.IsTorsionBoundary (ℓ ^ (v.obj q').level) n (torsionElement
              (w ≫ (E.comap φ).closedTorsion u J.toFlasqueComplex n -
                freeYonedaMap (v.map g) ≫ y)).val := by
  obtain ⟨q', g, hg, hPg, w, hNw, hw, hwy⟩ := E.exists_isEtale_d_eq J
    (natCast_pow_ne_zero k F ℓ _) h hP (QuotientStack.torsionElement z).pow_smul_val
      (by rw [← QuotientStack.val_torsionElement_comp, hz, map_zero, map_zero])
      (torsionElement y).pow_smul_val
      (by rw [← val_torsionElement_comp_closedTorsion, hzE, val_torsionElement_comp])
  have hlg := level_map hl hg
  refine ⟨q', g, hg, hPg, QuotientStack.torsionElement.symm (.mk w (hlg ▸ hNw)),
    QuotientStack.torsionElement.injective (PowerTorsion.ext ?_), ?_⟩
  · rw [QuotientStack.val_torsionElement_freeYonedaMap_comp (power_map hp hg) hlg,
      QuotientStack.val_torsionElement_comp, AddEquiv.apply_symm_apply, PowerTorsion.val_mk, hw]
  · rw [map_sub, map_sub, val_torsionElement_comp_closedTorsion, AddEquiv.apply_symm_apply,
      PowerTorsion.val_mk, val_torsionElement_freeYonedaMap_comp (power_map hp hg) hlg, hlg]
    exact hwy

end

variable [HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]

/-- An extension that vanishes on the closed substack vanishes near its points. -/
theorem exists_isEtale_comp_eq_zero {x : Ext (Sheaf.freeYoneda (etaleTopology S F) (v.obj q)
      (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ])) (torsionCycles S F ∅ u J.toFlasqueComplex 0) n}
    (hx : x.comp (Ext.mk₀ ((E.comap φ).closedCycles u J.toFlasqueComplex)) (add_zero n) = 0) :
    ∃ (q' : Chart T F) (g : q' ⟶ q), IsEtale g ∧
      P ∈ Set.range (PrimeSpectrum.comap g.algHom.toRingHom) ∧
        (Ext.mk₀ (freeYonedaMap (v.map g))).comp x (zero_add n) = 0 := by
  let E' := E.comap φ
  let K := torsionResolution S F ∅ u J
  let K' := (torsionResolution E'.closedStack F ∅ u J).map (E'.directImage F ℤ_[ℓ])
  obtain ⟨z, hz, rfl⟩ := RightResolution.exists_cocycleClass_eq (K := K)
    (fun m n x ↦ ext_freeYoneda_torsionSheaf_eq_zero x) x
  rw [RightResolution.cocycleClass_comp (K := K) (K' := K') (E'.closedTorsion u _)
    (E'.closedTorsion_comp u _) (E'.kernelSheafι_comp_closedTorsion u _) hz] at hx
  cases n with
  | zero =>
    obtain ⟨q', g, hg, hPg, hgz⟩ := exists_isEtale_freeYonedaMap_comp_eq_zero h hp hl J hP hz
      (((RightResolution.cocycleClass_zero_eq_iff K' _ 0).1
        (hx.trans (Ext.mk₀_zero ..).symm)).symm.trans zero_comp)
    refine ⟨q', g, hg, hPg, ?_⟩
    rw [RightResolution.mk₀_comp_cocycleClass]
    exact ((RightResolution.cocycleClass_zero_eq_iff K _ 0).2 (zero_comp.trans hgz.symm)).trans
      (Ext.mk₀_zero ..)
  | succ n =>
    obtain ⟨y, hy⟩ := RightResolution.exists_comp_d_eq (K := K')
      (fun m n x ↦ E'.ext_directImage_torsionSheaf_eq_zero x) hx
    obtain ⟨q', g, hg, hPg, w, hw, -⟩ := exists_isEtale_comp_d_eq h hp hl J hP hz hy.symm
    refine ⟨q', g, hg, hPg, ?_⟩
    rw [RightResolution.mk₀_comp_cocycleClass]
    exact RightResolution.cocycleClass_eq_zero hw

/-- An extension on the closed substack comes from one on the source near its points. -/
theorem exists_isEtale_comp_eq (x : Ext (Sheaf.freeYoneda (etaleTopology S F) (v.obj q)
      (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ])) (((E.comap φ).directImage F ℤ_[ℓ]).obj
        (torsionCycles (E.comap φ).closedStack F ∅ u J.toFlasqueComplex 0)) n) :
    ∃ (q' : Chart T F) (g : q' ⟶ q), IsEtale g ∧
      P ∈ Set.range (PrimeSpectrum.comap g.algHom.toRingHom) ∧
        ∃ y : Ext (Sheaf.freeYoneda (etaleTopology S F) (v.obj q') (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ]))
          (torsionCycles S F ∅ u J.toFlasqueComplex 0) n,
          (Ext.mk₀ (freeYonedaMap (v.map g))).comp x (zero_add n) =
            y.comp (Ext.mk₀ ((E.comap φ).closedCycles u J.toFlasqueComplex)) (add_zero n) := by
  let E' := E.comap φ
  let K := torsionResolution S F ∅ u J
  let K' := (torsionResolution E'.closedStack F ∅ u J).map (E'.directImage F ℤ_[ℓ])
  obtain ⟨y, hy, rfl⟩ := RightResolution.exists_cocycleClass_eq (K := K')
    (fun m n x ↦ E'.ext_directImage_torsionSheaf_eq_zero x) x
  obtain ⟨q', g, hg, hPg, w, hw, hwy⟩ := exists_isEtale_comp_d_eq h hp hl J hP
    (z := 0) zero_comp (zero_comp.trans hy.symm)
  have hw' : w ≫ K.d n = 0 := hw.trans comp_zero
  refine ⟨q', g, hg, hPg, RightResolution.cocycleClass n K w hw', ?_⟩
  rw [RightResolution.mk₀_comp_cocycleClass,
    RightResolution.cocycleClass_comp (K := K) (K' := K') (E'.closedTorsion u _)
      (E'.closedTorsion_comp u _) (E'.kernelSheafι_comp_closedTorsion u _) hw']
  exact (cocycleClass_eq_of_isTorsionBoundary u J hwy).symm

/-- The extensions by the kernel of the restriction to the closed substack vanish near its
points. -/
theorem exists_isEtale_ext_eq_zero {M : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])}
    {i : M ⟶ torsionCycles S F ∅ u J.toFlasqueComplex 0}
    (hi : i ≫ (E.comap φ).closedCycles u J.toFlasqueComplex = 0)
    (hi' : (ShortComplex.mk _ _ hi).ShortExact) (x : Ext (Sheaf.freeYoneda (etaleTopology S F)
      (v.obj q) (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ])) M n) :
    ∃ (q' : Chart T F) (g : q' ⟶ q), IsEtale g ∧
      P ∈ Set.range (PrimeSpectrum.comap g.algHom.toRingHom) ∧
        (Ext.mk₀ (freeYonedaMap (v.map g))).comp x (zero_add n) = 0 := by
  obtain ⟨q', g, hg, ⟨P, rfl⟩, hx⟩ := exists_isEtale_comp_eq_zero u h hp hl J hP
    (x := x.comp (Ext.mk₀ i) (add_zero n)) (by
      rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, hi, Ext.mk₀_zero, Ext.comp_zero])
  have hP' : E.ideal q'.point ≤ P.asIdeal :=
    (E.map_ideal_point g).ge.trans (Ideal.map_le_iff_le_comap.2 hP)
  cases n with
  | zero =>
    refine ⟨q', g, hg, ⟨P, rfl⟩, ?_⟩
    have : Mono i := hi'.mono_f
    obtain ⟨a, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
    rw [Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀, ← Category.assoc, ← Ext.mk₀_zero] at hx
    rw [Ext.mk₀_comp_mk₀, zero_of_comp_mono i ((Ext.mk₀_bijective _ _).1 hx), Ext.mk₀_zero]
  | succ n =>
    obtain ⟨t, ht⟩ := Ext.covariant_sequence_exact₁ _ hi'
      ((Ext.mk₀ (freeYonedaMap (v.map g))).comp x (zero_add (n + 1))) (by
        rwa [Ext.comp_assoc_of_third_deg_zero]) rfl
    obtain ⟨q'', g', hg', ⟨P, rfl⟩, y, hy⟩ := exists_isEtale_comp_eq u h hp hl J hP' t
    refine ⟨q'', g' ≫ g, hg'.comp hg, ⟨P, rfl⟩, ?_⟩
    rw [v.map_comp, FurtherNotions.WebsterWilliamson.freeYonedaMap_comp, ← Ext.mk₀_comp_mk₀,
      Ext.comp_assoc_of_second_deg_zero, ← ht]
    refine (Ext.comp_assoc _ _ _ (zero_add n) rfl (by lia)).symm.trans ?_
    rw [hy, Ext.comp_assoc_of_second_deg_zero]
    exact (congrArg (y.comp · _) hi'.comp_extClass).trans (Ext.comp_zero ..)

end Equations

end WebsterWilliamson.QuotientStack
