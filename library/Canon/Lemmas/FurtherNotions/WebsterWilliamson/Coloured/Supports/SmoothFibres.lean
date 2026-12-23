import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ChernMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.ClosedClasses
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.DirectSupports
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.MemberStalks

/-!
# Classes supported off a closed fibre

Let a smooth map of quotient stacks have charts that are products with a fixed smooth algebra. Then
an extension class of the constant sheaf, extended by zero from the inverse image of an open
substack, vanishes near every point of the closed complement.

## Main results

* `FurtherNotions.WebsterWilliamson.exists_isEtale_map_comp_eq_zero`: the vanishing.
-/

open CategoryTheory Limits Abelian DerivedCategory Opposite
open StatementNotions.EtaleCohomology
open _root_.StatementNotions.WebsterWilliamson

universe w

noncomputable section

namespace WebsterWilliamson.QuotientStack

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {φ : Map S T} {hφ : φ.IsSmooth} {v : Chart T F ⥤ Chart S F}

/-- The description of the inverse images of free sheaves is natural. -/
theorem inverseImageFreeIso_hom_comp (R : Type) [CommRing R] (adj : chartMap hφ ⊣ v)
    {p q : Chart T F} (g : p ⟶ q) :
    (inverseImageFreeIso R adj p).hom ≫ (inverseImage hφ R).map (freeYonedaMap g) =
      freeYonedaMap (v.map g) ≫ (inverseImageFreeIso R adj q).hom := by
  let a := adjointSectionsAdjunction R adj
  have h (q : Chart T F) {X} (f : (inverseImage hφ R).obj (Sheaf.freeYoneda _ q _) ⟶ X) :
      sectionEquiv ((inverseImageFreeIso R adj q).hom ≫ f) = sectionEquiv (a.homEquiv _ _ f) := by
    have h₁ : sectionEquiv (inverseImageFreeIso R adj q).hom =
        sectionEquiv (a.homEquiv _ _ (𝟙 _)) := sectionEquiv.apply_symm_apply _
    rw [sectionEquiv_comp, h₁]
    refine (sectionEquiv_comp (a.homEquiv _ _ (𝟙 _)) ((adjointSections R adj).map f)).symm.trans ?_
    rw [← a.homEquiv_naturality_right, Category.id_comp]
  refine sectionEquiv.injective ?_
  rw [h, sectionEquiv_freeYonedaMap_comp, ← Category.comp_id (inverseImageFreeIso R adj q).hom, h,
    ← Category.comp_id ((inverseImage hφ R).map _), a.homEquiv_naturality_left]
  exact sectionEquiv_freeYonedaMap_comp g _

/-- A class on the inverse image of a free sheaf vanishes over a finer chart if it does as a class
on the free sheaf of the corresponding chart. -/
theorem comp_eq_zero_of_freeYonedaMap {R : Type} [CommRing R]
    [HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} R))] (adj : chartMap hφ ⊣ v)
    {p q : Chart T F} (g : p ⟶ q) {L : Sheaf (etaleTopology S F) (ModuleCat.{0} R)} {d : ℕ}
    {x : Ext ((inverseImage hφ R).obj
      (Sheaf.freeYoneda (etaleTopology T F) q (ModuleCat.of R R))) L d}
    (h : (Ext.mk₀ (freeYonedaMap (v.map g))).comp
      ((Ext.mk₀ (inverseImageFreeIso R adj q).hom).comp x (zero_add d)) (zero_add d) = 0) :
    (Ext.mk₀ ((inverseImage hφ R).map (freeYonedaMap g))).comp x (zero_add d) = 0 := by
  rw [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, ← inverseImageFreeIso_hom_comp,
    ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero] at h
  have h' := congrArg ((Ext.mk₀ (inverseImageFreeIso R adj p).inv).comp · (zero_add d)) h
  rwa [Ext.comp_zero, ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, Iso.inv_hom_id,
    Ext.mk₀_id_comp] at h'

end WebsterWilliamson.QuotientStack

namespace FurtherNotions.WebsterWilliamson

open _root_.WebsterWilliamson _root_.WebsterWilliamson.QuotientStack Charts Equations

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {φ : Map S T} {hφ : φ.IsSmooth} {v : Chart T F ⥤ Chart S F}
  {adj : chartMap hφ ⊣ v} {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] [IsAlgClosed F]

/-- Short exact sequences may be transported along isomorphisms. -/
theorem exists_shortExact_of_iso {A : Type*} [Category* A] [Abelian A] {X : ShortComplex A}
    (hX : X.ShortExact) {C D : A} (c : C ≅ X.X₂) (e : X.X₃ ≅ D) {d : C ⟶ D}
    (h : c.hom ≫ X.g ≫ e.hom = d) :
    ∃ (i : X.X₁ ⟶ C) (hi : i ≫ d = 0), (ShortComplex.mk i d hi).ShortExact := by
  have h' : c.inv ≫ d = X.g ≫ e.hom := c.inv_comp_eq.2 h.symm
  exact ⟨X.f ≫ c.inv, by rw [Category.assoc, h', reassoc_of% X.zero, zero_comp],
    ShortComplex.shortExact_of_iso
      (ShortComplex.isoMk (S₁ := X) (.refl _) c.symm e (Category.id_comp _) h') hX⟩

/-- The extension by zero of the constant sheaf from an open substack is the kernel of the
restriction of cocycles to the closed complement. -/
theorem exists_shortExact_closedCycles (E : Equations S) (J : UnitsResolution.{0, 0} k) (b : ℤ) :
    ∃ (i : (restriction F ℤ_[ℓ] E.openPart ⋙ extensionByZero F ℤ_[ℓ] E.openPart).obj
        (constantSheaf F ℓ ∅ b) ⟶
          torsionCycles S F ∅ ((isUnit_natCard k ℓ).unit ^ (1 - b)) J.toFlasqueComplex 0)
      (hi : i ≫ E.closedCycles _ J.toFlasqueComplex = 0), (ShortComplex.mk _ _ hi).ShortExact := by
  let adj := extensionByZeroAdjunction F ℤ_[ℓ] E.openPart
  let O : WeilSheaf S F ℤ_[ℓ] := constantSheaf F ℓ ∅ b
  let c := asIso (cocycleFunction (S := S) F ℓ ∅ J b)
  let c' := (E.directImage F ℤ_[ℓ]).mapIso (asIso (cocycleFunction (S := E.closedStack) F ℓ ∅ J b))
  let r : O ⟶ (E.directImage F ℤ_[ℓ]).obj (constantSheaf F ℓ ∅ b) := E.restriction F _ _
  obtain ⟨e, he⟩ : ∃ e : (cokernel adj.counit).obj O ≅ (E.directImage F ℤ_[ℓ]).obj
      (constantSheaf F ℓ ∅ b), (cokernel.π adj.counit).app O ≫ e.hom = r :=
    (isOpenQuotient_cokernel_π E.openPart O).exists_iso (E.isOpenQuotient_restriction _ _)
  have hc : E.closedCycles _ J.toFlasqueComplex ≫ c'.hom = c.hom ≫ r :=
    ObjectProperty.hom_ext _
      ((E.closedHom F).cyclesMap_comp_cocycleFunction (ℓ := ℓ) J (fun _ _ ↦ rfl) b)
  refine exists_shortExact_of_iso (shortExact_counit adj O) c (e ≪≫ c'.symm) ?_
  change c.hom ≫ (cokernel.π adj.counit).app O ≫ e.hom ≫ c'.inv = _
  rw [reassoc_of% he, ← Category.assoc, ← hc, Category.assoc, c'.hom_inv_id, Category.comp_id]

variable [HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]

/-- An extension class of the constant sheaf of an open substack vanishes near the points of the
closed complement. -/
theorem exists_isEtale_map_comp_eq_zero (h : HasSmoothFibres adj)
    (hp : ∀ q, (adj.counit.app q).power = 0) (hl : ∀ q, (v.obj q).level = q.level)
    {E : Equations T} {q : Chart T F} {P : PrimeSpectrum q.ring} (hP : E.ideal q.point ≤ P.asIdeal)
    {b : ℤ} {d : ℕ} (x : Ext ((inverseImage hφ ℤ_[ℓ]).obj
      (Sheaf.freeYoneda (etaleTopology T F) q (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ])))
        ((restriction F ℤ_[ℓ] (E.comap φ).openPart ⋙ extensionByZero F ℤ_[ℓ]
          (E.comap φ).openPart).obj (constantSheaf F ℓ ∅ b)) d) :
    ∃ (q' : Chart T F) (g : q' ⟶ q), Chart.IsEtale g ∧
      P ∈ Set.range (PrimeSpectrum.comap g.algHom.toRingHom) ∧
        (Ext.mk₀ ((inverseImage hφ ℤ_[ℓ]).map (freeYonedaMap g))).comp x (zero_add d) = 0 := by
  obtain ⟨J⟩ := exists_unitsResolution k
  obtain ⟨i, hi, hi'⟩ := exists_shortExact_closedCycles (F := F) (ℓ := ℓ) (E.comap φ) J b
  obtain ⟨q', g, hg, hPg, h⟩ := exists_isEtale_ext_eq_zero _ h hp hl J hP hi hi'
    ((Ext.mk₀ (inverseImageFreeIso ℤ_[ℓ] adj q).hom).comp x (zero_add d))
  exact ⟨q', g, hg, hPg, comp_eq_zero_of_freeYonedaMap adj g h⟩

end FurtherNotions.WebsterWilliamson
