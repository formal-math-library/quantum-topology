import Canon.InfinityCat.SymmetricMonoidalFamily
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.FamilyFibres
import Canon.Lemmas.InfinityCat.RelativeLocalization.Fibre
import Canon.Lemmas.InfinityCat.RelativeLocalization.ToBase
import Canon.Lemmas.InfinityCat.SymmetricMonoidalLocalization

/-!
# Families of symmetric monoidal infinity-categories from relative localizations

Let `p : D ⥤ A × Fin_*` have strongly coCartesian lifts, let functors to the fibres over `{*, 1}`
with strongly coCartesian transformations over the `ρ^i` decompose each fibre over
`{*, 1, …, n}`, and let a stable class `W` of vertical morphisms be detected by them.  Fibres of
the localization are localizations of fibres, and powers of localizations are localizations, so
the localization relative to the base is a coCartesian family of symmetric monoidal
infinity-categories (Hinich, *Dwyer-Kan localization revisited*, 3.1.4).

## Main results

* `InfinityCat.RelativeLocalization.exists_toBase_fibre_localizations`
* `InfinityCat.RelativeLocalization.isCoCartesianFamily_relativeLocalization_toBase`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

namespace InfinityCat.RelativeLocalization

open Monadicity CobordismGeneral.Localisation

section Fibres

variable {D I : Type (u + 1)} [Category.{u} D] [Category.{u} I] {p : D ⥤ I}

/-- A morphism of a fibre lies over the identity of the image of its source. -/
theorem isHomLift_id_fibre {i : I} {X Y : p.Fiber i} (f : X ⟶ Y) :
    p.IsHomLift (𝟙 (p.obj X.1)) f.1 := by
  obtain ⟨X, rfl⟩ := X
  exact f.2

/-- A stable class of vertical morphisms contains the identities of each fibre. -/
theorem IsStableVertical.containsIdentities_fibre {W : MorphismProperty D}
    (hW : IsStableVertical p W) (i : I) :
    (W.inverseImage (Functor.Fiber.fiberInclusion : p.Fiber i ⥤ D)).ContainsIdentities :=
  ⟨fun X => hW.iso (Functor.Fiber.fiberInclusion.map (𝟙 X)) (isHomLift_id_fibre (𝟙 X))⟩

/-- A stable class of vertical morphisms respects the isomorphisms of each fibre. -/
theorem IsStableVertical.respectsIso_fibre {W : MorphismProperty D}
    (hW : IsStableVertical p W) (i : I) :
    (W.inverseImage (Functor.Fiber.fiberInclusion : p.Fiber i ⥤ D)).RespectsIso := by
  have key : ∀ {X Y : p.Fiber i} (e : X ⟶ Y) [IsIso e],
      W (Functor.Fiber.fiberInclusion.map e) := fun e _ =>
    hW.iso _ (isHomLift_id_fibre e)
  refine MorphismProperty.RespectsIso.mk _ (fun e f hf => ?_) fun e f hf => ?_
  · rw [MorphismProperty.inverseImage_iff, Functor.map_comp]
    exact hW.comp _ _ (key e.hom) hf
  · rw [MorphismProperty.inverseImage_iff, Functor.map_comp]
    exact hW.comp _ _ hf (key e.hom)

/-- **The fibres of the relative localization of an opfibration.**  A localization lying strictly
over the base sends strongly coCartesian morphisms to coCartesian edges and restricts to a
localization of every fibre. -/
theorem exists_toBase_fibre_localizations
    (hp : ∀ (d : D) {i : I} (f : p.obj d ⟶ i),
      ∃ (d' : D) (φ : d ⟶ d'), p.IsStronglyCocartesian f φ)
    {W : MorphismProperty D} (hW : IsStableVertical p W) {S : SSet.{u + 1}} (e : nerve I ⟶ S)
    [IsIso e] (q : nerve D ⟶ S) (hq : nerveMap p ≫ e = q) (W' : Set ((nerve D) _⦋1⦌))
    (hW' : ∀ x, nerveEdges W x ↔ verticalClass q W' x) :
    IsCoCartesianFibration (relativeLocalization.toBase q W') ∧
      ∃ L : nerve D ⟶ relativeLocalization q W',
        L ≫ relativeLocalization.toBase q W' = q ∧
        (∀ {a b : D} (φ : a ⟶ b), p.IsStronglyCocartesian (p.map φ) φ →
          IsCoCartesianEdge (relativeLocalization.toBase q W')
            (L.app (op ⦋1⦌) (ComposableArrows.mk₁ φ))) ∧
        ∀ i : I, ∃ l : nerve (p.Fiber i) ⟶
            (fibre (relativeLocalization.toBase q W')
              (e.app (op ⦋0⦌) (ComposableArrows.mk₀ i)) : SSet.{u + 1}),
          l ≫ (fibre (relativeLocalization.toBase q W')
              (e.app (op ⦋0⦌) (ComposableArrows.mk₀ i))).ι =
              nerveMap (Functor.Fiber.fiberInclusion : p.Fiber i ⥤ D) ≫ L ∧
            IsLocalizationAt (nerveEdges (W.inverseImage Functor.Fiber.fiberInclusion)) l := by
  have hr := isCoCartesianFibration_relativeLocalization_toBase hp hW e q hq W' hW'
  refine ⟨hr, ?_⟩
  obtain ⟨E, L₀, q₀, hE, hq₀, hLq, hL₀, hcc, hfib⟩ :=
    exists_localization_over_large_fibres hp hW e
  have : Quasicategory S := quasicategory_of_iso (asIso e)
  have := hr.1
  have := hq₀.1
  have := quasicategory_of_innerFibration (relativeLocalization.toBase q W')
  have hL' : IsLocalizationAt (nerveEdges W) (relativeLocalization.unit q W') := by
    rw [show nerveEdges W = verticalClass q W' from funext fun x => propext (hW' x)]
    exact isLocalizationAt_relativeLocalization_unit q W'
  have hq' : relativeLocalization.unit q W' ≫ relativeLocalization.toBase q W' = q := by
    exact (Category.assoc _ _ _).trans
      ((congrArg _ (relativeLocalizationData q W').fac).trans (Limits.pushout.inl_desc _ _ _))
  obtain ⟨T, hT, hLT⟩ := exists_isEquivalence_of_isLocalizationAt hL₀ hL'
  obtain ⟨T', hT'q, hTT'⟩ := exists_over_of_areNaturallyEquivalent hr T (r := q₀)
    (areNaturallyEquivalent_of_natEquiv (natEquiv_of_comp hL₀ inferInstance (by
      rw [← Category.assoc, hLq, hq]
      have h := natEquiv_comp_right hLT (relativeLocalization.toBase q W')
      rw [hq'] at h
      exact h)))
  have hT' := (hT.of_areNaturallyEquivalent hTT').isEquivalenceOver hq₀ hr hT'q
  refine ⟨L₀ ≫ T', by rw [Category.assoc, hT'q, hLq, hq], fun φ hφ => ?_, fun i => ?_⟩
  · exact (CatTransfer.exists_inverse_preserving hq₀ hr hT').2.1 _ (hcc φ hφ)
  · obtain ⟨l₀, hl₀, hloc⟩ := hfib i
    refine ⟨l₀ ≫ fibreMap T' hT'q _, ?_,
      isLocalizationAt_comp_of_isEquivalence hloc (hT'.isEquivalence_fibreMap _)⟩
    exact (Category.assoc _ _ _).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ T') hl₀).trans (Category.assoc _ _ _)))

end Fibres

section Transformations

variable {D I : Type (u + 1)} [Category.{u} D] [Category.{u} I] {p : D ⥤ I} {i j : I}

/-- The functor of a transformation between fibres over a morphism lies over that morphism. -/
theorem transformationFunctor_comp_eq {t : p.Fiber i ⥤ p.Fiber j}
    (α : (Functor.Fiber.fiberInclusion : p.Fiber i ⥤ D) ⟶ t ⋙ Functor.Fiber.fiberInclusion)
    (g : i ⟶ j) (hα : ∀ X, p.IsHomLift g (α.app X)) :
    transformationFunctor α ⋙ p =
      CategoryTheory.Prod.fst (Fin 2) (p.Fiber i) ⋙ ComposableArrows.mk₁ g := by
  have hobj : ∀ x : Fin 2 × p.Fiber i,
      p.obj ((transformationFunctor α).obj x) = (ComposableArrows.mk₁ g).obj x.1 := by
    rintro ⟨s, X⟩
    fin_cases s
    exacts [X.2, (t.obj X).2]
  refine CategoryTheory.Functor.ext hobj ?_
  rintro ⟨s, X⟩ ⟨r, Y⟩ ⟨h, f⟩
  have : p.IsHomLift ((ComposableArrows.mk₁ g).map h)
      ((transformationFunctor α).map (h, f)) := by
    have := hα X
    have := f.2
    have := (t.map f).2
    fin_cases s <;> fin_cases r
    · change p.IsHomLift (𝟙 i) (𝟙 X.1 ≫ f.1)
      rw [Category.id_comp]
      assumption
    · change p.IsHomLift g (α.app X ≫ (t.map f).1)
      exact @IsHomLift.comp_lift_id_right' _ _ _ _ p _ _ _ _ _ g (α.app X) (hα X) j (t.map f).1
        (t.map f).2
    · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom h) (by decide)
    · change p.IsHomLift (𝟙 j) (𝟙 (t.obj X).1 ≫ (t.map f).1)
      rw [Category.id_comp]
      assumption
  exact IsHomLift.fac' p ((ComposableArrows.mk₁ g).map h) ((transformationFunctor α).map (h, f))

end Transformations

section Family

variable {D A : Type (u + 1)} [Category.{u} D] [Category.{u} A] {p : D ⥤ A × FinPtd.{u + 1}}

variable (A) in
/-- The nerve of a product with pointed finite sets, in the product of the nerves. -/
abbrev pairNerve : nerve (A × FinPtd.{u + 1}) ⟶ (nerve A : SSet.{u + 1}) ⊗ NFin.{u + 1} :=
  lift (nerveMap (CategoryTheory.Prod.fst _ _)) (nerveSnd A FinPtd.{u + 1})

/-- The homotopy of a transformation between fibres over `ρ^i` lies over `ρ^i`. -/
theorem nerveHomotopy_comp_pairNerve {a : A} {n : ℕ} {i : Fin n}
    {t : p.Fiber (a, FinPtd.of n) ⥤ p.Fiber (a, FinPtd.of 1)}
    (α : (Functor.Fiber.fiberInclusion : p.Fiber (a, FinPtd.of n) ⥤ D) ⟶
      t ⋙ Functor.Fiber.fiberInclusion)
    (hα : ∀ X, p.IsHomLift
      (Prod.mkHom (𝟙 a) (FinPtd.rho.{u + 1} n i)) (α.app X)) :
    nerveHomotopy α ≫ nerveMap p ≫ pairNerve A =
      lift (SSet.const (nerveEquiv.symm a))
        (snd _ _ ≫ SSet.yonedaEquiv.symm (NFin.rho.{u + 1} n i).edge) := by
  let g : ((a, FinPtd.of n) : A × FinPtd.{u + 1}) ⟶ (a, FinPtd.of 1) :=
    Prod.mkHom (𝟙 a) (FinPtd.rho.{u + 1} n i)
  have h₁ : ComposableArrows.mk₁ g ⋙ CategoryTheory.Prod.fst A _ = (Functor.const _).obj a :=
    ComposableArrows.ext₁ rfl rfl (show 𝟙 a = 𝟙 a ≫ 𝟙 a ≫ 𝟙 a by simp)
  have h₂ : ComposableArrows.mk₁ g ⋙ CategoryTheory.Prod.snd A _ =
      ComposableArrows.mk₁ (FinPtd.rho.{u + 1} n i) :=
    ComposableArrows.ext₁ rfl rfl
      (show FinPtd.rho.{u + 1} n i = 𝟙 _ ≫ FinPtd.rho.{u + 1} n i ≫ 𝟙 _ by simp)
  have key := transformationFunctor_comp_eq α g hα
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [lift_fst]
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact (congrArg (fun F => (SimplexCategory.toCat.map
      (stdSimplex.objEquiv x.2)).toFunctor.prod' x.1 ⋙
        F ⋙ CategoryTheory.Prod.fst A _) key).trans
      (congrArg (fun F => (SimplexCategory.toCat.map
        (stdSimplex.objEquiv x.2)).toFunctor ⋙ F) h₁)
  · rw [lift_snd]
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact (congrArg (fun F => (SimplexCategory.toCat.map
      (stdSimplex.objEquiv x.2)).toFunctor.prod' x.1 ⋙
        F ⋙ CategoryTheory.Prod.snd A _) key).trans
      (congrArg (fun F => (SimplexCategory.toCat.map
        (stdSimplex.objEquiv x.2)).toFunctor ⋙ F) h₂)

/-- A strongly coCartesian morphism is one over its image. -/
theorem isStronglyCocartesian_map_self {I : Type (u + 1)} [Category.{u} I] {P : D ⥤ I} {i j : I}
    {g : i ⟶ j} {b c : D} {φ : b ⟶ c} (hφ : P.IsStronglyCocartesian g φ) :
    P.IsStronglyCocartesian (P.map φ) φ := by
  subst_hom_lift P g φ
  exact hφ

variable {W : MorphismProperty D}
  (t : ∀ a n, Fin n → (p.Fiber (a, FinPtd.of.{u + 1} n) ⥤ p.Fiber (a, FinPtd.of.{u + 1} 1)))
  (η : ∀ a n i, (Functor.Fiber.fiberInclusion : p.Fiber (a, FinPtd.of.{u + 1} n) ⥤ D) ⟶
    t a n i ⋙ Functor.Fiber.fiberInclusion)
  (hη : ∀ a n i X, p.IsStronglyCocartesian
    (Prod.mkHom (𝟙 a) (FinPtd.rho.{u + 1} n i)) ((η a n i).app X))
  (ht : ∀ a n, (Functor.pi' (t a n)).IsEquivalence)
  (hcomp : ∀ a n ⦃X Y : p.Fiber (a, FinPtd.of n)⦄ (f : X ⟶ Y),
    (∀ i, W ((t a n i).map f).1) → W f.1)

include hη ht hcomp in
/-- A fibrewise localization over the pair of the nerves is symmetric monoidal over each object
of the first factor. -/
theorem isSymmetricMonoidal_familyFibreProj_of_fibre_localizations (hW : IsStableVertical p W)
    {E : SSet.{u + 1}} {r : E ⟶ (nerve A : SSet.{u + 1}) ⊗ NFin.{u + 1}}
    (hr : IsCoCartesianFibration r) (L : nerve D ⟶ E) (hLr : L ≫ r = nerveMap p ≫ pairNerve A)
    (hcc : ∀ {a b : D} (φ : a ⟶ b), p.IsStronglyCocartesian (p.map φ) φ →
      IsCoCartesianEdge r (L.app (op ⦋1⦌) (ComposableArrows.mk₁ φ)))
    (hfib : ∀ i : A × FinPtd.{u + 1}, ∃ l : nerve (p.Fiber i) ⟶
        (fibre r ((pairNerve A).app (op ⦋0⦌) (ComposableArrows.mk₀ i)) : SSet.{u + 1}),
      l ≫ (fibre r ((pairNerve A).app (op ⦋0⦌) (ComposableArrows.mk₀ i))).ι =
          nerveMap (Functor.Fiber.fiberInclusion : p.Fiber i ⥤ D) ≫ L ∧
        IsLocalizationAt (nerveEdges (W.inverseImage Functor.Fiber.fiberInclusion)) l)
    (s : (nerve A : SSet.{u + 1}) _⦋0⦌) (a : A) (hs : s = nerveEquiv.symm a) :
    IsSymmetricMonoidal (familyFibreProj r s) := by
  have := hr.1
  have sq := isPullback_fibre_slice r s
  have hπ := hr.of_isPullback sq
  have := hπ.1
  have hl : ∀ n, ∃ l : nerve (p.Fiber (a, FinPtd.of n)) ⟶
      (fibre (familyFibreProj r s) (NFin.pt n) : SSet.{u + 1}),
      (l ≫ (fibre (familyFibreProj r s) (NFin.pt n)).ι) ≫ (fibre (r ≫ fst _ _) s).ι =
        nerveMap Functor.Fiber.fiberInclusion ≫ L ∧
      IsLocalizationAt (nerveEdges (W.inverseImage Functor.Fiber.fiberInclusion)) l := fun n => by
    have hv : (pairNerve A).app (op ⦋0⦌) (ComposableArrows.mk₀ (a, FinPtd.of n)) =
        (lift (SSet.const s) (𝟙 NFin.{u + 1})).app _ (NFin.pt n) := by
      subst hs
      exact Prod.ext (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)
    obtain ⟨l₀, hl₀, hloc⟩ := hv ▸ hfib (a, FinPtd.of n)
    have : Quasicategory (fibre (familyFibreProj r s) (NFin.pt n) : SSet.{u + 1}) :=
      quasicategory_fibre _ _
    refine ⟨l₀ ≫ (fibreIsoOfIsPullback sq (NFin.pt n)).inv, ?_,
      isLocalizationAt_comp_of_isEquivalence hloc (isEquivalence_of_isIso _)⟩
    rw [← hl₀, Category.assoc, Category.assoc]
    refine congrArg (l₀ ≫ ·) ?_
    rw [Iso.inv_comp_eq, fibreIsoOfIsPullback_hom_ι]
  choose l hlι hl using hl
  have := fun n => hW.respectsIso_fibre (a, FinPtd.of.{u + 1} n)
  have := hW.containsIdentities_fibre (a, FinPtd.of.{u + 1} 1)
  refine isSymmetricMonoidal_of_fibre_localizations.{u, u + 1}
    (F := fun n => p.Fiber (a, FinPtd.of.{u + 1} n)) hπ
    (fun n => W.inverseImage Functor.Fiber.fiberInclusion) l hl (t a) (ht a)
    (fun n X Y f => ⟨fun hf i => hW.transport (Prod.mkHom (𝟙 a) (FinPtd.rho n i))
      ((η a n i).app X) ((η a n i).app Y) f.1 ((t a n i).map f).1 (hη a n i X) (hη a n i Y)
      ((t a n i).map f).2 ((η a n i).naturality f).symm hf, hcomp a n f⟩)
    fun n i => ?_
  have hfac : (nerveHomotopy (η a n i) ≫ L) ≫ r =
      lift (SSet.const s) (snd _ _ ≫ SSet.yonedaEquiv.symm (NFin.rho.{u + 1} n i).edge) := by
    subst hs
    rw [Category.assoc, hLr]
    exact nerveHomotopy_comp_pairNerve (η a n i) fun X => (hη a n i X).toIsHomLift
  let h : nerve (p.Fiber (a, FinPtd.of n)) ⊗ Δ[1] ⟶ (fibre (r ≫ fst _ _) s : SSet.{u + 1}) :=
    Subcomplex.lift (nerveHomotopy (η a n i) ≫ L) (range_le_fibre _ _ _ (by
      rw [← Category.assoc, hfac, lift_fst]))
  have hι : h ≫ (fibre (r ≫ fst _ _) s).ι = nerveHomotopy (η a n i) ≫ L := Subcomplex.lift_ι _ _
  refine ⟨h, ⟨?_, fun x => ?_⟩, ?_, ?_⟩
  · rw [reassoc_of% hι, reassoc_of% hfac, lift_snd]
  · obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective x
    refine IsCoCartesianEdge.of_isPullback sq ?_
    refine (congrArg (IsCoCartesianEdge r) ?_).mpr
      (hcc _ (isStronglyCocartesian_map_self (hη a n i X)))
    rw [← component_nerveHomotopy (η a n i) X]
    have e₁ := component_comp h (fibre (r ≫ fst _ _) s).ι (nerveEquiv.symm X)
    have e₂ := component_comp (nerveHomotopy (η a n i)) L (nerveEquiv.symm X)
    rw [hι] at e₁
    exact e₁.symm.trans e₂
  · rw [← cancel_mono (fibre (r ≫ fst _ _) s).ι, Category.assoc, hι, ι₀_nerveHomotopy_assoc,
      hlι]
  · rw [← cancel_mono (fibre (r ≫ fst _ _) s).ι, Category.assoc, hι, ι₁_nerveHomotopy_assoc,
      Category.assoc, hlι]
    rfl

include hη ht hcomp in
/-- **Relative localizations with Segal decompositions of the fibres are families of symmetric
monoidal infinity-categories.** -/
theorem isCoCartesianFamily_relativeLocalization_toBase
    (hp : ∀ (d : D) {i : A × FinPtd.{u + 1}} (f : p.obj d ⟶ i),
      ∃ (d' : D) (φ : d ⟶ d'), p.IsStronglyCocartesian f φ)
    (hW : IsStableVertical p W) [IsIso (pairNerve A)]
    (q : nerve D ⟶ (nerve A : SSet.{u + 1}) ⊗ NFin.{u + 1})
    (hq : nerveMap p ≫ pairNerve A = q) (W' : Set ((nerve D) _⦋1⦌))
    (hW' : ∀ x, nerveEdges W x ↔ verticalClass q W' x) :
    IsCoCartesianFamily (relativeLocalization.toBase q W') := by
  obtain ⟨hr, L, hLr, hcc, hfib⟩ :=
    exists_toBase_fibre_localizations hp hW (pairNerve A) q hq W' hW'
  refine ⟨hr, fun s => ?_⟩
  exact isSymmetricMonoidal_familyFibreProj_of_fibre_localizations t η hη ht hcomp hW hr L
    (hLr.trans hq.symm) hcc hfib s (nerveEquiv s) (Equiv.symm_apply_apply _ _).symm

end Family

end InfinityCat.RelativeLocalization
