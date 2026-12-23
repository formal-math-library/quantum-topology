import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.LevelMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.ProjectorFibres
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.SmoothFibres
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.WebEquations

/-!
# Change of base to closed substacks of a web

The web in which the strands of every edge are cut into two parts has a smooth map to the original
web, whose fibres are varieties of projectors. The direct image of a constant sheaf along this map
commutes with the restriction to every closed substack.

## Main results

* `FurtherNotions.WebsterWilliamson.isIso_map_toClosed`: the change of base for a map which is a product
  with a smooth fibre up to a local equivalence.
* `FurtherNotions.WebsterWilliamson.isIso_map_toClosed_fromRefined`,
  `FurtherNotions.WebsterWilliamson.closedBaseChange`: the change of base for webs.
-/

open CategoryTheory Limits Abelian DerivedCategory Opposite
open StatementNotions.EtaleCohomology
open _root_.StatementNotions.WebsterWilliamson

universe w w'

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section Abstract

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian B] [Abelian C]
  [HasExt.{w} B] [HasExt.{w'} C] {P : A ⥤ B} {Ψ : B ⥤ C} [Ψ.Additive] [PreservesFiniteLimits Ψ]
  [PreservesFiniteColimits Ψ] {Φ : A ⥤ C} (c : P ⋙ Ψ ≅ Φ) {M : B} {L : C} (j : Ψ.obj M ≅ L) {X : A}
  {d : ℕ}

include c j in
/-- A class is killed by every morphism that kills a class of which it is the image. -/
theorem exists_forall_comp_eq_zero (h : Function.Surjective (Ψ.mapExtAddHom (P.obj X) M d))
    (x : Ext (Φ.obj X) L d) : ∃ y : Ext (P.obj X) M d, ∀ (X' : A) (m : X' ⟶ X),
      (Ext.mk₀ (P.map m)).comp y (zero_add d) = 0 →
        (Ext.mk₀ (Φ.map m)).comp x (zero_add d) = 0 := by
  obtain ⟨y, hy⟩ := h ((Ext.mk₀ (c.hom.app X)).comp (x.comp (Ext.mk₀ j.inv) (add_zero d))
    (zero_add d))
  refine ⟨y, fun X' m hm ↦ ?_⟩
  have h₁ : (Ext.mk₀ (Ψ.map (P.map m))).comp (y.mapExactFunctor Ψ) (zero_add d) = 0 := by
    rw [← Ext.mapExactFunctor_mk₀, ← Ext.mapExactFunctor_comp, hm, ← Functor.mapExtAddHom_apply,
      map_zero]
  have hc : Ψ.map (P.map m) ≫ c.hom.app X = c.hom.app X' ≫ Φ.map m := c.hom.naturality m
  rw [← Functor.mapExtAddHom_apply, hy, ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, hc,
    ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero] at h₁
  have h₂ := congrArg ((Ext.mk₀ (c.inv.app X')).comp · (zero_add d)) h₁
  rw [Ext.comp_zero, ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, Iso.inv_hom_id_app,
    Ext.mk₀_id_comp, ← Ext.comp_assoc_of_third_deg_zero] at h₂
  have h₃ := congrArg (Ext.comp · (Ext.mk₀ j.hom) (add_zero d)) h₂
  rwa [Ext.zero_comp, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Iso.inv_hom_id,
    Ext.comp_mk₀_id] at h₃

end Abstract

open _root_.WebsterWilliamson _root_.WebsterWilliamson.QuotientStack Charts Equations

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ψ : Map S T} (hψ : ψ.IsSmooth) {R : Type} [CommRing R]

/-- The part of a sheaf supported on an open substack commutes with inverse images. -/
theorem nonempty_inverseImage_extension_iso (U : OpenPart T) {X : WeilSheaf T F R}
    {Y : WeilSheaf S F R} (i : (inverseImage hψ R).obj X ≅ Y) :
    Nonempty ((inverseImage hψ R).obj ((restriction F R U ⋙ extensionByZero F R U).obj X) ≅
      (restriction F R (openPreimage ψ U) ⋙ extensionByZero F R (openPreimage ψ U)).obj Y) := by
  obtain ⟨e, he⟩ := ((isOpenQuotient_cokernel_π U X).inverseImage hψ).exists_iso
    ((isOpenQuotient_cokernel_π (openPreimage ψ U) Y).iso_comp i.hom)
  exact ⟨KernelFork.mapIsoOfIsLimit ((shortExact_counit (extensionByZeroAdjunction F R U)
    X).map_of_exact (inverseImage hψ R)).fIsKernel (shortExact_counit (extensionByZeroAdjunction F R
      (openPreimage ψ U)) Y).fIsKernel (Arrow.isoMk i e he.symm)⟩

variable {Q : QuotientStack k} {φ : Map S Q} (hφ : φ.IsSmooth) {π : Map T Q} {hπ : π.IsSmooth}
  {v : Chart Q F ⥤ Chart T F} {adj : chartMap hπ ⊣ v} {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [IsAlgClosed F]

/-- Let a map of quotient stacks factor through a local equivalence and a map whose charts are
products with a smooth algebra. Then the direct image of the constant sheaf commutes with the
restriction to closed substacks. -/
theorem isIso_map_toClosed (hψ : ψ.IsLocalEquivalence) (e : π.comp ψ = φ) (h : HasSmoothFibres adj)
    (hp : ∀ q, (adj.counit.app q).power = 0) (hl : ∀ q, (v.obj q).level = q.level)
    (E : Equations Q) (b : ℤ) :
    IsIso ((closedPart F ℤ_[ℓ] E.openPart false).map ((inverseImage (F := F) hφ
      ℤ_[ℓ]).rightAdjoint.rightDerivedFunctorPlus.map ((toClosed F ℤ_[ℓ]
        (openPreimage φ E.openPart)).app (constantTwist F ℓ S b)))) := by
  have := HasExt.standard (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))
  have := HasExt.standard (Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ]))
  obtain ⟨j⟩ := nonempty_inverseImage_extension_iso (F := F) hψ.isSmooth (E.comap π).openPart
    (constantIso F hψ.isSmooth ℓ b)
  subst e
  refine isIso_closedPart_map_toClosed _ _ (isZero_closedPart_of_ext
    (.ofIsLeftAdjoint (inverseImage hφ ℤ_[ℓ])) fun q P d x ↦ ?_) _
  by_cases hP : E.ideal q.point ≤ P.asIdeal
  · obtain ⟨y, hy⟩ := exists_forall_comp_eq_zero
      (compositeIso F ℓ hπ hψ.isSmooth hφ rfl) j (hψ.bijective_mapExtAddHom _ _ d).2 x
    obtain ⟨q', g, hg, hPg, h⟩ := exists_isEtale_map_comp_eq_zero h hp hl hP y
    exact ⟨q', g, hg, hPg, .inr (hy _ _ h)⟩
  · obtain ⟨c, hc, hcP⟩ := SetLike.not_le_iff_exists.1 hP
    let g : _ ⟶ q := q.ofEtaleMap (Localization.Away c)
    have hu : IsUnit (g.algHom c) :=
      IsLocalization.Away.algebraMap_isUnit (S := Localization.Away c) c
    exact ⟨_, g, q.isEtale_ofEtaleMap _,
      (PrimeSpectrum.localization_away_comap_range (Localization.Away c) c).ge hcP,
      .inl (Ideal.eq_top_of_isUnit_mem _
        ((E.map_ideal_point g).le (Ideal.mem_map_of_mem g.algHom hc)) hu)⟩

variable {N : ℕ} (V : Web N) [Finite V.Vertex] [Finite V.Edge] (D : V.Edge → Set (Fin N))

/-- The direct image of the constant sheaf commutes with the restriction to closed parts. -/
theorem isIso_map_toClosed_fromRefined (U : OpenPart (V.stack k)) (b : ℤ) :
    IsIso ((closedPart F ℤ_[ℓ] U false).map ((inverseImage (F := F) (V.isSmooth_fromRefined D k)
      ℤ_[ℓ]).rightAdjoint.rightDerivedFunctorPlus.map
        ((toClosed F ℤ_[ℓ] (openPreimage ((V.fromRefined D).map k) U)).app
          (constantTwist F ℓ ((V.refined D).stack k) b)))) := by
  obtain ⟨E, rfl⟩ := V.exists_openPart_eq U
  exact isIso_map_toClosed (V.isSmooth_fromRefined D k) (V.isLocalEquivalence_toProjectors D k) rfl
    Web.hasSmoothFibres_projectorAdjunction Web.power_counit_projectorAdjunction (fun _ ↦ rfl) E b

variable (k F ℓ N) in
/-- The direct images for all webs commute with the restrictions to closed parts. -/
theorem closedBaseChange : ClosedBaseChange N k F ℓ :=
  fun V _ _ D U b ↦ isIso_map_toClosed_fromRefined V D U b

end FurtherNotions.WebsterWilliamson
