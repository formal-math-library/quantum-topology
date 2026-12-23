import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.RelativeLocalization.Comparison
import Canon.Lemmas.InfinityCat.RelativeLocalization.LargeFibres

/-!
# The fibres of every localization of an opfibration

Let `p : D ⥤ I` have strongly cocartesian lifts and let `W` be a stable class of vertical
morphisms.  Every localization `q : E ⟶ N I` of the nerve of `D` at `W` over the nerve of `I` is
equivalent over `N I` to the relative one, so its fibre over an object is the localization of the
category over that object at the morphisms in `W` (Hinich, *Dwyer–Kan localization revisited*,
2.1.4).

## Main results

* `InfinityCat.exists_over_of_areNaturallyEquivalent`: moving a map over the base.
* `InfinityCat.RelativeLocalization.exists_fibre_localization`: fibres of localizations.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

namespace InfinityCat

/-- A map into a coCartesian fibration whose projection is naturally equivalent to `r` is
naturally equivalent to a map over `r`. -/
theorem exists_over_of_areNaturallyEquivalent {X Y S : SSet.{u}} [Quasicategory S] {q : Y ⟶ S}
    (hq : IsCoCartesianFibration q) (T : X ⟶ Y) {r : X ⟶ S}
    (h : AreNaturallyEquivalent (T ≫ q) r) :
    ∃ T' : X ⟶ Y, T' ≫ q = r ∧ AreNaturallyEquivalent T T' := by
  have := hq.1
  have : Quasicategory Y := quasicategory_of_innerFibration q
  obtain ⟨H, h₀, h₁, hH⟩ := h
  obtain ⟨L, hL, hL₀, hLco⟩ := hq.exists_coCartesian_homotopy T H h₀
  refine ⟨ι₁ ≫ L, by rw [Category.assoc, hL, h₁], L, hL₀, rfl, fun k => ?_⟩
  refine (isInvertibleEdge_iff_edge _).2 (IsCoCartesianEdge.isInvertibleEdge_of_base hq.1
    (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ L))) (hLco k) ?_)
  refine (congrArg S.IsInvertibleEdge ?_).mpr ((isInvertibleEdge_iff_edge _).1 (hH k))
  change q.app _ (SSet.yonedaEquiv _) = SSet.yonedaEquiv _
  rw [← SSet.yonedaEquiv_comp, Category.assoc, hL]

namespace RelativeLocalization

open Monadicity CobordismGeneral.Localisation

variable {D I : Type (u + 1)} [Category.{u} D] [Category.{u} I] {p : D ⥤ I}

/-- **The fibres of every localization of an opfibration are localizations.** -/
theorem exists_fibre_localization (hp : ∀ (d : D) {i : I} (f : p.obj d ⟶ i),
      ∃ (d' : D) (φ : d ⟶ d'), p.IsStronglyCocartesian f φ)
    {W : MorphismProperty D} (hW : IsStableVertical p W)
    {E : SSet.{u + 1}} [Quasicategory E] {L : nerve D ⟶ E} {q : E ⟶ nerve I}
    (hLq : L ≫ q = nerveMap p) (hL : IsLocalizationAt (nerveEdges W) L) :
    IsCoCartesianFibration q ∧ ∀ i : I,
      ∃ l : nerve (p.Fiber i) ⟶ (fibre q (ComposableArrows.mk₀ i) : SSet.{u + 1}),
        AreNaturallyEquivalent (l ≫ (fibre q (ComposableArrows.mk₀ i)).ι)
            (nerveMap (Functor.Fiber.fiberInclusion : p.Fiber i ⥤ D) ≫ L) ∧
          IsLocalizationAt (nerveEdges (W.inverseImage Functor.Fiber.fiberInclusion)) l := by
  obtain ⟨E₀, L₀, q₀, hE₀, hq₀, hL₀q, hL₀, -, hfib⟩ :=
    exists_localization_over_large_fibres hp hW (𝟙 (nerve I))
  rw [Category.comp_id] at hL₀q
  have hiso : ∀ (d : D) {j : I} (α : p.obj d ≅ j), ∃ (d' : D) (φ : d ≅ d'),
      p.IsHomLift α.hom φ.hom := fun d j α => by
    obtain ⟨d', φ, hφ⟩ := hp d α.hom
    have : IsIso φ := Functor.IsStronglyCocartesian.isIso_of_base_isIso p α.hom φ
    exact ⟨d', asIso φ, hφ.toIsHomLift⟩
  have hq : IsCoCartesianFibration q :=
    isCoCartesianFibration_of_isLocalizationAt.{u + 1, u} hq₀ hL₀ hL hL₀q hLq hiso
  obtain ⟨T, hT, hLT⟩ := exists_isEquivalence_of_isLocalizationAt hL₀ hL
  obtain ⟨T', hT'q, hTT'⟩ := exists_over_of_areNaturallyEquivalent hq T (r := q₀)
    (areNaturallyEquivalent_of_natEquiv (natEquiv_of_comp hL₀ inferInstance (by
      rw [← Category.assoc, hL₀q, ← hLq]
      exact natEquiv_comp_right hLT q)))
  refine ⟨hq, fun i => ?_⟩
  obtain ⟨l₀, hl₀, hloc⟩ := hfib i
  have := hq₀.1
  have := hq.1
  have hfibre : IsEquivalence (fibreMap T' hT'q (ComposableArrows.mk₀ i)) :=
    ((hT.of_areNaturallyEquivalent hTT').isEquivalenceOver hq₀ hq hT'q).isEquivalence_fibreMap _
  refine ⟨l₀ ≫ fibreMap T' hT'q (ComposableArrows.mk₀ i), ?_,
    isLocalizationAt_comp_of_isEquivalence hloc hfibre⟩
  have e : (l₀ ≫ fibreMap T' hT'q (ComposableArrows.mk₀ i)) ≫
      (fibre q (ComposableArrows.mk₀ i)).ι =
        (nerveMap (Functor.Fiber.fiberInclusion : p.Fiber i ⥤ D) ≫ L₀) ≫ T' :=
    (Category.assoc _ _ _).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ T') hl₀))
  rw [e, Category.assoc]
  exact ((hTT'.symm.comp_left L₀).trans (areNaturallyEquivalent_of_natEquiv hLT)).comp_left _

end RelativeLocalization

end InfinityCat
