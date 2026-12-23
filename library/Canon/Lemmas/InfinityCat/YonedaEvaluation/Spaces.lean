import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.UniversalLoops
import Canon.Lemmas.InfinityCat.FreeLinear.EquivalenceLifting
import Canon.Lemmas.InfinityCat.Stable.SpectraUniversal.SpectraDiagrams
import Canon.Lemmas.InfinityCat.UniversalArrowFullPart
import Canon.Lemmas.LanglandsSpectral.SL.FullInclusionUniversal
import Canon.Lemmas.InfinityCat.YonedaEvaluation.Universe

/-!
# The Yoneda lemma for functors to spaces

A functor `F` from a quasicategory `K` to spaces, represented by a point of its value at `a`, is
universal among all functors to spaces with a point of their value at `a`: evaluation at `a` on the
functors to spaces is represented by `F` with the same point.

## Main results

* `isUniversalArrow_evalAt_universe`: for functors into the universe of left families.
* `isUniversalArrow_evalAt`: for functors to spaces.

## See more

* J. Lurie, *Higher Topos Theory*, 5.1.5.2
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
open SSet InfinityCat InfinityCat.LeftStraighten Family Limits
open FoundationalLemmas.SigmaInfinity FurtherNotions.MappingSpectrum

noncomputable section

namespace InfinityCat.YonedaEvaluation

variable {A K : SSet.{u + 1}} [Quasicategory A] [Quasicategory K] [Quasicategory leftUniverse.{u}]

/-- Arrows out of the family with a single member are universal when they are initial members. -/
theorem isUniversalArrow_iff_isStronglyInitial {t : spaceFamily.{u}.total _⦋0⦌}
    (ht : IsStronglyInitial t) {G : A ⟶ leftUniverse.{u}}
    {v : (spaceFamily.{u}.pull G).total _⦋0⦌} {z : spaceFamily.{u}.total _⦋0⦌} (f : Edge t z)
    (hz : (spaceFamily.{u}.pullMap G).app _ v = z) {x : A _⦋0⦌}
    (hx : (spaceFamily.{u}.pull G).proj.app _ v = x)
    (e : Edge (spaceFamily.{u}.proj.app _ t) (G.app _ x))
    (he : e.edge = spaceFamily.{u}.proj.app _ f.edge) :
    IsUniversalArrow G e ↔ IsStronglyInitial v := by
  have hE : leftFibrations spaceFamily.{u}.proj := leftFibrations_universalFamily
  let i := (isPullback_pullMap spaceFamily.{u} G).isoPullback
  have h₁ : (pullback.fst spaceFamily.{u}.proj G).app _ (i.hom.app _ v) = z :=
    (congrArg (fun φ : (spaceFamily.{u}.pull G).total ⟶ _ => φ.app _ v)
      (IsPullback.isoPullback_hom_fst _)).trans hz
  have h₂ : (pullback.snd spaceFamily.{u}.proj G).app _ (i.hom.app _ v) = x :=
    (congrArg (fun φ : (spaceFamily.{u}.pull G).total ⟶ A => φ.app _ v)
      (IsPullback.isoPullback_hom_snd _)).trans hx
  rw [← isStronglyInitial_app_iff_of_isIso i.hom v]
  let f' := f.ofEq rfl h₁.symm
  let e' := e.ofEq rfl (congrArg (G.app _) h₂.symm)
  exact ⟨fun h => isStronglyInitial_pullback_of_edge hE ht _ f' e' he
      (h.of_endpoints_eq rfl h₂.symm e' rfl),
    fun h => (isUniversalArrow_of_isStronglyInitial_pullback hE ht _ f' e' he h).of_endpoints_eq rfl
      h₂ e rfl⟩

/-- **The Yoneda lemma in the universe of left families.** -/
theorem isUniversalArrow_evalAt_universe {t : spaceFamily.{u}.total _⦋0⦌} (ht : IsStronglyInitial t)
    {F : K ⟶ leftUniverse.{u}} {a : K _⦋0⦌} {e : Edge (spaceFamily.{u}.proj.app _ t) (F.app _ a)}
    (he : IsUniversalArrow F e) (e' : Edge (spaceFamily.{u}.proj.app _ t)
      ((SSet.evalAt leftUniverse.{u} a).app _ (SSet.diagramVertex F))) (hee' : e'.edge = e.edge) :
    IsUniversalArrow (SSet.evalAt leftUniverse.{u} a) e' := by
  have hE : leftFibrations spaceFamily.{u}.proj := leftFibrations_universalFamily
  obtain ⟨z, hz, f, hf⟩ := LeftClass.exists_edge_from hE rfl e
  have key : ∀ {C : SSet.{u + 1}} (G : C ⟶ leftUniverse.{u}) (c : C _⦋0⦌) (_ : z.1 = G.app _ c),
      ∃ v : (spaceFamily.{u}.pull G).total _⦋0⦌, (spaceFamily.{u}.pullMap G).app _ v = z ∧
        (spaceFamily.{u}.pull G).proj.app _ v = c := fun G c h =>
    ⟨⟨c, spaceFamily.{u}.ofTotal z h⟩, spaceFamily.{u}.mk_transport h z.2, rfl⟩
  obtain ⟨v, hvz, hva⟩ := key F a hz
  obtain ⟨w, hwz, hwF⟩ := key (SSet.evalAt leftUniverse.{u} a) (SSet.diagramVertex F)
    (hz.trans (SSet.evalAt_app_diagramVertex F a).symm)
  have hv := (isUniversalArrow_iff_isStronglyInitial ht f hvz hva e hf.symm).1 he
  exact (isUniversalArrow_iff_isStronglyInitial ht f hwz hwF e' (hee'.trans hf.symm)).2
    (isStronglyInitial_memberPair hva hwF (hwz.trans hvz.symm) hv)

omit [Quasicategory leftUniverse.{u}] in
/-- **The Yoneda lemma for functors to spaces.**  A universal arrow from the point to a functor to
spaces is universal for evaluation, at this functor. -/
theorem isUniversalArrow_evalAt {F : K ⟶ kanComplexNerve.{u}} {a : K _⦋0⦌}
    {e : Edge kanComplexNerve.point.{u} (F.app _ a)} (he : IsUniversalArrow F e)
    (e' : Edge kanComplexNerve.point.{u}
      ((SSet.evalAt kanComplexNerve.{u} a).app _ (SSet.diagramVertex F)))
    (hee' : e'.edge = e.edge) : IsUniversalArrow (SSet.evalAt kanComplexNerve.{u} a) e' := by
  obtain ⟨hU, Φ, E, hE, hΦ, hP, ⟨i⟩⟩ := exists_universe_equivalence.{u}
  have : Quasicategory kanComplexNerve.{u} := SSet.kanComplexNerve_isQuasicategory
  obtain ⟨-, -, Ψ, hΨ₁, hΨ₂⟩ := id hΦ
  have hΨ : IsEquivalence Ψ := ⟨this, hU, Φ, hΨ₂.symm, hΨ₁.symm⟩
  have hL : leftFibrations spaceFamily.{u}.proj := leftFibrations_universalFamily
  have : Quasicategory spaceFamily.{u}.total := DerivedGeometry.quasicategory_of_leftFibrations hL
  -- an initial member over the image of the point
  obtain ⟨t₀, ht₀, ht₀E⟩ := exists_isStronglyInitial_of_isPointFamily (hE := hE) hP
  obtain ⟨t, ht, htp⟩ : ∃ t, IsStronglyInitial t ∧
      spaceFamily.{u}.proj.app _ t = Ψ.app _ kanComplexNerve.point.{u} := by
    obtain ⟨j⟩ := vertexIso_app_of_areNaturallyEquivalent hΨ₁ (universeVertex E hE)
    obtain ⟨k⟩ := nonempty_hoIso_map Ψ ⟨i⟩
    obtain ⟨ε, hε⟩ := exists_isInvertibleEdge_of_iso (j ≪≫ k)
    obtain ⟨t, ht, f, hf⟩ := LeftClass.exists_edge_from hL ht₀E ε
    obtain ⟨I⟩ := hL.isInvertibleEdge_of_map (e := f.edge)
      (hf ▸ (isInvertibleEdge_iff_edge ε).1 hε)
    exact ⟨t, ht₀.of_invStruct (e := f) (I.ofEq rfl), ht⟩
  have h₁ := (LanglandsSpectral.isUniversalArrow_map_fullyFaithful he
    hΨ.isFullyFaithful_mapSpace).of_endpoints_eq htp.symm rfl ((e.map Ψ).ofEq htp.symm rfl) rfl
  have h₂ := isUniversalArrow_evalAt_universe ht h₁
    ((e.map Ψ).ofEq htp.symm (SSet.evalAt_app_diagramVertex (F ≫ Ψ) a).symm) rfl
  have hF := ihom_map_app_diagramVertex F Ψ
  have hev := InfinityFoundations.map_comp_evalAt Ψ a
  let e₃ : Edge (Ψ.app _ kanComplexNerve.point.{u}) ((SSet.evalAt leftUniverse.{u} a).app _
      (((ihom K).map Ψ).app _ (SSet.diagramVertex F))) :=
    (e'.map Ψ).ofEq rfl
      (congrArg (fun φ : _ ⟶ leftUniverse.{u} => φ.app _ (SSet.diagramVertex F)) hev).symm
  have h₃ : IsUniversalArrow (SSet.evalAt leftUniverse.{u} a) e₃ :=
    h₂.of_endpoints_eq htp hF.symm e₃ (congrArg (Ψ.app _) hee')
  have h₄ := h₃.comp_fullyFaithful (hΨ.ihom_map K).isFullyFaithful_mapSpace
  exact IsUniversalArrow.of_map_fullyFaithful hΨ.isFullyFaithful_mapSpace
    (h₄.of_functor_eq hev (e'.map Ψ) rfl)

end InfinityCat.YonedaEvaluation
