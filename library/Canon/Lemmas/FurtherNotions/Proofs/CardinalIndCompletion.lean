import Canon.Bridge.Proofs.InfinityCat.IndCompletion.FilteredExtensionExists
import Canon.Bridge.Proofs.InfinityCat.SpanDiagram.ClosedValue
import Canon.Lemmas.SatakeTheory.IndCompletion.Proofs.Cardinal.UniversalProperty

/-!
# Completions under `κ`-filtered colimits are the equivalences out of `Ind_κ(C)`

`SatakeTheory.IsCardinalIndCompletion` asks a functor `f : C ⟶ D` to be fully faithful and to have
`κ`-compact values that generate `D` under small `κ`-filtered colimits.  For a small
infinity-category `C` and a regular cardinal `κ`, Lurie tests the extension of `f` instead: the
functor `F : Ind_κ(C) ⟶ D` that restricts to `f` along the Yoneda embedding and preserves small
`κ`-filtered colimits.  It exists, is unique up to natural equivalence, and is an equivalence
exactly when `f` passes the first test.  So `f` passes exactly when `D` is equivalent to `Ind_κ(C)`
under `C`.

See more: Lurie, *Higher topos theory*, Propositions 5.3.5.10 and 5.3.5.11.

## Main results

* `FurtherNotions.exists_isCardinalContinuous_extension`: the extension exists.
* `FurtherNotions.areNaturallyEquivalent_of_restriction`: the extension is unique.
* `FurtherNotions.isCardinalIndCompletion_iff_isEquivalence`: the test on the extension.
* `FurtherNotions.isCardinalIndCompletion_iff_exists_isEquivalence`: the functors that exhibit a
  completion are those that extend to an equivalence out of `Ind_κ(C)`.
-/

universe w v u

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite SSet
open InfinityCat InfinityFoundations SatakeTheory SatakeTheory.IndCompletion

noncomputable section

namespace FurtherNotions

/-- An infinity-category equivalent to one with small `κ`-filtered colimits has them too. -/
theorem hasCardinalFilteredColimits_of_isEquivalence {κ : Cardinal.{w}} {X Y : SSet.{u}}
    {F : X ⟶ Y} (hF : InfinityCat.IsEquivalence F) (hX : HasCardinalFilteredColimits κ X) :
    HasCardinalFilteredColimits κ Y := by
  obtain ⟨_, _, G, -, hG⟩ := id hF
  intro K hKs hK p
  obtain ⟨c, hc⟩ := hX K hKs hK (p ≫ G)
  have h₁ : InfinityCat.IsColimitCocone (coconeCylinder c ≫ F) (F.app _ (coconeApex c)) := by
    have h := isColimitCocone_of_sset ((mapsToColimit_iff F c).1 ((hF.mapsToColimit_iff c).2 hc))
    rwa [coconeCylinder_coconeSpaceMap, coconeApex_coconeSpaceMap] at h
  have hp : AreNaturallyEquivalent ((p ≫ G) ≫ F) p := by
    have h := hG.comp_left p
    rwa [Category.comp_id, ← Category.assoc] at h
  obtain ⟨h', hh', hcol⟩ := exists_isColimitCocone_of_areNaturallyEquivalent h₁
    (p := p) (by rwa [← Category.assoc, ι₀_coconeCylinder])
  obtain ⟨c', hc', hx'⟩ := exists_coconeCylinder_eq h' _ hh' hcol.choose
  rw [← hc', ← hx'] at hcol
  exact ⟨c', hcol.sset⟩

variable {C : SSet.{w + 1}} [Quasicategory C] [∀ n, Small.{w} (C.obj n)] {κ : Cardinal.{w}}
  (hκ : κ.IsRegular) {j : C ⟶ (indCategory C κ hκ : SSet.{w + 1})}
  (hj : IsYonedaEmbedding (j ≫ (indCategory C κ hκ).ι)) {D : SSet.{max (w + 1) v}}
  [Quasicategory D] {f : SSet.uliftFunctor.{v, w + 1}.obj C ⟶ D}

include hj

/-- A functor from a small infinity-category `C` to one with small `κ`-filtered colimits extends to
`Ind_κ(C)` preserving them. -/
theorem exists_isCardinalContinuous_extension (hD : HasCardinalFilteredColimits κ D)
    (f : SSet.uliftFunctor.{v, w + 1}.obj C ⟶ D) :
    ∃ F : SSet.uliftFunctor.{v, w + 1}.obj (indCategory C κ hκ : SSet.{w + 1}) ⟶ D,
      IsCardinalContinuous κ F ∧
        AreNaturallyEquivalent (SSet.uliftFunctor.{v, w + 1}.map j ≫ F) f := by
  obtain ⟨x, hx⟩ :=
    (isEquivalence_restriction_indCategory.{w, v} hκ hj rfl hD).exists_vertexIso_app
      (homVertexEquiv _ D f)
  refine ⟨homOfVertex x.1, (vertex_mem_fullSubcomplex_iff _).1 x.2,
    areNaturallyEquivalent_iff_vertexIso.2 ((congrArg (fun a => VertexIso _ a _) ?_).mp hx)⟩
  apply (homVertexEquiv _ D).symm.injective
  rw [Equiv.symm_apply_apply]
  exact RightCompleteness.homOfVertex_pre _ x.1

/-- Functors out of `Ind_κ(C)` that preserve small `κ`-filtered colimits are naturally equivalent if
their restrictions to `C` are. -/
theorem areNaturallyEquivalent_of_restriction (hD : HasCardinalFilteredColimits κ D)
    {F G : SSet.uliftFunctor.{v, w + 1}.obj (indCategory C κ hκ : SSet.{w + 1}) ⟶ D}
    (hF : IsCardinalContinuous κ F) (hG : IsCardinalContinuous κ G)
    (h : AreNaturallyEquivalent (SSet.uliftFunctor.{v, w + 1}.map j ≫ F)
      (SSet.uliftFunctor.{v, w + 1}.map j ≫ G)) : AreNaturallyEquivalent F G := by
  let x : ∀ K : SSet.uliftFunctor.{v, w + 1}.obj (indCategory C κ hκ : SSet.{w + 1}) ⟶ D,
      IsCardinalContinuous κ K → (cardinalContinuousFunctors κ _ D : SSet) _⦋0⦌ := fun K hK =>
    ⟨homVertexEquiv _ D K, (vertex_mem_fullSubcomplex_iff _).2
      (show IsCardinalContinuous κ ((homVertexEquiv _ D).symm _) by rwa [Equiv.symm_apply_apply])⟩
  have hx : ∀ K hK, (homVertexEquiv _ D).symm
      (((cardinalContinuousFunctors κ _ D).ι ≫
        (pre (SSet.uliftFunctor.{v, w + 1}.map j)).app D).app _ (x K hK)) =
      SSet.uliftFunctor.{v, w + 1}.map j ≫ K := fun K hK => by
    refine (RightCompleteness.homOfVertex_pre _ (x K hK).1).trans ?_
    exact congrArg _ ((homVertexEquiv _ D).symm_apply_apply K)
  rw [← hx F hF, ← hx G hG, areNaturallyEquivalent_iff_vertexIso, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply] at h
  exact areNaturallyEquivalent_iff_vertexIso.2
    (nonempty_hoIso_map (cardinalContinuousFunctors κ _ D).ι
      ((isEquivalence_restriction_indCategory.{w, v} hκ hj rfl hD).vertexIso_of_map h))

/-- **The completion under `κ`-filtered colimits, tested on the extension.**  A functor `f` from a
small infinity-category `C` exhibits a completion under small `κ`-filtered colimits exactly when its
extension to `Ind_κ(C)` that preserves them is an equivalence. -/
theorem isCardinalIndCompletion_iff_isEquivalence (hD : HasCardinalFilteredColimits κ D)
    {F : SSet.uliftFunctor.{v, w + 1}.obj (indCategory C κ hκ : SSet.{w + 1}) ⟶ D}
    (hF : IsCardinalContinuous κ F)
    (he : AreNaturallyEquivalent (SSet.uliftFunctor.{v, w + 1}.map j ≫ F) f) :
    IsCardinalIndCompletion κ f ↔ InfinityCat.IsEquivalence F :=
  (isEquivalence_iff_isCardinalIndCompletion hκ.aleph0_le
    (isCardinalIndCompletion_ulift.{w, v, w + 1} (isCardinalIndCompletion_indCategory hκ hj rfl))
    hD hF he).symm

/-- A functor from a small infinity-category `C` exhibits a completion under small `κ`-filtered
colimits exactly when it extends to an equivalence from `Ind_κ(C)`. -/
theorem isCardinalIndCompletion_iff_exists_isEquivalence :
    IsCardinalIndCompletion κ f ↔
      ∃ F : SSet.uliftFunctor.{v, w + 1}.obj (indCategory C κ hκ : SSet.{w + 1}) ⟶ D,
        InfinityCat.IsEquivalence F ∧
          AreNaturallyEquivalent (SSet.uliftFunctor.{v, w + 1}.map j ≫ F) f := by
  constructor
  · intro h
    obtain ⟨F, hF, he⟩ := exists_isCardinalContinuous_extension hκ hj h.2.2.1 f
    exact ⟨F, (isCardinalIndCompletion_iff_isEquivalence hκ hj h.2.2.1 hF he).1 h, he⟩
  · rintro ⟨F, hF, he⟩
    have hI := isCardinalIndCompletion_ulift.{w, v, w + 1}
      (isCardinalIndCompletion_indCategory hκ hj rfl)
    exact (isCardinalIndCompletion_iff_isEquivalence hκ hj
      (hasCardinalFilteredColimits_of_isEquivalence hF hI.2.2.1)
      (fun _ _ _ c _ hc => (hF.mapsToColimit_iff c).2 hc) he).2 hF

end FurtherNotions

end
