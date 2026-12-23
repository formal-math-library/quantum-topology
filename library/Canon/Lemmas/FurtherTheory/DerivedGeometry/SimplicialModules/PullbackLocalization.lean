import Canon.Lemmas.InfinityCat.CartesianEquivalenceOver
import Canon.Lemmas.InfinityCat.RelativeLocalization.FibreLift

/-!
# Base change of a localization of an opfibration

Let `p : D ⥤ I` be an opfibration and `L : nerve D ⟶ E` a localization at a stable class of
vertical morphisms, strictly over the nerve of `I`.  Along every functor `a : J ⥤ I` the pullback of
`E` is the localization of the pullback of `D`.

## Main results

* `InfinityCat.RelativeLocalization.isLocalizationAt_of_isPullback`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet

namespace InfinityCat.RelativeLocalization

open CobordismGeneral.Localisation

variable {D I J : Type (u + 1)} [Category.{u} D] [Category.{u} I] [Category.{u} J] {p : D ⥤ I}
  {W : MorphismProperty D} {E E' : SSet.{u + 1}} [Quasicategory E] {L : nerve D ⟶ E}
  {q : E ⟶ nerve I}

/-- **The base change of a localization of an opfibration is a localization.** -/
theorem isLocalizationAt_of_isPullback (hp : ∀ (d : D) {i : I} (f : p.obj d ⟶ i),
      ∃ (d' : D) (φ : d ⟶ d'), p.IsStronglyCocartesian f φ)
    (hW : IsStableVertical p W) (hLq : L ≫ q = nerveMap p)
    (hL : IsLocalizationAt (nerveEdges W) L) (a : J ⥤ I) {π : E' ⟶ E} {q' : E' ⟶ nerve J}
    (sq : IsPullback π q' q (nerveMap a))
    {L' : nerve (strictPullback p a).FullSubcategory ⟶ E'}
    (hπ : L' ≫ π = nerveMap ((strictPullback p a).ι ⋙ Comma.fst p a) ≫ L)
    (hq' : L' ≫ q' = nerveMap ((strictPullback p a).ι ⋙ Comma.snd p a)) :
    IsLocalizationAt (nerveEdges (strictClass a W)) L' := by
  obtain ⟨E₀, L₀, q₀, hE₀, hq₀, hL₀q, hL₀, -, -, hbc⟩ :=
    exists_localization_over_large_baseChange hp hW (𝟙 (nerve I))
  rw [Category.comp_id] at hL₀q
  have hq : IsCoCartesianFibration q := (exists_fibre_localization hp hW hLq hL).1
  obtain ⟨T, hT, hTq, hover⟩ := exists_equivalence_over_of_isLocalizationAt hq hL₀ hL
    (hL₀q.trans hLq.symm)
  have sq₀ : IsPullback (pullback.fst q₀ (nerveMap a)) (pullback.snd q₀ (nerveMap a)) q₀
    (nerveMap a) := IsPullback.of_hasPullback _ _
  let N₁ := nerveMap ((strictPullback p a).ι ⋙ Comma.fst p a)
  let N₂ := nerveMap ((strictPullback p a).ι ⋙ Comma.snd p a)
  have w : (N₁ ≫ L₀) ≫ q₀ = N₂ ≫ nerveMap a := by
    rw [Category.assoc, hL₀q]
    exact congrArg nerveMap (strictPullback_fst p a)
  have hloc := hbc a (pullback.fst q₀ (nerveMap a)) (pullback.snd q₀ (nerveMap a))
    (by rw [Category.comp_id]; exact sq₀) (pullback.lift _ _ w) (pullback.lift_fst _ _ w)
    (pullback.lift_snd _ _ w)
  obtain ⟨T', hT'π, hT'⟩ := (hT.isEquivalenceOver hq₀ hq hTq).exists_baseChange hq₀ hq sq₀ sq
  have := (hq.of_isPullback sq).1
  have := (hq₀.of_isPullback sq₀).1
  have : Quasicategory E' := quasicategory_of_innerFibration q'
  have : Quasicategory (pullback q₀ (nerveMap a)) :=
    quasicategory_of_innerFibration (pullback.snd q₀ (nerveMap a))
  have key : AreNaturallyEquivalentOver q' (pullback.lift _ _ w ≫ T') L' :=
    hover.baseChangeOver sq hq (i := N₁)
      (by rw [Category.assoc, hT'π, pullback.lift_fst_assoc, Category.assoc]) hπ
      (by rw [hq', Category.assoc, hT'.1, pullback.lift_snd])
  exact isLocalizationAt_of_natEquiv inferInstance inferInstance
    (isLocalizationAt_comp_of_isEquivalence hloc hT'.isEquivalence)
    (natEquiv_of_areNaturallyEquivalent key.areNaturallyEquivalent)

end InfinityCat.RelativeLocalization
