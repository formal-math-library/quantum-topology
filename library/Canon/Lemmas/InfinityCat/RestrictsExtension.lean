import Canon.Lemmas.InfinityCat.LeftLocalizationExistence
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan

/-!
# Extensions along a map that restricts

When restriction along `j : X ⟶ Y` is a trivial fibration on maps into `V`, maps from `X` to `V`
over the base extend strictly along `j`.

## Main results

* `InfinityCat.LeftLocalization.Restricts.exists_comp_eq`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

noncomputable section

namespace InfinityCat.LeftLocalization

variable {S : SSet.{u}} {X Y V : Over S} {j : X ⟶ Y}

/-- Maps extend strictly along a map that restricts. -/
theorem Restricts.exists_comp_eq (h : Restricts j V) (f : X ⟶ V) :
    ∃ z : Y ⟶ V, j ≫ z = f := by
  obtain ⟨s, hs⟩ := exists_section_of_trivialFibrations h
  let c : (Δ[0] : SSet.{u}) ⟶ mapOver X.hom V.hom :=
    mapOver.curry X.hom V.hom (fst X.left Δ[0] ≫ f.left) (by rw [Category.assoc, Over.w f])
  let pt : ∀ {Z : SSet.{u}}, Z ⟶ (Δ[0] : SSet.{u}) :=
    fun {Z} => SSet.const (stdSimplex.obj₀Equiv.symm 0)
  have hz : (lift (𝟙 Y.left) pt ≫ (Y.left ◁ (c ≫ s)) ≫ mapOver.ev Y.hom V.hom) ≫ V.hom =
      Y.hom := by
    rw [Category.assoc, Category.assoc, mapOver.ev_comp, whiskerLeft_fst_assoc, lift_fst_assoc,
      Category.id_comp]
  refine ⟨Over.homMk _ hz, Over.OverMorphism.ext ?_⟩
  change j.left ≫ lift (𝟙 Y.left) pt ≫ (Y.left ◁ (c ≫ s)) ≫ mapOver.ev Y.hom V.hom = f.left
  have e : j.left ≫ lift (𝟙 Y.left) pt = lift (𝟙 X.left) pt ≫ (j.left ▷ Δ[0]) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [pt]
  rw [reassoc_of% e, ← whisker_exchange_assoc, ← mapOver.whiskerLeft_precomp_ev j.left (Over.w j),
    ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, hs, Category.comp_id,
    mapOver.whiskerLeft_curry_ev, lift_fst_assoc, Category.id_comp]

end InfinityCat.LeftLocalization

end
