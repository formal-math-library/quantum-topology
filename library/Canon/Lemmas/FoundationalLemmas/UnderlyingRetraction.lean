/-
A localisation of categories of operators by a retraction restricts to the underlying categories.
-/
import Canon.Lemmas.InfinityCat.FinPointedQuasicategory
import Canon.Lemmas.InfinityCat.PullbackFibreHo
import Canon.Lemmas.InfinityCat.RetractionLocalization
import Canon.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Basic

/-!
# Retractions over the finite pointed sets and their underlying categories

A map `i : O ⟶ T` over `N(Fin∗)` with a section `s` and a homotopy from `i ≫ s` to the identity
that stays over the base cuts down to the fibres over `⟨1⟩`.  So the fibre of `T` is the
localization of the fibre of `O` at a class `W` as soon as `i` inverts `W` in the fibre and the
components of the homotopy lie in `W`.

## Main results

* `FoundationalLemmas.underlyingMap`: the map of fibres over `⟨1⟩` of a map over `N(Fin∗)`.
* `FoundationalLemmas.isLocalizationAt_underlyingMap_of_retraction`.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial SSet

noncomputable section

namespace FoundationalLemmas

variable {O T A : SSet.{u}} {p : O ⟶ finPointedNerve.{u}} {q : T ⟶ finPointedNerve.{u}}

/-- The inclusion of the fibre over `⟨1⟩` lies over the constant map at `⟨1⟩`. -/
theorem underlyingι_comp_eq (p : O ⟶ finPointedNerve.{u}) :
    underlyingι p ≫ p = const (finStarVertex 1) := by
  rw [underlyingι, pullback.condition, comp_const]

/-- Two maps into the fibre over `⟨1⟩` that agree in the total space are equal. -/
theorem underlying_hom_ext {f g : A ⟶ underlyingCategory p}
    (h : f ≫ underlyingι p = g ≫ underlyingι p) : f = g :=
  pullback.hom_ext h (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- A simplex of the fibre over `⟨1⟩` is determined by its image in the total space. -/
theorem underlyingι_app_injective {n : ℕ} {x y : (underlyingCategory p) _⦋n⦌}
    (h : (underlyingι p).app _ x = (underlyingι p).app _ y) : x = y := by
  obtain ⟨f, rfl⟩ := SSet.yonedaEquiv.surjective x
  obtain ⟨g, rfl⟩ := SSet.yonedaEquiv.surjective y
  rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp] at h
  exact congrArg _ (underlying_hom_ext (SSet.yonedaEquiv.injective h))

/-- A map over `N(Fin∗)` restricted to the fibres over `⟨1⟩`. -/
def underlyingMap (i : O ⟶ T) (hi : i ≫ q = p) :
    underlyingCategory p ⟶ underlyingCategory q :=
  pullback.lift (underlyingι p ≫ i) (pullback.snd p _) (by
    rw [Category.assoc, hi, underlyingι_comp_eq, comp_const])

/-- The restricted map commutes with the inclusions of the fibres. -/
@[reassoc]
theorem underlyingMap_comp_underlyingι (i : O ⟶ T) (hi : i ≫ q = p) :
    underlyingMap i hi ≫ underlyingι q = underlyingι p ≫ i :=
  pullback.lift_fst _ _ _

/-- The fibre over `⟨1⟩` of an inner fibration over `N(Fin∗)` is a quasi-category. -/
theorem quasicategory_underlying_of_innerFibrations (hp : innerFibrations p) :
    (underlyingCategory p).Quasicategory := by
  have := (innerFibrations.{u}).pullback_snd p (const (X := Δ[0]) (finStarVertex.{u} 1)) hp
  exact (quasicategory_iff_of_isTerminal (pullback.snd p (const (finStarVertex 1)))
    stdSimplex.isTerminalObj₀).2 ⟨this⟩

/-- A retraction over `N(Fin∗)` restricts to a localization of the fibres over `⟨1⟩`. -/
theorem isLocalizationAt_underlyingMap_of_retraction (hp : innerFibrations p)
    (hq : innerFibrations q) (i : O ⟶ T) (hi : i ≫ q = p) (s : T ⟶ O) (hs : s ≫ i = 𝟙 T)
    (h : O ⊗ Δ[1] ⟶ O) (h₀ : ι₀ ≫ h = i ≫ s) (h₁ : ι₁ ≫ h = 𝟙 O) (hh : h ≫ p = fst _ _ ≫ p)
    (W : (underlyingCategory p) _⦋1⦌ → Prop)
    (hW : ∀ w, W w → (underlyingCategory q).IsInvertibleEdge ((underlyingMap i hi).app _ w))
    (hS : ∀ (a : (underlyingCategory p) _⦋0⦌) w, (underlyingι p).app _ w =
      yonedaEquiv (lift (const ((underlyingι p).app _ a)) (𝟙 Δ[1]) ≫ h) → W w) :
    IsLocalizationAt W (underlyingMap i hi) := by
  have := quasicategory_underlying_of_innerFibrations hp
  have := quasicategory_underlying_of_innerFibrations hq
  have hsp : s ≫ p = q := by rw [← hi, reassoc_of% hs]
  let h' : underlyingCategory p ⊗ Δ[1] ⟶ underlyingCategory p :=
    pullback.lift (underlyingι p ▷ Δ[1] ≫ h) (fst _ _ ≫ pullback.snd p _) (by
      rw [Category.assoc, hh, whiskerRight_fst_assoc, underlyingι_comp_eq, comp_const,
        comp_const])
  have h'ι : h' ≫ underlyingι p = underlyingι p ▷ Δ[1] ≫ h := pullback.lift_fst _ _ _
  refine isLocalizationAt_of_retraction (underlyingMap i hi) (underlyingMap s hsp) ?_ hW h' ?_ ?_
    fun a => hS a _ ?_
  · refine underlying_hom_ext ?_
    rw [Category.assoc, underlyingMap_comp_underlyingι, underlyingMap_comp_underlyingι_assoc,
      hs, Category.comp_id, Category.id_comp]
  · refine underlying_hom_ext ?_
    rw [Category.assoc, h'ι, Category.assoc, underlyingMap_comp_underlyingι,
      underlyingMap_comp_underlyingι_assoc, ← h₀, ι₀_comp_assoc]
  · refine underlying_hom_ext ?_
    rw [Category.assoc, h'ι, Category.id_comp, ι₁_comp_assoc, h₁, Category.comp_id]
  · rw [← SSet.yonedaEquiv_comp, Category.assoc, h'ι, lift_whiskerRight_assoc, const_comp]

end FoundationalLemmas
