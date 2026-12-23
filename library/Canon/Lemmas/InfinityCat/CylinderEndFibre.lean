import Canon.Lemmas.Export.Higher.PullbackMapInvariance
import Canon.Lemmas.InfinityCat.CoCartesianSectionsUniversal
import Canon.Lemmas.InfinityCat.LeftStraighten.Lifting
import Canon.Lemmas.InfinityCat.LocalAlongLifts
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.PairsMap

/-!
# The fibre of restriction to the end of a cylinder

Let `f : X ⟶ Y` be a left fibration over `C` between left fibrations and `p` a cylinder in `C`.
When restriction of maps into `Y` to the end of the cylinder is a weak equivalence and `f` is one
on maps at the end, the fibre of restriction of maps into `X` to the end is the fibre of `f` on
maps at the start.

## Main results

* `InfinityCat.mapOver.subsingleton_π₀_fibre_end`
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace InfinityCat.mapOver

open SSet (leftFibrations ι₀ ι₁)

variable {A C X Y : SSet.{u}} {q : X ⟶ C} {q' : Y ⟶ C} (f : X ⟶ Y) (hf : f ≫ q' = q)
  (p : A ⊗ Δ[1] ⟶ C)

/-- **The fibre of restriction to the end is connected** when the fibre of `f` at the start is. -/
theorem subsingleton_π₀_fibre_end (hq : leftFibrations q) (hq' : leftFibrations q')
    (hfl : leftFibrations f)
    (hY : HigherCat.IsWeakEquivalence (precomp ι₁ (rfl : ι₁ ≫ p = _) q'))
    (hf₁ : HigherCat.IsWeakEquivalence (postcomp (ι₁ ≫ p) f hf)) (w : Δ[0] ⟶ mapOver p q')
    (h₀ : Subsingleton (SSet.π₀ (pullback (postcomp (ι₀ ≫ p) f hf) (w ≫ precomp ι₀ rfl q'))))
    (x : Δ[0] ⟶ mapOver (ι₁ ≫ p) q)
    (hx : x ≫ postcomp (ι₁ ≫ p) f hf = w ≫ precomp ι₁ rfl q') :
    Subsingleton (SSet.π₀ (pullback (precomp ι₁ (rfl : ι₁ ≫ p = _) q) x)) := by
  have := hq.kanComplex_mapOver p
  have := hq.kanComplex_mapOver (ι₀ ≫ p)
  have := hq.kanComplex_mapOver (ι₁ ≫ p)
  have := hq'.kanComplex_mapOver p
  have := hq'.kanComplex_mapOver (ι₀ ≫ p)
  have := hq'.kanComplex_mapOver (ι₁ ≫ p)
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := HigherCat.kanComplex_stdSimplex_zero
  have : Mono (ι₁ : A ⟶ A ⊗ Δ[1]) := mono_of_mono_fac (SSet.ι₁_fst _)
  have : Mono (ι₀ : A ⟶ A ⊗ Δ[1]) := mono_of_mono_fac (SSet.ι₀_fst _)
  have := fibration_postcomp hq' hfl hf p
  have := fibration_postcomp hq' hfl hf (ι₀ ≫ p)
  have := hq.fibration_precomp (ι₁ : A ⟶ A ⊗ Δ[1]) (rfl : ι₁ ≫ p = _)
  have := hq'.fibration_precomp (ι₁ : A ⟶ A ⊗ Δ[1]) (rfl : ι₁ ≫ p = _)
  have hpt : HigherCat.IsWeakEquivalence (𝟙 (Δ[0] : SSet.{u})) := HigherCat.isWeakEquivalence_id _
  -- to the start
  have hs := Export.isWeakEquivalence_pullback_map
    (f := postcomp p f hf) (g := w) (f' := postcomp (ι₀ ≫ p) f hf) (g' := w ≫ precomp ι₀ rfl q')
    (hq.isWeakEquivalence_precomp ι₀ (InfinityCat.leftAnodyne_ι₀ A) (rfl : ι₀ ≫ p = _)) hpt
    (hq'.isWeakEquivalence_precomp ι₀ (InfinityCat.leftAnodyne_ι₀ A) (rfl : ι₀ ≫ p = _))
    (postcomp_precomp _ _ _ _) (Category.id_comp _).symm
  have hc : Subsingleton (SSet.π₀ (pullback (postcomp p f hf) w)) :=
    hs.bijective_mapπ₀.1.subsingleton
  -- to the end
  have he := Export.isWeakEquivalence_pullback_map
    (f := postcomp p f hf) (g := w) (f' := postcomp p f hf ≫ precomp ι₁ (rfl : ι₁ ≫ p = _) q')
    (g' := w ≫ precomp ι₁ rfl q') (HigherCat.isWeakEquivalence_id _) hpt hY
    (Category.id_comp _).symm (Category.id_comp _).symm
  have he' := Export.isWeakEquivalence_pullback_map
    (f := precomp ι₁ (rfl : ι₁ ≫ p = _) q) (g := x)
    (f' := postcomp p f hf ≫ precomp ι₁ (rfl : ι₁ ≫ p = _) q') (g' := w ≫ precomp ι₁ rfl q')
    (HigherCat.isWeakEquivalence_id _) hpt hf₁
    (((postcomp_precomp _ _ _ _).symm).trans (Category.id_comp _).symm)
    (hx.trans (Category.id_comp _).symm)
  have : Subsingleton (SSet.π₀ (pullback (postcomp p f hf ≫ precomp ι₁ (rfl : ι₁ ≫ p = _) q')
      (w ≫ precomp ι₁ rfl q'))) := he.bijective_mapπ₀.2.subsingleton
  exact he'.bijective_mapπ₀.1.subsingleton

end InfinityCat.mapOver

end
