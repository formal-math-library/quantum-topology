import Canon.Lemmas.DerivedGeometry.CotangentSpacePoint
import Canon.Lemmas.InfinityCat.Filtered.LeftLifting
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.DeformationMaps

/-!
# Deformations form a left fibration

The edges of points over augmentations that end at a given point over `K` lift along left horns,
because the end of the interval is glued on by left anodyne maps.

## Main results

* `LanglandsSpectral.leftFibrations_deformationsOver`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry
open DerivedGeometry.Prestack (deformations)
open DerivedGeometry.CotangentSpacePoint (pointVertex augmentations_evalAt_one)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k} {Y : Prestack k} {σ : Y.points _⦋0⦌}

/-- **The deformations of a point over `K` form a left fibration.** -/
theorem leftFibrations_deformationsOver (hσ : Y.proj.app _ σ = pointVertex K) :
    leftFibrations (deformationsOver K Y σ).hom := by
  intro A B j hj
  refine ⟨fun {f g} sq => ?_⟩
  let o : (Δ[1] : SSet.{u + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm (Fin.last 1)
  let i : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1] := SSet.const o
  have : Mono i := stdSimplex.isTerminalObj₀.mono_from _
  let e := (deformations K Y σ).ι
  let F := f ≫ e ≫ pullback.fst _ _
  let H := g ≫ augmentations K
  have hi : ∀ {Z X : SSet.{u + 1}} (G : Z ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X),
      i ▷ Z ≫ MonoidalClosed.uncurry G = snd _ _ ≫ G ≫ SSet.evalAt X o := by
    intro Z X G
    have h : i ▷ Z = lift (SSet.const o) (snd _ _) := by
      ext1 <;> simp [i, SSet.comp_const]
    rw [h, MonoidalClosed.uncurry_eq, lift_whiskerLeft_assoc, SSet.evalAt]
    simp only [← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id]
  have hF : F ≫ SSet.evalAt _ o = SSet.const σ := by
    ext n x
    obtain ⟨φ, hφ⟩ := (f.app n x).2
    obtain rfl : φ = (SimplexCategory.isTerminalZero.from n.unop).op :=
      Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)
    exact hφ.symm
  have hFH : F ≫ (ihom _).map Y.proj = j ≫ H := by
    simp only [F, H, e, Category.assoc, pullback.condition]
    exact (by simpa using congrArg (· ≫ augmentations K) sq.w)
  obtain ⟨L, hL, hu, hv⟩ := Y.property.exists_lift_pushoutProduct i j
    (leftAnodyne_pushoutObjObjι _ (leftHornInclusions_le_leftAnodyne _ hj))
    (MonoidalClosed.uncurry H) (SSet.const σ) (MonoidalClosed.uncurry F)
    (by rw [hi, Category.assoc, augmentations_evalAt_one, SSet.comp_const, SSet.comp_const,
      SSet.const_comp, hσ])
    (by rw [← MonoidalClosed.uncurry_natural_right, hFH, MonoidalClosed.uncurry_natural_left])
    (by rw [hi, hF, SSet.comp_const, SSet.comp_const])
  let l := MonoidalClosed.curry L
  have hlast : l ≫ SSet.evalAt _ o = SSet.const σ := by
    have h := congrArg (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 B) ≫ ·)
      ((hi l).symm.trans ((congrArg (i ▷ B ≫ ·) (MonoidalClosed.uncurry_curry L)).trans hu))
    simpa [SSet.comp_const] using h
  let m : B ⟶ pullback ((ihom _).map Y.proj) (augmentations K) := pullback.lift l g (by
    rw [← MonoidalClosed.curry_natural_right, hL, MonoidalClosed.curry_uncurry])
  have hm : Subcomplex.range m ≤ deformations K Y σ := by
    rintro n _ ⟨x, rfl⟩
    refine ⟨(SimplexCategory.isTerminalZero.from _).op, ?_⟩
    change _ = (m ≫ pullback.fst _ _ ≫ SSet.evalAt _ o).app n x
    rw [pullback.lift_fst_assoc, hlast]
    rfl
  refine ⟨⟨Subcomplex.lift m hm, (cancel_mono e).1 (pullback.hom_ext ?_ ?_), ?_⟩⟩
  · simp only [e, Category.assoc, Subcomplex.lift_ι_assoc, m, pullback.lift_fst]
    rw [← MonoidalClosed.curry_natural_left, hv, MonoidalClosed.curry_uncurry]
  · simp only [e, Category.assoc, Subcomplex.lift_ι_assoc, m, pullback.lift_snd]
    exact sq.w.symm
  · exact (Subcomplex.lift_ι_assoc _ _ _).trans (pullback.lift_snd _ _ _)

end LanglandsSpectral

end
