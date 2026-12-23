/-
The orientation of the torus in the two parts of the library.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Surface.TorusOrientation
import Canon.Other.Proofs.Lemmas.Skein.Torus.AngleLink

/-!
# The orientation of the torus

Both parts of the library orient the torus `Circle × Circle` by its two angles, longitude first.

## Main results

* `Published2.Links.TorusOrientation.toOther_torusOrientation`
-/

open Module
open scoped Manifold ContDiff

namespace Published2.Links.TorusOrientation

/-- The plane oriented by its standard basis is the product of two oriented lines. -/
theorem prod_realOrientation :
    Canon.prodOrientation Canon.realOrientation Canon.realOrientation =
      Canon.Skein.Torus.planeOrientation := by
  let b : Basis (Fin (finrank ℝ ℝ)) ℝ ℝ :=
    (Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)
  have hb : Canon.IsPositiveFrame Canon.realOrientation b :=
    Canon.isPositiveFrame_orientation_self b
  refine (Canon.isPositiveFrame_basis_iff _ _).1 ?_
  refine Eq.mp (congrArg (Canon.IsPositiveFrame _) ?_)
    ((Canon.isPositiveFrame_prodOrientation_iff _ _ _ _).2 (Or.inl ⟨hb, hb⟩))
  funext i
  obtain ⟨i, rfl⟩ := (finCongr (show 2 = finrank ℝ (ℝ × ℝ) by simp)).surjective i
  fin_cases i
  · have h : (Canon.prodFrameEquiv ℝ ℝ).symm (finCongr (by simp) (0 : Fin 2)) =
        Sum.inl (finCongr (finrank_self ℝ).symm 0) :=
      (Equiv.symm_apply_eq _).2 (Fin.ext (by simp [Canon.prodFrameEquiv]))
    simp only [Fin.zero_eta, Canon.prodFrame, Function.comp_apply, h]
    simp [b]
  · have h : (Canon.prodFrameEquiv ℝ ℝ).symm (finCongr (by simp) (1 : Fin 2)) =
        Sum.inr (finCongr (finrank_self ℝ).symm 0) :=
      (Equiv.symm_apply_eq _).2 (Fin.ext (by simp [Canon.prodFrameEquiv]))
    simp only [Fin.mk_one, Canon.prodFrame, Function.comp_apply, h]
    simp [b]

/-- **The standard orientation of the torus** is the same in both parts of the library. -/
theorem toOther_torusOrientation :
    Surface.torusOrientation.toOther = Canon.Skein.Torus.orientation := by
  have h : Manifold.Orientation.ofOther Canon.Skein.Torus.orientation =
      Surface.torusOrientation := by
    refine Surface.eq_torusOrientation_of_preserves_torusCover ?_
    rw [← Manifold.Orientation.preserves_toOther_iff, Manifold.Orientation.toOther_ofOther,
      Manifold.Orientation.toOther_prod, Manifold.Orientation.toOther_ofModel]
    intro v
    have h := Canon.Skein.Torus.isOrientationPreserving_angleMap v
    have e : Canon.Skein.Torus.angleMap 1 = Prod.map Circle.exp Circle.exp :=
      funext fun w => by simp [Canon.Skein.Torus.angleMap, Prod.map]
    rw [e] at h
    show Canon.PreservesOrientation (Canon.differential (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) _ _ v).toLinearMap
      (Canon.prodOrientation Canon.realOrientation Canon.realOrientation) _
    rw [prod_realOrientation, ← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact h
  rw [← h, Manifold.Orientation.toOther_ofOther]

end Published2.Links.TorusOrientation
