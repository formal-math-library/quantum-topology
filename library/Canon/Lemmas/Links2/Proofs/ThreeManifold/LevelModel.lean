/-
Collars of regular levels in the proofs and oriented bicollars of the library.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.LevelModel
import Canon.Published2.LevelSurface.OrientedBicollar

/-!
# Regular levels with a collar

`Canon.Chartwise.LevelModel o g` is a closed oriented surface together with a collar of the zero set
of the function `g` on the 3-manifold with orientation `o`. These are the closed oriented surfaces
with an official oriented bicollar, `Published2.LevelSurface.IsOrientedBicollar`.

## Main definition

* `Published2.Links.ThreeManifold.levelModelEquiv`: the equivalence.
-/

open Set
open scoped Manifold ContDiff

namespace Published2.Links.ThreeManifold

open Manifold (Orientation)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- For a closed oriented surface `F` and an oriented 3-manifold, a map of `F × ℝ` preserves the
official orientations exactly when it satisfies the condition of the proofs. -/
theorem preserves_prod_line_iff (F : Canon.ClosedOrientedManifold 2)
    (o : Canon.ManifoldOrientation (𝓡 3) N) (c : F.carrier × ℝ → N) :
    ((Orientation.ofOther F.orientation).prod Manifold.lineOrientation).Preserves
        (Orientation.ofOther o) c ↔
      ∀ z, Canon.PreservesOrientation
        (Canon.differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) c z).toLinearMap
        (Canon.prodOrientation (F.orientation.orient z.1) Canon.realOrientation)
        (o.orient (c z)) := by
  rw [← Orientation.preserves_toOther_iff, Orientation.toOther_prod]
  rfl

/-- Two real numbers have the same sign exactly when they are positive together and zero
together. -/
theorem sign_eq_sign_iff {a b : ℝ} :
    SignType.sign a = SignType.sign b ↔ (0 < a ↔ 0 < b) ∧ (a = 0 ↔ b = 0) := by
  constructor
  · intro h
    exact ⟨by rw [← sign_eq_one_iff, h, sign_eq_one_iff],
      by rw [← sign_eq_zero_iff, h, sign_eq_zero_iff]⟩
  · rintro ⟨h, h0⟩
    rcases lt_trichotomy b 0 with hb | rfl | hb
    · rw [sign_neg hb, sign_neg]
      exact lt_of_le_of_ne (not_lt.1 fun ha => hb.not_gt (h.1 ha)) fun ha => hb.ne (h0.1 ha)
    · rw [h0.2 rfl]
    · rw [sign_pos hb, sign_pos (h.2 hb)]

/-- A closed oriented surface with a collar of the zero set of a function on an oriented 3-manifold,
in the sense of the proofs, is a closed oriented surface with an official oriented bicollar; the
surface and the collar stay the same. -/
def levelModelEquiv (o : Canon.ManifoldOrientation (𝓡 3) N) (g : N → ℝ) :
    Canon.Chartwise.LevelModel o g ≃ Σ F : Canon.ClosedOrientedManifold 2,
      {c : F.carrier × ℝ → N // LevelSurface.IsOrientedBicollar
        (Orientation.ofOther F.orientation) (Orientation.ofOther o) g c} where
  toFun L := ⟨L.surface, L.collar, L.isLocalDiffeomorph, L.injective,
    (preserves_prod_line_iff _ _ _).2 L.preservesOrientation,
    fun x t => sign_eq_sign_iff.2 ⟨L.pos_iff x t, L.zero_iff x t⟩, L.zeros_subset⟩
  invFun L := ⟨L.1, L.2.1, L.2.2.1, L.2.2.2.1,
    fun x t => (sign_eq_sign_iff.1 (L.2.2.2.2.2.1 x t)).1,
    fun x t => (sign_eq_sign_iff.1 (L.2.2.2.2.2.1 x t)).2, L.2.2.2.2.2.2,
    (preserves_prod_line_iff _ _ _).1 L.2.2.2.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Published2.Links.ThreeManifold
