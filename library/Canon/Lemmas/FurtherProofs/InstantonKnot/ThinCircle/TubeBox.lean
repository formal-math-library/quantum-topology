/-
Neighbourhoods of the core of a tube in the cylinder over a three-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.Sum

/-!
# Neighbourhoods of a knot in the cylinder

The sets `FurtherProofs.InstantonKnot.tubeBox` are compact, and each of them lies in the interior
of the larger ones.
-/

open scoped Manifold ContDiff
open Set Manifold Metric

namespace FurtherProofs.InstantonKnot.IsTube

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {τ : Circle × ℂ → Y} (h : IsTube τ)
include h

theorem isCompact_tubeBox (b : ℝ) : IsCompact (tubeBox τ b) := by
  have h1 : tubeBox τ b = Prod.map id τ '' (Icc (-b) b ×ˢ (univ ×ˢ closedBall 0 b)) := by
    ext ⟨t, y⟩
    simp [tubeBox, abs_le, and_assoc]
  rw [h1]
  exact (isCompact_Icc.prod (isCompact_univ.prod (isCompact_closedBall 0 b))).image
    (continuous_id.prodMap h.isLocalDiffeomorph.contMDiff.continuous)

theorem tubeBox_subset_interior {b b' : ℝ} (hb : b < b') :
    tubeBox τ b ⊆ interior (tubeBox τ b') := by
  refine subset_interior_iff.2 ⟨Prod.map id τ '' (Ioo (-b') b' ×ˢ (univ ×ˢ ball 0 b')),
    (IsOpenMap.id.prodMap h.isLocalDiffeomorph.isOpenMap) _
      (isOpen_Ioo.prod (isOpen_univ.prod isOpen_ball)), ?_, ?_⟩
  · rintro ⟨t, _⟩ ⟨ht, p, hp, rfl⟩
    exact ⟨(t, p), ⟨abs_lt.1 (lt_of_le_of_lt ht hb), mem_univ _,
      mem_ball_zero_iff.2 (hp.trans_lt hb)⟩, rfl⟩
  · rintro _ ⟨⟨t, p⟩, ⟨ht, -, hp⟩, rfl⟩
    exact ⟨(abs_lt.2 ht).le, p, (mem_ball_zero_iff.1 hp).le, rfl⟩

end FurtherProofs.InstantonKnot.IsTube
