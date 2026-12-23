import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.Arcs
import Canon.Published3.Braid.CylinderStringLink

/-!
# Arcs between vertical lines are string links

A proof in the library works with arcs in the cylinder over a region of the plane that continue
vertical lines smoothly (`Canon.PlaneMotion.IsArcs`).  If they stay between the bottom and the top,
they are the official string links in this cylinder with this property.

## Main results

* `Published3.Links.StringLinkArcs.isArcs_and_iff`: the agreement.
-/

noncomputable section

open Set Function Canon.PlaneMotion
open scoped ContDiff

namespace Published3.Links.StringLinkArcs

/-- Space as the product of the plane and a line. -/
def coords : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℂ × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun y := (shadow y, y 2)
      invFun q := point q.1 q.2
      map_add' y y' := Prod.ext (Complex.ext (by simp [shadow]) (by simp [shadow])) (by simp)
      map_smul' r y := Prod.ext (Complex.ext (by simp [shadow]) (by simp [shadow])) (by simp)
      left_inv := point_shadow
      right_inv q := by simp }

/-- The coordinates of a point. -/
theorem coords_apply (y : EuclideanSpace ℝ (Fin 3)) : coords y = (shadow y, y 2) := rfl

/-- The coordinates of a point given by them. -/
theorem coords_point (q : ℂ) (z : ℝ) : coords (point q z) = (q, z) := by simp [coords_apply]

/-- **Arcs that stay between the bottom and the top are string links**, namely those that continue
the vertical lines above and below smoothly. -/
theorem isArcs_and_iff (C S : Set ℂ) (A : ℂ → ℝ → EuclideanSpace ℝ (Fin 3)) :
    (IsArcs C S A ∧ ∀ q ∈ S, ∀ z ∈ Ioo (0 : ℝ) 1, A q z 2 ∈ Ioo (0 : ℝ) 1) ↔
      IsCylinderStringLink C (Subtype.val : S → ℂ) (fun q z => coords (A q z)) ∧
        (∀ q ∈ S, ContDiff ℝ ∞ (A q)) ∧ ∀ q ∈ S, ∀ z ∉ Ioo (0 : ℝ) 1, A q z = point q z := by
  have h0 : (0 : ℝ) ∉ Ioo (0 : ℝ) 1 := fun h => lt_irrefl _ h.1
  have h1 : (1 : ℝ) ∉ Ioo (0 : ℝ) 1 := fun h => lt_irrefl _ h.2
  have hd : ∀ q, ContDiff ℝ ∞ (A q) → ∀ t ∈ Icc (0 : ℝ) 1,
      derivWithin (fun z => coords (A q z)) (Icc 0 1) t = coords (deriv (A q) t) := fun q hq t ht =>
    ((coords.hasFDerivAt.comp_hasDerivAt t
      (hq.differentiable (by simp) t).hasDerivAt).hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc zero_lt_one t ht)
  constructor
  · rintro ⟨h, hh⟩
    refine ⟨⟨fun q => (coords.contDiff.comp (h.contDiff q q.2)).contDiffOn, fun q t ht hz => ?_,
      fun q => ?_, fun q => ?_, fun q t ht => (h.mem q q.2 t ht).1, fun q t ht => hh q q.2 t ht,
      fun q q' s hs t ht hst => ?_⟩, h.contDiff, h.ends⟩
    · rw [hd q (h.contDiff q q.2) t ht, map_eq_zero_iff _ coords.injective] at hz
      by_cases htI : t ∈ Ioo (0 : ℝ) 1
      · exact h.deriv_ne_zero q q.2 t htI hz
      have hu : UniqueDiffWithinAt ℝ (Ioo (0 : ℝ) 1)ᶜ t := by
        rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h2
        · exact (uniqueDiffOn_Iic 0 0 self_mem_Iic).mono fun z hz h => hz.not_gt h.1
        · exact (uniqueDiffOn_Ici 1 1 self_mem_Ici).mono fun z hz h => hz.not_gt h.2
        · exact (htI h2).elim
      have h2 := hu.eq_deriv _ (((h.contDiff q q.2).differentiable (by simp) t).hasDerivAt
        |>.hasDerivWithinAt) ((hasDerivAt_point q t).hasDerivWithinAt.congr
          (fun z hz => h.ends q q.2 z hz) (h.ends q q.2 t htI))
      simpa [hz, coords_apply] using congrArg coords h2
    · exact (congrArg coords (h.ends q q.2 0 h0)).trans (coords_point _ _)
    · exact (congrArg coords (h.ends q q.2 1 h1)).trans (coords_point _ _)
    · obtain ⟨h2, h3⟩ := h.injective q q.2 q' q'.2 s hs t ht (coords.injective hst)
      exact ⟨Subtype.ext h2, h3⟩
  · rintro ⟨h, hc, he⟩
    refine ⟨⟨hc, he, fun q hq z hz => ⟨h.mem ⟨q, hq⟩ z hz, ?_⟩, fun q hq z hz h2 => ?_,
      fun q hq q' hq' z hz z' hz' h2 => ?_⟩, fun q hq z hz => h.height_mem ⟨q, hq⟩ z hz⟩
    · by_cases hzI : z ∈ Ioo (0 : ℝ) 1
      · exact Ioo_subset_Icc_self (h.height_mem ⟨q, hq⟩ z hzI)
      · rw [he q hq z hzI, point_two]
        exact hz
    · refine h.derivWithin_ne_zero ⟨q, hq⟩ z (Ioo_subset_Icc_self hz) ?_
      rw [hd q (hc q hq) z (Ioo_subset_Icc_self hz), h2, map_zero]
    · obtain ⟨h3, h4⟩ := h.injective ⟨q, hq⟩ ⟨q', hq'⟩ z hz z' hz' (congrArg coords h2)
      exact ⟨congrArg Subtype.val h3, h4⟩

end Published3.Links.StringLinkArcs
