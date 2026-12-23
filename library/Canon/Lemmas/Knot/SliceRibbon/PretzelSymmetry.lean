/-
Rotations and mirror images of pretzel knots.
-/
import Canon.Knot.Pretzel
import Canon.Knot.RibbonKnot
import Canon.Knot.SphereMirror
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.Diagram.PresentsNatural
import Canon.Lemmas.Knot.MontesinosShift
import Canon.Lemmas.Knot.SliceRotate
import Canon.Lemmas.LinkPoly.MortonCromwell.SphereMirror

/-!
# Symmetries of pretzel knots

Rotating the bands of a pretzel knot gives the same knot, and the mirror image of `P(q)` is
`P(-q)`.

## Main results

* `Knot.IsPretzel.of_isRotated`
* `Knot.IsPretzel.sphereMirror`
* `Knot.IsRibbonKnot.sphereMirror`, `Knot.isRibbonKnot_sphereMirror_iff`
-/

open scoped Manifold

namespace Diagram

/-- The tangle diagram with every crossing changed. -/
def flipTangle (T : TangleB.PD 2 2) : TangleB.PD 2 2 :=
  ⟨T.numCrossings, T.edge, T.edge_edge, T.edge_ne, fun c => !T.oddOver c, T.loops, T.planar⟩

/-- Adding a crossing commutes with changing every crossing. -/
theorem flipTangle_addCrossing (T : TangleB.PD 2 2) (κ : ZMod 4 → ZMod 4) (hκ : ∀ i, κ (κ i) = i)
    (hκ' : ∀ i, κ i ≠ i) (b₁ b₂ : Fin 2 ⊕ Fin 2) (i₁ i₂ : ZMod 4) (pos : Bool) (hP) :
    flipTangle (addCrossing T κ hκ hκ' b₁ b₂ i₁ i₂ pos hP) =
      addCrossing (flipTangle T) κ hκ hκ' b₁ b₂ i₁ i₂ (!pos) hP := by
  unfold flipTangle addCrossing
  congr 1
  funext c
  dsimp only
  split_ifs <;> rfl

/-- A horizontal twist of the other hand. -/
theorem flipTangle_hTwist (pos : Bool) (T : TangleB.PD 2 2) :
    flipTangle (hTwist pos T) = hTwist (!pos) (flipTangle T) :=
  flipTangle_addCrossing T _ _ _ _ _ _ _ _ _

/-- A vertical twist of the other hand. -/
theorem flipTangle_vTwist (pos : Bool) (T : TangleB.PD 2 2) :
    flipTangle (vTwist pos T) = vTwist (!pos) (flipTangle T) :=
  flipTangle_addCrossing T _ _ _ _ _ _ _ _ _

/-- Changing every crossing of a vertical band negates its length. -/
theorem flipTangle_rationalTangle_vertical (k : ℤ) :
    flipTangle (rationalTangle [0, k]) = rationalTangle [0, -k] := by
  have hinfty : flipTangle inftyTangle = inftyTangle := by
    unfold flipTangle inftyTangle
    congr 1
    exact funext fun c => c.elim0
  have hit : ∀ (p : Bool) (n : ℕ),
      flipTangle ((vTwist p)^[n] inftyTangle) = (vTwist (!p))^[n] inftyTangle := by
    intro p n
    induction n with
    | zero => exact hinfty
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', flipTangle_vTwist, ih]
  show flipTangle ((vTwist (decide (0 < k)))^[k.natAbs] inftyTangle) =
    (vTwist (decide (0 < -k)))^[(-k).natAbs] inftyTangle
  rw [hit, Int.natAbs_neg]
  rcases lt_trichotomy k 0 with h | rfl | h
  · rw [decide_eq_false h.le.not_gt, decide_eq_true (neg_pos.2 h), Bool.not_false]
  · rfl
  · rw [decide_eq_true h, decide_eq_false (neg_nonpos.2 h.le).not_gt, Bool.not_true]

/-- Changing every crossing of a sum of tangles changes those of the summands. -/
theorem flipTangle_tangleSum (S T : TangleB.PD 2 2) :
    flipTangle (tangleSum S T) = tangleSum (flipTangle S) (flipTangle T) := by
  unfold flipTangle tangleSum
  congr 1
  funext c
  dsimp only
  split_ifs <;> rfl

/-- The numerator closure of the changed tangle is the mirror image. -/
theorem numerator_flipTangle (T : TangleB.PD 2 2) :
    numerator (flipTangle T) = (numerator T).mirror := by
  show _ = ({ numerator T with
    isOver := fun d => !(numerator T).isOver d, isOver_rot := _ } : PD)
  unfold numerator closeUp flipTangle
  congr 1
  funext d
  show (decide (d.2 = 1 ∨ d.2 = 3) == !T.oddOver d.1) =
    !(decide (d.2 = 1 ∨ d.2 = 3) == T.oddOver d.1)
  cases decide (d.2 = 1 ∨ d.2 = 3) <;> cases T.oddOver d.1 <;> rfl

/-- The mirror image of a pretzel diagram is that of the negated list. -/
theorem pretzel_mirror (q : List ℤ) : (pretzel q).mirror = pretzel (q.map fun k => -k) := by
  rw [pretzel, closedRow, ← numerator_flipTangle, pretzel, closedRow]
  refine congrArg numerator ?_
  induction q with
  | nil =>
    show flipTangle zeroTangle = zeroTangle
    unfold flipTangle zeroTangle
    congr 1
    exact funext fun c => c.elim0
  | cons k q ih =>
    simp only [List.map_cons, List.foldr_cons] at ih ⊢
    rw [flipTangle_tangleSum, flipTangle_rationalTangle_vertical, ih]

end Diagram

namespace Knot

variable {q q' : List ℤ} {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The bands of a pretzel knot may be rotated. -/
theorem IsPretzel.of_isRotated (h : IsPretzel q K) (hq : q.IsRotated q') : IsPretzel q' K := by
  obtain ⟨o, ho⟩ := h
  exact Diagram.PD.IsDiagramOfSphere.exists_of_iso ho
    (Diagram.closedRow_iso_of_isRotated (hq.map _))

/-- The mirror image of `P(q)` is `P(-q)`. -/
theorem IsPretzel.sphereMirror (h : IsPretzel q K) :
    IsPretzel (q.map fun k => -k) K.sphereMirror := by
  obtain ⟨o, L, hK, hL⟩ := h
  rw [IsPretzel, ← Diagram.pretzel_mirror]
  refine ⟨_, L.mirror, ?_, hL.mirror⟩
  rw [LinkPoly.MortonCromwell.toSphere_mirror]
  exact LinkPoly.MortonCromwell.isotopic_sphereMirror hK

open Set Metric

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The image of a ribbon knot under a linear isometry is ribbon. -/
theorem IsRibbonKnot.rotate (h : IsRibbonKnot K)
    (A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) :
    IsRibbonKnot (K.rotate A) := by
  obtain ⟨S, hS, h0, hmorse, hmax⟩ := h
  refine ⟨A '' S, IsSliceSurface.image_of_norm_eq A.contDiff A.symm.contDiff A.symm_apply_apply
    A.apply_symm_apply A.norm_map ?_ hS, ?_, ?_, ?_⟩
  · rw [Link.carrier_rotate, Set.image_image, Set.image_image]
    rfl
  · rintro ⟨x, hx, hx0⟩
    exact h0 (A.map_eq_zero_iff.1 hx0 ▸ hx)
  · intro V φ hV hφ hmaps p hp hinj hd
    have hnorm : (fun r => ‖A.symm (φ r)‖) = fun r => ‖φ r‖ := funext fun r => A.symm.norm_map _
    have hψ : MapsTo (fun r => A.symm (φ r)) V S := fun r hr => by
      obtain ⟨x, hx, e⟩ := hmaps hr
      show A.symm (φ r) ∈ S
      rw [← e, A.symm_apply_apply]
      exact hx
    have hdiff : DifferentiableAt ℝ φ p :=
      ((hφ.differentiableOn (by simp)).differentiableAt (hV.mem_nhds hp))
    have hder := ((A.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).comp p
      hdiff.hasFDerivAt).fderiv
    have key := hmorse V (fun r => A.symm (φ r)) hV (A.symm.contDiff.comp_contDiffOn hφ) hψ p hp
    rw [hnorm] at key
    refine key ?_ hd
    rw [show fderiv ℝ (fun r => A.symm (φ r)) p = _ from hder]
    exact A.symm.injective.comp hinj
  · rintro _ ⟨x, hx, rfl⟩ hlt hloc
    refine hmax x hx ((A.norm_map x).symm ▸ hlt) ?_
    have ht : Filter.Tendsto A (nhdsWithin x S) (nhdsWithin (A x) (A '' S)) :=
      A.continuous.continuousWithinAt.tendsto_nhdsWithin (mapsTo_image A S)
    have h2 := ht.eventually hloc
    simp only [A.norm_map] at h2
    exact h2

/-- A knot is ribbon exactly when its mirror image is. -/
theorem isRibbonKnot_sphereMirror_iff : IsRibbonKnot K.sphereMirror ↔ IsRibbonKnot K := by
  refine ⟨fun h => ?_, fun h => h.rotate sphereMirrorMap⟩
  have h' : IsRibbonKnot ((K.rotate sphereMirrorMap).rotate sphereMirrorMap.symm) :=
    IsRibbonKnot.rotate h _
  simpa using h'

end Knot
