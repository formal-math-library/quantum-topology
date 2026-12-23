import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Frame.Proofs.SaddleTwo
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Frame.Proofs.Trace.SaddleFlow

/-!
# The feet of a saddle flow

The side points of the box of a saddle flow are reached from tubes in the two ends, `lowFoot` and
`highFoot`, in the times `lowTime` and `highTime`; off the core of the low tube the orbits pass
from one end to the other, moving the point by `crossMap` and the time by `crossShift`.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.lowFoot`, `highFoot`, `crossMap`, and their
  times.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.IsSaddleFlow.inCollar_eq_outCollar`: one
  orbit in both collars. -/

open Set Filter Function Topology Manifold Canon

open Canon (exchangeCircles coreCircle)

open FurtherProofs.DInvariant.BordismPresentation.Signature (orbitPoint sideCoord sidePoint)

open HandleCalculus (crossing)

open scoped Manifold ContDiff

noncomputable section

attribute [local instance] finrank_real_complex_fact'

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

variable {U : Type} {A : Type*} [Nonempty A]

/-- The time at which a side point is reached from the low section. -/
def lowTime (φ : ℝ → U → U) (κ : A → U) (b : ℂ × ℂ → U) (q : Circle × ℂ) : ℝ :=
  (sideCoord φ κ b q).1

/-- The point of the low section whose orbit reaches a side point. -/
def lowFoot (φ : ℝ → U → U) (κ : A → U) (b : ℂ × ℂ → U) (q : Circle × ℂ) : A :=
  (sideCoord φ κ b q).2

/-- The time at which a point of the other side is reached from the high section. -/
def highTime (φ : ℝ → U → U) (κ' : A → U) (b : ℂ × ℂ → U) (q : Circle × ℂ) : ℝ :=
  -(sideCoord (fun t => φ (-t)) κ' (b ∘ Prod.swap) q).1

/-- The point of the high section whose orbit reaches a point of the other side. -/
def highFoot (φ : ℝ → U → U) (κ' : A → U) (b : ℂ × ℂ → U) (q : Circle × ℂ) : A :=
  (sideCoord (fun t => φ (-t)) κ' (b ∘ Prod.swap) q).2

/-- The point of the high section on the orbit of a point of the low one. -/
def crossMap {B : Type*} (φ : ℝ → U → U) (κ : B → U) (κ' : A → U) (y : B) : A :=
  crossing (orbitPoint φ κ') (κ y)

/-- The time from the high section to a point of the low one. -/
def crossShift {B : Type*} (φ : ℝ → U → U) (κ : B → U) (κ' : A → U) (y : B) : ℝ :=
  (invFun (orbitPoint φ κ') (κ y)).1

namespace IsSaddleFlow

variable {M N : BordismB.ClosedOrientedManifold 3} [TopologicalSpace U]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U] [IsManifold (𝓡 4) ∞ U] {W : BordismB M N}
  {ι : U → W.carrier} {φ : ℝ → U → U} {X : U → EuclideanSpace ℝ (Fin 4)} {b : ℂ × ℂ → U} {p : U}
  {κ : M.carrier → U} {κ' : N.carrier → U} {oU : Manifold.Orientation (𝓡 4) U}
  {C : EuclideanHalfSpace 1 × M.carrier → W.carrier}
  {C' : EuclideanHalfSpace 1 × N.carrier → W.carrier}
  (S : IsSaddleFlow W ι φ X b p κ κ' oU C C')

include S

/-- The flow of the high section in the time of its orbit map. -/
theorem flow_high (t s : ℝ) (z : N.carrier) :
    φ t (orbitPoint φ κ' (s, z)) = orbitPoint φ κ' (t + s, z) :=
  (S.isFlow.map_add t s (κ' z)).symm

/-- The flow of the low section in the time of its orbit map. -/
theorem flow_low (t s : ℝ) (y : M.carrier) :
    φ t (orbitPoint φ κ (s, y)) = orbitPoint φ κ (t + s, y) :=
  (S.isFlow.map_add t s (κ y)).symm

/-- The high section is low for the reversed flow. -/
theorem mem_range_reverse (x : U) : x ∈ range (orbitPoint (fun t => φ (-t)) κ') ↔
    ¬Tendsto (fun t => φ (-t) x) atBot (𝓝 p) :=
  mem_range_reverse_iff S.mem_range_high x

/-- The incoming end is not in the interior. -/
theorem inEnd_ne_incl (y : M.carrier) (u : U) : W.inEnd y ≠ ι u := fun h => by
  have hm : W.inEnd y ∈ (𝓡∂ 4).interior W.carrier := S.range_incl ▸ h ▸ mem_range_self u
  exact ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).1 hm (by
    show _ ∈ (𝓡∂ 4).boundary W.carrier
    rw [W.boundary_eq]
    exact .inl ⟨(halfLineMk 0, y), halfLineCoord_mk_of_nonneg le_rfl, rfl⟩)

/-- The outgoing end is not in the interior. -/
theorem outEnd_ne_incl (z : N.carrier) (u : U) : W.outEnd z ≠ ι u := fun h => by
  have hm : W.outEnd z ∈ (𝓡∂ 4).interior W.carrier := S.range_incl ▸ h ▸ mem_range_self u
  exact ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).1 hm (by
    show _ ∈ (𝓡∂ 4).boundary W.carrier
    rw [W.boundary_eq]
    exact .inr ⟨(halfLineMk 0, z), halfLineCoord_mk_of_nonneg le_rfl, rfl⟩)

omit S in
/-- The two ends are disjoint. -/
theorem inEnd_ne_outEnd (y : M.carrier) (z : N.carrier) : W.inEnd y ≠ W.outEnd z := fun h =>
  disjoint_left.1 W.disjoint_range ⟨_, rfl⟩ ⟨_, h.symm⟩

/-- A point of the incoming collar off the end. -/
theorem inCollar_mk {r : ℝ} (hr : 0 < r) (y : M.carrier) :
    C (halfLineMk r, y) = ι (orbitPoint φ κ (Real.log r, y)) := by
  have h := halfLineCoord_mk_of_nonneg hr.le
  rw [S.inCollar_pos _ (by rw [h]; exact hr), h]

/-- A point of the outgoing collar off the end. -/
theorem outCollar_mk {r : ℝ} (hr : 0 < r) (z : N.carrier) :
    C' (halfLineMk r, z) = ι (orbitPoint φ κ' (-Real.log r, z)) := by
  have h := halfLineCoord_mk_of_nonneg hr.le
  rw [S.outCollar_pos _ (by rw [h]; exact hr), h]

section Low

variable [Nonempty M.carrier]

/-- The orbit of a low foot reaches its side point. -/
theorem orbitPoint_lowTime (q : Circle × ℂ) :
    orbitPoint φ κ (lowTime φ κ b q, lowFoot φ κ b q) = b (sidePoint q) :=
  orbitPoint_foot S.isFlow S.isNarrowBox S.mem_range_low q

/-- The time of a low foot is smooth. -/
theorem contMDiff_lowTime :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞ (lowTime φ κ b) :=
  (BordismPresentation.Signature.contMDiff_sideCoord S.isLocalDiffeomorph_low S.injective_low
    S.isNarrowBox.isFlowBox (sidePoint_mem_range S.isFlow S.isNarrowBox S.mem_range_low)).fst

/-- The low feet are an open tube. -/
theorem isOpenEmbedding_lowFoot :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (lowFoot φ κ b) ∧
      IsOpenEmbedding (lowFoot φ κ b) :=
  isOpenEmbedding_foot S.isFlow S.isNarrowBox S.isLocalDiffeomorph_low S.injective_low
    S.mem_range_low

end Low

variable [Nonempty N.carrier]

/-- The orbit of a high foot reaches its point of the other side. -/
theorem orbitPoint_highTime (q : Circle × ℂ) :
    orbitPoint φ κ' (highTime φ κ' b q, highFoot φ κ' b q) = b (sidePoint q).swap :=
  orbitPoint_foot S.isFlow.reverse S.isNarrowBox.swap S.mem_range_reverse q

/-- The time of a high foot is smooth. -/
theorem contMDiff_highTime :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞ (highTime φ κ' b) :=
  (BordismPresentation.Signature.contMDiff_sideCoord
    (BordismPresentation.Signature.isLocalDiffeomorph_orbitPoint_reverse S.isLocalDiffeomorph_high)
    (injective_orbitPoint_reverse S.injective_high) S.isNarrowBox.swap.isFlowBox
    (sidePoint_mem_range S.isFlow.reverse S.isNarrowBox.swap S.mem_range_reverse)).fst.neg

/-- The high feet are an open tube. -/
theorem isOpenEmbedding_highFoot :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (highFoot φ κ' b) ∧
      IsOpenEmbedding (highFoot φ κ' b) :=
  isOpenEmbedding_foot S.isFlow.reverse S.isNarrowBox.swap
    (BordismPresentation.Signature.isLocalDiffeomorph_orbitPoint_reverse S.isLocalDiffeomorph_high)
    (injective_orbitPoint_reverse S.injective_high) S.mem_range_reverse

variable [Nonempty M.carrier]

/-- Off the core of the low tube an orbit is read in both sections. -/
theorem orbitPoint_cross {y : M.carrier} (hy : y ∉ coreCircle (lowFoot φ κ b)) (t : ℝ) :
    orbitPoint φ κ (t, y) =
      orbitPoint φ κ' (t + crossShift φ κ κ' y, crossMap φ κ κ' y) := by
  have h := (notMem_coreCircle_iff S.isFlow S.isNarrowBox S.injective_low S.mem_range_low
    S.mem_range_high y).1 hy
  rw [← S.flow_high]
  exact (congrArg (φ t) (invFun_eq h)).symm

/-- The crossing exchanges the feet. -/
theorem crossMap_lowFoot {q : Circle × ℂ} (hq : q.2 ≠ 0) :
    crossMap φ κ κ' (lowFoot φ κ b q) = highFoot φ κ' b (exchangeCircles q) :=
  crossing_foot S.isFlow S.isNarrowBox S.mem_range_low S.injective_high S.mem_range_high hq

/-- The crossing and its time are smooth off the core. -/
theorem contMDiffAt_cross {y : M.carrier} (hy : y ∉ coreCircle (lowFoot φ κ b)) :
    ContMDiffAt (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (fun y => (crossShift φ κ κ' y, crossMap φ κ κ' y)) y := by
  have h := (notMem_coreCircle_iff S.isFlow S.isNarrowBox S.injective_low S.mem_range_low
    S.mem_range_high y).1 hy
  have hκ : ContMDiff (𝓡 3) (𝓡 4) ∞ κ :=
    (S.isLocalDiffeomorph_low.contMDiff.comp ((contMDiff_const (c := (0 : ℝ))).prodMk
      (contMDiff_id (I := 𝓡 3) (M := M.carrier)))).congr fun y => (S.isFlow.map_zero (κ y)).symm
  exact (BordismPresentation.Signature.contMDiffAt_invFun_orbitPoint S.isLocalDiffeomorph_high
    S.injective_high h).comp y (hκ y)

/-- A point of the incoming collar off the core, in the outgoing collar. -/
theorem inCollar_eq_outCollar {y : M.carrier} (hy : y ∉ coreCircle (lowFoot φ κ b)) {r : ℝ}
    (hr : 0 < r) :
    C (halfLineMk r, y) =
      C' (halfLineMk (Real.exp (-crossShift φ κ κ' y) / r), crossMap φ κ κ' y) := by
  rw [S.inCollar_mk hr, S.outCollar_mk (div_pos (Real.exp_pos _) hr), S.orbitPoint_cross hy,
    Real.log_div (Real.exp_ne_zero _) hr.ne', Real.log_exp]
  congr 3
  ring

end IsSaddleFlow

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
