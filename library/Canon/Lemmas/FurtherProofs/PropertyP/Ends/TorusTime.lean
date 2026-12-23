/-
The time on some of the ends of a framed four-manifold.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.EndDescend
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.EndDivergence

/-!
# The time on torus ends

A manifold may have torus ends and other ends.  A smooth function is the time on the torus ends if
they make up the part of the manifold where it is positive.

## Main results

* `FurtherProofs.PropertyP.TorusEnd.frameDeriv_eq_sum`: derivatives along the frame.
* `FurtherProofs.PropertyP.IsTorusTime.frameDeriv_eq`: the derivatives of the time.
* `FurtherProofs.PropertyP.IsTorusTime.isCompact_inter`,
  `FurtherProofs.PropertyP.IsTorusTime.isPreconnected_inter`: slabs are compact and connected.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Gauge.CurvatureEstimates

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]
  {κ : Type*} {τ : M → ℝ} {Φ : κ → TorusEnd e G}

/-- Derivatives along the frame in terms of the coordinates of an end. -/
theorem TorusEnd.frameDeriv_eq_sum (Φ : TorusEnd e G) {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {g : M → W} {y : Space 4} (hg : MDifferentiableAt I 𝓘(ℝ, W) g (Φ.coord y))
    (hy : 0 < y 0) (i : Fin 4) : frameDeriv e i g (Φ.coord y) =
      ∑ l, Φ.turnAt y l i • pd l (fun z => g (Φ.coord z)) y := by
  simp only [Φ.pd_comp_coord hg hy, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp [← Finset.sum_smul, Φ.sum_turnAt_mul_turnAt']

namespace IsTorusTime

variable (h : IsTorusTime τ Φ) (k : κ) {y : Space 4}
include h

/-- The time in the coordinates. -/
theorem apply_coord (hy : 0 < y 0) : τ ((Φ k).coord y) = y 0 :=
  h.height k _ _ hy

/-- Points at positive times have coordinates on one of the ends. -/
theorem exists_coord_eq {x : M} (hx : 0 < τ x) :
    ∃ k, ∃ y : Space 4, y 0 = τ x ∧ (Φ k).coord y = x := by
  obtain ⟨k, y, hy⟩ := h.exists_eq x hx
  exact ⟨k, torusPoint (Φ k).length (τ x, y), torusPoint_apply_zero _, by
    rw [TorusEnd.coord, torusCoord_torusPoint (Φ k).length_pos, hy]⟩

/-- **The derivatives of the time** are entries of the turn of the frame. -/
theorem frameDeriv_eq (hy : 0 < y 0) (i : Fin 4) :
    frameDeriv e i τ ((Φ k).coord y) = (Φ k).turnAt y 0 i := by
  have h1 : ∀ l, pd l (fun z => τ ((Φ k).coord z)) y = if l = 0 then 1 else 0 := fun l => by
    rw [pd_congr (isOpen_slab isOpen_Ioi) (fun z hz => h.apply_coord k hz) hy]
    have h2 : (fun z : Space 4 => z 0) = EuclideanSpace.proj (𝕜 := ℝ) 0 := rfl
    rw [pd, h2, ContinuousLinearMap.fderiv]
    simp [basisVec, eq_comm]
  rw [(Φ k).frameDeriv_eq_sum (h.contMDiff.mdifferentiableAt (by simp)) hy]
  simp [h1]

/-- **Slabs of the torus ends are compact.** -/
theorem isCompact_inter {K : Set ℝ} (hK : IsCompact K) (hK0 : K ⊆ Ioi 0) :
    IsCompact ((Φ k).coord '' slab (Ioi 0) ∩ τ ⁻¹' K) := by
  have h1 : (Φ k).coord '' slab (Ioi 0) ∩ τ ⁻¹' K =
      (Φ k).toFun '' (K ×ˢ Set.pi univ fun _ => Icc (0 : ℝ) 1) := by
    ext x
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hx⟩
      have hx' : y 0 ∈ K := (h.apply_coord k hy) ▸ hx
      refine ⟨(y 0, fun i => Int.fract ((torusCoord (Φ k).length y).2 i)), ⟨hx', fun i _ =>
        ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩, ?_⟩
      refine ((Φ k).toFun_eq_iff _ _ _ _ hy hy).2 ⟨rfl,
        fun i => -⌊(torusCoord (Φ k).length y).2 i⌋, fun i => ?_⟩
      push_cast
      exact (sub_eq_add_neg _ _)
    · rintro ⟨⟨t, x⟩, ⟨ht, -⟩, rfl⟩
      have ht0 : 0 < t := hK0 ht
      refine ⟨⟨torusPoint (Φ k).length (t, x), torusPoint_mem_slab.2 ht0, ?_⟩, ?_⟩
      · rw [TorusEnd.coord, torusCoord_torusPoint (Φ k).length_pos]
      · show τ _ ∈ K
        rwa [h.height k t x ht0]
  rw [h1]
  exact (hK.prod (isCompact_univ_pi fun _ => isCompact_Icc)).image_of_continuousOn
    ((Φ k).contMDiffOn_toFun.continuousOn.mono fun p hp => hK0 hp.1)

omit k in
/-- **Slabs are compact** if there are finitely many torus ends. -/
theorem isCompact_preimage [Finite κ] {K : Set ℝ} (hK : IsCompact K) (hK0 : K ⊆ Ioi 0) :
    IsCompact (τ ⁻¹' K) := by
  refine (isCompact_iUnion fun k => h.isCompact_inter k hK hK0).of_isClosed_subset
    (hK.isClosed.preimage h.contMDiff.continuous) fun x hx => ?_
  obtain ⟨k, y, hy, hyx⟩ := h.exists_coord_eq (hK0 hx)
  exact mem_iUnion.2 ⟨k, ⟨y, (hK0 hx).trans_eq hy.symm, hyx⟩, hx⟩

/-- Slabs of the torus ends are connected. -/
theorem isPreconnected_inter {O : Set ℝ} (hO : O.OrdConnected) (hO0 : O ⊆ Ioi 0) :
    IsPreconnected ((Φ k).coord '' slab (Ioi 0) ∩ τ ⁻¹' O) := by
  have h1 : (Φ k).coord '' slab (Ioi 0) ∩ τ ⁻¹' O = (Φ k).coord '' slab O := by
    ext x
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hx⟩
      refine ⟨y, ?_, rfl⟩
      show y 0 ∈ O
      rw [← h.apply_coord k hy]
      exact hx
    · rintro ⟨y, hy, rfl⟩
      refine ⟨⟨y, hO0 hy, rfl⟩, ?_⟩
      show τ _ ∈ O
      rwa [h.apply_coord k (hO0 hy)]
  rw [h1]
  refine IsPreconnected.image (Convex.isPreconnected ?_) _
    ((Φ k).contMDiffOn_coord.continuousOn.mono fun y hy => hO0 hy)
  exact hO.convex.linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).toLinearMap

end IsTorusTime

end FurtherProofs.PropertyP
