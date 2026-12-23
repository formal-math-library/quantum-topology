/-
Split coordinates for two metrics.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IsometryLength
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Volume
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapChange
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.BundleMap
import Canon.Lemmas.FurtherProofs.SplitCircles.Descent

/-!
# Split coordinates and isomorphic bundles

The two angles and the height which are coordinates of an orbifold off two circles, with the turns
of the fibres, are also such coordinates for an isomorphic bundle over another metric.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsSplit.of_isBundleMap`
-/

open scoped Manifold ContDiff Matrix Quaternion Topology
open Set Manifold Filter
open FurtherProofs.InstantonKnot (formMap formMap_apply_eq)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace SplitCircles RegularPart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]

/-- The matrices between the frames are bounded. -/
private theorem exists_abs_le [I.Boundaryless] [T2Space X] [CompactSpace X] {n : ℕ}
    {T T₀ : MetricFrame I X n} {F : QuaternionBundle T} {F₀ : QuaternionBundle T₀}
    {W : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {B : X → Matrix (Fin n) (Fin n) ℝ}
    {b : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (g : F.IsBundleMap F₀ (.refl X) W B b)
    (hT : T.IsPositive T₀ (.refl X)) : ∃ C : ℝ, ∀ x i l, |B x i l| ≤ C := by
  have h : F.IsEquivalence F₀ (.refl X) W univ :=
    ⟨rfl, rfl, hT, g.isCovered, g.map_mul, isCompact_univ, fun x hx => by simp at hx,
      fun hx => (hx (mem_univ _)).elim⟩
  obtain ⟨C, hC⟩ := h.exists_opNorm_formMap_le g
  refine ⟨C, fun x i l => ?_⟩
  set v : PiLp 2 fun _ : Fin n => ℍ[ℝ] := PiLp.single 2 l 1 with hv
  have h1 : ‖v‖ = 1 := by simp [hv]
  have h2 : formMap (B x) ((W x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) v i = (W x).symm (B x i l • 1) := by
    rw [formMap_apply_eq]
    simp [hv]
  have h3 := (PiLp.norm_apply_le (formMap (B x) ((W x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) v) i).trans
    (ContinuousLinearMap.le_of_opNorm_le _ (hC x) v)
  rwa [h2, LinearIsometryEquiv.norm_map, norm_smul, norm_one, mul_one, h1, mul_one] at h3

variable [I.Boundaryless] {T T₀ : MetricFrame I X 3} {F : QuaternionBundle T}
  {F₀ : QuaternionBundle T₀} {W : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {B : X → Matrix (Fin 3) (Fin 3) ℝ}
  {D : Set (ℝ × ℝ)}
  {q : ℝ × ℝ × ℝ → RegularPart I X} {U : ℝ × ℝ × ℝ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- **Split coordinates for another metric** and an isomorphic bundle. -/
theorem QuaternionBundle.IsSplit.of_isBundleMap [T2Space X] [CompactSpace X] (h : F₀.IsSplit D q U)
    (hD : IsOpen D) (hD' : ∀ y z, (y + 2 * Real.pi, z) ∈ D ↔ (y, z) ∈ D)
    (g : F.IsBundleMap F₀ (.refl X) W B 0) (hT : T.IsPositive T₀ (.refl X)) :
    F.IsSplit D q fun p => (W (q p).1).trans (U p) := by
  have hg := g.onRegular hT
  have h1 {t : ℝ} {x : ℝ × ℝ} (hx : x ∉ frontier D) : q (t + 2 * Real.pi, x) = q (t, x) :=
    ((h.eq_iff (.inr hx) (.inr hx)).2 ⟨1, 0, by ext <;> simp⟩).symm
  have h2 {t y z : ℝ} (hp : (t, y, z) ∈ wide D) : q (t, y + 2 * Real.pi, z) = q (t, y, z) :=
    ((h.eq_iff hp ((add_mem_wide_iff hD' t y z).2 hp)).2 ⟨0, 1, by ext <;> simp⟩).symm
  -- the coefficients for the two metrics
  have hg' := g.symm hT
  rw [OpenPartialHomeomorph.refl_symm] at hg'
  obtain ⟨C, hC⟩ := exists_abs_le hg' hT.symm
  have h3 (x : RegularPart I X) (v : TangentSpace I x) (l : Fin 3) : T.onRegular.coeff l x v =
      ((fun i => T₀.onRegular.coeff i x v) ᵥ* (B x.1)⁻¹) l := by
    have h4 := InstantonKnot.MetricFrame.coeff_mfderiv_eq (T := T.onRegular) (T' := T₀.onRegular)
      (j := id) (x := x) (R := (B x.1)⁻¹) (fun i => by
        rw [mfderiv_id]
        exact hg'.onRegular_frame i x) v l
    rwa [mfderiv_id] at h4
  exact {
    isOpen := h.isOpen
    contMDiffOn := h.contMDiffOn
    bijective_mfderiv := h.bijective_mfderiv
    map_mul := fun a b hp => by simp [g.map_mul, h.map_mul _ _ hp]
    isParallelAlong := fun c x => by
      obtain ⟨s, hs, hx⟩ := h.isParallelAlong c x
      refine ⟨fun y => (W y.1).symm (s y), hs.mono fun y hy => ?_, hx.mono fun z hz =>
        congrArg (W (q z).1).symm hz⟩
      refine ⟨hg.isSmoothAt_comp (mem_univ y) hy.1, PiLp.ext fun i => ?_⟩
      have h1 (l : Fin 3) : F₀.onRegular.deriv l s y = 0 :=
        congrArg (fun a : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => a l) hy.2
      refine (hg.deriv_comp i (mem_univ y) hy.1.isDiffAt).trans ?_
      simp [h1, Ring.lie_def]
    exists_eq := h.exists_eq
    eq_iff := h.eq_iff
    apply_add_of_mem := fun {t x} a hx => by
      rw [LinearIsometryEquiv.trans_apply, h.apply_add_of_mem _ hx,
        h1 ((disjoint_frontier_iff_isOpen.2 hD).notMem_of_mem_right hx)]
      rfl
    apply_add_of_notMem := fun {t x} a hx => by
      rw [LinearIsometryEquiv.trans_apply, h.apply_add_of_notMem _ hx,
        h1 fun h => hx (frontier_subset_closure h)]
      rfl
    apply_turn := fun {t y z} a hp => by
      rw [LinearIsometryEquiv.trans_apply, h.apply_turn _ hp, h2 hp]
      rfl
    det_pos := fun {p} hp => by
      have h4 := mul_pos (hg'.det_pos hT.symm (mem_univ (q p).1)) (h.det_pos hp)
      rw [← Matrix.det_transpose, ← Matrix.det_mul] at h4
      refine h4.trans_eq (congrArg Matrix.det (Matrix.ext fun i j => ?_))
      rw [Matrix.of_apply, h3, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    abs_coeff_le := fun {K} hK => by
      obtain ⟨M, hM⟩ := h.abs_coeff_le hK
      refine ⟨3 * (M * C), fun t ht x hx i v => ?_⟩
      rw [h3, Matrix.vecMul, dotProduct]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _
        (M * ((√t)⁻¹ + (√(2 * Real.pi - t))⁻¹) * ‖v‖ * C) fun k _ => ?_).trans_eq ?_)
      · rw [abs_mul]
        exact mul_le_mul (hM t ht x hx k v) (hC _ k i) (abs_nonneg _)
          ((abs_nonneg _).trans (hM t ht x hx k v))
      · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring }

end FurtherProofs.Orbifold
