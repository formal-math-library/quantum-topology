/-
Connections carried along isometries.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Carry
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Paste
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.RegaugeConnection

/-!
# Connections carried along isometries

Let a part of a Riemannian manifold be isometric to a part of another one, with an isomorphism of
their bundles over it.  A connection on the second manifold is carried to the first one, up to a
change far from a given closed set.  The frames need not correspond; so the curvature is turned, and
energy and charge are the same.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_isConnection_curvature`: the connection.
* `FurtherProofs.InstantonKnot.QuaternionBundle.energyDensity_eq_of_curvature`,
  `FurtherProofs.InstantonKnot.QuaternionBundle.chargeDensity_eq_of_curvature`: energy and charge.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology Matrix
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]

section

variable {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph N M} {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

omit [FiniteDimensional ℝ E'] in
/-- After a change of the frames, an isometry is given by the identity on the fibres, and
connections have the same curvature. -/
private theorem exists_isIsomorphism_curvature (hj : T'.IsIsometry T j)
    (hmul : ∀ x p q, U x (p * q) = U x p * U x q) (hU : F'.IsCovered F.toMetricBundle j U)
    (hA : F.IsConnection A) :
    ∃ (T₁ : MetricFrame I M n) (F₁ : QuaternionBundle T₁) (A₁ : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]),
      F'.IsIsomorphism F₁.toMetricBundle j ∧ F₁.IsConnection A₁ ∧
        ∀ x ∈ j.source, ∀ R : Matrix (Fin n) (Fin n) ℝ,
          (∀ i, mfderiv I' I j x (T'.frame i x) = ∑ l, R i l • T.frame l (j x)) →
            ∀ i m, F₁.curvature A₁ i m (j x) =
              (U x).symm (∑ k, ∑ l, (R i k * R m l) • F.curvature A k l (j x)) := by
  obtain ⟨S, hS, hm, U₁, hU₁, hm₁, h, h1, -⟩ := exists_isIsomorphism_regauge hj hmul hU
  refine ⟨_, _, turnForm S U₁ A, h, F.isConnection_regauge hS hm U₁ hU₁ hm₁ hA,
    fun x hx R hR i m => ?_⟩
  have h2 : S (j x) = R := by
    set k := T.index (j x)
    have h3 (B : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ∑ l, B i l • T.frame l (j x) =
        ∑ l, (B * (T.turn k (j x))ᵀ) i l • ∑ m, T.turn k (j x) l m • T.frame m (j x) := by
      rw [← sum_mul_smul, Matrix.mul_assoc, transpose_mul_of_mem (T.turn_mem k _), mul_one]
    have h4 := eq_of_sum_smul_eq ((T.isLocalFrameOn k).linearIndependent (T.mem_source_index (j x)))
      fun i => (h3 _ i).symm.trans (((h.mfderiv_frame i x hx).symm.trans (hR i)).trans (h3 R i))
    have h5 := congrArg (· * T.turn k (j x)) h4
    simpa only [Matrix.mul_assoc, transpose_mul_of_mem (T.turn_mem k _), mul_one] using h5
  rw [curvature_regauge, h1 x hx, h2]

variable [BoundarylessManifold I M] [BoundarylessManifold I' N] [T2Space N] [SigmaCompactSpace N]

/-- **A connection is carried along an isometry** which is covered by an isomorphism of bundles,
near a closed set. -/
theorem exists_isConnection_curvature (hj : T'.IsIsometry T j)
    (hmul : ∀ x p q, U x (p * q) = U x p * U x q) (hU : F'.IsCovered F.toMetricBundle j U)
    (hA : F.IsConnection A) {C : Set N} (hC : IsClosed C) (hCj : C ⊆ j.source) :
    ∃ B, F'.IsConnection B ∧ ∀ x ∈ C, ∀ R : Matrix (Fin n) (Fin n) ℝ,
      (∀ i, mfderiv I' I j x (T'.frame i x) = ∑ l, R i l • T.frame l (j x)) →
        ∀ i m, F'.curvature B i m x =
          (U x).symm (∑ k, ∑ l, (R i k * R m l) • F.curvature A k l (j x)) := by
  have : LocallyCompactSpace H' := I'.locallyCompactSpace
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace H' N
  obtain ⟨T₁, F₁, A₁, h, hA₁, h1⟩ := exists_isIsomorphism_curvature hj hmul hU hA
  have h2 : F₁.IsIsomorphism F'.toMetricBundle j.symm := ⟨h.toIsIdentification.symm,
    fun hx hk hl => MetricBundle.IsCovered.symm (F := F'.toMetricBundle) (U := fun _ => .refl ℝ _)
      (fun k l x hx hk hl => h.contMDiffAt_transition hx hk hl) h.contMDiffOn_symm _ _ _ hx hk hl⟩
  -- a function which is one near `C`
  obtain ⟨O, hO, hCO, hOj⟩ := normal_exists_closure_subset hC j.open_source hCj
  obtain ⟨φ, hφ1, hφ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) I' hC
    (hCO.trans (interior_maximal subset_closure hO))
  have hφs : tsupport φ ⊆ j.symm.target := (closure_minimal
    (fun y (hy : φ y ≠ 0) => by_contra fun h => hy (hφ0 y h)) isClosed_closure).trans hOj
  obtain ⟨W, hW, hCW, hW1⟩ := eventually_nhdsSet_iff_exists.1 hφ1
  obtain ⟨G, hG, -, h3⟩ := exists_interpolation h2 φ.contMDiff hφs
  have h4 := (h3 (j.isOpen_inter_preimage_symm hW) fun y hy => hW1 _ hy.2).symm
  have hCs : C ⊆ (j.symm.restrOpen _ (j.isOpen_inter_preimage_symm hW)).symm.source := fun x hx =>
    ⟨hCj hx, j.map_source (hCj hx), by
      show j.symm (j x) ∈ W
      rw [j.left_inv (hCj hx)]
      exact hCW hx⟩
  obtain ⟨B', hB', hB⟩ := exists_isConnection_comp h4 hA₁ hC hCs
  obtain ⟨B, hB₁, hB₂⟩ := G.exists_isConnection_curvature_eq hG.symm hB'
  refine ⟨B, hB₁, fun x hx R hR i m => ?_⟩
  rw [hB₂, curvature_congr (hB x hx), curvature_comp h4 (hCs hx) (hA₁.1.isDiffAt _)]
  exact h1 x (hCj hx) R hR i m

end

section

variable {T : MetricFrame I M 4} {T' : MetricFrame I' N 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {A : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}
  {B : N → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} {x : N} {y : M} {R : Matrix (Fin 4) (Fin 4) ℝ}
  {u : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- The energy does not change when the curvature is turned. -/
theorem energyDensity_eq_of_curvature (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (h : ∀ i m, F'.curvature B i m x = u (∑ k, ∑ l, (R i k * R m l) • F.curvature A k l y)) :
    F'.energyDensity B x = F.energyDensity A y := by
  have h1 := PropertyP.sum_norm_rotated_sq (Matrix.mem_specialOrthogonalGroup_iff.1 hR).1
    fun k l => F.curvature A k l y
  have h2 := F'.two_mul_energyDensity B x
  simp only [h, LinearIsometryEquiv.norm_map] at h2
  have h3 := h2.trans (h1.trans (F.two_mul_energyDensity A y).symm)
  linarith

/-- The charge does not change when the curvature is turned. -/
theorem chargeDensity_eq_of_curvature (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (h : ∀ i m, F'.curvature B i m x = u (∑ k, ∑ l, (R i k * R m l) • F.curvature A k l y)) :
    F'.chargeDensity B x = F.chargeDensity A y := by
  have h1 := sum_inner_turn R (F := fun k l => F.curvature A k l y)
    (fun i j => F.curvature_swap A j i y) fun i j => rfl
  rw [chargeDensity, chargeDensity, ← one_mul (∑ i : Fin 3, ⟪F.curvature A 0 i.succ y, _⟫),
    ← (Matrix.mem_specialOrthogonalGroup_iff.1 hR).2, ← h1]
  simp only [h, LinearIsometryEquiv.inner_map_map]

/-- The norm of the self-dual part does not change when the curvature is turned. -/
theorem sum_norm_selfDualCurvature_sq_eq_of_curvature
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (h : ∀ i m, F'.curvature B i m x = u (∑ k, ∑ l, (R i k * R m l) • F.curvature A k l y)) :
    ∑ i, ‖F'.selfDualCurvature B i x‖ ^ 2 = ∑ i, ‖F.selfDualCurvature A i y‖ ^ 2 := by
  have h1 := F'.energyDensity_eq B x
  have h2 := F.energyDensity_eq A y
  rw [energyDensity_eq_of_curvature hR h, chargeDensity_eq_of_curvature hR h] at h1
  linarith

end

end FurtherProofs.InstantonKnot.QuaternionBundle
