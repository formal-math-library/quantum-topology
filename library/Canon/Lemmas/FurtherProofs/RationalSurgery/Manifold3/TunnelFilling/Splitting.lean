/-
The Heegaard splitting of a filling induced by a system of tunnels of the knot.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold3.OrientedSurgeryLink
import Canon.Lemmas.Manifold3.SmoothHandlebody
import Canon.Lemmas.Manifold3.TunnelFilling.Squeeze
import Canon.Lemmas.Skein.BallCompress

/-!
# Heegaard splittings of fillings from tunnels

If the exterior of a knot with `t` tunnels is a handlebody of genus `t + 1`, then every manifold
obtained by surgery on the knot has a Heegaard splitting of genus `t + 1`: the new solid torus
with the same tunnels is one handlebody, the unchanged exterior is the other.  The charts of the
tunnels are first compressed into the complement of the knot, without changing the tunnels.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace FurtherProofs.RationalSurgery.Manifold3.TunnelFilling

open _root_.Manifold3 _root_.Manifold3.TunnelFilling

/-- The closure of the interior of the standard smooth handlebody is the whole handlebody. -/
theorem subset_closure_interior_smoothHandlebody (g : ℕ) :
    smoothHandlebody g ⊆ closure (interior (smoothHandlebody g)) := by
  intro q hq
  rw [interior_smoothHandlebody]
  by_contra hcl
  rw [smoothHandlebody_eq] at hq
  have h0 : Surface.StandardModel.defect g q = 0 :=
    le_antisymm hq (not_lt.1 fun hlt => hcl (subset_closure hlt))
  refine Surface.StandardModel.fderiv_defect_ne_zero (g := g) (q := q) ?_
    (IsLocalMin.fderiv_eq_zero ?_)
  · rw [Surface.StandardModel.carrier_eq_zeroSet]
    exact h0
  · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hcl] with x hx
    rw [h0]
    exact not_lt.1 fun hlt => hx (subset_closure hlt)

/-- An embedded handlebody is the closure of its interior. -/
theorem closure_interior_of_isSmoothHandlebody {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] {g : ℕ} {H : Set M} (h : IsSmoothHandlebody g H) :
    closure (interior H) = H := by
  refine subset_antisymm ((closure_mono interior_subset).trans h.isCompact.isClosed.closure_eq.le)
    ?_
  obtain ⟨f, hf, -, rfl⟩ := h
  rintro _ ⟨q, hq, rfl⟩
  exact closure_mono (IsSmoothHandlebody.image_interior_subset hf)
    (mem_closure_image (hf ⟨q, hq⟩).contMDiffAt.continuousAt
      (subset_closure_interior_smoothHandlebody g hq))

/-- The compression of space into the open cube of half side `1 + ε`, coordinate by coordinate,
which is the identity on the cube of half side one. -/
def boxSquash (ε : ℝ) (q : E3) : E3 := (3 : ℝ)⁻¹ • Skein.ballCompress (3 * ε) ((3 : ℝ) • q)

/-- The coordinates of the compression. -/
theorem boxSquash_apply (ε : ℝ) (q : E3) (k : Fin 3) :
    boxSquash ε q k = Skein.compressLine (3 * ε) (3 * q k) / 3 := by
  simp [boxSquash, div_eq_inv_mul]

variable {ε : ℝ}

/-- The compression fixes the coordinates of absolute value at most one. -/
theorem boxSquash_apply_of_abs_le (hε : 0 < ε) {q : E3} {k : Fin 3} (hq : |q k| ≤ 1) :
    boxSquash ε q k = q k := by
  rw [boxSquash_apply, Skein.compressLine_of_abs_le (by linarith)
    (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith)]
  ring

/-- The values of the compression lie in the cube of half side `1 + ε`. -/
theorem abs_boxSquash_lt (hε : 0 < ε) (q : E3) (k : Fin 3) : |boxSquash ε q k| < 1 + ε := by
  rw [boxSquash_apply, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3), div_lt_iff₀ (by norm_num)]
  linarith [Skein.abs_compressLine_lt (show 0 < 3 * ε by linarith) (3 * q k)]

/-- The compression keeps each coordinate on its side of `1` and of `-1`. -/
theorem one_le_abs_boxSquash_iff (hε : 0 < ε) (q : E3) (k : Fin 3) :
    1 ≤ |boxSquash ε q k| ↔ 1 ≤ |q k| := by
  have h3 : 0 < 3 * ε := by linarith
  rcases le_total |q k| 1 with h | h
  · rw [boxSquash_apply_of_abs_le hε h]
  · refine iff_of_true ?_ h
    have hmono := strictMono_of_deriv_pos (Skein.deriv_compressLine_pos h3)
    have hfix : ∀ x : ℝ, |x| ≤ 3 → Skein.compressLine (3 * ε) x = x := fun x =>
      Skein.compressLine_of_abs_le h3
    rw [boxSquash_apply, le_abs]
    rcases le_abs.1 h with h | h
    · left
      have := hmono.monotone (show (3 : ℝ) ≤ 3 * q k by linarith)
      rw [hfix 3 (by norm_num)] at this
      linarith
    · right
      have := hmono.monotone (show 3 * q k ≤ -3 by linarith)
      rw [hfix (-3) (by norm_num)] at this
      linarith

/-- The compression is injective. -/
theorem boxSquash_injective (hε : 0 < ε) : Injective (boxSquash ε) := by
  intro x y h
  ext k
  have hk : boxSquash ε x k = boxSquash ε y k := by rw [h]
  rw [boxSquash_apply, boxSquash_apply, div_left_inj' (by norm_num)] at hk
  have := (strictMono_of_deriv_pos
    (Skein.deriv_compressLine_pos (show 0 < 3 * ε by linarith))).injective hk
  linarith

/-- The compression is a local diffeomorphism. -/
theorem isLocalDiffeomorph_boxSquash (hε : 0 < ε) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (boxSquash ε) := by
  have hb : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (Skein.ballCompress (3 * ε)) := fun x =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (Eventually.of_forall fun y => (Skein.contDiff_ballCompress _).contMDiff y)
      (SurgeryData.bijective_mfderiv_of_preservesAt
        (Skein.preserves_ballCompress (by linarith) x))
  have hs : ∀ c : ℝ, c ≠ 0 → IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ fun q : E3 => c • q :=
    fun c hc => (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := E3)
      (Units.mk0 c hc)).toDiffeomorph.isLocalDiffeomorph
  exact fun x => (((hs 3 (by norm_num)) x).comp _ _ (hb _)).comp _ _ (hs _ (by norm_num) _)

/-- Charts can be compressed into any open set containing the cube of half side one, without
changing their tunnel pieces and the sides of the planes `|z| = 1`. -/
theorem exists_compression {U : Set E3} (hU : IsOpen U)
    (hbox : ∀ q : E3, (∀ k, |q k| ≤ 1) → q ∈ U) :
    ∃ β : E3 → E3, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ β ∧ Injective β ∧ (∀ q, β q ∈ U) ∧
      EqOn β id tunnelPiece ∧ ∀ q, 1 ≤ |β q 2| ↔ 1 ≤ |q 2| := by
  set c : E3 ≃L[ℝ] (Fin 3 → ℝ) := PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ
  have hcU : Metric.closedBall (0 : Fin 3 → ℝ) 1 ⊆ c.symm ⁻¹' U := fun x hx =>
    hbox _ fun k => (norm_le_pi_norm x k).trans (mem_closedBall_zero_iff.1 hx)
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_closedBall (0 : Fin 3 → ℝ) 1).exists_cthickening_subset_open
    (hU.preimage c.symm.continuous) hcU
  rw [cthickening_closedBall hδ.le zero_le_one] at hδU
  refine ⟨boxSquash δ, isLocalDiffeomorph_boxSquash hδ, boxSquash_injective hδ, fun q => ?_,
    fun q hq => ?_, fun q => one_le_abs_boxSquash_iff hδ q 2⟩
  · have h : c (boxSquash δ q) ∈ Metric.closedBall (0 : Fin 3 → ℝ) (δ + 1) := by
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by linarith)]
      intro k
      exact (abs_boxSquash_lt hδ q k).le.trans (by linarith)
    simpa using hδU h
  · ext k
    refine boxSquash_apply_of_abs_le hδ ?_
    have h := sq_add_sq_lt_one_of_mem_tunnelPiece hq
    fin_cases k
    · change |q 0| ≤ 1
      exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg (q 1)])
    · change |q 1| ≤ 1
      exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg (q 0)])
    · exact hq.2.le

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}

/-- The cube of half side one of a chart of a tunnel lies in the complement of the knot. -/
theorem apply_mem_complement_of_abs_le [T2Space Y] (T : Knot.Tube K) {φ : E3 → Y}
    (hc : Continuous φ) (hpre : φ ⁻¹' T.closedTube = {q | 1 ≤ |q 2|}) {q : E3}
    (hq : |q 2| ≤ 1) : φ q ∈ K.complement := by
  refine SurgeryData.exterior_subset_complement T fun ho => ?_
  have htend : Tendsto (fun s : ℝ => s • q) (𝓝[<] 1) (𝓝 q) :=
    ((continuous_id.smul continuous_const).tendsto' 1 q (one_smul ℝ q)).mono_left
      nhdsWithin_le_nhds
  obtain ⟨s, hs, hs1, hs0⟩ := ((htend.eventually (hc.continuousAt.preimage_mem_nhds
    (T.isOpen_openTube.mem_nhds ho))).and (eventually_mem_nhdsWithin.and
      ((eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds))).exists
  have hmem : s • q ∈ φ ⁻¹' T.closedTube := (T.closedTube_eq ▸ subset_union_left) hs
  rw [hpre, mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hs0] at hmem
  nlinarith [mem_Iio.1 hs1, abs_nonneg (q 2)]

end FurtherProofs.RationalSurgery.Manifold3.TunnelFilling
