/-
Connections with bounded transforms on both sides of a time on an end.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Limits
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CurvatureTransform
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Slab
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.StoppedGauge

/-!
# Unions of sets with bounded transforms

Let a connection have bounded transforms on both sides of a time on an end.  The quotient of the
gauge transformations is stopped in time on the end, and so the connection has a bounded transform
on the union.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.exists_isBoundedOn_union`: the theorem.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T} {x : M}

/-- The defect of a section from the connection `0` to itself. -/
private theorem defect_zero (v : M → ℍ[ℝ]) : F.defect 0 0 v x = F.gradient v x :=
  PiLp.ext fun i => by simp [defect_apply, MetricBundle.gradient_apply]

/-- The transform by a product. -/
private theorem norm_gaugeTransform_mul_le {u v : M → ℍ[ℝ]} (hu : F.IsSmoothAt u x)
    (hu1 : ‖u x‖ = 1) (hv : F.IsSmoothAt v x) (hv1 : ‖v x‖ = 1)
    (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    ‖F.gaugeTransform (u * v) A x‖ ≤ ‖F.gaugeTransform u A x‖ + ‖F.gradient v x‖ := by
  have h1 := norm_gaugeTransform_sub_gaugeTransform (F := F) hv1 (F.gaugeTransform u A) 0
  have h2 := norm_gaugeTransform_sub (F := F) (A := 0) (B := 0) hv1
  rw [Pi.zero_apply, sub_zero] at h1 h2
  rw [gaugeTransform_mul_apply hu.isDiffAt hv.isDiffAt (norm_ne_zero_iff.1 (by
    rw [hu1]
    exact one_ne_zero)), ← h1, ← defect_zero, ← h2]
  exact norm_le_norm_sub_add _ _

/-- The quotient of two gauge transformations with bounded transforms. -/
private theorem norm_gradient_inv_mul_le {u v : M → ℍ[ℝ]} (hu : F.IsSmoothAt u x)
    (hu1 : ‖u x‖ = 1) (hv : F.IsSmoothAt v x) (hv1 : ‖v x‖ = 1)
    (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) : ‖F.gradient (fun y => (v y)⁻¹ * u y) x‖ ≤
      ‖F.gaugeTransform u A x‖ + ‖F.gaugeTransform v A x‖ := by
  have h1 := norm_defect_inv_mul_le (A := A) (X := 0) (Y := 0) hv hv1 hu hu1
  rwa [defect_zero, Pi.zero_apply, sub_zero, sub_zero] at h1

variable {T : MetricFrame I M 4} {F : QuaternionBundle T} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}

/-- A section of a cylinder with a changed time. -/
private theorem norm_gradient_comp_le {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold J ∞ N] {T' : MetricFrame J N 3} {F' : QuaternionBundle T'} {w : ℝ × N → ℍ[ℝ]}
    {θ : ℝ → ℝ} {p : ℝ × N} {K : ℝ} (hK : 1 ≤ K) (hθ : ContDiff ℝ ∞ θ) (hθK : |deriv θ p.1| ≤ K)
    (hw : F'.cylinder.IsSmoothAt w (θ p.1, p.2)) :
    F'.cylinder.IsSmoothAt (fun p => w (θ p.1, p.2)) p ∧
      ‖F'.cylinder.gradient (fun p => w (θ p.1, p.2)) p‖ ≤
        K * ‖F'.cylinder.gradient w (θ p.1, p.2)‖ := by
  have h1 : (fun p : ℝ × N => liftForm ((0 : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) p.2)) = 0 :=
    funext fun p => PiLp.ext (Fin.cases rfl fun _ => rfl)
  have h2 := norm_covForm_comp_le (X := 0) hK hθ hθK hw
  rwa [h1, covForm_zero, covForm_zero] at h2

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']

/-- **Unions of sets with bounded transforms.**  Connections with bounded transforms on both sides
of a time on an end have one on the union. -/
theorem Ends.exists_isBoundedOn_union {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
    (W : F.Ends N ε) (k : κ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (t : ℝ) (S : Set M) (A : M → FormSpace) (K : ℝ), 6 ≤ t → IsOpen S →
      W.piece k (Ioo (t - 2) (t + 2)) ⊆ S → F.IsConnection A →
      F.IsBoundedOn (S \ W.piece k (Ici (t + 2))) A K →
      F.IsBoundedOn (S ∩ W.piece k (Ioi (t - 2))) A K → F.IsBoundedOn S A (C * K) := by
  obtain ⟨C, hC1, hC⟩ := exists_abs_deriv_stopTime_le
  refine ⟨1 + 2 * C, by linarith, fun t S A K ht hS hO _ ⟨u, hu⟩ ⟨v, hv⟩ => ?_⟩
  set j := (W.endAt k).map
  have hj := (W.endAt k).isIdentification
  have hsq (s : ℝ) : ε k * (ε k * s) = s := by rw [← mul_assoc, W.sign_mul_self, one_mul]
  have h0 : Ioi (t - 2) ⊆ Ioi 0 := fun r hr => (show 0 < r by linarith [mem_Ioi.1 hr])
  have h1 : Ioo (t - 2) (t + 2) ⊆ Ioi 0 := fun r hr => h0 hr.1
  have hsrc {p : ℝ × (N k).Slice} (hp : t - 2 < ε k * p.1) : p ∈ j.source :=
    ((W.endAt k).mem_source_map p).2 (h0 hp)
  -- the quotient on the slab
  set q : M → ℍ[ℝ] := fun x => (v x)⁻¹ * u x
  have hq {x : M} (hx : x ∈ W.piece k (Ioo (t - 2) (t + 2))) :
      F.IsSmoothAt q x ∧ ‖q x‖ = 1 ∧ ‖F.gradient q x‖ ≤ K + K := by
    obtain ⟨⟨h2, h3⟩, h4⟩ := hu x ⟨hO hx, fun h => (show W.time x < t + 2 from hx.2.2).not_ge h.2⟩
    obtain ⟨⟨h5, h6⟩, h7⟩ := hv x ⟨hO hx, hx.1, hx.2.1⟩
    have h8 : v x ≠ 0 := norm_ne_zero_iff.1 (by rw [h6]; exact one_ne_zero)
    exact ⟨isSmoothAt_mul (isSmoothAt_inv h5 h8) h2, by simp [q, h3, h6],
      (norm_gradient_inv_mul_le h2 h3 h5 h6 A).trans (add_le_add h4 h7)⟩
  -- the stopped quotient
  set θ : ℝ → ℝ := fun s => ε k * stopTime t 1 (ε k * s)
  have hθ {s : ℝ} (hs : t - 2 < ε k * s) : ε k * θ s ∈ Ioo (t - 2) (t + 2) := by
    rw [hsq]
    rcases le_or_gt (ε k * s) t with h2 | h2
    · rw [stopTime_of_le one_pos h2]
      exact ⟨hs, by linarith⟩
    · have h3 := stopTime_mem one_pos h2.le
      exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
  have hθ' (s : ℝ) : |deriv θ s| ≤ C := by
    have h2 : HasDerivAt (fun s => ε k * s) (ε k) s := by
      simpa using (hasDerivAt_id s).const_mul (ε k)
    have h3 : HasDerivAt θ _ s := (((contDiff_stopTime t 1).differentiable (by simp)
      (ε k * s)).hasDerivAt.comp s h2).const_mul (ε k)
    rw [h3.deriv, mul_left_comm, W.sign_mul_self, mul_one]
    exact hC t 1 _ one_pos
  set q' : ℝ × (N k).Slice → ℍ[ℝ] := fun p => (q ∘ j) (θ p.1, p.2)
  have hq' {p : ℝ × (N k).Slice} (hp : t - 2 < ε k * p.1) : (N k).bundle.cylinder.IsSmoothAt q' p ∧
      ‖q' p‖ = 1 ∧ ‖(N k).bundle.cylinder.gradient q' p‖ ≤ C * (K + K) := by
    have h2 : (θ p.1, p.2) ∈ j.source := hsrc (hθ hp).1
    obtain ⟨h3, h4, h5⟩ := hq ((mem_piece_iff h1).2 ⟨(θ p.1, p.2), hθ hp, rfl⟩)
    have hθs : ContDiff ℝ ∞ θ :=
      contDiff_const.mul ((contDiff_stopTime t 1).comp (contDiff_const.mul contDiff_id))
    have h6 := norm_gradient_comp_le hC1 hθs (hθ' p.1) ((hj.isSmoothAt_comp_iff h2).2 h3)
    have h7 : (N k).bundle.cylinder.gradient (q ∘ j) (θ p.1, p.2) = F.gradient q _ :=
      hj.gradient_comp h2 h3.isDiffAt
    exact ⟨h6.1, h4, h6.2.trans (mul_le_mul_of_nonneg_left ((congrArg norm h7).trans_le h5)
      (zero_le_one.trans hC1))⟩
  -- the gauge transformation
  classical
  set g : M → ℍ[ℝ] := fun x => if x ∈ W.piece k (Ici t) then v x * q' (j.symm x) else u x
  refine ⟨g, fun x hx => ?_⟩
  by_cases hxt : x ∈ W.piece k (Ici t)
  · have h2 : x ∈ W.piece k (Ioi (t - 2)) :=
      ⟨hxt.1, show t - 2 < W.time x by linarith [show t ≤ W.time x from hxt.2]⟩
    have h3 : g =ᶠ[𝓝 x] v * (q' ∘ j.symm) := by
      filter_upwards [(hS.inter (W.isOpen_piece k isOpen_Ioi)).mem_nhds ⟨hx, h2⟩] with y hy
      by_cases hyt : y ∈ W.piece k (Ici t)
      · exact if_pos hyt
      · refine (if_neg hyt).trans ?_
        have h4 : v y ≠ 0 := norm_ne_zero_iff.1 (by rw [(hv y hy).1.2]; exact one_ne_zero)
        obtain ⟨p, hp, rfl⟩ := (mem_piece_iff h0).1 hy.2
        have h5 : ε k * p.1 ≤ t := le_of_not_ge fun h => hyt ((mem_piece_iff fun r hr =>
          (show 0 < r by linarith [mem_Ici.1 hr])).2 ⟨p, h, rfl⟩)
        have h6 : θ p.1 = p.1 := (congrArg (ε k * ·) (stopTime_of_le one_pos h5)).trans (hsq p.1)
        have h7 : q' (j.symm (j p)) = q (j p) := by
          rw [j.left_inv (hsrc hp)]
          exact congrArg (fun s => q (j (s, p.2))) h6
        exact (mul_inv_cancel_left₀ h4 _).symm.trans (congrArg (v (j p) * ·) h7.symm)
    obtain ⟨p, hp, rfl⟩ := (mem_piece_iff h0).1 h2
    have h4 : j p ∈ j.target := j.map_source (hsrc hp)
    obtain ⟨h5, h6, h7⟩ := hq' hp
    obtain ⟨⟨h8, h9⟩, h10⟩ := hv _ ⟨hx, h2⟩
    have h11 : j.symm (j p) = p := j.left_inv (hsrc hp)
    have h12 : F.IsSmoothAt (q' ∘ j.symm) (j p) :=
      (hj.symm.isSmoothAt_comp_iff h4).2 (h11.symm ▸ h5)
    have h13 : ‖(q' ∘ j.symm) (j p)‖ = 1 := by rw [Function.comp_apply, h11, h6]
    have h14 : F.gradient (q' ∘ j.symm) (j p) = (N k).bundle.cylinder.gradient q' (j.symm (j p)) :=
      hj.symm.gradient_comp h4 (h11.symm ▸ h5.isDiffAt)
    refine ⟨⟨(isSmoothAt_mul h8 h12).congr_of_eventuallyEq h3, ?_⟩, ?_⟩
    · rw [h3.self_of_nhds, Pi.mul_apply, norm_mul, h9, h13, one_mul]
    · rw [gaugeTransform_congr h3]
      refine (norm_gaugeTransform_mul_le h8 h9 h12 h13 A).trans ?_
      rw [h14, h11]
      linarith
  · have h2 : g =ᶠ[𝓝 x] u := by
      filter_upwards [(isClosed_piece (show 3 < t by linarith)).isOpen_compl.mem_nhds hxt] with y hy
      exact if_neg hy
    obtain ⟨⟨h3, h4⟩, h5⟩ := hu x ⟨hx, fun h =>
      hxt ⟨h.1, show t ≤ W.time x by linarith [show t + 2 ≤ W.time x from h.2]⟩⟩
    refine ⟨⟨h3.congr_of_eventuallyEq h2, by rw [h2.self_of_nhds, h4]⟩, ?_⟩
    rw [gaugeTransform_congr h2]
    have h6 : 0 ≤ K := (norm_nonneg _).trans h5
    exact h5.trans (le_mul_of_one_le_left h6 (by linarith))

end FurtherProofs.InstantonKnot.QuaternionBundle
