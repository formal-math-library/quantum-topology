/-
Composites of maps of bundles, and maps which are identifications on an open set.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMapChange
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderIdentification
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.DenseIdentification

/-!
# Composites of maps of bundles

Maps of bundles of quaternion algebras compose.  If the frames, the fibres and the connections
correspond at the points of an open set, then the bundles are identified there.  A partial
diffeomorphism identifies two bundles on a dense set if it does so near every point.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsBundleMap.trans`: composites.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsBundleMap.isIdentificationOn`: identifications
  on an open set.
* `FurtherProofs.InstantonKnot.MetricBundle.IsIdentificationOn.of_forall_exists`: identifications
  near every point.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {j : OpenPartialHomeomorph N M} {R : Set N} {hR : IsOpen R}

/-- A partial diffeomorphism which identifies two bundles on a dense set near every point does so
everywhere. -/
theorem MetricBundle.IsIdentificationOn.of_forall_exists {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V} {F' : MetricBundle T' V}
    (hd : Dense R) (h : ∀ x ∈ j.source,
      ∃ i, F'.IsIdentificationOn F i hR ∧ x ∈ i.source ∧ j =ᶠ[𝓝 x] i) :
    F'.IsIdentificationOn F j hR := by
  refine .of_forall hd (fun x hx => ?_) (fun y hy => ?_)
    (.of_forall_exists fun x hx => ?_) fun {k l x} hx hk hl => ?_
  · obtain ⟨i, hi, hxi, he⟩ := h x hx
    exact ((hi.contMDiffOn.contMDiffAt (i.open_source.mem_nhds hxi)).congr_of_eventuallyEq
      he).contMDiffWithinAt
  · obtain ⟨x, hx, rfl⟩ : ∃ x ∈ j.source, j x = y := ⟨j.symm y, j.map_target hy, j.right_inv hy⟩
    obtain ⟨i, hi, hxi, he⟩ := h x hx
    have h1 : Tendsto j.symm (𝓝 (j x)) (𝓝 x) := by
      simpa [j.left_inv hx] using (j.continuousAt_symm (j.map_source hx)).tendsto
    have h2 : j.symm =ᶠ[𝓝 (j x)] i.symm := by
      filter_upwards [j.open_target.mem_nhds (j.map_source hx),
        h1.eventually (he.and (i.open_source.mem_nhds hxi))] with z hz hz'
      rw [← i.left_inv hz'.2, ← hz'.1, j.right_inv hz]
    have h3 := hi.contMDiffOn_symm.contMDiffAt (i.open_target.mem_nhds (i.map_source hxi))
    rw [← he.eq_of_nhds] at h3
    exact (h3.congr_of_eventuallyEq h2).contMDiffWithinAt
  · obtain ⟨i, hi, hxi, he⟩ := h x hx.1
    exact ⟨i.restrOpen R hR, hi.isIdentification, ⟨hxi, hx.2⟩, he⟩
  · obtain ⟨i, hi, hxi, he⟩ := h x hx
    obtain ⟨U, hU, h1⟩ := hi.exists_isCovered
    rw [he.eq_of_nhds] at hk
    refine ⟨_, hU k l x hxi hk hl, ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (i.open_source.mem_nhds hxi),
      mem_nhdsWithin_of_mem_nhds he] with y hy hy' hy''
    rw [transition, readMap, h1 y ⟨hy', hy⟩, hy'']
    rfl

namespace QuaternionBundle.IsBundleMap

variable {F : QuaternionBundle T} {F' : QuaternionBundle T'} {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {B : N → Matrix (Fin n) (Fin n) ℝ} {b : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
  (h : F'.IsBundleMap F j U B b)
include h

/-- **Identifications on an open set** are the maps for which the frames, the fibres and the
connections correspond there. -/
theorem isIdentificationOn (hR : IsOpen R)
    (hU : ∀ x ∈ j.source ∩ R, U x = .refl ℝ ℍ[ℝ] ∧ B x = 1 ∧ b x = 0) :
    F'.IsIdentificationOn F.toMetricBundle j hR where
  contMDiffOn := h.contMDiffOn
  contMDiffOn_symm := h.contMDiffOn_symm
  isIdentification := (h.restrOpen hR).isIdentification hU
  exists_isCovered := ⟨U, h.isCovered, fun x hx => (hU x hx).1⟩

private theorem isDiffAt_comp {x : N} (hx : x ∈ j.source) {φ : M → ℍ[ℝ]}
    (hφ : F.IsDiffAt φ (j x)) : F'.IsDiffAt (fun y => (U y).symm (φ (j y))) x := by
  have h1 : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse : (ℍ[ℝ] →L[ℝ] ℍ[ℝ]) → ℍ[ℝ] →L[ℝ] ℍ[ℝ])
      (F'.readMap F.toMetricBundle j U (T.index (j x)) (T'.index x) x) := contDiffAt_map_inverse _
  refine (((h1.comp_contMDiffAt (h.isCovered _ _ x hx (T.mem_source_index _)
    (T'.mem_source_index x))).mdifferentiableAt (by simp)).clm_apply (MDifferentiableAt.comp x hφ
      ((h.contMDiffAt hx).mdifferentiableAt (by simp)))).congr_of_eventuallyEq (.of_forall
        fun y => ?_)
  simp [MetricBundle.readMap, MetricBundle.read, ContinuousLinearMap.inverse_equiv]

omit h in
/-- **Composites** of maps of bundles. -/
theorem trans {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*}
    [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {L : Type*} [TopologicalSpace L]
    [ChartedSpace H'' L] [IsManifold I'' ∞ L] {T'' : MetricFrame I'' L n}
    {F'' : QuaternionBundle T''} {i : OpenPartialHomeomorph L N} {U' : L → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {B' : L → Matrix (Fin n) (Fin n) ℝ} {b' : L → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (h' : F''.IsBundleMap F' i U' B' b') (h : F'.IsBundleMap F j U B b) :
    F''.IsBundleMap F (i.trans j) (fun x => (U' x).trans (U (i x))) (fun x => B' x * B (i x))
      fun x => b' x + formMap (B' x) (U' x).symm (b (i x)) := by
  have hmul (x : L) (p q : ℍ[ℝ]) : (U' x).symm (p * q) = (U' x).symm p * (U' x).symm q :=
    (U' x).injective (by simp [h'.map_mul])
  refine ⟨h.contMDiffOn.comp' h'.contMDiffOn, h'.contMDiffOn_symm.comp' h.contMDiffOn_symm,
    fun {x} k hx => ?_, fun x p q => by simp [h.map_mul, h'.map_mul],
    h'.isCovered.trans h.isCovered h'.contMDiffOn, fun x k => ?_, fun {x φ} k hx hφ => ?_⟩
  · have h1 := mfderiv_comp x ((h.contMDiffAt hx.2).mdifferentiableAt (by simp))
      ((h'.contMDiffAt hx.1).mdifferentiableAt (by simp))
    refine (congrArg (fun L : E'' →L[ℝ] E => L (T''.frame k x)) h1).trans ?_
    refine (congrArg (mfderiv I' I j (i x)) (h'.mfderiv_frame k hx.1)).trans ((map_sum _ _ _).trans
      (Eq.trans (Finset.sum_congr rfl fun l _ => (map_smul _ _ _).trans
        (congrArg (B' x k l • ·) (h.mfderiv_frame l hx.2))) ?_))
    exact (sum_mul_smul (B' x) (B (i x)) (fun m => T.frame m (j (i x))) k).symm
  · rw [PiLp.add_apply, formMap_apply_eq, Quaternion.re_add, h'.re_eq_zero, zero_add,
      re_apply_of_map_mul (hmul x)]
    exact re_sum_eq_zero fun l => by simp [h.re_eq_zero]
  · refine (h'.deriv_comp k hx.1 (h.isDiffAt_comp hx.2 hφ)).trans ?_
    have h1 (l : Fin n) := h.deriv_comp (x := i x) l hx.2 hφ
    simp only [h1, sum_mul_smul, smul_sub, Finset.sum_sub_distrib, PiLp.add_apply, formMap_apply_eq,
      LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply,
      OpenPartialHomeomorph.trans_apply, Ring.lie_def, map_sub, map_sum, map_smul, hmul, add_mul,
      mul_add, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
    abel

end QuaternionBundle.IsBundleMap

end FurtherProofs.InstantonKnot
