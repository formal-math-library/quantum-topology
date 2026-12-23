/-
Equivalences of bundles over manifolds which are isometric far out.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMapFields
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Comap

/-!
# Equivalences of bundles

Two manifolds with bundles are equivalent if there is a diffeomorphism which keeps the orientation
and is covered by an isomorphism of the bundles.  It need not keep metrics and connections, but off
a compact set it does.  Connections are carried back along equivalences of bundles of quaternion
algebras.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricBundle.IsEquivalence F' F j U K`: the diffeomorphism `j` and
  the isomorphisms `U` of the fibres are an equivalence, which is an isometry off `K`.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence F' F j U K`: the same for bundles of
  quaternion algebras.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence.shift`: the difference of the
  reference connections.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence.carry`: the connections which
  correspond.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence.isBundleMap`: equivalences are maps
  of bundles.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence.carry_eq`: off `K` connections do
  not change.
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
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The diffeomorphism `j` and the isomorphisms `U` of the fibres are an equivalence of the bundles.
Off the compact set `K` they keep the metric and the connection. -/
structure MetricBundle.IsEquivalence (F' : MetricBundle T' V) (F : MetricBundle T V)
    (j : OpenPartialHomeomorph N M) (U : N → V ≃ₗᵢ[ℝ] V) (K : Set N) : Prop where
  source_eq : j.source = univ
  target_eq : j.target = univ
  isPositive : T'.IsPositive T j
  isCovered : F'.IsCovered F j U
  isCompact : IsCompact K
  isIdentification : F'.IsIdentification F (j.restr Kᶜ)
  lift_eq {x : N} : x ∉ K → U x = .refl ℝ V

/-- Equivalences of bundles of quaternion algebras. -/
structure QuaternionBundle.IsEquivalence (F' : QuaternionBundle T') (F : QuaternionBundle T)
    (j : OpenPartialHomeomorph N M) (U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (K : Set N) : Prop extends
    F'.toMetricBundle.IsEquivalence F.toMetricBundle j U K where
  map_mul (x : N) (p q : ℍ[ℝ]) : U x (p * q) = U x p * U x q

namespace MetricBundle.IsEquivalence

variable {F : MetricBundle T V} {F' : MetricBundle T' V} {j : OpenPartialHomeomorph N M}
  {U : N → V ≃ₗᵢ[ℝ] V} {K : Set N} (h : F'.IsEquivalence F j U K) {x : N}
include h

theorem mem_source (x : N) : x ∈ j.source := h.source_eq ▸ mem_univ x

theorem mem_target (y : M) : y ∈ j.target := h.target_eq ▸ mem_univ y

theorem symm_apply_apply (x : N) : j.symm (j x) = x := j.left_inv (h.mem_source x)

theorem apply_symm_apply (y : M) : j (j.symm y) = y := j.right_inv (h.mem_target y)

theorem contMDiff : ContMDiff I' I ∞ j :=
  contMDiffOn_univ.1 (h.source_eq ▸ h.isPositive.contMDiffOn)

/-- The diffeomorphism. -/
def diffeomorph : N ≃ₘ⟮I', I⟯ M where
  toFun := j
  invFun := j.symm
  left_inv := h.symm_apply_apply
  right_inv := h.apply_symm_apply
  contMDiff_toFun := h.contMDiff
  contMDiff_invFun := contMDiffOn_univ.1 (h.target_eq ▸ h.isPositive.contMDiffOn_symm)

/-- The derivatives keep the orientation. -/
theorem det_derivMatrix_pos (x : N) : 0 < (T'.derivMatrix T j x).det := by
  obtain ⟨B, hB, h1⟩ := h.isPositive.exists_matrix x (h.mem_source x)
  rwa [T.eq_of_sum_smul_frame_eq (x := j x) fun i =>
    (MetricFrame.mfderiv_frame_eq_sum T' T j x i).symm.trans (h1 i)]

variable [T2Space N]

theorem mem_restr (hx : x ∉ K) : x ∈ (j.restr Kᶜ).source :=
  ⟨h.mem_source x, by rwa [h.isCompact.isClosed.isOpen_compl.interior_eq]⟩

/-- Off `K` the derivative carries the frames to the frames. -/
theorem derivMatrix_eq_one (hx : x ∉ K) : T'.derivMatrix T j x = 1 := by
  refine T.eq_of_sum_smul_frame_eq (x := j x) fun i => ?_
  refine (MetricFrame.mfderiv_frame_eq_sum T' T j x i).symm.trans
    ((h.isIdentification.mfderiv_frame i x (h.mem_restr hx)).trans ?_)
  simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]
  rfl

end MetricBundle.IsEquivalence

namespace QuaternionBundle.IsEquivalence

variable {F : QuaternionBundle T} {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph N M}
  {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set N} (h : F'.IsEquivalence F j U K) {x : N} [T2Space N]
include h

private theorem exists_shift : ∃ b : N → PiLp 2 fun _ : Fin n => ℍ[ℝ],
    F'.IsBundleMap F j U (T'.derivMatrix T j) b ∧ ∀ x ∉ K, b x = 0 := by
  obtain ⟨B, b, hb⟩ := exists_isBundleMap h.isPositive h.map_mul h.isCovered
  have hB : B = T'.derivMatrix T j := funext fun x => T.eq_of_sum_smul_frame_eq (x := j x)
    fun i => (hb.mfderiv_frame i (h.mem_source x)).symm.trans
      (MetricFrame.mfderiv_frame_eq_sum T' T j x i)
  subst hB
  refine ⟨b, hb, fun x hx => PiLp.ext fun i =>
    eq_zero_of_forall_lie (hb.re_eq_zero x i) fun v => ?_⟩
  set k := T.index (j x)
  set φ : M → ℍ[ℝ] := fun y => (F.turn k y).symm (F.turn k (j x) v)
  have h1 : F.IsDiffAt φ (j x) := ((MetricBundle.isSmoothAt_iff (T.mem_source_index (j x))).2
    ((contMDiffAt_const (c := F.turn k (j x) v)).congr_of_eventuallyEq
      (.of_forall fun y => (F.turn k y).apply_symm_apply _))).eventually_isDiffAt.self_of_nhds
  have h2 : (fun y => (U y).symm (φ (j y))) =ᶠ[𝓝 x] φ ∘ j := by
    filter_upwards [h.isCompact.isClosed.isOpen_compl.mem_nhds hx] with y hy
    rw [h.lift_eq hy]
    rfl
  have h3 := hb.deriv_comp i (h.mem_source x) h1
  have h4 : F'.deriv i (φ ∘ j) x = F.deriv i φ (j x) :=
    h.isIdentification.deriv_comp (h.mem_restr hx) h1 i
  have h5 : φ (j x) = v := (F.turn k (j x)).symm_apply_apply v
  rw [MetricBundle.deriv_congr_of_eventuallyEq h2, h4, h.derivMatrix_eq_one hx, h.lift_eq hx,
    h5] at h3
  simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true] at h3
  exact sub_eq_self.1 h3.symm

/-- The difference of the reference connection and the one which is carried back. -/
def shift : N → PiLp 2 fun _ : Fin n => ℍ[ℝ] := h.exists_shift.choose

/-- **Equivalences are maps of bundles.** -/
theorem isBundleMap : F'.IsBundleMap F j U (T'.derivMatrix T j) h.shift :=
  h.exists_shift.choose_spec.1

theorem shift_eq_zero (hx : x ∉ K) : h.shift x = 0 := h.exists_shift.choose_spec.2 x hx

/-- The connections which correspond. -/
def carry : (M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) ≃ (N → PiLp 2 fun _ : Fin n => ℍ[ℝ]) where
  toFun A x := formMap (T'.derivMatrix T j x) (U x).symm (A (j x)) + h.shift x
  invFun A y := formMap (T'.derivMatrix T j (j.symm y))⁻¹ (U (j.symm y) : ℍ[ℝ] →L[ℝ] ℍ[ℝ])
    (A (j.symm y) - h.shift (j.symm y))
  left_inv A := funext fun y => by
    beta_reduce
    rw [add_sub_cancel_right, formMap_formMap,
      Matrix.nonsing_inv_mul _ (h.det_derivMatrix_pos _).ne'.isUnit, h.apply_symm_apply]
    simp
  right_inv A := funext fun x => by
    beta_reduce
    rw [h.symm_apply_apply, formMap_formMap,
      Matrix.mul_nonsing_inv _ (h.det_derivMatrix_pos _).ne'.isUnit]
    simp

theorem carry_apply (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (x : N) :
    h.carry A x = formMap (T'.derivMatrix T j x) (U x).symm (A (j x)) + h.shift x := rfl

variable {A A' : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- **Off `K` connections do not change.** -/
theorem carry_eq (hx : x ∉ K) : h.carry A x = A (j x) := by
  rw [carry_apply, h.shift_eq_zero hx, add_zero, h.lift_eq hx, h.derivMatrix_eq_one hx]
  exact congrArg (fun L : _ →L[ℝ] _ => L (A (j x))) formMap_one_id

theorem isConnection_carry [CompleteSpace E] [CompleteSpace E'] :
    F'.IsConnection (h.carry A) ↔ F.IsConnection A :=
  h.isBundleMap.isConnection_iff h.isPositive h.source_eq h.target_eq

theorem isGaugeEquivalent_carry :
    F'.IsGaugeEquivalent (h.carry A) (h.carry A') ↔ F.IsGaugeEquivalent A A' :=
  h.isBundleMap.isGaugeEquivalent_iff h.isPositive h.source_eq h.target_eq

end QuaternionBundle.IsEquivalence

end FurtherProofs.InstantonKnot
