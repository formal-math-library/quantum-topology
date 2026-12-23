/-
Critical connections on all marked bundles over a bifold have bounded curvature.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.CurvatureForm
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PerturbationTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Official.TermBound

/-!
# The curvature of critical connections

The curvature of a critical connection is the gradient of the perturbation, up to the sign.  This is
bounded by one number for all connections on all marked bundles.

## Main results

* `FurtherProofs.Orbifold.Official.exists_sliceTerm_le`: perturbations are slice terms with
  bounded gradients.
* `FurtherProofs.Orbifold.Official.exists_forall_isCritical`: critical connections of small
  perturbations.
* `FurtherProofs.Orbifold.Official.exists_norm_curvatureForm_le`: the bound on the curvature.
-/

open scoped Manifold ContDiff Quaternion
open InstantonWeb GaugeAnalysis

noncomputable section

namespace FurtherProofs.Orbifold

/-- The curvature of a critical connection is the gradient of the perturbation, up to the sign. -/
theorem SliceTerm.IsCritical.norm_curvatureForm_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [OrbifoldSpace I X] [MeasurableSpace X] [BorelSpace X] {T : MetricFrame I X 3}
    {F : QuaternionBundle T} {S : SliceTerm F} {a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : S.IsCritical a) (x : X) : ‖F.curvatureForm a x‖ ≤ 2 * ‖S.toFun a x‖ := by
  have h1 (i : Fin 3) : ‖F.curvature a (i + 1) (i + 2) x‖ = ‖S.toFun a x i‖ := by
    rw [eq_neg_of_add_eq_zero_left (ha.2 i x), norm_neg]
  have h2 (i j : Fin 3) : ‖F.curvature a i j x‖ = ‖F.curvature a j i x‖ := by
    rw [F.curvature_swap, norm_neg]
  have h3 (i : Fin 3) : ‖F.curvature a i i x‖ = 0 := by
    have h4 := eq_neg_iff_add_eq_zero.1 (F.curvature_swap a i i x)
    rwa [← two_smul ℝ, smul_eq_zero_iff_right two_ne_zero, ← norm_eq_zero] at h4
  have h4 : ‖F.curvatureForm a x‖ ^ 2 = 2 * ‖S.toFun a x‖ ^ 2 := by
    have h5 : ‖F.curvature a 1 2 x‖ = _ := h1 0
    have h6 : ‖F.curvature a 2 0 x‖ = _ := h1 1
    have h7 : ‖F.curvature a 0 1 x‖ = _ := h1 2
    simp only [PiLp.norm_sq_eq_of_L2, QuaternionBundle.curvatureForm, Fin.sum_univ_three, h3,
      h2 1 0, h2 2 1, h2 0 2, h5, h6, h7]
    ring
  nlinarith [norm_nonneg (S.toFun a x), norm_nonneg (F.curvatureForm a x)]

namespace Official

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [T2Space M] {K U w : Set M}
  {A : BifoldAtlas 3 I M K} (g : BifoldMetric A) (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i))

/-- Slice terms of perturbations which are small if the weights are. -/
theorem exists_sliceTerm_le [MeasurableSpace M] [BorelSpace M] {P : BifoldBundle A}
    {B : FrameOneForm A} (hB : P.IsConnection B) (L : SpinLift P (U \ (K ∪ w)))
    {N : CylinderDatum A U w → ℝ}
    (hN : ∀ D (Q : SliceTerm (quaternionBundle g ho hA hB)),
      (∀ a, (quaternionBundle g ho hA hB).IsConnection a →
        Q.function a = D.eval L (B + ofForm g hA P a)) →
          ∀ a, (quaternionBundle g ho hA hB).IsConnection a → ∀ x, ‖Q.toFun a x‖ ≤ N D)
    (π : List (ℝ × CylinderDatum A U w)) : ∃ Q : SliceTerm (quaternionBundle g ho hA hB),
      (∀ a, (quaternionBundle g ho hA hB).IsConnection a →
        Q.function a = Perturbation.eval π L (B + ofForm g hA P a)) ∧
          ∀ a, (quaternionBundle g ho hA hB).IsConnection a → ∀ x,
            ‖Q.toFun a x‖ ≤ (π.map fun t => |t.1| * N t.2).sum := by
  induction π with
  | nil => exact ⟨0, fun _ _ => rfl, fun a _ x => (norm_zero).le⟩
  | cons t π ih =>
    obtain ⟨S, -, hS⟩ := exists_sliceTerm_cylinder g ho hA hB L t.2
    obtain ⟨Q, hQ, hQ'⟩ := ih
    refine ⟨t.1 • S + Q, fun a ha => ?_, fun a ha x => ?_⟩
    · rw [SliceTerm.add_function, SliceTerm.smul_function, hS a ha, hQ a ha]
      exact (List.sum_cons ..).symm
    · rw [List.map_cons, List.sum_cons]
      refine (norm_add_le (t.1 • S.toFun a x) _).trans (add_le_add ?_ (hQ' a ha x))
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hN _ S hS a ha x) (abs_nonneg _)

/-- **Critical connections** on all marked bundles are critical for slice terms whose gradients are
small if the weights of the perturbation are. -/
theorem exists_forall_isCritical [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M] :
    ∃ N : CylinderDatum A U w → ℝ, ∀ (π : InstantonWeb.Perturbation A U w)
      (c : MarkedConnection A U w), c.form ∈ criticalForms g π c.spin →
        ∃ S : SliceTerm (quaternionBundle g ho hA c.isConnection), S.IsCritical 0 ∧
          ∀ x, ‖S.toFun 0 x‖ ≤ (π.map fun t => |t.1| * N t.2).sum := by
  borelize E
  choose N hN using exists_norm_toFun_le (U := U) (w := w) g ho hA
  refine ⟨fun D => 1 / 4 * N D, fun π c hc => ?_⟩
  obtain ⟨Q, hQ, hQ'⟩ := exists_sliceTerm_le g ho hA c.isConnection c.spin
    (fun D => hN D c.isConnection c.spin) π
  have h0 : toForm g hA (c.form - c.form) = 0 := by
    rw [sub_self]
    simpa using toForm_add g hA (0 : FrameOneForm A) 0
  refine ⟨(1 / 4 : ℝ) • Q, h0 ▸ (isCritical_toForm_iff g ho hA c.isConnection
    (isTermOf_smul g ho hA π c.spin c.isConnection hQ) c.isConnection).2 hc, fun x => ?_⟩
  have h1 : (π.map fun t => |t.1| * (1 / 4 * N t.2)).sum =
      1 / 4 * (π.map fun t => |t.1| * N t.2).sum :=
    (congrArg List.sum (List.map_congr_left fun t _ => mul_left_comm ..)).trans
      (List.sum_map_mul_left π _ _)
  refine (norm_smul (1 / 4 : ℝ) (Q.toFun 0 x)).trans_le ?_
  rw [h1, Real.norm_of_nonneg (by norm_num)]
  exact mul_le_mul_of_nonneg_left (hQ' 0 QuaternionBundle.isConnection_zero x) (by norm_num)

/-- **Critical connections** on all marked bundles have bounded curvature. -/
theorem exists_norm_curvatureForm_le [BoundarylessManifold I M]
    (π : InstantonWeb.Perturbation A U w) : ∃ C : ℝ, ∀ c : MarkedConnection A U w,
      c.form ∈ criticalForms g π c.spin →
        ∀ x, ‖(quaternionBundle g ho hA c.isConnection).curvatureForm 0 x‖ ≤ C := by
  borelize E M
  obtain ⟨N, hN⟩ := exists_forall_isCritical (U := U) (w := w) g ho hA
  refine ⟨2 * (π.map fun t => |t.1| * N t.2).sum, fun c hc x => ?_⟩
  obtain ⟨S, hS, h⟩ := hN π c hc
  exact (hS.norm_curvatureForm_le x).trans (mul_le_mul_of_nonneg_left (h x) two_pos.le)

end Official

end FurtherProofs.Orbifold
