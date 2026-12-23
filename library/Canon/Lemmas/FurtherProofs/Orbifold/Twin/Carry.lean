/-
Slice terms with the same function on isomorphic bundles.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.FiniteEnergy
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapCurvature
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderFibreMap

/-!
# Slice terms on isomorphic bundles

An isomorphism of two bundles over an orbifold, which is isometric but need not keep the reference
connections, makes connections on one bundle connections on the other.  Let two slice terms have the
same function of corresponding connections.  Then they have the same critical connections and
gradient lines.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.toFun_eq`,
  `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.gradient_eq`: the gradients.
* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.exists_carry`: critical connections and
  gradient lines.
-/

open scoped Manifold Quaternion RealInnerProductSpace
open Set
open FurtherProofs.InstantonKnot (formMap formMap_apply_eq pathForm pathVelocity)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] {T : MetricFrame I N 3}
  {F F' : QuaternionBundle T} {Φ : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {a b c : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- The components of the image of a one-form. -/
private theorem formMap_one_apply (U : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (v : PiLp 2 fun _ : Fin 3 => ℍ[ℝ])
    (i : Fin 3) : formMap 1 (U : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) v i = U (v i) := by
  simp [formMap_apply_eq, Matrix.one_apply]

/-- The connection which corresponds to `a`. -/
private def carry (Φ : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (c a : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (x : N) :
    PiLp 2 fun _ : Fin 3 => ℍ[ℝ] :=
  formMap 1 (Φ x : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a x - c x)

omit [TopologicalSpace N] in
private theorem carry_eq_iff :
    carry Φ c a = b ↔ ∀ x, a x = formMap 1 (Φ x).symm (b x) + c x := by
  refine funext_iff.trans (forall_congr' fun x => ?_)
  rw [← sub_eq_iff_eq_add]
  refine ⟨fun h => PiLp.ext fun i => ?_, fun h => PiLp.ext fun i => ?_⟩
  · rw [formMap_one_apply, ← h, carry, formMap_one_apply, LinearIsometryEquiv.symm_apply_apply]
  · rw [carry, h, formMap_one_apply, formMap_one_apply, LinearIsometryEquiv.apply_symm_apply]

namespace QuaternionBundle.IsBundleMap

variable (h : F.IsBundleMap F' (.refl N) Φ 1 c)
include h

/-- Connections correspond. -/
private theorem isConnection_carry : F'.IsConnection (carry Φ c a) ↔ F.IsConnection a := by
  have h1 := h.isConnection_iff (A := carry Φ c a)
    F'.toMetricBundle.isIdentification_refl.toIsIdentification.isPositive rfl rfl
  refine h1.symm.trans (iff_of_eq (congrArg F.IsConnection (funext fun x => ?_)))
  exact (carry_eq_iff.1 rfl x).symm

/-- Curvatures correspond. -/
private theorem curvature_carry (ha : F.IsConnection a) (i j : Fin 3) (x : N) :
    F'.curvature (carry Φ c a) i j x = Φ x (F.curvature a i j x) := by
  have h1 := h.curvature_eq (fun _ _ => one_mem _) (mem_univ x)
    ((h.isConnection_carry.2 ha).1.isDiffAt x) i j
  rw [show (fun y => formMap ((1 : N → Matrix (Fin 3) (Fin 3) ℝ) y) (Φ y).symm
    (carry Φ c a (OpenPartialHomeomorph.refl N y)) + c y) = a from
      funext fun y => (carry_eq_iff.1 rfl y).symm] at h1
  rw [h1, LinearIsometryEquiv.apply_symm_apply]
  simp [Matrix.one_apply]

/-- Paths of connections correspond. -/
private theorem isConnectionPath_carry {a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : F.IsConnectionPath a) : F'.IsConnectionPath fun t => carry Φ c (a t) := by
  have h1 := (h.symm F'.toMetricBundle.isIdentification_refl.toIsIdentification.isPositive
    ).isConnectionPath rfl ha
  convert h1 using 3 with t x
  simp [carry, sub_eq_add_neg]

variable [MeasurableSpace E] [BorelSpace E] [CompactSpace N] [MeasurableSpace N] [BorelSpace N]
  {S : SliceTerm F} {S' : SliceTerm F'}
  (hS : ∀ a b, F.IsConnection a → F'.IsConnection b →
    (∀ x, a x = formMap 1 (Φ x).symm (b x) + c x) → S.function a = S'.function b)
include hS

/-- The gradients of the functions correspond. -/
private theorem toFun_carry (ha : F.IsConnection a) (x : N) (i : Fin 3) :
    S'.toFun (carry Φ c a) x i = Φ x (S.toFun a x i) := by
  have hc : F.IsConnection c :=
    ⟨MetricBundle.isSmooth_iff.2 fun x => h.isSmoothAt_shift (mem_univ x), h.re_eq_zero⟩
  have hb := h.isConnection_carry.2 ha
  -- the gradient of the second function as a one-form on the first bundle
  have hw : F.IsConnection fun x => formMap 1 (Φ x).symm (S'.toFun (carry Φ c a) x) := by
    simpa [Pi.sub_def] using! (h.isConnection rfl (S'.isConnection hb)).sub hc
  set u := SmoothSection.mk F.forms _ (S.isConnection ha).1
  set v := SmoothSection.mk F.forms _ hw.1
  have hd : F.IsConnection (v - u) := hw.sub (S.isConnection ha)
  -- the difference as a one-form on the second bundle
  set d : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ] := fun x =>
    formMap 1 (Φ x : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ((v - u) x) with hd'
  have h1 (s : ℝ) : carry Φ c (a + s • (v - u)) = carry Φ c a + s • d := funext fun x => by
    simp [carry, hd', add_sub_right_comm]
  have h2 : F'.IsConnection d := by
    have h3 := (h.isConnection_carry.2 (ha.add hd)).sub hb
    have h4 := h1 1
    rw [one_smul, one_smul] at h4
    rwa [h4, add_sub_cancel_left] at h3
  have h3 := S.hasDerivAt_function 0 (ha.line hd)
  have h4 := S'.hasDerivAt_function 0 (hb.line h2)
  have h5 (s : ℝ) : S.function (a + s • (v - u)) = S'.function (carry Φ c a + s • d) := by
    rw [← h1]
    exact hS _ _ ((ha.line hd).isConnection s)
      (h.isConnection_carry.2 ((ha.line hd).isConnection s)) (carry_eq_iff.1 rfl)
  have h6 (a d : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (x : N) :
      _root_.deriv (fun s : ℝ => (a + s • d) x) 0 = d x :=
    ((((hasDerivAt_id (0 : ℝ)).smul_const (d x)).const_add (a x)).deriv).trans (one_smul _ _)
  have h7 (x : N) : ⟪S'.toFun (carry Φ c a) x, d x⟫ = ⟪v x, (v - u) x⟫ := by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hd', formMap_one_apply, real_inner_comm, LinearIsometryEquiv.inner_map_eq_flip,
      real_inner_comm, SmoothSection.coe_mk, formMap_one_apply]
  simp only [h5] at h3
  have h8 := h3.unique h4
  simp only [h6, zero_smul, add_zero, h7] at h8
  have h9 : ⟪v - u, v - u⟫ = 0 := by
    rw [inner_sub_left, SmoothSection.inner_def, SmoothSection.inner_def]
    exact sub_eq_zero.2 h8.symm
  have h10 := congrArg (fun w : SmoothSection F.forms => w x i)
    (sub_eq_zero.1 (inner_self_eq_zero (𝕜 := ℝ).1 h9))
  refine (LinearIsometryEquiv.symm_apply_eq _).1 (Eq.trans ?_ h10)
  exact (formMap_one_apply _ _ _).symm

/-- **The gradients of the functions** of corresponding connections. -/
theorem toFun_eq (hb : F'.IsConnection b) (hab : ∀ x, a x = formMap 1 (Φ x).symm (b x) + c x)
    (x : N) : S.toFun a x = formMap 1 (Φ x).symm (S'.toFun b x) := by
  obtain rfl := carry_eq_iff.2 hab
  refine PiLp.ext fun i => ?_
  rw [formMap_one_apply, h.toFun_carry hS (h.isConnection_carry.1 hb),
    LinearIsometryEquiv.symm_apply_apply]

/-- The gradients of the Chern-Simons functions correspond. -/
private theorem gradient_carry (ha : F.IsConnection a) (x : N) : S'.gradient (carry Φ c a) x =
    formMap 1 (Φ x : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (S.gradient a x) :=
  PiLp.ext fun i => by
    rw [formMap_one_apply, SliceTerm.gradient_apply, SliceTerm.gradient_apply, map_add,
      h.curvature_carry ha, h.toFun_carry hS ha]

/-- **The gradients of the Chern-Simons functions** at corresponding connections. -/
theorem gradient_eq (hb : F'.IsConnection b) (hab : ∀ x, a x = formMap 1 (Φ x).symm (b x) + c x)
    (x : N) : S.gradient a x = formMap 1 (Φ x).symm (S'.gradient b x) := by
  obtain rfl := carry_eq_iff.2 hab
  refine PiLp.ext fun i => ?_
  rw [h.gradient_carry hS (h.isConnection_carry.1 hb), formMap_one_apply, formMap_one_apply,
    LinearIsometryEquiv.symm_apply_apply]

/-- Critical connections correspond. -/
private theorem isCritical_carry : S'.IsCritical (carry Φ c a) ↔ S.IsCritical a := by
  rw [SliceTerm.isCritical_iff, SliceTerm.isCritical_iff, h.isConnection_carry]
  refine and_congr_right fun ha => forall_congr' fun x => ?_
  rw [h.gradient_carry hS ha]
  refine ⟨fun h1 => PiLp.ext fun i => ?_, fun h1 => by rw [h1, map_zero]⟩
  have h2 := congrArg (fun v : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => v i) h1
  simpa [formMap_one_apply] using h2

/-- Gradient lines correspond. -/
private theorem isFlowLine_carry {s : Set ℝ} {a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : S.IsFlowLine s a) : S'.IsFlowLine s fun t => carry Φ c (a t) where
  isConnectionPath := h.isConnectionPath_carry ha.isConnectionPath
  hasDerivAt t ht x := by
    rw [h.gradient_carry hS (ha.isConnectionPath.isConnection t), ← map_neg]
    exact (formMap 1 (Φ x : ℍ[ℝ] →L[ℝ] ℍ[ℝ])).hasFDerivAt.comp_hasDerivAt t
      ((ha.hasDerivAt t ht x).sub_const (c x))

omit hS [CompactSpace N] in
/-- The energies of paths of connections correspond. -/
private theorem sliceEnergy_carry {a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : F.IsConnectionPath a) (t : ℝ) :
    F'.sliceEnergy (pathForm fun t => carry Φ c (a t)) t = F.sliceEnergy (pathForm a) t := by
  refine MeasureTheory.integral_congr_ae (.of_forall fun x => Finset.sum_congr rfl fun i _ => ?_)
  have h1 := (MetricBundle.hasDerivAt_cylinder
    (ha.isSmooth.isDiffAt (t, x))).differentiableAt.hasDerivAt
  have h2 : pathVelocity (fun t => carry Φ c (a t)) t x =
      formMap 1 (Φ x : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (pathVelocity a t x) :=
    ((formMap 1 (Φ x : ℍ[ℝ] →L[ℝ] ℍ[ℝ])).hasFDerivAt.comp_hasDerivAt t (h1.sub_const (c x))).deriv
  rw [(h.isConnectionPath_carry ha).curvature_pathForm_zero, ha.curvature_pathForm_zero, h2,
    formMap_one_apply, LinearIsometryEquiv.norm_map]

/-- **Slice terms with the same function** on isomorphic bundles have the same critical connections
and gradient lines. -/
theorem exists_carry : ∃ G : (N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ],
    (∀ a b, G a = b ↔ ∀ x, a x = formMap 1 (Φ x).symm (b x) + c x) ∧
    (∀ a, F'.IsConnection (G a) ↔ F.IsConnection a) ∧
    (∀ a, S'.IsCritical (G a) ↔ S.IsCritical a) ∧
    ∀ s a, S.IsFlowLine s a → S'.IsFlowLine s (fun t => G (a t)) ∧
      ∀ t, F'.sliceEnergy (pathForm fun t => G (a t)) t = F.sliceEnergy (pathForm a) t :=
  ⟨carry Φ c, fun _ _ => carry_eq_iff, fun _ => h.isConnection_carry,
    fun _ => h.isCritical_carry hS, fun _ _ ha => ⟨h.isFlowLine_carry hS ha,
      h.sliceEnergy_carry ha.isConnectionPath⟩⟩

end QuaternionBundle.IsBundleMap

end FurtherProofs.Orbifold
