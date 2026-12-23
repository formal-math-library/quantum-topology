/-
Flat bundles of quaternion algebras over flat tori.
-/
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Manifold.TorusFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.Periods

/-!
# Flat bundles over flat tori

Let automorphisms `P x` of the quaternions over Euclidean space change by constants under the
periods of the flat torus.  Then there is a bundle of quaternion algebras with a flat connection
over the torus, whose sections are parallel where `P` carries them to constants.

## Main definitions

* `FurtherProofs.InstantonKnot.IsHolonomy P`: the automorphisms.
* `FurtherProofs.InstantonKnot.cubeTorus d`: the flat torus with gauges over open cubes.
* `FurtherProofs.InstantonKnot.IsHolonomy.bundle`: the bundle.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.curvature_zero_of_form_eq_zero`: connections
  without potentials.
* `FurtherProofs.InstantonKnot.IsHolonomy.isSmoothAt_iff`,
  `FurtherProofs.InstantonKnot.IsHolonomy.apply_deriv`: smooth sections and their derivatives.
* `FurtherProofs.InstantonKnot.IsHolonomy.isFrameAlong`: a frame over Euclidean space.
* `FurtherProofs.InstantonKnot.IsHolonomy.isOddTorus`: the bundle is odd over two periods whose
  constants anticommute.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **A connection without potentials** is flat. -/
theorem QuaternionBundle.curvature_zero_of_form_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
    (h : ∀ k i x, F.form k i x = 0) (i j : Fin n) (x : M) : F.curvature 0 i j x = 0 := by
  have h1 (k : T.Index) : F.localForm k 0 = 0 := by
    funext i x
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [potential, h, Pi.zero_apply, PiLp.zero_apply, map_zero, add_zero]
    exact smul_eq_zero_of_right _ (Quaternion.ext _ _ rfl (zero_div 2) (zero_div 2) (zero_div 2))
  have h2 (k : T.Index) (a : Fin n) (x : T.piece k) :
      frameDeriv (T.gaugeFrame k) a (0 : T.piece k → ℍ[ℝ]) x = 0 :=
    frameDeriv_fun_const _ a 0 x
  rw [curvature, h1]
  simp [PropertyP.curvature, PropertyP.extDeriv, h2, Ring.lie_def]

open FlatTorus

variable {d : ℕ}

/-- Where a coordinate begins. -/
private def start (b : Bool) : ℝ := cond b 2⁻¹ 0

private theorem start_mem (b : Bool) : start b ∈ Ico (0 : ℝ) (0 + 1) := by
  cases b <;> norm_num [start]

/-- The point above a point of the torus whose coordinates begin at the given numbers. -/
private def above (k : Fin d → Bool) (q : FlatTorus d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i => AddCircle.equivIco (1 : ℝ) (start (k i)) (q i)

private theorem above_eq {k : Fin d → Bool} {q : FlatTorus d} {y : EuclideanSpace ℝ (Fin d)}
    (hy : ∀ i, y i ∈ Ico (start (k i)) (start (k i) + 1)) (h : proj y = q) : above k q = y := by
  subst h
  ext i
  exact congrArg Subtype.val (AddCircle.equivIco_coe_eq (hy i))

/-- The points of the torus whose coordinates are different from the given numbers. -/
private def cube (k : Fin d → Bool) : Set (FlatTorus d) :=
  {q | ∀ i, q i ≠ (start (k i) : AddCircle (1 : ℝ))}

private theorem isOpen_cube (k : Fin d → Bool) : IsOpen (cube k) := by
  rw [show cube k = ⋂ i, {q | q i ≠ (start (k i) : AddCircle (1 : ℝ))} by ext; simp [cube]]
  have h (i : Fin d) : Continuous fun q : FlatTorus d => (q i : AddCircle (1 : ℝ)) :=
    continuous_apply (A := fun _ : Fin d => AddCircle (1 : ℝ)) i
  exact isOpen_iInter_of_finite fun i => isOpen_ne_fun (h i) continuous_const

private theorem exists_mem_cube (q : FlatTorus d) : ∃ k, q ∈ cube k := by
  have h (i : Fin d) : ∃ b, q i ≠ (start b : AddCircle (1 : ℝ)) := by
    by_contra! h
    have h1 := congrArg (fun c => (AddCircle.equivIco (1 : ℝ) 0 c : ℝ))
      ((h false).symm.trans (h true))
    simp only [AddCircle.equivIco_coe_eq (start_mem _)] at h1
    norm_num [start] at h1
  exact Classical.skolem.1 h

/-- Over a cube the point above a point of the torus differs by a constant from each other one. -/
private theorem eventually_over {k : Fin d → Bool} {x : EuclideanSpace ℝ (Fin d)}
    (hx : proj x ∈ cube k) : ∃ n : EuclideanSpace ℝ (Fin d), proj n = 0 ∧
      ∀ᶠ y in 𝓝 x, above k (proj y) = y + n := by
  have h1 (i : Fin d) : above k (proj x) i ∈ Ioo (start (k i)) (start (k i) + 1) := by
    have h := (AddCircle.equivIco (1 : ℝ) (start (k i)) (proj x i)).2
    refine ⟨lt_of_le_of_ne h.1 fun h0 => hx i ?_, h.2⟩
    rw [h0]
    exact AddCircle.coe_equivIco.symm
  have h2 : proj (above k (proj x)) = proj x := by
    funext i
    show ((AddCircle.equivIco (1 : ℝ) (start (k i)) (proj x i) : ℝ) : AddCircle (1 : ℝ)) = proj x i
    exact AddCircle.coe_equivIco
  have hn : proj (above k (proj x) - x) = 0 := by
    have h3 := proj_add (above k (proj x) - x) x
    rw [sub_add_cancel, h2] at h3
    exact right_eq_add.1 h3
  refine ⟨above k (proj x) - x, hn, ?_⟩
  have hc (i : Fin d) : Continuous fun y : EuclideanSpace ℝ (Fin d) =>
      (y + (above k (proj x) - x)) i := by fun_prop
  have h3 (i : Fin d) : ∀ᶠ y in 𝓝 x, (y + (above k (proj x) - x)) i ∈
      Ioo (start (k i)) (start (k i) + 1) :=
    (hc i).continuousAt.eventually_mem (isOpen_Ioo.mem_nhds (by simpa using h1 i))
  filter_upwards [eventually_all.2 h3] with y hy
  exact above_eq (fun i => Ioo_subset_Ico_self (hy i)) (by rw [proj_add, hn, add_zero])

/-- **The flat torus** with gauges over open cubes. -/
def cubeTorus (d : ℕ) : MetricFrame (𝓡 d) (FlatTorus d) d where
  frame := torusFrame
  Index := Fin d → Bool
  countable_index := inferInstance
  source := cube
  isOpen_source := isOpen_cube
  exists_mem_source := exists_mem_cube
  turn _ _ := 1
  turn_mem _ _ := one_mem _
  measurable_turn _ _ _ := measurable_const
  isLocalFrameOn k := by
    simpa [Matrix.one_apply] using isLocalFrameOn_torusFrame.mono (subset_univ (cube k))

/-- The automorphisms `P x` of the quaternions change by constants under the periods of the flat
torus. -/
structure IsHolonomy (P : EuclideanSpace ℝ (Fin d) → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) : Prop where
  measurable (p : ℍ[ℝ]) : @Measurable _ _ _ (borel ℍ[ℝ]) fun x => P x p
  map_mul (x : EuclideanSpace ℝ (Fin d)) (p q : ℍ[ℝ]) : P x (p * q) = P x p * P x q
  exists_eq {n : EuclideanSpace ℝ (Fin d)} : proj n = 0 → ∃ c, ∀ x, P (x + n) = (P x).trans c

namespace IsHolonomy

variable {P : EuclideanSpace ℝ (Fin d) → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hP : IsHolonomy P)

include hP in
/-- Near a point a gauge and the automorphisms `P` differ by a constant. -/
private theorem eventually_eq {k : Fin d → Bool} {x : EuclideanSpace ℝ (Fin d)}
    (hx : proj x ∈ cube k) : ∃ c, ∀ᶠ y in 𝓝 x, P (above k (proj y)) = (P y).trans c := by
  obtain ⟨n, hn, h⟩ := eventually_over hx
  obtain ⟨c, hc⟩ := hP.exists_eq hn
  exact ⟨c, h.mono fun y hy => by rw [hy, hc]⟩

include hP in
/-- The change between two gauges is constant near a point. -/
private theorem eventually_change {k l : Fin d → Bool} {q : FlatTorus d} (hk : q ∈ cube k)
    (hl : q ∈ cube l) (p : ℍ[ℝ]) : ∃ c : ℍ[ℝ],
      (fun q' => P (above k q') ((P (above l q')).symm p)) =ᶠ[𝓝 q] fun _ => c := by
  obtain ⟨x, rfl⟩ := proj_surjective q
  obtain ⟨a, ha⟩ := hP.eventually_eq hk
  obtain ⟨b, hb⟩ := hP.eventually_eq hl
  refine ⟨a (b.symm p), ?_⟩
  rw [EventuallyEq, ← isOpenQuotientMap_proj.map_nhds_eq]
  exact (ha.and hb).mono fun y ⟨h1, h2⟩ => by simp [h1, h2]

/-- **The bundle** whose sections are parallel where `P` carries them to constants. -/
def bundle : QuaternionBundle (cubeTorus d) where
  turn k q := P (above k q)
  measurable_turn k p := by
    rw [← BorelSpace.measurable_eq (α := FlatTorus d)]
    refine (hP.measurable p).comp ?_
    refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_lambda _ fun i => ?_)
    exact measurable_subtype_coe.comp ((AddCircle.measurableEquivIco (1 : ℝ) _).measurable.comp
      (measurable_pi_apply i))
  contMDiffOn_turn k l p q hq := by
    obtain ⟨c, hc⟩ := hP.eventually_change hq.1 hq.2 p
    exact (contMDiffAt_const.congr_of_eventuallyEq hc).contMDiffWithinAt
  form _ _ _ := 0
  contMDiffOn_form k i p := by simpa using contMDiffOn_const
  inner_form k i q p p' := by simp
  turn_form k l i q p hk hl := by
    obtain ⟨c, hc⟩ := hP.eventually_change hk hl p
    simp only [LinearMap.zero_apply, map_zero, add_zero]
    rw [frameDeriv, hc.mfderiv_eq]
    exact (frameDeriv_fun_const (cubeTorus d).frame i _ q).symm
  turn_mul k q := hP.map_mul _
  form_mul k i q p p' := by simp

variable {φ : FlatTorus d → ℍ[ℝ]} {x : EuclideanSpace ℝ (Fin d)}

/-- **Smooth sections** are those which `P` carries to smooth functions. -/
theorem isSmoothAt_iff :
    hP.bundle.IsSmoothAt φ (proj x) ↔ ContDiffAt ℝ ∞ (fun y => P y (φ (proj y))) x := by
  obtain ⟨k, hk⟩ := exists_mem_cube (proj x)
  obtain ⟨c, hc⟩ := hP.eventually_eq hk
  rw [MetricBundle.isSmoothAt_iff (F := hP.bundle.toMetricBundle) (k := k) hk,
    ← (isLocalDiffeomorph_proj ∞ x).contMDiffAt_comp_iff, contMDiffAt_iff_contDiffAt]
  have h1 : hP.bundle.read k φ ∘ proj =ᶠ[𝓝 x] fun y => c (P y (φ (proj y))) :=
    hc.mono fun y hy => by simp [MetricBundle.read, bundle, hy]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h2 := (c.symm.toContinuousLinearEquiv.contDiff.contDiffAt).comp x
      (h.congr_of_eventuallyEq h1.symm)
    exact h2.congr_of_eventuallyEq (.of_forall fun y => (c.symm_apply_apply _).symm)
  · exact (c.toContinuousLinearEquiv.contDiff.contDiffAt.comp x h).congr_of_eventuallyEq h1

/-- **The derivatives of sections** are those of the functions to which `P` carries them. -/
theorem apply_deriv (h : hP.bundle.IsSmoothAt φ (proj x)) (i : Fin d) :
    P x (hP.bundle.deriv i φ (proj x)) =
      fderiv ℝ (fun y => P y (φ (proj y))) x (EuclideanSpace.single i 1) := by
  obtain ⟨k, hk⟩ := exists_mem_cube (proj x)
  obtain ⟨c, hc⟩ := hP.eventually_eq hk
  have h1 : hP.bundle.read k φ ∘ proj =ᶠ[𝓝 x] fun y => c (P y (φ (proj y))) :=
    hc.mono fun y hy => by simp [MetricBundle.read, bundle, hy]
  have h2 := MetricBundle.turn_deriv (F := hP.bundle.toMetricBundle) (k := k) hk h.isDiffAt i
  have h3 : fderiv ℝ (hP.bundle.read k φ ∘ proj) x (EuclideanSpace.single i 1) =
      c (fderiv ℝ (fun y => P y (φ (proj y))) x (EuclideanSpace.single i 1)) := by
    rw [h1.fderiv_eq]
    exact congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℍ[ℝ] => L (EuclideanSpace.single i 1))
      (c.toContinuousLinearEquiv.comp_fderiv (f := fun y => P y (φ (proj y))))
  refine c.injective (Eq.trans ?_ h3)
  rw [← frameDeriv_torusFrame_proj]
  have h4 : c (P x (hP.bundle.deriv i φ (proj x))) =
      hP.bundle.turn k (proj x) (hP.bundle.deriv i φ (proj x)) := by
    simp [bundle, hc.self_of_nhds]
  exact h4.trans (h2.trans (add_zero _))

/-- **A frame over Euclidean space.** -/
theorem isFrameAlong : hP.bundle.IsFrameAlong proj fun x => (P x).symm where
  map_mul x a b := (P x).injective (by simp [hP.map_mul])
  contDiffAt {x k} u hk := by
    obtain ⟨c, hc⟩ := hP.eventually_eq hk
    refine (contDiffAt_const (c := c u)).congr_of_eventuallyEq ?_
    filter_upwards [hc] with y hy
    show P (above k (proj y)) ((P y).symm u) = c u
    rw [hy, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]

/-- **Odd tori.**  The changes under two periods are conjugations with quaternions which
anticommute. -/
theorem isOddTorus {v w : EuclideanSpace ℝ (Fin d)} (hv : proj v = 0) (hw : proj w = 0) {p q : ℍ[ℝ]}
    (hp : ‖p‖ = 1) (hpP : ∀ x u, P x u = p * P (x + v) u * p⁻¹) (hq : ‖q‖ = 1)
    (hqP : ∀ x u, P x u = q * P (x + w) u * q⁻¹) (h : p * q = -(q * p))
    (x : EuclideanSpace ℝ (Fin d)) :
    hP.bundle.IsOddTorus fun z => proj (z.1 • v + z.2 • w + x) := by
  have hl : ContDiff ℝ ∞ fun z : ℝ × ℝ => z.1 • v + z.2 • w + x := by fun_prop
  have h1 {y n : EuclideanSpace ℝ (Fin d)} (hn : proj n = 0) : proj (y + n) = proj y := by
    rw [proj_add, hn, add_zero]
  have h2 {y n : EuclideanSpace ℝ (Fin d)} {r : ℍ[ℝ]} (hr : ∀ u, P y u = r * P (y + n) u * r⁻¹)
      (u : ℍ[ℝ]) : (P (y + n)).symm u = (P y).symm (r * u * r⁻¹) := by
    refine (P y).injective ?_
    rw [hr, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
  have h3 (z : ℝ × ℝ) : (z + (1, 0)).1 • v + (z + (1, 0)).2 • w + x =
      z.1 • v + z.2 • w + x + v := by
    simp only [Prod.fst_add, Prod.snd_add, add_zero, add_smul, one_smul]
    abel
  have h4 (z : ℝ × ℝ) : (z + (0, 1)).1 • v + (z + (0, 1)).2 • w + x =
      z.1 • v + z.2 • w + x + w := by
    simp only [Prod.fst_add, Prod.snd_add, add_zero, add_smul, one_smul]
    abel
  refine (hP.isFrameAlong.comp hl).isOddTorus (p := fun _ => p) (q := fun _ => q)
    ((contMDiff_proj ∞).comp hl.contMDiff) (fun z => ?_) (fun z => ?_) (differentiable_const p)
    (fun z => ⟨hp, fun u => ?_⟩) (differentiable_const q) (fun z => ⟨hq, fun u => ?_⟩) h
  · rw [h3, h1 hv]
  · rw [h4, h1 hw]
  · rw [h3]
    exact h2 (hpP _) u
  · rw [h4]
    exact h2 (hqP _) u

end IsHolonomy

end FurtherProofs.InstantonKnot
