/-
The bundle of quaternion algebras of a spin-c structure.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Connection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ParallelCurvature
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.LineCurvature
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.Stretch

/-!
# The quaternions that act on spinors

The vectors act on the spinors of a spin-c structure by left multiplications, which leaves room for
an action of a bundle of quaternion algebras on the positive spinors from the right.  This bundle
contains the complex numbers, and a connection on the determinant line is a connection of the
algebra with abelian curvature.  So everything that holds for the charges and the energies of the
connections of quaternion algebras holds for those of a spin-c structure.

## Main definitions

* `FurtherProofs.MonopoleKnot.SpincBundle.algebra`: the algebra.
* `FurtherProofs.MonopoleKnot.SpincBundle.lineForm`: its connections with abelian curvature.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.isParallelPairing_algebra`: the action is parallel.
* `FurtherProofs.MonopoleKnot.SpincBundle.curvature_lineForm`: the curvature.
* `FurtherProofs.MonopoleKnot.SpincBundle.algebra_stretch`: other metrics have the same algebra.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The rotation `p ↦ (U 1)⁻¹ U p`. -/
private def unitTurn (U : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
  LinearIsometry.toLinearIsometryEquiv
    ⟨LinearMap.mulLeft ℝ (star (U 1)) ∘ₗ U.toLinearEquiv.toLinearMap, fun p => by simp⟩ rfl

private theorem unitTurn_apply (U : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (p : ℍ[ℝ]) :
    unitTurn U p = star (U 1) * U p := rfl

private theorem star_mul_self {q : ℍ[ℝ]} (hq : ‖q‖ = 1) : star q * q = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hq, one_mul,
    Quaternion.coe_one]

private theorem self_mul_star {q : ℍ[ℝ]} (hq : ‖q‖ = 1) : q * star q = 1 := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hq, one_mul,
    Quaternion.coe_one]

/-- The multiples of `-i`. -/
private def lineMap : ℝ →ₗ[ℝ] ℍ[ℝ] := (LinearMap.lsmul ℝ ℍ[ℝ]).flip (-(Complex.I : ℍ[ℝ]))

private theorem lineMap_apply (c : ℝ) : lineMap c = c • -(Complex.I : ℍ[ℝ]) := rfl

/-- The form `a` as a connection of the algebra. -/
def SpincBundle.lineForm {M : Type*} (a : M → PiLp 2 fun _ : Fin 4 => ℝ) (x : M) :
    PiLp 2 fun _ : Fin 4 => ℍ[ℝ] :=
  WithLp.toLp 2 fun i => -(a x i) • (Complex.I : ℍ[ℝ])

private theorem lineForm_eq {M : Type*} (a : M → PiLp 2 fun _ : Fin 4 => ℝ) :
    SpincBundle.lineForm a = fun x => mapForm 4 lineMap (a x) :=
  funext fun x => PiLp.ext fun i => by simp [SpincBundle.lineForm, lineMap_apply]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}

namespace SpincBundle

variable (S : SpincBundle T) {a : M → PiLp 2 fun _ : Fin 4 => ℝ} {x : M} {k : T.Index}

/-- The Clifford multiplication with a unit vector in a gauge. -/
private theorem exists_turn_minus (hk : x ∈ T.source k) :
    ∃ o : ℍ[ℝ], o * star o = 1 ∧ ∀ q, S.minus.turn k x q = star o * S.plus.turn k x q := by
  have h (v : PiLp 2 fun _ : Fin 4 => ℝ) : ‖toQuaternion v‖ = ‖v‖ :=
    LinearIsometryEquiv.norm_map _ v
  refine ⟨toQuaternion ((MetricBundle.trivial T ℝ).forms.turn k x (EuclideanSpace.single 0 1)),
    self_mul_star ?_, fun q => ?_⟩
  · rw [h, LinearIsometryEquiv.norm_map]
    simp
  · rw [← clifford_apply, ← S.isParallelPairing_clifford.turn hk, clifford_single_zero]

/-- The gauges commute with products from the right. -/
private theorem turn_mul (hk : x ∈ T.source k) (p q : ℍ[ℝ]) :
    S.plus.turn k x (p * q) = S.plus.turn k x p * unitTurn (S.plus.turn k x) q := by
  obtain ⟨v, hv⟩ : ∃ v, toQuaternion v = star p :=
    Quaternion.linearIsometryEquivTuple.symm.surjective _
  obtain ⟨o, ho, h1⟩ := S.exists_turn_minus hk
  have h2 (q : ℍ[ℝ]) : S.plus.turn k x (p * q) = o *
      star (toQuaternion ((MetricBundle.trivial T ℝ).forms.turn k x v)) * S.plus.turn k x q := by
    have h := S.isParallelPairing_clifford.turn hk v q
    rw [clifford_apply, clifford_apply, hv, star_star, h1] at h
    rw [mul_assoc, ← h, ← mul_assoc, ho, one_mul]
  have h3 := h2 1
  rw [mul_one] at h3
  rw [h2, h3, unitTurn_apply, mul_assoc _ (S.plus.turn k x 1), ← mul_assoc (S.plus.turn k x 1),
    self_mul_star (by simp), one_mul]

/-- The potentials are derivations for products from the right. -/
private theorem form_mul (hk : x ∈ T.source k) (i : Fin 4) (p q : ℍ[ℝ]) :
    S.plus.form k i x (p * q) = S.plus.form k i x p * q +
      p * (S.plus.form k i x q - S.plus.form k i x 1 * q) := by
  obtain ⟨v, hv⟩ : ∃ v, toQuaternion v = star p :=
    Quaternion.linearIsometryEquivTuple.symm.surjective _
  have h1 (v : PiLp 2 fun _ : Fin 4 => ℝ) (q : ℍ[ℝ]) :=
    S.isParallelPairing_clifford.form hk i v q
  simp only [clifford_apply] at h1
  have h2 (q : ℍ[ℝ]) := S.isParallelPairing_clifford.form hk i (EuclideanSpace.single 0 1) q
  simp only [clifford_single_zero] at h2
  simp only [h2, clifford_apply] at h1
  have h3 := h1 v
  simp only [hv, star_star] at h3
  have h4 := h3 1
  have h5 := h3 q
  rw [mul_one, mul_one] at h4
  linear_combination (norm := noncomm_ring) h5 - h4 * q

/-- Changes of gauges commute with products from the right. -/
private theorem change_mul {l : T.Index} (hk : x ∈ T.source k) (hl : x ∈ T.source l)
    (p q : ℍ[ℝ]) : S.plus.turn k x ((S.plus.turn l x).symm (p * q)) =
      S.plus.turn k x ((S.plus.turn l x).symm p) *
        unitTurn (S.plus.turn k x) ((unitTurn (S.plus.turn l x)).symm q) := by
  rw [← S.turn_mul hk]
  congr 1
  rw [LinearIsometryEquiv.symm_apply_eq, S.turn_mul hl, LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply]

private theorem contMDiffOn_change (k l : T.Index) (p : ℍ[ℝ]) : ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞
    (fun x => unitTurn (S.plus.turn k x) ((unitTurn (S.plus.turn l x)).symm p))
      (T.source k ∩ T.source l) := by
  have h1 (p : ℍ[ℝ]) := S.plus.contMDiffOn_turn k l p
  let L : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] := ⟨⟨star, star_add⟩, fun c q => Quaternion.star_smul c q⟩
  refine ((contDiff_mul (𝕜 := ℝ) (𝔸 := ℍ[ℝ])).contMDiff.comp_contMDiffOn
    ((L.toContinuousLinearMap.contMDiff.comp_contMDiffOn (h1 1)).prodMk_space (h1 p))).congr
      fun x hx => ?_
  have h2 := S.change_mul hx.1 hx.2 1 p
  rw [one_mul] at h2
  show _ = star (S.plus.turn k x ((S.plus.turn l x).symm 1)) * S.plus.turn k x _
  rw [h2, ← mul_assoc, star_mul_self (by simp), one_mul]

/-- The change of the potentials. -/
private theorem change_form {l : T.Index} (hk : x ∈ T.source k) (hl : x ∈ T.source l) (i : Fin 4)
    (p : ℍ[ℝ]) : unitTurn (S.plus.turn k x) ((unitTurn (S.plus.turn l x)).symm
      (S.plus.form l i x p - S.plus.form l i x 1 * p)) = frameDeriv T.frame i
        (fun y => unitTurn (S.plus.turn k y) ((unitTurn (S.plus.turn l y)).symm p)) x +
      (S.plus.form k i x (unitTurn (S.plus.turn k x) ((unitTurn (S.plus.turn l x)).symm p)) -
        S.plus.form k i x 1 *
          unitTurn (S.plus.turn k x) ((unitTurn (S.plus.turn l x)).symm p)) := by
  have hn : (T.source k ∩ T.source l) ∈ 𝓝 x :=
    ((T.isOpen_source k).inter (T.isOpen_source l)).mem_nhds ⟨hk, hl⟩
  have h1 := ((S.contMDiffOn_change k l p).contMDiffAt hn).mdifferentiableAt (by simp)
  have h2 := ((S.plus.contMDiffOn_turn k l 1).contMDiffAt hn).mdifferentiableAt (by simp)
  have h3 : frameDeriv T.frame i (fun y => S.plus.turn k y ((S.plus.turn l y).symm p)) x =
      frameDeriv T.frame i (fun y => S.plus.turn k y ((S.plus.turn l y).symm 1) *
        unitTurn (S.plus.turn k y) ((unitTurn (S.plus.turn l y)).symm p)) x := by
    have h : (fun y => S.plus.turn k y ((S.plus.turn l y).symm p)) =ᶠ[𝓝 x] fun y =>
        S.plus.turn k y ((S.plus.turn l y).symm 1) *
          unitTurn (S.plus.turn k y) ((unitTurn (S.plus.turn l y)).symm p) := by
      filter_upwards [hn] with y hy
      rw [← S.change_mul hy.1 hy.2, one_mul]
    exact congrArg (fun L : TangentSpace I x →L[ℝ] ℍ[ℝ] => L (T.frame i x)) h.mfderiv_eq
  have h4 := frameDeriv_fun_bilin T.frame i (ContinuousLinearMap.mul ℝ ℍ[ℝ]) h2 h1
  simp only [ContinuousLinearMap.mul_apply'] at h4
  have h5 := S.plus.turn_form k l i x p hk hl
  have h6 := S.plus.turn_form k l i x 1 hk hl
  have h7 := S.change_mul hk hl (S.plus.form l i x 1) p
  have h8 := S.change_mul hk hl 1 (S.plus.form l i x p - S.plus.form l i x 1 * p)
  have h9 := S.change_mul hk hl 1 p
  rw [one_mul] at h8 h9
  rw [h9, S.form_mul hk, h3, h4] at h5
  refine mul_left_cancel₀ (a := S.plus.turn k x ((S.plus.turn l x).symm 1)) (by simp) ?_
  rw [← h8, map_sub, map_sub, h5, h7, h6]
  noncomm_ring

open Classical in
/-- **The bundle of quaternion algebras** that acts on the positive spinors from the right. -/
def algebra : QuaternionBundle T where
  turn k x := if x ∈ T.source k then unitTurn (S.plus.turn k x) else .refl ℝ _
  measurable_turn k p := by
    borelize M ℍ[ℝ]
    have h : Measurable fun x => if x ∈ T.source k then star (S.plus.turn k x 1) * S.plus.turn k x p
        else p := by
      refine Measurable.ite (T.isOpen_source k).measurableSet ?_ measurable_const
      exact (continuous_star.measurable.comp (S.plus.measurable_turn k 1)).mul
        (S.plus.measurable_turn k p)
    convert h using 2
    split_ifs <;> rfl
  contMDiffOn_turn k l p := (S.contMDiffOn_change k l p).congr fun x hx => by
    rw [if_pos hx.1, if_pos hx.2]
  form k i x := if x ∈ T.source k then S.plus.form k i x - LinearMap.mulLeft ℝ (S.plus.form k i x 1)
    else 0
  contMDiffOn_form k i p := by
    refine ((S.plus.contMDiffOn_form k i p).sub ((contDiff_mul (𝕜 := ℝ) (𝔸 := ℍ[ℝ])).contMDiff
      |>.comp_contMDiffOn ((S.plus.contMDiffOn_form k i 1).prodMk_space
        (contMDiffOn_const (c := p))))).congr fun x hx => ?_
    simp only [if_pos hx]
    simp [smul_sub, Finset.sum_mul]
  inner_form k i x p q := by
    split_ifs
    · have h : (S.plus.form k i x 1).re = 0 := by
        have h := S.plus.inner_form k i x 1 1
        simp [Quaternion.inner_def] at h
        linarith
      have h1 := inner_mul_add_inner_mul h p q
      have h2 := S.plus.inner_form k i x p q
      simp only [LinearMap.sub_apply, LinearMap.mulLeft_apply, inner_sub_left, inner_sub_right]
      linarith
    · simp
  turn_form k l i x p hk hl := by
    have h : (fun y => unitTurn (S.plus.turn k y) ((unitTurn (S.plus.turn l y)).symm p)) =ᶠ[𝓝 x]
        fun y => (if y ∈ T.source k then unitTurn (S.plus.turn k y) else .refl ℝ _)
          ((if y ∈ T.source l then unitTurn (S.plus.turn l y) else .refl ℝ _).symm p) := by
      filter_upwards [(T.isOpen_source k).mem_nhds hk, (T.isOpen_source l).mem_nhds hl] with y hk hl
      rw [if_pos hk, if_pos hl]
    rw [if_pos hk, if_pos hl, if_pos hk, if_pos hl]
    refine (S.change_form hk hl i p).trans (congrArg (· + _) ?_)
    exact congrArg (fun L : TangentSpace I x →L[ℝ] ℍ[ℝ] => L (T.frame i x)) h.mfderiv_eq
  turn_mul k x p q := by
    split_ifs with hk
    · rw [unitTurn_apply, S.turn_mul hk, ← mul_assoc, ← unitTurn_apply]
    · rfl
  form_mul k i x p q := by
    split_ifs with hk
    · simp only [LinearMap.sub_apply, LinearMap.mulLeft_apply, S.form_mul hk i p q]
      noncomm_ring
    · simp

private theorem algebra_turn (hk : x ∈ T.source k) (p : ℍ[ℝ]) :
    S.algebra.turn k x p = star (S.plus.turn k x 1) * S.plus.turn k x p :=
  congrArg (fun U : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] => U p) (if_pos hk)

private theorem algebra_form (hk : x ∈ T.source k) (i : Fin 4) (p : ℍ[ℝ]) :
    S.algebra.form k i x p = S.plus.form k i x p - S.plus.form k i x 1 * p :=
  congrArg (fun L : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] => L p) (if_pos hk)

/-- **The action on the positive spinors is parallel.** -/
theorem isParallelPairing_algebra :
    IsParallelPairing S.plus S.algebra.toMetricBundle S.plus (LinearMap.mul ℝ ℍ[ℝ]) where
  turn hk p q := by
    rw [LinearMap.mul_apply', S.turn_mul hk, LinearMap.mul_apply', S.algebra_turn hk,
      unitTurn_apply]
  form hk i p q := by
    simp only [LinearMap.mul_apply', S.form_mul hk i p q, S.algebra_form hk]

private theorem isParallel_lineMap :
    IsParallel (MetricBundle.trivial T ℝ) S.algebra.toMetricBundle lineMap where
  turn {k x} hk c := by
    have h := S.isParallel_plus.turn hk 1
    rw [phase_apply, phase_apply, one_mul] at h
    rw [lineMap_apply, map_smul, map_neg, S.algebra_turn hk, h, ← mul_assoc,
      star_mul_self (by simp), one_mul]
    rfl
  form {k x} hk i c := by
    have h := S.isParallel_plus.form hk i 1
    rw [phase_apply, phase_apply, one_mul] at h
    rw [lineMap_apply, map_smul, map_neg, S.algebra_form hk, h, sub_self, neg_zero, smul_zero]
    exact (map_zero lineMap).symm

theorem isConnection_lineForm (ha : (MetricBundle.trivial T ℝ).forms.IsSmooth a) :
    S.algebra.IsConnection (lineForm a) := by
  refine ⟨?_, fun x i => by simp [lineForm]⟩
  rw [lineForm_eq]
  exact S.isParallel_lineMap.forms.isSmooth ha

omit [CompleteSpace E] in
private theorem quaternionBundle_ext {F F' : QuaternionBundle T} (h : F.turn = F'.turn)
    (h' : F.form = F'.form) : F = F' := by
  rcases F with ⟨⟨_, _, _, _, _, _, _⟩, _, _⟩
  rcases F' with ⟨⟨_, _, _, _, _, _, _⟩, _, _⟩
  subst h h'
  rfl

/-- **The algebra does not depend on the metric.** -/
theorem algebra_stretch (G : T.Stretch) : (S.stretch G).algebra = S.algebra.stretch G := by
  refine quaternionBundle_ext rfl (funext fun k => funext fun i => funext fun x =>
    LinearMap.ext fun p => ?_)
  have h : (S.algebra.stretch G).form k i x p = ∑ j, G.toFun x i j • S.algebra.form k j x p :=
    (LinearMap.sum_apply _ _ _).trans rfl
  rw [h]
  by_cases hk : x ∈ T.source k
  · rw [(S.stretch G).algebra_form hk]
    simp only [S.algebra_form hk]
    refine (congrArg₂ (· - · * p) (S.form_twist_left hk i p) (S.form_twist_left hk i 1)).trans ?_
    simp only [smul_sub, Finset.sum_sub_distrib, sub_mul, Finset.sum_mul, smul_mul_assoc, mul_one]
    abel
  · have h1 (j : Fin 4) : S.algebra.form k j x = 0 := if_neg hk
    have h2 : (S.stretch G).algebra.form k i x = 0 := if_neg hk
    simp [h1, h2]

end SpincBundle

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] {T : MetricFrame I M 4}

namespace SpincBundle

variable (S : SpincBundle T) {a : M → PiLp 2 fun _ : Fin 4 => ℝ}

/-- The curvature of the reference connection. -/
private theorem algebra_curvature_zero (i j : Fin 4) (x : M) :
    S.algebra.curvature 0 i j x = lineMap (S.lineCurvature i j x) := by
  set c := S.algebra.curvature 0 i j x
  have h1 : c.re = 0 :=
    S.algebra.re_curvature (fun _ _ => rfl) (MetricBundle.isSmooth_zero.isDiffAt x) i j
  have h2 : ⁅c, (Complex.I : ℍ[ℝ])⁆ = 0 := by
    have h := S.isParallel_lineMap.curvatureMap i j x (-1)
    rw [curvatureMap_trivial, QuaternionBundle.curvatureMap_apply, lineMap_apply] at h
    simpa using h
  have h3 : c = c.imI • (Complex.I : ℍ[ℝ]) := by
    have h4 := congrArg QuaternionAlgebra.imJ h2
    have h5 := congrArg QuaternionAlgebra.imK h2
    simp [Ring.lie_def] at h4 h5
    ext
    · simp [h1]
    · simp
    · simp
      linarith
    · simp
      linarith
  have h4 : S.lineCurvature i j x = -c.imI := by
    refine lineCurvature_eq (q := S.plus.curvatureMap i j x 1 + c) fun q => ?_
    have h := S.isParallelPairing_algebra.curvatureMap i j x 1 q
    simp only [LinearMap.mul_apply', one_mul, QuaternionBundle.curvatureMap_apply] at h
    have h5 : q * c = c.imI • phase Complex.I q := by
      rw [phase_apply, ← mul_smul_comm, ← h3]
    rw [h, Ring.lie_def, h5, add_mul, neg_smul]
    abel
  rw [h4, lineMap_apply, neg_smul_neg, ← h3]

/-- **The curvature** of the connections of the algebra. -/
theorem curvature_lineForm (ha : (MetricBundle.trivial T ℝ).forms.IsSmooth a) (i j : Fin 4)
    (x : M) : S.algebra.curvature (lineForm a) i j x =
      -(S.curvature a i j x) • (Complex.I : ℍ[ℝ]) := by
  have h1 := S.isParallel_lineMap.extDeriv (i := i) (j := j) (ha.isDiffAt x)
  have h2 : ⁅lineForm a x i, lineForm a x j⁆ = 0 := by
    simp only [lineForm, Ring.lie_def, smul_mul_smul_comm, mul_comm (-a x i), sub_self]
  rw [QuaternionBundle.curvature_eq ((S.isConnection_lineForm ha).1.isDiffAt x), h2, lineForm_eq,
    h1, S.algebra_curvature_zero, curvature, ← map_add, add_zero, lineMap_apply, smul_neg, neg_smul]

end SpincBundle

end

end FurtherProofs.MonopoleKnot
