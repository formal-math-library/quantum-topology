/-
The curvature in every gauge, and the curvature of sums.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CovariantForm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Curvature
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Calculus
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Imaginary

/-!
# The curvature and the exterior derivative

The curvature of a connection is that of the reference connection, plus the exterior derivative of
the difference and its square.  It can be computed in every gauge.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.covExtDeriv_covForm`: the curvature is the
  commutator of covariant derivatives.
* `FurtherProofs.InstantonKnot.QuaternionBundle.re_curvature`: the curvature is imaginary.
* `FurtherProofs.InstantonKnot.QuaternionBundle.curvature_eq`: the curvature in terms of the
  reference connection.
* `FurtherProofs.InstantonKnot.QuaternionBundle.sum_turn_curvature`: the curvature in a gauge.
* `FurtherProofs.InstantonKnot.QuaternionBundle.curvature_add`: the curvature of a sum.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {x : M} {k : T.Index}
  {F : QuaternionBundle T} {A a : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {f : M → ℍ[ℝ]}
  [BoundarylessManifold I M]

private theorem sum_smul_lie (c : Fin n → Fin n → ℝ) (u : Fin n → Fin n → ℍ[ℝ]) (v : ℍ[ℝ]) :
    ∑ i, ∑ j, c i j • ⁅u i j, v⁆ = ⁅∑ i, ∑ j, c i j • u i j, v⁆ := by
  simp only [Ring.lie_def, smul_sub, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm]

/-- **The curvature as the commutator of covariant derivatives.** -/
theorem covExtDeriv_covForm (hA : F.forms.IsDiffAt A x) (hf : F.IsSmoothAt f x) (i j : Fin n) :
    F.covExtDeriv A (F.covForm A f) i j x = ⁅F.curvature A i j x, f x⁆ := by
  set k := T.index x
  apply (F.turn k x).injective
  have h1 := sum_turn_covExtDeriv_covForm (k := k) (x := ⟨x, T.mem_source_index x⟩) hA hf
  rw [← T.sum_turn_sum_turn k x (fun i j => F.turn k x (F.covExtDeriv A (F.covForm A f) i j x)) i j]
  simp only [h1]
  rw [sum_smul_lie, turn_lie, curvature, LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- An imaginary quaternion which commutes with all others. -/
theorem eq_zero_of_forall_lie {q : ℍ[ℝ]} (hq : q.re = 0) (h : ∀ v : ℍ[ℝ], ⁅q, v⁆ = 0) :
    q = 0 := by
  obtain ⟨i, i0, i1, i2, i3⟩ : ∃ i : ℍ[ℝ], i.re = 0 ∧ i.imI = 1 ∧ i.imJ = 0 ∧ i.imK = 0 :=
    ⟨⟨0, 1, 0, 0⟩, rfl, rfl, rfl, rfl⟩
  obtain ⟨j, j0, j1, j2, j3⟩ : ∃ i : ℍ[ℝ], i.re = 0 ∧ i.imI = 0 ∧ i.imJ = 1 ∧ i.imK = 0 :=
    ⟨⟨0, 0, 1, 0⟩, rfl, rfl, rfl, rfl⟩
  have h1 := congrArg QuaternionAlgebra.imJ (h i)
  have h2 := congrArg QuaternionAlgebra.imK (h i)
  have h3 := congrArg QuaternionAlgebra.imK (h j)
  simp [Ring.lie_def, i0, i1, i2, i3] at h1 h2
  simp [Ring.lie_def, j0, j1, j2, j3] at h3
  ext
  · exact hq
  · show q.imI = 0
    linarith
  · show q.imJ = 0
    linarith
  · show q.imK = 0
    linarith

omit [BoundarylessManifold I M] in
/-- The curvature of an imaginary form is imaginary. -/
private theorem re_localCurvature (hA : ∀ x i, (A x i).re = 0) (hd : F.forms.IsDiffAt A x)
    (hk : x ∈ T.source k) (i j : Fin n) : (PropertyP.curvature (T.isLocalFrameOn_gaugeFrame k)
      (F.localForm k A) i j ⟨x, hk⟩).re = 0 := by
  have h1 (i j : Fin n) :
      (frameDeriv (T.gaugeFrame k) i (F.localForm k A j) ⟨x, hk⟩).re = 0 := by
    have h := frameDeriv_clm_apply (T.gaugeFrame k) i PropertyP.realPart
      (mdifferentiableAt_localForm (x := ⟨x, hk⟩) hd j)
    simp only [PropertyP.realPart_apply, re_localForm hA, frameDeriv_fun_const] at h
    exact h.symm
  have h2 : (∑ m, structureFunction (T.isLocalFrameOn_gaugeFrame k) i j m ⟨x, hk⟩ •
      F.localForm k A m ⟨x, hk⟩).re = 0 := by
    rw [← PropertyP.realPart_apply, map_sum]
    exact Finset.sum_eq_zero fun m _ => by
      rw [map_smul, PropertyP.realPart_apply, re_localForm hA, smul_zero]
  have h3 (p q : ℍ[ℝ]) : (⁅p, q⁆ : ℍ[ℝ]).re = 0 := by
    rw [Ring.lie_def, Quaternion.re_sub, Quaternion.re_mul, Quaternion.re_mul]
    ring
  rw [PropertyP.curvature, PropertyP.extDeriv, Quaternion.re_add, Quaternion.re_sub,
    Quaternion.re_sub, h1, h1, h2, h3]
  simp

private theorem re_sum_smul {u : Fin n → Fin n → ℍ[ℝ]} (hu : ∀ i j, (u i j).re = 0)
    (c : Fin n → Fin n → ℝ) : (∑ i, ∑ j, c i j • u i j).re = 0 := by
  rw [← PropertyP.realPart_apply, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_sum]
  exact Finset.sum_eq_zero fun j _ => by rw [map_smul, PropertyP.realPart_apply, hu, smul_zero]

omit [BoundarylessManifold I M] in
/-- The curvature of a connection is imaginary. -/
theorem re_curvature (hA : ∀ x i, (A x i).re = 0) (hd : F.forms.IsDiffAt A x) (i j : Fin n) :
    (F.curvature A i j x).re = 0 := by
  have hs (k : T.Index) (p : ℍ[ℝ]) : ((F.turn k x).symm p).re = p.re := by
    rw [← F.re_turn k x, LinearIsometryEquiv.apply_symm_apply]
  rw [curvature, hs]
  exact re_sum_smul (fun a b => re_localCurvature hA hd _ a b) _

/-- The curvature of the reference connection in a gauge. -/
private theorem sum_turn_curvature_zero (x : T.piece k) (i j : Fin n) :
    ∑ p, ∑ q, (T.turn k x i p * T.turn k x j q) • F.turn k x (F.curvature 0 p q x) =
      PropertyP.curvature (T.isLocalFrameOn_gaugeFrame k) (F.localForm k 0) i j x := by
  have h0 : F.forms.IsDiffAt 0 (x : M) := MetricBundle.isSmooth_zero.isDiffAt _
  have hre : ∀ (x : M) (i : Fin n), ((0 : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) x i).re = 0 :=
    fun _ _ => rfl
  refine sub_eq_zero.1 (eq_zero_of_forall_lie ?_ fun v => ?_)
  · rw [Quaternion.re_sub, re_localCurvature hre h0 x.2, sub_zero]
    exact re_sum_smul (fun p q => by rw [re_turn, re_curvature hre h0]) _
  · have hf : F.IsSmoothAt (fun y => (F.turn k y).symm v) (x : M) :=
      (MetricBundle.isSmoothAt_iff x.2).2 (contMDiffAt_const (c := v) |>.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y => (F.turn k y).apply_symm_apply v))
    have h1 := sum_turn_covExtDeriv_covForm h0 hf i j
    simp only [covExtDeriv_covForm h0 hf, turn_lie, LinearIsometryEquiv.apply_symm_apply,
      sum_smul_lie, MetricBundle.read] at h1
    rw [Ring.lie_def, Ring.lie_def] at h1
    rw [Ring.lie_def, sub_mul, mul_sub, sub_sub_sub_comm, h1, sub_self]

/-- The curvature in a gauge in terms of that of the reference connection. -/
private theorem localCurvature_eq {x : T.piece k} (hA : F.forms.IsDiffAt A x) (i j : Fin n) :
    PropertyP.curvature (T.isLocalFrameOn_gaugeFrame k) (F.localForm k A) i j x =
      ∑ p, ∑ q, (T.turn k x i p * T.turn k x j q) • F.turn k x
        (F.curvature 0 p q x + F.extDeriv A p q x + ⁅A x p, A x q⁆) := by
  have h0 : F.forms.IsDiffAt 0 (x : M) := MetricBundle.isSmooth_zero.isDiffAt _
  have h1 : F.localForm k A =
      F.localForm k 0 + fun i (y : T.piece k) => F.forms.read k A y i := by
    funext i y
    have h : F.forms.read k A y i = ∑ q, T.turn k y i q • F.turn k y (A y q) := rfl
    rw [Pi.add_apply, Pi.add_apply, h]
    simp [localForm, smul_add, Finset.sum_add_distrib]
  have h2 (i : Fin n) : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y : T.piece k => F.forms.read k A y i)
      x := ((PiLp.proj 2 (fun _ : Fin n => ℍ[ℝ]) i : _ →L[ℝ] ℍ[ℝ]).differentiableAt
        |>.comp_mdifferentiableAt ((MetricBundle.isDiffAt_iff x.2).1 hA)).comp x
          ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
  rw [h1, PropertyP.curvature_add _ (mdifferentiableAt_localForm h0) h2, ← sum_turn_curvature_zero,
    ← sum_turn_covExtDeriv hA]
  have h3 : ∑ p, ∑ q, (T.turn k x i p * T.turn k x j q) • F.turn k x ⁅A x p, A x q⁆ =
      ⁅F.forms.read k A x i, F.forms.read k A x j⁆ := sum_turn_lie F k x _ _ i j
  rw [← h3]
  simp only [covExtDeriv_zero, map_add, smul_add, Finset.sum_add_distrib]

/-- **The curvature** in terms of the difference from the reference connection. -/
theorem curvature_eq (hA : F.forms.IsDiffAt A x) (i j : Fin n) :
    F.curvature A i j x = F.curvature 0 i j x + F.extDeriv A i j x + ⁅A x i, A x j⁆ := by
  rw [curvature, LinearIsometryEquiv.symm_apply_eq]
  simp only [localCurvature_eq (k := T.index x) (x := ⟨x, T.mem_source_index x⟩) hA]
  exact T.sum_turn_sum_turn (T.index x) x (fun i j => F.turn (T.index x) x
    (F.curvature 0 i j x + F.extDeriv A i j x + ⁅A x i, A x j⁆)) i j

/-- **The curvature in a gauge.** -/
theorem sum_turn_curvature {x : T.piece k} (hA : F.forms.IsDiffAt A x) (i j : Fin n) :
    ∑ p, ∑ q, (T.turn k x i p * T.turn k x j q) • F.turn k x (F.curvature A p q x) =
      PropertyP.curvature (T.isLocalFrameOn_gaugeFrame k) (F.localForm k A) i j x := by
  rw [localCurvature_eq hA]
  simp only [curvature_eq hA]

/-- **The curvature of the sum of a connection and a one-form.** -/
theorem curvature_add (hA : F.forms.IsDiffAt A x) (ha : F.forms.IsDiffAt a x) (i j : Fin n) :
    F.curvature (fun y => A y + a y) i j x =
      F.curvature A i j x + F.covExtDeriv A a i j x + ⁅a x i, a x j⁆ := by
  rw [curvature_eq (hA.add ha), curvature_eq hA, covExtDeriv, MetricBundle.extDeriv,
    MetricBundle.deriv_add hA ha, MetricBundle.deriv_add hA ha]
  simp only [PiLp.add_apply, Ring.lie_def, MetricBundle.extDeriv]
  noncomm_ring

end FurtherProofs.InstantonKnot.QuaternionBundle
