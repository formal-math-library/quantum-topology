/-
Isomorphisms of spin-c structures for two metrics, normalised where the metrics agree.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Structures
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Metrics
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Ratio

/-!
# Normalised isomorphisms

Two spin-c structures are isomorphic along a diffeomorphism after a change of the metric.  The
metric and the frames can be left alone wherever the diffeomorphism is an isometry.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.AgreesAlong.exists_normal`: such isomorphisms.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- A positive definite matrix is one if its product with a rotation is. -/
private theorem eq_one_of_mul_eq_one {A G : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : A ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) (hG : G.PosDef) (h : A * G = 1) :
    G = 1 ∧ A = 1 := by
  have h1 : Gᵀ = G := by simpa using hG.isHermitian.eq
  have h2 : G = Aᵀ := by
    rw [← one_mul G, ← transpose_mul_of_mem hA, Matrix.mul_assoc, h, mul_one]
  have h3 : A = G := by rw [← A.transpose_transpose, ← h2, h1]
  rw [h3] at h ⊢
  have h4 : (G + 1) * (G - 1) = 0 := by
    rw [add_mul, one_mul, mul_sub, h, mul_one]
    abel
  have h5 := sub_eq_zero.1 ((hG.add Matrix.PosDef.one).isUnit.mul_right_eq_zero.1 h4)
  exact ⟨h5, h5⟩

/-- A unit quaternion that commutes with all others is one, up to the sign. -/
private theorem eq_one_or_eq_neg_one {l : ℍ[ℝ]} (h0 : ‖l‖ = 1) (h : ∀ q : ℍ[ℝ], l * q = q * l) :
    l = 1 ∨ l = -1 := by
  obtain ⟨q, e0, e1, e2, e3⟩ : ∃ q : ℍ[ℝ], q.re = 0 ∧ q.imI = 1 ∧ q.imJ = 1 ∧ q.imK = 0 :=
    ⟨⟨_, _, _, _⟩, rfl, rfl, rfl, rfl⟩
  obtain ⟨r, f0, f1, f2, f3⟩ : ∃ q : ℍ[ℝ], q.re = 0 ∧ q.imI = 0 ∧ q.imJ = 1 ∧ q.imK = 0 :=
    ⟨⟨_, _, _, _⟩, rfl, rfl, rfl, rfl⟩
  have h1 := Quaternion.ext_iff.1 (h q)
  have h2 := Quaternion.ext_iff.1 (h r)
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, e0, e1,
    e2, e3, f0, f1, f2, f3] at h1 h2
  have h3 : l = (l.re : ℍ[ℝ]) := by
    ext <;> simp <;> linarith
  rw [h3, Quaternion.norm_coe] at h0
  rw [h3]
  rcases eq_or_eq_neg_of_abs_eq h0 with h4 | h4 <;> simp [h4]

/-- Where the frames are not turned, the spinors are turned by a sign. -/
private theorem SpinTurn.left_eq {M : Type*} [TopologicalSpace M] (A : SpinTurn M) {x : M}
    (h : A.matrix x = 1) : A.right x = A.left x ∧
      ((A.left x : ℍ[ℝ]) = 1 ∨ (A.left x : ℍ[ℝ]) = -1) := by
  have h1 (q : ℍ[ℝ]) : q = A.left x * q * star (A.right x : ℍ[ℝ]) := by
    have h2 := A.toQuaternion_mulVec x (WithLp.toLp 2 ![q.re, q.imI, q.imJ, q.imK])
    rw [h, Matrix.one_mulVec] at h2
    exact h2
  have h2 : A.right x = A.left x := by
    have h3 := h1 1
    rw [mul_one] at h3
    refine Subtype.ext ?_
    rw [← one_mul (A.right x : ℍ[ℝ]), h3, mul_assoc, Unitary.star_mul_self_of_mem (A.right x).2,
      mul_one]
  refine ⟨h2, eq_one_or_eq_neg_one (by simp) fun q => ?_⟩
  conv_rhs => rw [h1 q, h2, mul_assoc, Unitary.star_mul_self_of_mem (A.left x).2, mul_one]

/-- The rotations of the spinors with the other sign where they are minus one. -/
private theorem SpinTurn.exists_sign {M : Type*} [TopologicalSpace M] (A : SpinTurn M) :
    ∃ (B : SpinTurn M) (s : M → ℝ), B.matrix = A.matrix ∧ (∀ x, s x = 1 ∨ s x = -1) ∧
      (∀ x, (B.left x : ℍ[ℝ]) = s x • (A.left x : ℍ[ℝ])) ∧
        ∀ x, A.matrix x = 1 → B.left x = 1 ∧ B.right x = 1 := by
  classical
  borelize M ℍ[ℝ]
  have h0 : MeasurableSet {x | (A.left x : ℍ[ℝ]) = 1} :=
    A.measurable_left (measurableSet_singleton _)
  let s (x : M) : ℝ := if (A.left x : ℍ[ℝ]) = 1 then 1 else -1
  have hs (x : M) : s x = 1 ∨ s x = -1 := ite_eq_or_eq _ _ _
  have hm : Measurable s := .ite h0 measurable_const measurable_const
  have hu (x : M) (a : unitary ℍ[ℝ]) : s x • (a : ℍ[ℝ]) ∈ unitary ℍ[ℝ] := by
    rcases hs x with h | h
    · rw [h, one_smul]
      exact a.2
    · rw [h, neg_one_smul]
      exact (-a).2
  have h1 (x : M) (hx : A.matrix x = 1) : s x • (A.left x : ℍ[ℝ]) = 1 := by
    rcases (A.left_eq hx).2 with h2 | h2
    · rw [h2, show s x = 1 from if_pos h2, one_smul]
    · have h3 : (A.left x : ℍ[ℝ]) ≠ 1 := fun h3 => by
        have h4 := congrArg QuaternionAlgebra.re (h3.symm.trans h2)
        norm_num at h4
      rw [show s x = -1 from if_neg h3, h2, neg_smul_neg, one_smul]
  exact ⟨⟨A.matrix, A.mem, A.measurable_matrix, fun x => ⟨_, hu x (A.left x)⟩,
    hm.smul A.measurable_left, fun x => ⟨_, hu x (A.right x)⟩, hm.smul A.measurable_right,
    fun x v => by
      rw [A.toQuaternion_mulVec]
      rcases hs x with h | h <;> simp [h]⟩, s, rfl, hs, fun x => rfl, fun x hx =>
    ⟨Subtype.ext (h1 x hx), Subtype.ext ((congrArg (fun a : unitary ℍ[ℝ] => s x • (a : ℍ[ℝ]))
      (A.left_eq hx).1).trans (h1 x hx))⟩⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace H' M'] [IsManifold I' ∞ M'] {T' : MetricFrame I' M' 4} {S' : SpincBundle T'}
  {S : SpincBundle T} {j : OpenPartialHomeomorph M' M}

/-- **Normalised isomorphisms**: where the diffeomorphism is an isometry, nothing is stretched or
turned. -/
theorem SpincBundle.AgreesAlong.exists_normal (h : S'.AgreesAlong S j) (hs : j.source = univ) :
    ∃ (G : T.Stretch) (A : SpinTurn M) (c : M' → Circle), (∀ x, (G.toFun x).PosDef) ∧
      S'.IsIso ((S.stretch G).regauge A) j (fun x => c x) ∧
      ∀ x, (∀ i, mfderiv I' I j x (T'.frame i x) = T.frame i (j x)) →
        G.toFun (j x) = 1 ∧ A.matrix (j x) = 1 ∧ A.left (j x) = 1 ∧ A.right (j x) = 1 := by
  obtain ⟨G, A, g, hG, hi⟩ := h
  obtain ⟨B, s, hB, hs1, hBl, hB1⟩ := A.exists_sign
  have hx (x : M') : x ∈ j.source := hs ▸ mem_univ x
  have hn (x : M') : ‖(s (j x) : ℂ) * g x‖ = 1 := by
    rw [norm_mul, hi.norm_eq_one x (hx x)]
    rcases hs1 (j x) with h | h <;> simp [h]
  refine ⟨G, B, fun x => ⟨s (j x) * g x, mem_sphere_zero_iff_norm.2 (hn x)⟩, hG, ?_, fun x h1 => ?_⟩
  · refine ⟨⟨hi.contMDiffOn, hi.contMDiffOn_symm, fun i x hx => ?_⟩, fun x _ => hn x,
      fun φ x _ => ?_⟩
    · refine (hi.mfderiv_frame i x hx).trans ?_
      exact congrArg (fun R : Matrix (Fin 4) (Fin 4) ℝ => ∑ l, R i l • (T.stretch G).frame l (j x))
        (congrFun hB (j x)).symm
    · have h1 (y : M') : phase (s (j y) * g y) (φ (j y)) = phase (g y) (s (j y) • φ (j y)) := by
        rw [mul_comm, phase_mul, phase_eq (s (j y) : ℂ)]
        simp
      have h2 (y : M) : star (B.left y : ℍ[ℝ]) * φ y = star (A.left y : ℍ[ℝ]) * (s y • φ y) := by
        rw [hBl, Quaternion.star_smul, smul_mul_assoc, mul_smul_comm]
      have h3 := hi.isSmoothAt_iff (fun y => s y • φ y) x (hx x)
      simp only [← h1] at h3
      exact h3.trans (iff_of_eq (congrArg (S.plus.IsSmoothAt · (j x))
        (funext fun y => (h2 y).symm)))
  · have h2 : A.matrix (j x) * G.toFun (j x) = 1 :=
      MetricFrame.eq_one_of_sum_smul_frame (T := T) (x := j x) fun i =>
        (sum_mul_smul _ _ _ i).trans ((hi.mfderiv_frame i x (hx x)).symm.trans (h1 i))
    obtain ⟨h3, h4⟩ := eq_one_of_mul_eq_one (A.mem _) (hG _) h2
    exact ⟨h3, hB ▸ h4, hB1 _ h4⟩

end FurtherProofs.MonopoleKnot
