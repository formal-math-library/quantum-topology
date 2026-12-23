/-
Complex structures over a closed surface which come from changes of a frame.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Fourfold.FieldPath
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.AxisLift

/-!
# Complex structures over a surface

A smooth family of changes of a frame over a closed surface carries a constant complex structure to
a conjugate of it by a smooth unit function on the surface.

## Main results

* `FurtherProofs.PropertyP.exists_rotation_segment`: rotations near a family of matrices.
* `FurtherProofs.PropertyP.exists_unitTurn_eq`
-/

open scoped Quaternion Matrix Manifold ContDiff
open Set Manifold Manifold.ClosedBall InnerProductSpace

noncomputable section

namespace FurtherProofs.PropertyP

section Rotation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A smooth family of matrices of positive determinant is joined by segments to a smooth family of
rotations. -/
theorem exists_rotation_segment {n : ℕ} {A : M → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => A x i j) (hA0 : ∀ x, 0 < (A x).det) :
    ∃ O : M → Matrix (Fin n) (Fin n) ℝ, (∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => O x i j) ∧
      (∀ x, O x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) ∧
      ∀ x, ∀ s ∈ Icc (0 : ℝ) 1, 0 < ((1 - s) • A x + s • O x).det := by
  let w : M → Fin n → EuclideanSpace ℝ (Fin n) := fun x i => WithLp.toLp 2 (A x i)
  have hw : ∀ x, w x ∈ PositiveFrames n := fun x => mem_positiveFrames_iff.2 (hA0 x)
  have hws : ContMDiff I 𝓘(ℝ, Fin n → EuclideanSpace ℝ (Fin n)) ∞ w :=
    contMDiff_pi_space.2 fun i => (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.contMDiff.comp
      (contMDiff_pi_space.2 fun j => hA i j)
  refine ⟨fun x => Matrix.of fun i j => gramSchmidtNormed ℝ (w x) i j, fun i j x => ?_,
    fun x => gramSchmidtNormed_mem (hw x), fun x s hs => ?_⟩
  · exact (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contMDiff.contMDiffAt.comp x
      ((contDiffAt_gramSchmidtNormed (PositiveFrames.linearIndependent_and_span_eq_top (hw x)).1
        i).comp_contMDiffAt (hws x))
  · refine lt_of_lt_of_eq (mem_positiveFrames_iff.1
      (PositiveFrames.lineMap_gramSchmidtNormed_mem (hw x) hs.1 hs.2)) (congrArg Matrix.det ?_)
    ext i j
    rfl

end Rotation

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] {n : ℕ}

/-- **Changes of a frame over a closed surface** carry constant complex structures to conjugates. -/
theorem exists_unitTurn_eq (hS : Surface.IsOfType S n 0 0) {A : S → Matrix (Fin 4) (Fin 4) ℝ}
    (hA : ∀ i j, ContMDiff (𝓡 2) 𝓘(ℝ) ∞ fun x => A x i j) (hA0 : ∀ x, 0 < (A x).det) {d : ℍ[ℝ]}
    (hd : d * d = -1) : ∃ u : S → ℍ[ℝ], ContMDiff (𝓡 2) 𝓘(ℝ, ℍ[ℝ]) ∞ u ∧ (∀ x, ‖u x‖ = 1) ∧
      ∀ x, unitTurn (A x) d = u x * d * star (u x) := by
  obtain ⟨O, hO, hO1, hOA⟩ := exists_rotation_segment hA hA0
  obtain ⟨z, u, v, -, hu, -, hu1, hv1, h⟩ := exists_pairTurn_mul_axisTurn hS hO hO1
    (a := fun _ => d) contMDiff_const fun _ => hd
  have h0 : ∀ x, unitTurn (O x) d = u x * d * star (u x) := fun x => by
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective (z x)
    set c : ℍ[ℝ] := (circleUnit hd (Circle.exp (θ / 2)) : ℍ[ℝ]) with hc
    have hc1 : ‖c‖ = 1 := CStarRing.norm_coe_unitary _
    have hcd : c * d = d * c := by simp [hc, coe_circleUnit, add_mul, mul_add]
    rw [unitTurn_eq (hO1 x) hd, ← h x, ← hθ, axisTurn_exp hd, ← pairTurn_mul,
      quaternionTurn_pairTurn (by rw [norm_mul, hu1, hc1, one_mul])
        (by rw [norm_mul, hv1, hc1, one_mul]), star_mul, mul_assoc (u x), hcd, ← mul_assoc (u x),
      mul_assoc, ← mul_assoc c, self_mul_star_of_norm_eq_one hc1, one_mul]
  -- the path from the rotations to the matrices
  have hχ : ContMDiff (𝓘(ℝ).prod (𝓡 2)) 𝓘(ℝ) ∞ fun p : ℝ × S => Real.smoothTransition p.1 :=
    Real.smoothTransition.contDiff.comp_contMDiff contMDiff_fst
  let M (p : ℝ × S) : Matrix (Fin 4) (Fin 4) ℝ :=
    Real.smoothTransition p.1 • A p.2 + (1 - Real.smoothTransition p.1) • O p.2
  have hM : ∀ i j, ContMDiff (𝓘(ℝ).prod (𝓡 2)) 𝓘(ℝ) ∞ fun p => M p i j := fun i j =>
    (hχ.mul ((hA i j).comp contMDiff_snd)).add
      ((contMDiff_const.sub hχ).mul ((hO i j).comp contMDiff_snd))
  have hM0 : ∀ p, (M p).det ≠ 0 := fun p => by
    have h1 := hOA p.2 (1 - Real.smoothTransition p.1)
      ⟨sub_nonneg.2 (Real.smoothTransition.le_one _), sub_le_self _ (Real.smoothTransition.nonneg _)⟩
    rw [sub_sub_cancel] at h1
    exact h1.ne'
  obtain ⟨w, hw, hw1, -, hwq, -⟩ := exists_conj_path (contMDiff_unitTurn hM hM0 contMDiff_const
    fun _ => hd) fun p => unitTurn_mul_self (hM0 p) hd
  have hw' : ContMDiff (𝓡 2) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => w (1, x) :=
    hw.comp (contMDiff_const.prodMk contMDiff_id)
  refine ⟨fun x => star (w (1, x)) * u x, contDiff_mul.comp_contMDiff
    ((conjugation.contDiff.comp_contMDiff hw').prodMk_space hu), fun x => ?_, fun x => ?_⟩
  · rw [norm_mul, Quaternion.norm_star, hw1, hu1, one_mul]
  · have h1 := hwq 1 x
    simp only [M, Real.smoothTransition.one, Real.smoothTransition.zero, sub_self, zero_smul,
      one_smul, add_zero, zero_add, sub_zero, h0] at h1
    rw [h1]
    simp only [star_mul, star_star, mul_assoc]

end FurtherProofs.PropertyP
