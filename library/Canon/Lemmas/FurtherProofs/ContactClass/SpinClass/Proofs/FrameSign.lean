/-
The sign of a frame in positively oriented tubes.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.FrameMap
import Canon.Lemmas.Manifold.Orientation.GlobalFrame
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.AdaptedForms
import Canon.Lemmas.FurtherProofs.ContactClass.SpinClass.BookTurns

/-!
# The sign of a frame

A frame of a connected three-manifold has one sign in all positively oriented tubes.

## Main results

* `FurtherProofs.ContactClass.exists_tubeSign`: the sign.
-/

open Set Function Module FloerAnalysis.SpinClass GaugeAnalysis.ContactExistence
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

/-- The determinant in the frame. -/
theorem det_toBasisAt (x : M) (u v w : TangentSpace (𝓡 3) x) :
    (he.toBasisAt (mem_univ x)).det ![u, v, w] =
      triple (frameMap he x u) (frameMap he x v) (frameMap he x w) := by
  rw [Basis.det_apply, Matrix.det_fin_three]
  simp [Basis.toMatrix_apply, frameMap, triple, IsLocalFrameOn.coeff]
  ring

variable {o : Manifold.Orientation (𝓡 3) M} {n : ℕ} {L : Knot.Link (𝓡 3) M n} {T : Knot.Tube L}

/-- **The sign of a frame** in positively oriented tubes. -/
theorem exists_tubeSign [ConnectedSpace M] (hT : T.PreservesOrientation o) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ i t, 0 < σ * triple (tubeFrame (frameMap he) T i t (1, 0))
      (tubeFrame (frameMap he) T i t (0, 1)) (tubeFrame (frameMap he) T i t (0, Complex.I)) := by
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  obtain ⟨x₀⟩ := ‹ConnectedSpace M›.toNonempty
  let b : ∀ x : M, Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) x) :=
    fun x => (he.toBasisAt (mem_univ x)).reindex (finCongr hn.symm)
  have key : ∀ i t, ∃ c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ
      (TangentSpace (𝓡 3) (T i (t, 0))), c.orientation = o.toFun (T i (t, 0)) ∧
      (b (T i (t, 0))).det c = triple (tubeFrame (frameMap he) T i t (1, 0))
        (tubeFrame (frameMap he) T i t (0, 1)) (tubeFrame (frameMap he) T i t (0, Complex.I)) := by
    intro i t
    obtain ⟨c, hc, hcf⟩ := _root_.ContactClass.exists_tube_frame hT i (t, 0) one_ne_zero
    refine ⟨c, hc, ?_⟩
    rw [Basis.det_reindex]
    refine (congrArg (he.toBasisAt (mem_univ (T i (t, 0)))).det hcf).trans
      ((det_toBasisAt he _ _ _ _).trans ?_)
    have h1 : ∀ v : ℝ × ℂ, frameMap he _ (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, 0) v) =
        tubeFrame (frameMap he) T i t v := fun v => by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      rfl
    rw [mul_one, ← h1, ← h1, ← h1]
  by_cases h₀ : (b x₀).orientation = o.toFun x₀
  · refine ⟨1, Or.inl rfl, fun i t => ?_⟩
    obtain ⟨c, hc, hcd⟩ := key i t
    rw [one_mul, ← hcd, ← Basis.orientation_eq_iff_det_pos, hc]
    exact Manifold.orientation_toBasisAt_eq_of_exists he hn o h₀ _
  · refine ⟨-1, Or.inr rfl, fun i t => ?_⟩
    obtain ⟨c, hc, hcd⟩ := key i t
    have h1 : ¬ 0 < (b (T i (t, 0))).det c := fun h => h₀ <|
      Manifold.orientation_toBasisAt_eq_of_exists he hn o
        (((b _).orientation_eq_iff_det_pos c).2 h |>.trans hc) _
    have h2 := (b (T i (t, 0))).isUnit_det c
    rw [← hcd, neg_one_mul, neg_pos]
    exact (not_lt.1 h1).lt_of_ne h2.ne_zero

end FurtherProofs.ContactClass
