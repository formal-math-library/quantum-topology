/-
Signs of frames under orientation-preserving maps.
-/
import Canon.Lemmas.Manifold.Integral.Properties
import Canon.Lemmas.Manifold3.SolidTorusOrientation

/-!
# Signs of frames under maps which preserve orientation

* `Manifold.frameSign_mfderiv_of_preservesAt`: the differential of a map which preserves
  orientation keeps the sign of a frame.
* `Manifold3.frameSign_stdOrientationRealComplex`: the sign of three vectors of `ℝ × ℂ` with
  negative determinant.
-/

open scoped Manifold ContDiff
open Module Set

noncomputable section

namespace Manifold

/-- The sign of a reindexed family for the reindexed orientation. -/
theorem frameSign_reindex {V ι ι' : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι]
    [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (e : ι ≃ ι')
    (o : _root_.Orientation ℝ V ι) (v : ι → V) :
    frameSign (_root_.Orientation.reindex ℝ V e o) (v ∘ e.symm) = frameSign o v := by
  unfold frameSign
  congr 1
  refine propext ⟨?_, ?_⟩
  · rintro ⟨b, hb, ho⟩
    refine ⟨b.reindex e.symm, ?_, ?_⟩
    · rw [Basis.coe_reindex, hb]
      funext i
      simp
    · rw [Basis.orientation_reindex, ho, ← _root_.Orientation.reindex_symm,
        Equiv.symm_apply_apply]
  · rintro ⟨b, hb, ho⟩
    exact ⟨b.reindex e, by rw [Basis.coe_reindex, hb], by rw [Basis.orientation_reindex, ho]⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- A map which preserves orientation at a point keeps the sign of a frame there. -/
theorem frameSign_mfderiv_of_preservesAt {o : Orientation I M} {o' : Orientation I' M'}
    {f : M → M'} {x : M} (h : o.PreservesAt o' f x) (hn : finrank ℝ E' = finrank ℝ E)
    (v : Fin (finrank ℝ E) → TangentSpace I x) :
    frameSign (o'.toFun (f x)) (fun i => mfderiv I I' f x (v (Fin.cast hn i))) =
      frameSign (o.toFun x) v := by
  obtain ⟨A, hA, hAo⟩ := h
  have h1 := frameSign_reindex (finCongr A.finrank_eq)
    (_root_.Orientation.map (Fin (finrank ℝ E)) A (o.toFun x)) (⇑A ∘ v)
  rw [hAo] at h1
  refine Eq.trans ?_ (h1.trans (frameSign_map A (o.toFun x) v))
  congr 1
  funext i
  exact (hA _).symm

end Manifold

namespace Manifold3

/-- Three vectors of `ℝ × ℂ` of negative determinant are negative for the standard orientation. -/
theorem frameSign_stdOrientationRealComplex (h : finrank ℝ (ℝ × ℂ) = 3)
    {v : Fin 3 → ℝ × ℂ} (hv : realComplexBasis.det v < 0) :
    Manifold.frameSign stdOrientationRealComplex (fun i => v (Fin.cast h i)) = -1 := by
  set b := realComplexBasis.reindex (finCongr h.symm)
  set w : Fin (finrank ℝ (ℝ × ℂ)) → ℝ × ℂ := fun i => v (Fin.cast h i)
  set L : (ℝ × ℂ) →ₗ[ℝ] ℝ × ℂ := b.constr ℝ w
  have hw : w = ⇑L ∘ ⇑b := funext fun i => (b.constr_basis ℝ w i).symm
  have hdet : LinearMap.det L = realComplexBasis.det v := by
    have h1 := Basis.det_comp b L b
    rw [Basis.det_self, mul_one, ← hw] at h1
    rw [← h1, Basis.det_reindex]
    rfl
  have hb : Manifold.frameSign stdOrientationRealComplex b = 1 := by
    refine Manifold.frameSign_basis_of_eq ?_
    rw [stdOrientationRealComplex_eq]
  rw [hw, Manifold.frameSign_comp_basis _ b L (hdet ▸ hv.ne), hdet, hb, sign_neg hv]
  simp

end Manifold3
