import Canon.Lemmas.HigherFusion.Ribbon.Bundles.FrameMatrix
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.TangentLifts
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.UnframedOperators
import Canon.Lemmas.HigherFusion.Ribbon.Framings.Basic

/-!
# Transition matrices of frames

Two continuous injections of the tangent spaces of manifolds with walls to `ℝ³` differ by a
continuous family of matrices, of positive determinant where the tangent spaces are not solid.

## Main results

* `HigherFusion.WalledFamily.IsManifold.exists_transitionMatrix`
-/

open Set TopologicalSpace
open scoped Matrix

noncomputable section

namespace HigherFusion

variable {Q : ParameterSpace}

/-- The columns of a map of a plane are those of a positive basis. -/
theorem det_frameColumns_nonneg {p : Prop} (hp : p) (a : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) :
    0 ≤ (frameColumns p a).det := by
  rw [frameColumns, Matrix.det_transpose]
  change 0 ≤ Matrix.det ![_, _, _]
  rw [if_pos hp, ← triple_product_eq_det, triple_product_permutation, triple_product_permutation]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

/-- Matrices that take cross products on a plane to cross products have positive determinant. -/
theorem FramedFamily.IsManifold.det_pos_of_isFrameMatrix {W : FramedFamily Q} {B : Set Q.Point}
    (hW : W.IsManifold B) {w : Q.Points W.dim} (hw : w ∈ W.space)
    {ν : (Fin W.dim → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)} (hν : InjOn ν (W.tangent w))
    {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : W.IsFrameMatrix w ν M)
    (hT : (W.frame w *ᵥ ·) '' W.tangent w ≠ univ) : 0 < M.det := by
  obtain ⟨p, K, -, h⟩ := hW.exists_columns hw
  obtain ⟨hK, ha, h⟩ := h.self_of_nhdsWithin hw
  obtain ⟨hb, h⟩ := h ν hν
  by_cases hp : p
  · have h' := congrArg Matrix.det ((h M).1 hM)
    rw [Matrix.det_mul] at h'
    exact pos_of_mul_pos_left (h' ▸ (det_frameColumns_nonneg hp _).lt_of_ne' hb)
      (det_frameColumns_nonneg hp _)
  · rw [frameColumns_of_not hp] at ha
    refine absurd (eq_univ_of_forall fun u => ?_) hT
    obtain ⟨v, hv⟩ := Matrix.mulVec_surjective_iff_isUnit.2
      ((Matrix.isUnit_iff_isUnit_det _).2 ha.isUnit) u
    exact ⟨_, hK v (absurd · hp), (LinearMap.toMatrix'_mulVec _ v).symm.trans hv⟩

namespace WalledFamily

/-- Two continuous injections of the tangent spaces to `ℝ³` differ by a continuous family of
matrices. -/
theorem IsManifold.exists_transitionMatrix {W : WalledFamily Q} {B C : Set Q.Point}
    (hW : W.IsManifold B) {ψ A : Q.Points W.dim → Matrix (Fin 3) (Fin W.dim) ℝ}
    (hψ : ContinuousOn ψ {w ∈ W.space | w.2 ∈ C}) (hA : ContinuousOn A {w ∈ W.space | w.2 ∈ C})
    (hψi : ∀ w ∈ W.space, w.2 ∈ C →
      InjOn (ψ w *ᵥ ·) (tangentConeAt ℝ {y | (y, w.2) ∈ W.space} w.1))
    (hAi : ∀ w ∈ W.space, w.2 ∈ C →
      InjOn (A w *ᵥ ·) (tangentConeAt ℝ {y | (y, w.2) ∈ W.space} w.1)) :
    ∃ M : Q.Points W.dim → Matrix (Fin 3) (Fin 3) ℝ, ContinuousOn M {w ∈ W.space | w.2 ∈ C} ∧
      ∀ w ∈ W.space, w.2 ∈ C → (M w).det ≠ 0 ∧
        (∀ v ∈ tangentConeAt ℝ {y | (y, w.2) ∈ W.space} w.1, M w *ᵥ (ψ w *ᵥ v) = A w *ᵥ v) ∧
          ((ψ w *ᵥ ·) '' tangentConeAt ℝ {y | (y, w.2) ∈ W.space} w.1 ≠ univ →
            0 < (M w).det) := by
  set S : Set (Q.Points W.dim) := {w ∈ W.space | w.2 ∈ C}
  -- the part over `C` with such an injection as its frame
  let V : (Q.Points W.dim → Matrix (Fin 3) (Fin W.dim) ℝ) → FramedFamily Q := fun X =>
    (W.inter {w | w.2 ∈ C}).withFrame (S.indicator X)
  have hT : ∀ X, ∀ w ∈ S, (V X).tangent w = tangentConeAt ℝ {y | (y, w.2) ∈ W.space} w.1 :=
    fun X w hw => congrArg (tangentConeAt ℝ · w.1) (Set.ext fun y => and_iff_left hw.2)
  have hF : ∀ X, ∀ w ∈ S, (V X).frame w = X w := fun X w hw => indicator_of_mem hw X
  have hV : ∀ X, ContinuousOn X S →
      (∀ w ∈ W.space, w.2 ∈ C →
        InjOn (X w *ᵥ ·) (tangentConeAt ℝ {y | (y, w.2) ∈ W.space} w.1)) →
          (V X).IsManifold (B ∩ C) := fun X hX hXi =>
    (hW.over C).withFrame ⟨hX.congr (hF X), fun w hw => by
      have h := hXi w hw.1 hw.2
      rwa [← hT X w hw, ← hF X w hw] at h, fun w hw => indicator_of_notMem (s := S) hw X⟩
  obtain ⟨M, hM, -, hM'⟩ := (hV ψ hψ hψi).exists_frameMatrix (hV A hA hAi) (S := S)
    (e := fun w => w) (f := fun w => w) continuousOn_id continuousOn_id (fun _ h => h)
    (fun _ h => h) (L := fun _ => .id ℝ _) continuous_snd.continuousOn
    (fun w hw => (hT ψ w hw).trans (hT A w hw).symm ▸ mapsTo_id _) fun _ _ => injOn_id _
  refine ⟨M, hM, fun w hw hC => ?_⟩
  have hS : w ∈ S := ⟨hw, hC⟩
  obtain ⟨h₁, h₂⟩ := hM' w hS
  have h₃ : (V ψ).IsFrameMatrix w (A w).mulVecLin (M w) := by
    have h₃ : (V ψ).IsFrameMatrix w ((V A).frame w *ᵥ ·) (M w) := h₂
    rwa [hF A w hS] at h₃
  refine ⟨h₁, fun v hv => ?_, fun hne => (hV ψ hψ hψi).det_pos_of_isFrameMatrix hS ?_ h₃ ?_⟩
  · have h := (h₃ v ((hT ψ w hS).ge hv)).1
    rwa [hF ψ w hS] at h
  · rw [hT ψ w hS]
    exact hAi w hw hC
  · rwa [hF ψ w hS, hT ψ w hS]

end WalledFamily

end HigherFusion

end
