import Canon.Lemmas.Manifold.Orientation.BoundaryFixed
import Canon.Lemmas.Manifold.Orientation.LinearSign
import Canon.Lemmas.Manifold.Orientation.LocalSignPush

/-!
# Local signs of composites and of homotheties

A map of `ℝⁿ` of local sign one followed by a map of local sign one has local sign one, and a
homothety of positive ratio followed by a translation has local sign one everywhere.  So the
translations of `ℝⁿ` are embeddings that preserve orientation.
-/

open Module Topology
open scoped Manifold

namespace Published2.EmbeddingSpace

open Manifold (Orientation)

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] {o : Orientation I M}
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {g : EuclideanSpace ℝ (Fin n) → M}
  {y : EuclideanSpace ℝ (Fin n)}

/-- Maps of local sign one compose to a map of local sign one. -/
theorem hasLocalSign_comp (hf : ContinuousAt f y) (h : (Orientation.euclidean n).HasLocalSign f y 1)
    (h' : o.HasLocalSign g (f y) 1) : o.HasLocalSign (g ∘ f) y 1 := by
  obtain ⟨A, hA, hop⟩ := h'
  have hA' := (hA.resolve_right fun h => absurd h.1 (by norm_num)).2
  exact h.comp_of_chart hf A hA' hop

/-- The identity of `ℝⁿ` has local sign one. -/
theorem hasLocalSign_id (y : EuclideanSpace ℝ (Fin n)) :
    (Orientation.euclidean n).HasLocalSign id y 1 :=
  Orientation.hasLocalSign_of_det_pos (LinearEquiv.refl ℝ _) y (by simp)

/-- A homothety of positive ratio followed by a translation has local sign one. -/
theorem hasLocalSign_homothety {r : ℝ} (hr : 0 < r) (c y : EuclideanSpace ℝ (Fin n)) :
    (Orientation.euclidean n).HasLocalSign (fun x => c + r • x) y 1 := by
  let L := (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin n)) r hr.ne').toContinuousLinearEquiv
  have hL : L.toLinearEquiv.toLinearMap = r • LinearMap.id := rfl
  have hd : 0 < LinearMap.det L.toLinearEquiv.toLinearMap := by
    rw [hL, LinearMap.det_smul, LinearMap.det_id, mul_one]
    exact pow_pos hr _
  have h := Orientation.HasLocalSign.comp_linear_add (y := y) L c (Or.inl ⟨rfl, hd⟩)
    (hasLocalSign_id (L y + c))
  exact h.congr (Filter.Eventually.of_forall fun w => add_comm _ _)

/-- A translation of `ℝⁿ` is a homeomorphism and keeps local signs equal to one. -/
theorem translation_spec (v : EuclideanSpace ℝ (Fin n)) :
    IsOpenEmbedding (fun p : Unit × EuclideanSpace ℝ (Fin n) => v + p.2) ∧
      ∀ (_ : Unit) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        (y : EuclideanSpace ℝ (Fin n)), ContinuousAt f y →
          (Orientation.euclidean n).HasLocalSign f y 1 →
            (Orientation.euclidean n).HasLocalSign (fun z => v + f z) y 1 :=
  ⟨(Homeomorph.addLeft v).isOpenEmbedding.comp (Homeomorph.punitProd _).isOpenEmbedding,
    fun _ f y hf hs => (hasLocalSign_comp hf hs (hasLocalSign_homothety one_pos v (f y))).congr
      (.of_forall fun z => congrArg (v + ·) (one_smul ℝ (f z)))⟩

end Published2.EmbeddingSpace
