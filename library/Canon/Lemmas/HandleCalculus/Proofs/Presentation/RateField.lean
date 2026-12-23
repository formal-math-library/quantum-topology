/-
Fields with prescribed signs of rates on closed sets.
-/
import Canon.Other.Proofs.Lemmas.Manifold.GradientLikeExistence
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.ChartCurve
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Fields with prescribed rates

Given finitely many closed sets, each with a function of class `C¹` near it, such that at every
point some vector raises all functions whose sets contain it, there is a smooth field which raises
each function on its set; it may be prescribed near one more closed set.

## Main results

* `HandleCalculus.exists_field_of_rates`.
-/

noncomputable section

open Set Filter Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {ι : Type*} [Finite ι] {S O : ι → Set M} {f : ι → M → ℝ} {P O' : Set M}
  {W : M → EuclideanSpace ℝ (Fin n)}

/-- A field raising every function on its set and equal to the given one on `P`. -/
theorem exists_field_of_rates (hS : ∀ i, IsClosed (S i)) (hO : ∀ i, IsOpen (O i))
    (hSO : ∀ i, S i ⊆ O i) (hf : ∀ i, ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) 1 (f i) (O i))
    (hv : ∀ x, ∃ v : EuclideanSpace ℝ (Fin n),
      ∀ i, x ∈ S i → 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) (f i) x v)
    (hP : IsClosed P) (hO' : IsOpen O') (hPO : P ⊆ O')
    (hW : ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞
      (fun x => (⟨x, W x⟩ : TangentBundle (𝓡 n) M)) O')
    (hWpos : ∀ i, ∀ x ∈ S i, x ∈ O' → 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) (f i) x (W x)) :
    ∃ V : M → EuclideanSpace ℝ (Fin n),
      ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 n) M)) ∧
      (∀ i, ∀ x ∈ S i, 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) (f i) x (V x)) ∧ EqOn V W P := by
  classical
  let t : (x : M) → Set (TangentSpace (𝓡 n) x) := fun x =>
    {v | (∀ i, x ∈ S i → 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) (f i) x v) ∧ (x ∈ P → v = W x)}
  have key : ∀ (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (a b : ℝ)
      (u v : EuclideanSpace ℝ (Fin n)), L (a • u + b • v) = a • L u + b • L v :=
    fun L a b u v => by simp
  have ht : ∀ x, Convex ℝ (t x) := fun x u hu v hv a b ha hb hab =>
    ⟨fun i hi => lt_of_lt_of_eq (convex_Ioi (0 : ℝ) (hu.1 i hi) (hv.1 i hi) ha hb hab)
        (key _ a b u v).symm,
      fun hx => (congrArg₂ (fun p q : EuclideanSpace ℝ (Fin n) => a • p + b • q) (hu.2 hx)
          (hv.2 hx)).trans (Convex.combo_self hab _)⟩
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓡 n) (n := ⊤)
    (TangentSpace (𝓡 n) : M → Type _) t ht fun x₀ => by
    by_cases h₀ : x₀ ∈ P
    · exact ⟨O', hO'.mem_nhds (hPO h₀), W, hW, fun y hy =>
        ⟨fun i hi => hWpos i y hi hy, fun _ => rfl⟩⟩
    obtain ⟨v, hv⟩ := hv x₀
    set χ := chartAt (EuclideanSpace ℝ (Fin n)) x₀
    have hχ : χ ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M := IsManifold.chart_mem_maximalAtlas x₀
    have hx₀ : x₀ ∈ χ.source := mem_chart_source _ x₀
    set v' : EuclideanSpace ℝ (Fin n) := differential (𝓡 n) (𝓡 n) χ x₀ v
    obtain ⟨V, hV, hVd⟩ := exists_chartField hχ (v := fun _ => v') contDiff_const
    have hV₀ : (V x₀ : EuclideanSpace ℝ (Fin n)) = v := by
      have a := MorseDynamics.mfderiv_symm_differential hχ hx₀ (V x₀)
      have b := MorseDynamics.mfderiv_symm_differential hχ hx₀ v
      rw [(hVd x₀ hx₀).1] at a
      exact a.symm.trans b
    have hnear : ∀ i, ∀ᶠ y in 𝓝 x₀, y ∈ S i →
        0 < differential (𝓡 n) 𝓘(ℝ, ℝ) (f i) y (V y) := fun i => by
      by_cases hi : x₀ ∈ S i
      · have hmd : ∀ y ∈ O i, MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) (f i) y := fun y hy =>
          ((hf i y hy).contMDiffAt ((hO i).mem_nhds hy)).mdifferentiableAt one_ne_zero
        have hc : ContDiffAt ℝ 1 (f i ∘ χ.symm) (χ x₀) := by
          refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (χ x₀) ?_
            ((contMDiffAt_symm_of_mem_maximalAtlas hχ (χ.map_source hx₀)).of_le
              (by exact_mod_cast le_top)))
          rw [χ.left_inv hx₀]
          exact (hf i x₀ (hSO i hi)).contMDiffAt ((hO i).mem_nhds (hSO i hi))
        have hrate : ContinuousAt (fun y => fderiv ℝ (f i ∘ χ.symm) (χ y) v') x₀ :=
          ((hc.continuousAt_fderiv one_ne_zero).comp (χ.continuousAt hx₀)).clm_apply
            continuousAt_const
        have hpos : 0 < fderiv ℝ (f i ∘ χ.symm) (χ x₀) v' := by
          rw [← (hVd x₀ hx₀).2 _ (hmd _ (hSO i hi)), hV₀]
          exact hv i hi
        filter_upwards [continuousAt_const.eventually_lt hrate hpos,
          χ.open_source.mem_nhds hx₀, (hO i).mem_nhds (hSO i hi)] with y hy hys hyO _
        rw [(hVd y hys).2 _ (hmd y hyO)]
        exact hy
      · filter_upwards [(hS i).isOpen_compl.mem_nhds hi] with y hy h
        exact absurd h hy
    exact ⟨_, inter_mem (inter_mem (eventually_all.2 hnear) (hP.isOpen_compl.mem_nhds h₀))
      (χ.open_source.mem_nhds hx₀), V, hV.mono inter_subset_right,
      fun y hy => ⟨hy.1.1, fun h => absurd h hy.1.2⟩⟩
  exact ⟨fun x => s x, s.contMDiff, fun i x hx => (hs x).1 i hx, fun x hx => (hs x).2 hx⟩

end HandleCalculus

end
