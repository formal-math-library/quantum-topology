/-
Two components of a link in a closed three-manifold can be joined through a one-handle.
-/
import Canon.Lemmas.FurtherTheorems.TorresFormula.OrientedTube
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.JoinedLink
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.NeckCompact
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.NeckSphere
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.TubeFeet
import Canon.FurtherNotions.KnotFloer.Knotification

/-!
# The knot of a link exists

Balls about points of two components of a link in a closed oriented three-manifold are the feet of a
one-handle.  In the manifold with the handle the two components are joined to one: along the first
component, through the handle, along the second one, and back through the handle.

## Main results

* `FurtherNotions.KnotFloer.exists_joinsComponents`: two components of a link can be joined.
* `FurtherNotions.KnotFloer.exists_isKnotification`: every link has a knot `κ(L)`.
-/

open Set Metric Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.KnotFloer

open FurtherProofs.RibbonDiagrams

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {T : Knot.Tube L} {c : Bool → Fin n} {i : N → M}
  {G : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → N}

/-- In the balls about points of a link the link is the first axis. -/
private theorem isOnAxes_tubeFoot : IsOnAxes (tubeFoot T c) L c := by
  intro j s _
  rw [← T.core]
  refine congrArg (T (c j)) (Prod.ext ?_ (Complex.ext ?_ ?_)) <;> simp [footCoord_apply]

/-- The zero-sphere of the balls about points of the first two components lies on the link. -/
private theorem isOnLink [T2Space M] [IsManifold (𝓡 3) ∞ M] {l : ℕ}
    {L : Knot.Link (𝓡 3) M (l + 2)} {T : Knot.Tube L} {o : Manifold.Orientation (𝓡 3) M}
    (S : Manifold.FramedSphere.Embedding o 0 3) (hS : ∀ u w, S.toFun (u, w) =
      tubeFoot T firstTwo (decide (0 < (u : EuclideanSpace ℝ (Fin 1)) 0))
        ((1 / 2 : ℝ) • (w : EuclideanSpace ℝ (Fin 3)))) : JoinsComponents.IsOnLink S L := by
  refine ⟨fun u => firstTwo (decide (0 < (u : EuclideanSpace ℝ (Fin 1)) 0)),
    fun u v h => zeroSphere_eq_of_pos_iff (decide_eq_decide.1 (injective_firstTwo h)),
    fun u => ⟨fun w => ?_, 0, ?_, ?_⟩⟩
  · rw [hS, tubeFoot_mem_carrier]
    simp
  · rw [hS, smul_zero, isOnAxes_tubeFoot.apply_zero]
  · have hu := Manifold.coe_sphere_zero_apply_eq_one_or u
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
    refine ⟨⟨EuclideanSpace.single 0 ((u : EuclideanSpace ℝ (Fin 1)) 0 * (2 * t)), ?_⟩, ?_, ?_⟩
    · have h2 : |2 * t| ≤ 1 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rcases hu with h | h <;> simpa [h] using h2
    · rw [hS, tubeFoot, ← T.core]
      refine congrArg (T _) (Prod.ext ?_ (Complex.ext ?_ ?_))
      · rcases hu with h | h <;> norm_num [footCoord_apply, h] <;> ring
      all_goals simp [footCoord_apply]
    · rcases hu with h | h <;> simp [h, ht.1]

/-- **Two components of a link can be joined**, in a closed oriented three-manifold. -/
theorem exists_joinsComponents {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (o : Manifold.Orientation (𝓡 3) Y) {l : ℕ} (L : Knot.Link (𝓡 3) Y (l + 2)) :
    ∃ (Y' : Type) (_ : TopologicalSpace Y') (_ : T2Space Y') (_ : CompactSpace Y')
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y') (_ : IsManifold (𝓡 3) ∞ Y')
      (o' : Manifold.Orientation (𝓡 3) Y') (L' : Knot.Link (𝓡 3) Y' (l + 1)),
      JoinsComponents o L o' L' := by
  obtain ⟨T, hT⟩ := FurtherTheorems.TorresFormula.exists_tube_preservesOrientation L o
  have hf := fun j => contMDiff_tubeFoot T firstTwo j
  obtain ⟨N, _, _, _, _, oN, i, G, hG, hoN⟩ := exists_isNeck o (fun j => (hf j).contMDiffOn)
    (fun j y hy y' hy' e => (eq_of_tubeFoot_eq injective_firstTwo hy hy' e).2)
    (disjoint_left.2 fun x ⟨y, hy, hyx⟩ ⟨y', hy', hyx'⟩ => Bool.false_ne_true
      (eq_of_tubeFoot_eq injective_firstTwo hy' hy (hyx'.trans hyx.symm)).1)
    fun j y _ => preservesAt_tubeFoot hT j y
  have := compactSpace_of_isNeck hG
  obtain ⟨S, hSB, hS⟩ :=
    exists_framedSphere_of_isNeck hG hf fun j y _ => preservesAt_tubeFoot hT j y
  obtain ⟨L', hL, hL'⟩ := exists_joinedLink hG isOnAxes_tubeFoot
  refine ⟨N, inferInstance, inferInstance, this, inferInstance, inferInstance, oN, L', S, i,
    G '' ({0} ×ˢ univ), isOnLink S hS, hSB, hG.isLocalDiffeomorphOn, hG.injOn_compl,
    fun y hy => hoN y hy, ?_, hL, hL'⟩
  rw [hG.image_compl, compl_inj_iff, Manifold.FramedSphere.Embedding.core]
  simp only [hS, smul_zero]
  refine subset_antisymm ?_ (range_comp_subset_range _ fun j => tubeFoot T firstTwo j 0)
  rintro _ ⟨j, rfl⟩
  refine ⟨⟨EuclideanSpace.single 0 (bif j then 1 else -1), by cases j <;> simp⟩, ?_⟩
  cases j <;> norm_num

/-- **The knot of a link exists**, for every link in a closed oriented three-manifold. -/
theorem exists_isKnotification {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (o : Manifold.Orientation (𝓡 3) Y) {l : ℕ} (L : Knot.Link (𝓡 3) Y (l + 1)) :
    ∃ (Y' : Type) (_ : TopologicalSpace Y') (_ : T2Space Y') (_ : CompactSpace Y')
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y') (_ : IsManifold (𝓡 3) ∞ Y')
      (o' : Manifold.Orientation (𝓡 3) Y') (K' : Knot.Link (𝓡 3) Y' 1),
      IsKnotification o' K' o L := by
  induction l generalizing Y with
  | zero => exact ⟨Y, _, inferInstance, inferInstance, _, inferInstance, o, L, .knot⟩
  | succ l ih =>
    obtain ⟨Y₁, _, _, _, _, _, o₁, L₁, h₁⟩ := exists_joinsComponents o L
    obtain ⟨Y', _, _, _, _, _, o', K', h'⟩ := ih o₁ L₁
    exact ⟨Y', _, inferInstance, inferInstance, _, inferInstance, o', K', h'.join h₁⟩

end FurtherNotions.KnotFloer
