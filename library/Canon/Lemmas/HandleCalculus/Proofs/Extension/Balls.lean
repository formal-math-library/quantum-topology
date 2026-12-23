/-
Moving parametrised balls inside connected open sets.
-/
import Canon.Bridge.Proofs.KneserMilnor.Balls
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs

/-!
# Moving balls

In a connected open set of a 3-manifold one parametrised ball, or two disjoint ones, are carried
to any others with the same orientations by an isotopy with support in the set.

## Main results

* `HandleCalculus.exists_isIsotopicToIdIn_ball`
* `HandleCalculus.exists_isIsotopicToIdIn_two_balls`
* `HandleCalculus.exists_orientation_ball`
-/

open Set Metric Filter Function Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace E3 F] [IsManifold (𝓡 3) ∞ F]
  {U : Set F}

omit [T2Space F] in
/-- An isotopy with compact support preserves an orientation after a composition. -/
private theorem preservesOrientationAt_comp_isotopic {o : Canon.ManifoldOrientation (𝓡 3) F}
    {p : Orientation ℝ E3 (Fin (finrank ℝ E3))} {e : E3 → F} {g : F → F}
    (he : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ e 0)
    (ho : Canon.PreservesOrientationAt (Canon.ManifoldOrientation.ofVectorSpace p) o e 0)
    (hg : Canon.IsIsotopicToIdIn (𝓡 3) U g) :
    Canon.PreservesOrientationAt (Canon.ManifoldOrientation.ofVectorSpace p) o (g ∘ e) 0 := by
  have : IsManifold (𝓡 3) 1 F := IsManifold.of_le (n := ∞) (by simp)
  exact (show Canon.PreservesOrientationAt o o g (e 0) from
    hg.isCompactlyIsotopicToId.isOrientationPreserving (o := o) (e 0)).comp ho
    (hg.contMDiff.mdifferentiableAt (by simp)) (he.contMDiffAt.mdifferentiableAt (by simp))

/-- **Moving a ball.** Two parametrised balls in a connected open set with the same orientation
are carried to one another by an isotopy inside the set. -/
theorem exists_isIsotopicToIdIn_ball (hU : IsOpen U) (hUc : IsPreconnected U)
    {o : Canon.ManifoldOrientation (𝓡 3) F} {p : Orientation ℝ E3 (Fin (finrank ℝ E3))}
    {e e' : E3 → F} (he : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e) (hei : Injective e)
    (heU : range e ⊆ U) (he' : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e') (hei' : Injective e')
    (heU' : range e' ⊆ U)
    (ho : Canon.PreservesOrientationAt (Canon.ManifoldOrientation.ofVectorSpace p) o e 0)
    (ho' : Canon.PreservesOrientationAt (Canon.ManifoldOrientation.ofVectorSpace p) o e' 0)
    (R : ℝ) :
    ∃ g, Canon.IsIsotopicToIdIn (𝓡 3) U g ∧ ∀ u ∈ closedBall (0 : E3) R, g (e u) = e' u := by
  obtain ⟨g₁, hg₁, h0⟩ := Canon.exists_isIsotopicToIdIn_apply_eq (n := 3) hU hUc
    (heU (mem_range_self 0)) (heU' (mem_range_self 0))
  obtain ⟨Φ, hΦ⟩ := hg₁.exists_diffeomorph
  have hd₁ : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (g₁ ∘ e) 0 :=
    IsLocalDiffeomorphAt.comp _ _ (he 0) (hΦ ▸ Φ.isLocalDiffeomorph (e 0))
  obtain ⟨g₂, hg₂, hgerm⟩ := Canon.exists_isIsotopicToIdIn_germ hd₁ (he' 0)
    (preservesOrientationAt_comp_isotopic (he 0) ho hg₁) ho' h0 hU
    (hg₁.mapsTo (heU (mem_range_self 0)))
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 hgerm
  set δ := ε / (|R| + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨L, hL, hLe⟩ := Canon.LocalDiffeotopy.mem_extendableMaps_of_det_pos
    (A := δ • ContinuousLinearMap.id ℝ E3) (by
      rw [show (δ • ContinuousLinearMap.id ℝ E3).toLinearMap = δ • LinearMap.id from rfl,
        LinearMap.det_smul, LinearMap.det_id, mul_one]
      exact pow_pos hδ _) R
  have hH := Canon.isIsotopicToIdIn_extendById_of_supported he hei heU hL
  have hH' := Canon.isIsotopicToIdIn_extendById_of_supported he' hei' heU' hL
  obtain ⟨G, hG, hGl, -⟩ := hH'.exists_inverse
  refine ⟨G ∘ (g₂ ∘ g₁) ∘ Canon.extendById e L, hG.comp ((hg₂.comp hg₁).comp hH), fun u hu => ?_⟩
  have hsmall : L u ∈ ball (0 : E3) ε := by
    rw [hLe u hu, mem_ball_zero_iff]
    show ‖δ • u‖ < ε
    rw [norm_smul, Real.norm_of_nonneg hδ.le, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    have := mem_closedBall_zero_iff.1 hu
    exact mul_lt_mul_of_pos_left (by linarith [le_abs_self R]) hε
  have h1 : g₂ (g₁ (e (L u))) = e' (L u) := hb _ hsmall
  simp only [comp_apply, Canon.extendById_apply hei, h1]
  rw [show e' (L u) = Canon.extendById e' L (e' u) by rw [Canon.extendById_apply hei'], hGl]

/-- **Moving two balls.** Two disjoint parametrised balls in a connected open set are carried to
two others with the same orientations by an isotopy inside the set. -/
theorem exists_isIsotopicToIdIn_two_balls (hU : IsOpen U) (hUc : IsPreconnected U)
    {p : Orientation ℝ E3 (Fin (finrank ℝ E3))}
    {e e' : Fin 2 → E3 → F} (he : ∀ i, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (e i))
    (hei : ∀ i, Injective (e i)) (heU : ∀ i, range (e i) ⊆ U)
    (hed : Disjoint (range (e 0)) (range (e 1)))
    (he' : ∀ i, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (e' i)) (hei' : ∀ i, Injective (e' i))
    (heU' : ∀ i, range (e' i) ⊆ U) (hed' : Disjoint (range (e' 0)) (range (e' 1)))
    (ho : ∀ i, ∃ o : Canon.ManifoldOrientation (𝓡 3) F,
      Canon.PreservesOrientationAt (Canon.ManifoldOrientation.ofVectorSpace p) o (e i) 0 ∧
      Canon.PreservesOrientationAt (Canon.ManifoldOrientation.ofVectorSpace p) o (e' i) 0)
    (R : ℝ) :
    ∃ g, Canon.IsIsotopicToIdIn (𝓡 3) U g ∧
      ∀ i, ∀ u ∈ closedBall (0 : E3) R, g (e i u) = e' i u := by
  obtain ⟨o₀, ho₀, ho₀'⟩ := ho 0
  obtain ⟨g₁, hg₁, h₁⟩ := exists_isIsotopicToIdIn_ball hU hUc (he 0) (hei 0) (heU 0) (he' 0)
    (hei' 0) (heU' 0) ho₀ ho₀' (|R| + 2)
  set B := e' 0 '' closedBall (0 : E3) (|R| + 1)
  have hi : IsOpenEmbedding (e' 0) := .of_continuous_injective_isOpenMap
    (he' 0).contMDiff.continuous (hei' 0) (he' 0).isLocalHomeomorph.isOpenMap
  have hB : IsClosed B := ((isCompact_closedBall _ _).image hi.continuous).isClosed
  have hU₂c : IsPreconnected (U \ B) := KneserMilnor.isPreconnected_diff_image_closedBall hi hUc
    (by positivity) (show |R| + 1 < |R| + 2 by linarith)
    ((image_subset_range _ _).trans (heU' 0))
  have hr₁ : range (g₁ ∘ e 1) ⊆ U \ B := by
    rintro _ ⟨u, rfl⟩
    refine ⟨hg₁.mapsTo (heU 1 (mem_range_self u)), fun ⟨w, hw, hwe⟩ => ?_⟩
    rw [← h₁ w (closedBall_subset_closedBall (by linarith) hw)] at hwe
    exact disjoint_left.1 hed (mem_range_self w)
      ⟨u, (hg₁.bijective.injective hwe).symm⟩
  have hr₁' : range (e' 1) ⊆ U \ B := by
    rintro _ ⟨u, rfl⟩
    exact ⟨heU' 1 (mem_range_self u), fun ⟨w, _, hwe⟩ =>
      disjoint_left.1 hed' (mem_range_self w) ⟨u, hwe.symm⟩⟩
  obtain ⟨Φ, hΦ⟩ := hg₁.exists_diffeomorph
  have he₁ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (g₁ ∘ e 1) := fun u =>
    IsLocalDiffeomorphAt.comp _ _ (he 1 u) (hΦ ▸ Φ.isLocalDiffeomorph (e 1 u))
  obtain ⟨o₁, ho₁, ho₁'⟩ := ho 1
  obtain ⟨g₂, hg₂, h₂⟩ := exists_isIsotopicToIdIn_ball (hU.sdiff hB) hU₂c he₁
    (hg₁.bijective.injective.comp (hei 1)) hr₁ (he' 1) (hei' 1) hr₁'
    (preservesOrientationAt_comp_isotopic (he 1 0) ho₁ hg₁) ho₁' R
  refine ⟨g₂ ∘ g₁, (hg₂.mono sdiff_subset).comp hg₁, fun i u hu => ?_⟩
  have hu' : u ∈ closedBall (0 : E3) (|R| + 1) :=
    closedBall_subset_closedBall (by linarith [le_abs_self R]) hu
  fin_cases i
  · show g₂ (g₁ (e 0 u)) = e' 0 u
    rw [h₁ u (closedBall_subset_closedBall (by linarith) hu')]
    exact hg₂.apply_of_notMem fun h => h.2 (mem_image_of_mem _ hu')
  · exact h₂ u hu

omit [T2Space F] in
/-- A parametrised ball and its image under a map which preserves an orientation of the manifold
have the same orientation in one of the two orientations. -/
theorem exists_orientation_ball (o : Canon.ManifoldOrientation (𝓡 3) F)
    (p : Orientation ℝ E3 (Fin (finrank ℝ E3))) {e : E3 → F} {f : F → F}
    (he : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ e 0) (hf : MDifferentiableAt (𝓡 3) (𝓡 3) f (e 0))
    (hfo : Canon.PreservesOrientationAt o o f (e 0)) :
    ∃ o' : Canon.ManifoldOrientation (𝓡 3) F,
      Canon.PreservesOrientationAt (Canon.ManifoldOrientation.ofVectorSpace p) o' e 0 ∧
      Canon.PreservesOrientationAt (Canon.ManifoldOrientation.ofVectorSpace p) o' (f ∘ e) 0 := by
  have : IsManifold (𝓡 3) 1 F := IsManifold.of_le (n := ∞) (by simp)
  have hed := he.contMDiffAt.mdifferentiableAt (n := ∞) (by simp)
  rcases Canon.preservesOrientationAt_or_neg (o := Canon.ManifoldOrientation.ofVectorSpace p)
    (o' := o) (Canon.bijective_differential he (by simp)) with h | h
  · exact ⟨o, h, hfo.comp h hf hed⟩
  · exact ⟨-o, h, (Canon.preservesOrientationAt_neg_neg_iff.2 hfo).comp h hf hed⟩

end HandleCalculus
