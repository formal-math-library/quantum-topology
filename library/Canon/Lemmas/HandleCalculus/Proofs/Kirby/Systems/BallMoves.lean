/-
Moving finitely many parametrised balls inside connected open sets.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Balls
import Canon.Other.Proofs.Manifold.LinearOrientation

/-!
# Moving several balls

Finitely many disjoint parametrised balls in a connected open set of a 3-manifold are carried to
others with the same orientations by an isotopy with support in the set.  A parametrised ball gets
a prescribed orientation after at most a reflection of space.

## Main results

* `HandleCalculus.Calculus.exists_isIsotopicToIdIn_balls`
* `HandleCalculus.Calculus.exists_oriented_reparam`
-/

open Set Metric Filter Function Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Calculus

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace E3 F] [IsManifold (𝓡 3) ∞ F]
  {ι : Type*}

/-- **Moving several balls.** Disjoint parametrised balls in a connected open set are carried to
others with the same orientations by an isotopy inside the set. -/
theorem exists_isIsotopicToIdIn_balls [Finite ι] {U : Set F} (hU : IsOpen U)
    (hUc : IsPreconnected U) {p : Orientation ℝ E3 (Fin (finrank ℝ E3))}
    {e e' : ι → E3 → F} (he : ∀ i, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (e i))
    (hei : ∀ i, Injective (e i)) (heU : ∀ i, range (e i) ⊆ U)
    (hed : Pairwise fun i j => Disjoint (range (e i)) (range (e j)))
    (he' : ∀ i, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (e' i)) (hei' : ∀ i, Injective (e' i))
    (heU' : ∀ i, range (e' i) ⊆ U)
    (hed' : Pairwise fun i j => Disjoint (range (e' i)) (range (e' j)))
    (ho : ∀ i, ∃ o : Canon.ManifoldOrientation (𝓡 3) F,
      Canon.PreservesOrientationAt (Canon.ManifoldOrientation.ofVectorSpace p) o (e i) 0 ∧
      Canon.PreservesOrientationAt (Canon.ManifoldOrientation.ofVectorSpace p) o (e' i) 0)
    (R : ℝ) :
    ∃ g, Canon.IsIsotopicToIdIn (𝓡 3) U g ∧
      ∀ i, ∀ u ∈ closedBall (0 : E3) R, g (e i u) = e' i u := by
  classical
  cases nonempty_fintype ι
  suffices key : ∀ (s : Finset ι) (U : Set F), IsOpen U → IsPreconnected U →
      ∀ e : ι → E3 → F, (∀ i, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (e i)) → (∀ i, Injective (e i)) →
      (∀ i ∈ s, range (e i) ⊆ U) → (∀ i ∈ s, range (e' i) ⊆ U) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (range (e i)) (range (e j))) →
      (∀ i ∈ s, ∃ o : Canon.ManifoldOrientation (𝓡 3) F,
        Canon.PreservesOrientationAt (Canon.ManifoldOrientation.ofVectorSpace p) o (e i) 0 ∧
        Canon.PreservesOrientationAt (Canon.ManifoldOrientation.ofVectorSpace p) o (e' i) 0) →
      ∀ R, ∃ g, Canon.IsIsotopicToIdIn (𝓡 3) U g ∧
        ∀ i ∈ s, ∀ u ∈ closedBall (0 : E3) R, g (e i u) = e' i u by
    obtain ⟨g, hg, hge⟩ := key Finset.univ U hU hUc e he hei (fun i _ => heU i) (fun i _ => heU' i)
      (fun i _ j _ h => hed h) (fun i _ => ho i) R
    exact ⟨g, hg, fun i => hge i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact fun U _ _ _ _ _ _ _ _ _ _ => ⟨id, Canon.IsIsotopicToIdIn.id, fun i hi => by simp at hi⟩
  | @insert a s has ih =>
    intro U hU hUc e he hei heU heU' hed ho R
    have ha := Finset.mem_insert_self a s
    obtain ⟨oa, hoa, hoa'⟩ := ho a ha
    obtain ⟨g₁, hg₁, h₁⟩ := exists_isIsotopicToIdIn_ball hU hUc (he a) (hei a) (heU a ha) (he' a)
      (hei' a) (heU' a ha) hoa hoa' (|R| + 2)
    set B := e' a '' closedBall (0 : E3) (|R| + 1)
    have hi : IsOpenEmbedding (e' a) := .of_continuous_injective_isOpenMap
      (he' a).contMDiff.continuous (hei' a) (he' a).isLocalHomeomorph.isOpenMap
    have hB : IsClosed B := ((isCompact_closedBall _ _).image hi.continuous).isClosed
    have hU₂c : IsPreconnected (U \ B) := KneserMilnor.isPreconnected_diff_image_closedBall hi hUc
      (by positivity) (show |R| + 1 < |R| + 2 by linarith)
      ((image_subset_range _ _).trans (heU' a ha))
    have hne : ∀ i ∈ s, a ≠ i := fun i hi h => has (h ▸ hi)
    have hr₁ : ∀ i ∈ s, range (g₁ ∘ e i) ⊆ U \ B := by
      rintro i hi _ ⟨u, rfl⟩
      refine ⟨hg₁.mapsTo (heU i (Finset.mem_insert_of_mem hi) (mem_range_self u)),
        fun ⟨w, hw, hwe⟩ => ?_⟩
      rw [← h₁ w (closedBall_subset_closedBall (by linarith) hw)] at hwe
      exact disjoint_left.1 (hed a ha i (Finset.mem_insert_of_mem hi) (hne i hi))
        (mem_range_self w) ⟨u, (hg₁.bijective.injective hwe).symm⟩
    have hr₁' : ∀ i ∈ s, range (e' i) ⊆ U \ B := by
      rintro i hi _ ⟨u, rfl⟩
      exact ⟨heU' i (Finset.mem_insert_of_mem hi) (mem_range_self u), fun ⟨w, _, hwe⟩ =>
        disjoint_left.1 (hed' (hne i hi)) (mem_range_self w) ⟨u, hwe.symm⟩⟩
    obtain ⟨Φ, hΦ⟩ := hg₁.exists_diffeomorph
    obtain ⟨g₂, hg₂, h₂⟩ := ih (U \ B) (hU.sdiff hB) hU₂c (fun i => g₁ ∘ e i)
      (fun i u => IsLocalDiffeomorphAt.comp _ _ (he i u) (hΦ ▸ Φ.isLocalDiffeomorph (e i u)))
      (fun i => hg₁.bijective.injective.comp (hei i)) hr₁ hr₁'
      (fun i hi j hj hij => by
        rw [range_comp, range_comp]
        exact disjoint_image_of_injective hg₁.bijective.injective
          (hed i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij))
      (fun i hi => by
        obtain ⟨o, h1, h2⟩ := ho i (Finset.mem_insert_of_mem hi)
        exact ⟨o, (show Canon.PreservesOrientationAt o o g₁ (e i 0) from
          hg₁.isCompactlyIsotopicToId.isOrientationPreserving (o := o) (e i 0)).comp h1
          (hg₁.contMDiff.mdifferentiableAt (by simp))
          ((he i 0).contMDiffAt.mdifferentiableAt (by simp)), h2⟩) R
    refine ⟨g₂ ∘ g₁, (hg₂.mono sdiff_subset).comp hg₁, fun i hi u hu => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · show g₂ (g₁ (e i u)) = e' i u
      rw [h₁ u (closedBall_subset_closedBall (by linarith [le_abs_self R]) hu)]
      exact hg₂.apply_of_notMem fun h =>
        h.2 (mem_image_of_mem _ (closedBall_subset_closedBall (by linarith [le_abs_self R]) hu))
    · exact h₂ i hi u hu

/-- The reflection of space in its last coordinate. -/
def flipSpace : E3 ≃ₗᵢ[ℝ] E3 :=
  (ℝ ∙ EuclideanSpace.single (2 : Fin 3) (1 : ℝ))ᗮ.reflection

/-- The reflection has the determinant minus one. -/
theorem det_flipSpace : LinearMap.det (flipSpace : E3 →L[ℝ] E3).toLinearMap = -1 := by
  show LinearMap.det ((ℝ ∙ EuclideanSpace.single (2 : Fin 3) (1 : ℝ))ᗮ.reflection.toLinearEquiv :
    E3 →ₗ[ℝ] E3) = -1
  rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal, finrank_span_singleton (by simp)]
  norm_num

omit [T2Space F] in
/-- Of a parametrised ball and its reflection one preserves the orientation. -/
theorem exists_oriented_reparam (o : Canon.ManifoldOrientation (𝓡 3) F)
    (p : Orientation ℝ E3 (Fin (finrank ℝ E3))) {e : E3 → F}
    (he : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ e 0) :
    ∃ A : E3 ≃ₗᵢ[ℝ] E3, (A = LinearIsometryEquiv.refl ℝ E3 ∨ A = flipSpace) ∧
      Canon.PreservesOrientationAt (Canon.ManifoldOrientation.ofVectorSpace p) o (e ∘ A) 0 := by
  have : IsManifold (𝓡 3) 1 F := IsManifold.of_le (n := ∞) (by simp)
  set P := Canon.ManifoldOrientation.ofVectorSpace p
  rcases Canon.preservesOrientationAt_or_neg (o := P) (o' := o)
    (Canon.bijective_differential he (by simp)) with h | h
  · exact ⟨_, Or.inl rfl, h⟩
  refine ⟨_, Or.inr rfl, ?_⟩
  have hd : HasMFDerivAt (𝓡 3) (𝓡 3) (flipSpace : E3 → E3) 0 (flipSpace : E3 →L[ℝ] E3) :=
    (flipSpace : E3 →L[ℝ] E3).hasFDerivAt.hasMFDerivAt
  have h2 : Canon.PreservesOrientationAt (-P) P (flipSpace : E3 → E3) 0 := by
    rw [Canon.preservesOrientationAt_neg_left_iff]
    refine (Canon.preservesOrientationAt_or_neg (o := P) (o' := P) ?_).resolve_left fun h' => ?_
    · show Bijective (mfderiv (𝓡 3) (𝓡 3) (flipSpace : E3 → E3) 0)
      rw [hd.mfderiv]
      exact flipSpace.bijective
    · unfold Canon.PreservesOrientationAt Canon.differential at h'
      rw [hd.mfderiv] at h'
      have := (Canon.preservesOrientation_self_iff_det_pos _ _).1 h'
      rw [det_flipSpace] at this
      linarith
  have h3 := (show Canon.PreservesOrientationAt P (-o) e ((flipSpace : E3 → E3) 0) by
    rwa [map_zero]).comp h2 (by rw [map_zero]; exact he.mdifferentiableAt (by simp))
      hd.mdifferentiableAt
  exact Canon.preservesOrientationAt_neg_neg_iff.1 h3

end HandleCalculus.Calculus

end
