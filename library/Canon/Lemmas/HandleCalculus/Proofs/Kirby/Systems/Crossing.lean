/-
Exchanging the inside of one ball with the outside of another.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Systems.Inversion

/-!
# Crossing a pair of balls

For two parametrised balls of the three-sphere a diffeomorphism carries the outside of the one to
the inside of the other and is `r ↦ 1 - r` along the rays near the two spheres.

## Main results

* `HandleCalculus.Calculus.exists_crossing`
-/

open Set Metric Filter Function Topology Module
open scoped Manifold ContDiff
open Canon (SphereThree)

noncomputable section

namespace HandleCalculus.Calculus

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of space. -/
private abbrev S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- **Crossing.** The outside of one ball is carried to the inside of another, radially near the
spheres. -/
theorem exists_crossing {e e' : E3 → SphereThree} (he : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e)
    (hei : Injective e) (he' : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e') (hei' : Injective e') :
    ∃ (Φ : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree) (η : ℝ), 0 < η ∧
      (∀ (v : S2) (r : ℝ), |r - 1 / 2| < η →
        Φ (e (r • (v : E3))) = e' ((1 - r) • (v : E3))) ∧
      Φ '' (e '' closedBall 0 (1 / 2)) = (e' '' ball 0 (1 / 2))ᶜ := by
  have : IsManifold (𝓡 3) 1 SphereThree := IsManifold.of_le (n := ∞) (by simp)
  have : PreconnectedSpace SphereThree := Subtype.preconnectedSpace
    (isPreconnected_sphere (by rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 1)
  let p : Orientation ℝ E3 (Fin (finrank ℝ E3)) := (Module.finBasis ℝ _).orientation
  set P := Canon.ManifoldOrientation.ofVectorSpace p
  obtain ⟨S, hS, hSi, -, Ψ, ρ, η, hη, hΨ, hΨball, hρ⟩ := exists_inversion (e 0)
  have hlin : ∀ A : E3 ≃ₗᵢ[ℝ] E3, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (S ∘ A) ∧ Injective (S ∘ A) :=
    fun A => ⟨fun u => IsLocalDiffeomorphAt.comp _ _
      (A.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph u) (hS _),
      hSi.comp A.injective⟩
  have hpick : ∀ f : E3 → SphereThree, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f → Injective f →
      ∃ (A : E3 ≃ₗᵢ[ℝ] E3) (M : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree),
        (A = LinearIsometryEquiv.refl ℝ E3 ∨ A = flipSpace) ∧
        ∀ u ∈ closedBall (0 : E3) 1, M (f u) = S (A u) := fun f hf hfi => by
    obtain ⟨o', ho'⟩ : ∃ o' : Canon.ManifoldOrientation (𝓡 3) SphereThree,
        Canon.PreservesOrientationAt P o' f 0 := by
      rcases Canon.preservesOrientationAt_or_neg (o := P)
        (o' := Canon.ManifoldOrientation.sphere 3)
        (Canon.bijective_differential (hf 0) (by simp)) with h | h
      exacts [⟨_, h⟩, ⟨_, h⟩]
    obtain ⟨A, hA, hAo⟩ := exists_oriented_reparam o' p (hS 0)
    obtain ⟨g, hg, hge⟩ := exists_isIsotopicToIdIn_ball isOpen_univ isPreconnected_univ hf hfi
      (subset_univ _) (hlin A).1 (hlin A).2 (subset_univ _) ho' hAo 1
    obtain ⟨M, rfl⟩ := hg.exists_diffeomorph
    exact ⟨A, M, hA, hge⟩
  obtain ⟨A, M, hA, hM⟩ := hpick e he hei
  obtain ⟨A', M', hA', hM'⟩ := hpick e' he' hei'
  obtain ⟨T, hT⟩ : ∃ T : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree, ∀ u, T (S (A u)) = S (A' u) := by
    have hρ' : ∀ u, ρ (S (flipSpace u)) = S u := fun u => by
      rw [hρ]
      exact congrArg S (Submodule.reflection_reflection _ u)
    rcases hA with rfl | rfl <;> rcases hA' with rfl | rfl
    exacts [⟨Diffeomorph.refl _ _ _, fun _ => rfl⟩, ⟨ρ, hρ⟩, ⟨ρ, hρ'⟩,
      ⟨Diffeomorph.refl _ _ _, fun _ => rfl⟩]
  have hball : ∀ (f : E3 → SphereThree) (B : E3 ≃ₗᵢ[ℝ] E3) (K : SphereThree → SphereThree)
      (X : Set E3), (∀ u ∈ X, K (f u) = S (B u)) → B '' X = X → K '' (f '' X) = S '' X := by
    intro f B K X h hB
    rw [image_image, image_congr h]
    conv_rhs => rw [← hB]
    rw [image_image]
  have hsub : closedBall (0 : E3) (1 / 2) ⊆ closedBall 0 1 :=
    closedBall_subset_closedBall (by norm_num)
  refine ⟨((M.trans Ψ).trans T).trans M'.symm, min η (1 / 2), lt_min hη (by norm_num),
    fun v r hr => ?_, ?_⟩
  · obtain ⟨hr0, hr1⟩ : 0 < r ∧ r < 1 := by
      constructor <;> linarith [abs_lt.1 (hr.trans_le (min_le_right _ _))]
    have hmem : ∀ t : ℝ, 0 < t → t < 1 → t • (v : E3) ∈ closedBall (0 : E3) 1 := fun t h0 h1 => by
      rw [mem_closedBall_zero_iff, norm_smul, mem_sphere_zero_iff_norm.1 v.2, mul_one,
        Real.norm_of_nonneg h0.le]
      exact h1.le
    show M'.symm (T (Ψ (M (e _)))) = _
    rw [hM _ (hmem r hr0 hr1), map_smul]
    have := hΨ ⟨A v, by rw [mem_sphere_zero_iff_norm, A.norm_map, mem_sphere_zero_iff_norm.1 v.2]⟩ r
      (hr.trans_le (min_le_left _ _))
    rw [this, ← map_smul, hT, ← hM' _ (hmem _ (by linarith) (by linarith)), M'.symm_apply_apply]
  · have h1 : M '' (e '' closedBall 0 (1 / 2)) = S '' closedBall 0 (1 / 2) :=
      hball e A M _ (fun u hu => hM u (hsub hu)) (by rw [LinearIsometryEquiv.image_closedBall,
        map_zero])
    have h2 : M' '' (e' '' ball 0 (1 / 2)) = S '' ball 0 (1 / 2) :=
      hball e' A' M' _ (fun u hu => hM' u (hsub (ball_subset_closedBall hu)))
        (by rw [LinearIsometryEquiv.image_ball, map_zero])
    have h3 : T '' (S '' ball 0 (1 / 2)) = S '' ball 0 (1 / 2) := by
      have hA0 : ∀ B : E3 ≃ₗᵢ[ℝ] E3, B '' ball 0 (1 / 2) = ball 0 (1 / 2) := fun B => by
        rw [LinearIsometryEquiv.image_ball, map_zero]
      conv_lhs => rw [← hA0 A, image_image, image_image]
      simp only [hT]
      conv_rhs => rw [← hA0 A', image_image]
    simp only [Diffeomorph.coe_trans, image_comp]
    rw [h1, hΨball, image_compl_eq (f := T) T.bijective, h3, ← h2,
      image_compl_eq (f := M'.symm) M'.symm.bijective]
    congr 1
    rw [← image_comp]
    exact (image_congr fun y _ => M'.symm_apply_apply y).trans (image_id _)

end HandleCalculus.Calculus

end
