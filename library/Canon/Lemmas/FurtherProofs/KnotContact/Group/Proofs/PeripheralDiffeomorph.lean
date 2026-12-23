/-
Homeomorphisms of the sphere that are smooth near a knot.
-/
import Canon.Bridge.Proofs.Export.Manifold.RegularIsotopy
import Canon.Bridge.Proofs.Kirby.SphereDiffeo
import Canon.Bridge.Proofs.Knot.CircleTube
import Canon.Lemmas.Manifold.Orientation.CollarTwist

/-!
# Diffeomorphisms from homeomorphisms that respect tubes

A homeomorphism of the sphere that carries a tube of a knot to a tube of another knot in coordinates
is smooth near the knot.  So it may be replaced by a diffeomorphism that agrees with it near the
knot.  If both tubes preserve orientation, the diffeomorphism does, and the knots are isotopic.

## Main results

* `Knot.Tube.exists_diffeomorph_of_homeomorph`: the diffeomorphism.
* `Knot.Tube.isotopicB_of_diffeomorph`: the isotopy.
-/

open Metric Set
open scoped Manifold ContDiff Topology

namespace Knot.Tube

variable {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- A homeomorphism of the sphere that is smooth on a tube in coordinates may be replaced by a
diffeomorphism that agrees with it on a narrower tube. -/
theorem exists_diffeomorph_of_homeomorph (T : Tube K) (T' : Tube K')
    (F : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hF : ∀ t w, ‖w‖ ≤ 1 → F (T 0 (t, w)) = T' 0 (t, w)) :
    ∃ Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ∀ t w, ‖w‖ ≤ 1 / 2 → Φ (T 0 (t, w)) = T' 0 (t, w) := by
  set A : Set (Circle × ℂ) := univ ×ˢ closedBall 0 (1 / 2)
  have hA : IsCompact (T.circleTube 0 '' A) := (isCompact_univ.prod
    (isCompact_closedBall _ _)).image (T.isOpenEmbedding_circleTube 0).continuous
  have hreg : ∀ x ∈ T.circleTube 0 '' A, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F x := by
    rintro _ ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩
    refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (T.isLocalDiffeomorph_circleTube 0 _)
      (T'.isLocalDiffeomorph_circleTube 0 _) ?_
    have h : ‖w‖ < 1 := (mem_closedBall_zero_iff.1 hw).trans_lt (by norm_num)
    filter_upwards [continuous_snd.norm.continuousAt.eventually_lt_const h] with u hu
    exact hF _ _ hu.le
  obtain ⟨φ, -, ⟨S, -, hS, hφ⟩, h⟩ := Export.Manifold3.exists_homotopicWith_regular F
    isCompact_univ hA.isClosed hreg isOpen_univ (subset_univ _)
  have h1 : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (F ∘ φ) := fun x => h x (.inl (mem_univ x))
  refine ⟨h1.diffeomorphOfBijective (F.bijective.comp φ.bijective), fun t w hw => ?_⟩
  have h2 : φ (T 0 (t, w)) = T 0 (t, w) := hφ fun h3 => (hS h3).2
    ⟨(Circle.exp t, w), ⟨mem_univ _, mem_closedBall_zero_iff.2 hw⟩, T.circleTube_exp 0 t w⟩
  exact (congrArg F h2).trans (hF t w (hw.trans (by norm_num)))

/-- A diffeomorphism of the sphere that carries a positive tube to a positive tube in coordinates
preserves orientation, so the knots are isotopic. -/
theorem isotopicB_of_diffeomorph (T : Tube K) (T' : Tube K')
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hT' : T'.PreservesOrientation (Manifold.sphereOrientation 3))
    (Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hΦ : ∀ t w, ‖w‖ ≤ 1 / 2 → Φ (T 0 (t, w)) = T' 0 (t, w)) : K.IsotopicB K' := by
  have h1 : Φ ∘ T 0 =ᶠ[𝓝 (0 : ℝ × ℂ)] T' 0 := by
    have h : ‖(0 : ℝ × ℂ).2‖ < 1 / 2 := by simp
    filter_upwards [continuous_snd.norm.continuousAt.eventually_lt_const h] with u hu
    exact hΦ _ _ hu.le
  have h2 : (Manifold.sphereOrientation 3).PreservesAt (Manifold.sphereOrientation 3) Φ (T 0 0) :=
    (hT 0 0).of_comp_right ((hT' 0 0).congr_of_eventuallyEq h1.symm)
      (Φ.contMDiff.mdifferentiable (by simp) _) ((T.contMDiff_self 0).mdifferentiable (by simp) _)
  have h3 : K.mapDiffeo Φ = K' := by
    ext i t
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [Link.mapDiffeo_apply, ← T.core, ← T'.core, hΦ _ _ (by simp)]
  have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Subtype.preconnectedSpace (isPreconnected_sphere
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 1)
  refine (h3 ▸ K.isotopicB_mapDiffeo_sphere Φ fun x => ?_).symm
  exact h2.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) isPreconnected_univ
    (fun y _ => Φ.isLocalDiffeomorph y) (mem_univ _) (mem_univ x)

end Knot.Tube
