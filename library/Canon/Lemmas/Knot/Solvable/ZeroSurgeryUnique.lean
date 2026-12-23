/-
The zero surgery on a knot in the 3-sphere does not depend on the tube.
-/
import Canon.Lemmas.Knot.ClaspCurve
import Canon.Lemmas.Knot.MeridianPair
import Canon.Lemmas.Knot.SphereFramingLinking
import Canon.Lemmas.Knot.TubeAmbientSphere
import Canon.Lemmas.Manifold3.DehnSurgeryTube
import Canon.Lemmas.Manifold3.DehnSurgeryUnique

/-!
# The zero surgery on a knot

A zero-framed tube of a knot in the 3-sphere either preserves orientation or becomes a tube that
does when its discs are mirrored, which keeps the zero surgery.  Two zero-framed tubes that
preserve orientation correspond under a diffeomorphism of the sphere.

* `Knot.Tube.exists_preservesOrientation_of_isZeroFramed`: an oriented zero-framed tube with the
  same zero surgery.
* `Knot.Tube.nonempty_homeomorph_of_isZeroFramed`: the zero surgery is unique.
-/

open scoped Manifold ContDiff
open Metric

namespace Knot

namespace Tube

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- A zero-framed tube of a knot in the 3-sphere can be exchanged for one that preserves
orientation, has the parallel at linking number `0` and gives the same zero surgeries. -/
theorem exists_preservesOrientation_of_isZeroFramed {T : Tube K} (hT : T.IsZeroFramed) :
    ∃ A : Tube K, A.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      (∀ i, (A.corePair i).sphereLinkingNumber 0 1 = 0) ∧
      ∀ (M : Type) [TopologicalSpace M],
        Manifold3.IsDehnSurgery T (fun _ => 0) (fun _ => 1) M →
          Manifold3.IsDehnSurgery A (fun _ => 0) (fun _ => 1) M := by
  have hlink : ∀ {A : Tube K}, A.IsZeroFramed →
      ∀ i, (A.corePair i).sphereLinkingNumber 0 1 = 0 := fun {A} hA i =>
    (A.abelianization_parallel_eq_one_iff i (A.parallelLoop i) fun _ => rfl).1 (hA i)
  obtain ⟨ε, hε, -, hm, -⟩ := T.exists_sign_frameDet_sphereLinkingNumber 0
  rcases hε with rfl | rfl
  · refine ⟨T, ?_, hlink hT, fun _ _ h => h⟩
    rw [preservesOrientation_sphere_iff_sphereLinkingNumber_meridianPair]
    intro i
    rw [Subsingleton.elim i 0, hm]
  · refine ⟨T.conj, ?_, hlink ((isZeroFramed_conj_iff T).2 hT), fun M _ h =>
      (Manifold3.isDehnSurgery_iff_of_conj (fun i t w => T.conj_apply i t w) _ _ M).2
        (by simpa using h)⟩
    rw [preservesOrientation_sphere_iff_sphereLinkingNumber_meridianPair]
    intro i
    rw [Subsingleton.elim i 0, meridianPair_conj, Link.sphereLinkingNumber_reorient, hm]
    simp

/-- **The zero surgery on a knot does not depend on the tube.**  The results of the surgeries
along two zero-framed tubes of a knot in the 3-sphere, with coefficient `0`, are homeomorphic. -/
theorem nonempty_homeomorph_of_isZeroFramed {T T' : Tube K} (hT : T.IsZeroFramed)
    (hT' : T'.IsZeroFramed) {M M' : Type} [TopologicalSpace M] [TopologicalSpace M']
    (hM : Manifold3.IsDehnSurgery T (fun _ => 0) (fun _ => 1) M)
    (hM' : Manifold3.IsDehnSurgery T' (fun _ => 0) (fun _ => 1) M') : Nonempty (M ≃ₜ M') := by
  obtain ⟨A, hA, hA0, hAM⟩ := exists_preservesOrientation_of_isZeroFramed hT
  obtain ⟨B, hB, hB0, hBM⟩ := exists_preservesOrientation_of_isZeroFramed hT'
  obtain ⟨Ξ, -, hΞ⟩ :=
    A.exists_diffeomorph_of_sphereLinkingNumber_eq B hA hB fun i => by rw [hA0, hB0]
  have himage : ∀ (i : Fin 1) (D : Set ℂ), D ⊆ closedBall 0 1 →
      ∀ x, Ξ.toHomeomorph x ∈ B i '' (Set.univ ×ˢ D) ↔ x ∈ A i '' (Set.univ ×ˢ D) := by
    intro i D hD x
    constructor
    · rintro ⟨⟨t, w⟩, hw, e⟩
      refine ⟨(t, w), hw, Ξ.toHomeomorph.injective ?_⟩
      rw [← e]
      exact hΞ i t w (mem_closedBall_zero_iff.1 (hD hw.2))
    · rintro ⟨⟨t, w⟩, hw, rfl⟩
      exact ⟨(t, w), hw, (hΞ i t w (mem_closedBall_zero_iff.1 (hD hw.2))).symm⟩
  have hs : Manifold3.IsDehnSurgery B (fun _ => 0) (fun _ => 1) M :=
    (hAM M hM).of_ambient_homeomorph Ξ.toHomeomorph
      (fun x => by simp only [openTube, Set.mem_iUnion, himage _ _ ball_subset_closedBall])
      (fun i x => himage i _ sphere_subset_closedBall x)
      fun i u => (hΞ i _ _ (by simp)).symm
  exact hs.nonempty_homeomorph (hBM M' hM')

end Tube

end Knot
