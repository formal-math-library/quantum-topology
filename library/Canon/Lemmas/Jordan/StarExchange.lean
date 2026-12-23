/-
Stars of arcs with the same feet on a Jordan curve.
-/
import Canon.Lemmas.Jordan.PlaneSchoenflies
import Canon.Lemmas.MarkedSurface.GeneralPosition.Cone

/-!
# Exchanging two stars inside a Jordan curve

A star inside a Jordan curve consists of finitely many arcs, its legs, from an inner point, its
centre, to different points of the curve, its feet; the legs run inside the curve and meet in the
centre only. Two stars with the same feet are carried onto each other by a homeomorphism of the
plane that moves only points inside the curve. A star with one leg is an arc that is attached to the
curve, and one with two legs is a crosscut with a marked point.

## Main results

* `Jordan.IsJordanCurve.exists_homeomorph_star`
-/

open Set Metric

namespace Jordan

variable {ι : Type*} [Finite ι] {J : Set ℂ} {c c' : ℂ} {q : ι → ℂ} {a a' : ι → Set ℂ}

/-- **Exchanging two stars.** Two stars inside a Jordan curve with the same feet are carried onto
each other by a homeomorphism of the plane which fixes all points that are not inside the curve. -/
theorem IsJordanCurve.exists_homeomorph_star (hJ : IsJordanCurve J) (hq : ∀ j, q j ∈ J)
    (hinj : Function.Injective q) (hc : c ∈ inside J) (ha : ∀ j, IsArc (a j) c (q j))
    (hsub : ∀ j, a j ⊆ inside J ∪ {q j}) (hd : ∀ i j, i ≠ j → a i ∩ a j = {c})
    (hc' : c' ∈ inside J) (ha' : ∀ j, IsArc (a' j) c' (q j))
    (hsub' : ∀ j, a' j ⊆ inside J ∪ {q j}) (hd' : ∀ i j, i ≠ j → a' i ∩ a' j = {c'}) :
    ∃ H : ℂ ≃ₜ ℂ, (∀ z, z ∉ inside J → H z = z) ∧ H c = c' ∧ ∀ j, H '' a j = a' j := by
  obtain ⟨Φ, hΦ⟩ := hJ.exists_homeomorph_image_eq_sphere
  have hin : Φ '' inside J = ball 0 1 := by rw [← inside_image, hΦ, inside_sphere one_pos]
  have hball : ∀ z, z ∈ inside J ↔ ‖Φ z‖ < 1 := fun z => by
    rw [← mem_ball_zero_iff, ← hin, Φ.injective.mem_set_image]
  have hone : ∀ j, ‖Φ (q j)‖ = 1 := fun j => by
    rw [← mem_sphere_zero_iff_norm, ← hΦ]
    exact mem_image_of_mem Φ (hq j)
  have himg : ∀ (A B : ℂ ≃ₜ ℂ) (S : Set ℂ), A.trans B '' S = B '' (A '' S) := fun A B S =>
    (image_image B A S).symm
  -- each of the two stars is the image of the radii to the feet
  have key : ∀ (c : ℂ) (a : ι → Set ℂ), c ∈ inside J → (∀ j, IsArc (a j) c (q j)) →
      (∀ j, a j ⊆ inside J ∪ {q j}) → (∀ i j, i ≠ j → a i ∩ a j = {c}) →
      ∃ H : ℂ ≃ₜ ℂ, (∀ z, z ∉ inside J → H z = Φ z) ∧ H c = 0 ∧
        ∀ j, H '' a j = segment ℝ 0 (Φ (q j)) := by
    intro c a hc ha hsub hd
    obtain ⟨T, hT, hTc⟩ := exists_homeomorph_center ((hball c).1 hc)
    have hTq : ∀ j, T (Φ (q j)) = Φ (q j) := fun j => hT _ (hone j).ge
    have hTball : ∀ z, ‖z‖ < 1 → ‖T z‖ < 1 := fun z hz => by
      by_contra h
      rw [T.injective (hT _ (not_lt.1 h))] at h
      exact h hz
    obtain ⟨K, hK, hK0, hKa⟩ := MarkedSurface.exists_homeomorph_cone (fun j => Φ (q j)) hone
      (Φ.injective.comp hinj) (fun j => Φ.trans T '' a j)
      (fun j => by
        have h := (ha j).image (Φ.trans T).continuous.continuousOn (Φ.trans T).injective.injOn
        rwa [Homeomorph.trans_apply, Homeomorph.trans_apply, hTc, hTq] at h)
      (fun j => by
        rintro _ ⟨z, hz, rfl⟩
        rcases hsub j hz with h | rfl
        · exact Or.inl (mem_ball_zero_iff.2 (hTball _ ((hball z).1 h)))
        · exact Or.inr (hTq j))
      fun i j hij => by
        rw [← image_inter (Φ.trans T).injective, hd i j hij, image_singleton,
          Homeomorph.trans_apply, hTc]
    refine ⟨(Φ.trans T).trans K.symm, fun z hz => ?_, ?_, fun j => ?_⟩
    · have h1 : 1 ≤ ‖Φ z‖ := not_lt.1 fun h => hz ((hball z).2 h)
      simp only [Homeomorph.trans_apply]
      rw [K.symm_apply_eq, hT _ h1, hK _ h1]
    · simp only [Homeomorph.trans_apply]
      rw [hTc, K.symm_apply_eq, hK0]
    · rw [himg, ← hKa j]
      exact K.toEquiv.symm_image_image _
  obtain ⟨H, hH, hHc, hHa⟩ := key c a hc ha hsub hd
  obtain ⟨H', hH', hHc', hHa'⟩ := key c' a' hc' ha' hsub' hd'
  refine ⟨H.trans H'.symm, fun z hz => ?_, ?_, fun j => ?_⟩
  · rw [Homeomorph.trans_apply, H'.symm_apply_eq, hH z hz, hH' z hz]
  · rw [Homeomorph.trans_apply, hHc, H'.symm_apply_eq, hHc']
  · rw [himg, hHa, ← hHa']
    exact H'.toEquiv.symm_image_image _

end Jordan
