/-
The homeomorphism of the product with the interval given by a family of homeomorphisms.
-/
import Canon.Lemmas.FurtherProofs.DiscPair.Proofs.OnePointFamily
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Shell.Proofs.Collar

/-!
# Level preserving homeomorphisms

A continuous family of homeomorphisms of a compact Hausdorff space is a homeomorphism of its product
with the unit interval which preserves the levels.  On the shell of the four-ball it carries surfaces
to surfaces whose levels correspond.

## Main definitions and results

* `FurtherProofs.HaydenSundberg.familyMap`: the homeomorphism.
* `FurtherProofs.HaydenSundberg.Carries.attach_family`: surfaces whose levels correspond.
* `FurtherProofs.HaydenSundberg.Carries.attach_collar`: surfaces that become products.
-/

open Set Metric

noncomputable section

namespace FurtherProofs.HaydenSundberg

open DiscPair (IsFamily)

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
private abbrev B4 := closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The homeomorphism of the product with the interval that is `Θ t` in the level `t`. -/
def familyMap {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {Θ : unitInterval → X ≃ₜ X} (h : IsFamily Θ) : X × unitInterval ≃ₜ X × unitInterval where
  toFun p := (Θ p.2 p.1, p.2)
  invFun p := ((Θ p.2).symm p.1, p.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := (h.comp continuous_swap).prodMk continuous_snd
  continuous_invFun := (h.symm.comp continuous_swap).prodMk continuous_snd

variable {Θ : unitInterval → S3 ≃ₜ S3} {A A' : Set (S3 × ℝ)} {K K' : Set S3} {T T' : Set B4}

/-- **Levels that correspond under a family of homeomorphisms.** -/
theorem Carries.attach_family (hΘ : IsFamily Θ)
    (h : ∀ (t : unitInterval) (u : S3), (u, (t : ℝ)) ∈ A ↔ (Θ t u, (t : ℝ)) ∈ A')
    (hT : Carries (Θ 1) T T') :
    Carries (Θ 0) (HaydenSundberg.attach A T) (HaydenSundberg.attach A' T') :=
  hT.attach (familyMap hΘ) (fun _ => rfl) (fun _ => rfl) fun p => h p.2 p.1

/-- **Levels that become constant.**  A surface that a family of homeomorphisms carries to the product
of `K'` is absorbed by a collar. -/
theorem Carries.attach_collar (hΘ : IsFamily Θ)
    (h : ∀ (t : unitInterval) (u : S3), (u, (t : ℝ)) ∈ A ↔ Θ t u ∈ K') (hK : Θ 1 '' K = K')
    (hT : Carries (Θ 1) T T') :
    Carries (Θ 0) (HaydenSundberg.attach A (HaydenSundberg.attach (K ×ˢ univ) T))
      (HaydenSundberg.attach (K' ×ˢ univ) T') := by
  have h1 : Carries (Θ 1) (HaydenSundberg.attach (K ×ˢ univ) T)
      (HaydenSundberg.attach (K' ×ˢ univ) T') :=
    hT.attach ((Θ 1).prodCongr (Homeomorph.refl _)) (fun _ => rfl) (fun _ => rfl) fun p => by
      rw [← hK]
      exact and_congr_left' (Θ 1).injective.mem_set_image.symm
  have h2 := h1.attach_family hΘ (A := A) (A' := K' ×ˢ univ) fun t u => by
    rw [h, mem_prod, and_iff_left (mem_univ _)]
  exact (h2.trans (IsCollared.carries ⟨T', .refl _⟩)).congr fun _ => rfl

end FurtherProofs.HaydenSundberg
