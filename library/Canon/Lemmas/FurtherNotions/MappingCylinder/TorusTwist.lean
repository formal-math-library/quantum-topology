/-
The Dehn twist of the Clifford torus in the quantum representation by mapping cylinders.
-/
import Canon.Lemmas.FurtherTheory.TwistEigenvalue.CoreTwist
import Canon.Lemmas.FurtherNotions.MappingCylinder.Extension
import Canon.Lemmas.WRT.CliffordShear

/-!
# The Dehn twist of the Clifford torus

The Clifford torus cuts the 3-sphere into two solid tori.  The Dehn twist along the meridian of the
first solid torus extends over it, and turns the framing of its core by one full twist.

## Main results

* `FurtherNotions.MappingCylinder.exists_twist_eigenvalue`: the twist in the quantum representation.
-/

open scoped Manifold ContDiff
open BordismB Function Set Skein WRT WRT.Clifford FurtherTheory.TwistEigenvalue

noncomputable section

namespace FurtherNotions.MappingCylinder

variable {s : HeegaardSplitting Surface.torusOrientation 1} {p : ℕ} {A : ℂˣ}
  {ρ : Surface.Mod Surface.torusOrientation (∅ : Set (Circle × Circle)) →*
    (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A) ⧸
      Subgroup.center (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A)}

/-- **The Dehn twist along the meridian of the first solid torus** fixes the vector of the empty
link and multiplies that of the core by `-A⁻³`. -/
theorem exists_twist_eigenvalue (hl : s.lower = lower) (hb : s.bicollar = Clifford.bicollar)
    (h : IsBHMVRepresentation s p A ρ)
    {f : Surface.diffeoGroup Surface.torusOrientation (∅ : Set (Circle × Circle))}
    (hf : ∀ a b, (f : Circle × Circle ≃ₜ Circle × Circle) (a, b) = (a, b * a)) :
    ∃ T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A, ρ (QuotientGroup.mk f) = QuotientGroup.mk T ∧
      T (BHMVSpace.ofLink s ℂ A ∅) = BHMVSpace.ofLink s ℂ A ∅ ∧
      T (skeinOperator s ℂ A (curveClass Surface.torusOrientation ℂ A (torusCurve 1 0))
          (BHMVSpace.ofLink s ℂ A ∅)) =
        (((-(A ^ 3)) ^ (-1 : ℤ) : ℂˣ) : ℂ) •
          skeinOperator s ℂ A (curveClass Surface.torusOrientation ℂ A (torusCurve 1 0))
            (BHMVSpace.ofLink s ℂ A ∅) := by
  have hu := upper_eq s hl hb
  have hmem : ∀ x, x ∉ s.upper ↔ normSq₂ (x : EuclideanSpace ℝ (Fin 4)) ≤ 1 / 2 := fun x => by
    rw [hu, mem_upper_iff, not_lt]
  have hne : ∀ x ∉ s.upper, coord₁ (x : EuclideanSpace ℝ (Fin 4)) ≠ 0 := fun x hx => by
    have h1 := (hmem x).1 hx
    have h2 := normSq_add x
    exact (normSq₁_pos_iff _).1 (by linarith)
  have ho : ∀ x ∉ s.upper, s.orientation.PreservesAt s.orientation (coreTwist 1) x := fun x hx => by
    rcases Manifold.eq_sphereOrientation_or_eq_neg 3 (by norm_num) s.orientation with h | h
    · exact h ▸ preservesAt_coreTwist 1 (hne x hx)
    · exact h ▸ Manifold.Orientation.preservesAt_neg_neg_iff.2 (preservesAt_coreTwist 1 (hne x hx))
  obtain ⟨T, hT, hTL⟩ := exists_forall_apply_eq (Φ := coreTwist 1) h.2.2 (f := f)
    (fun x hx => ⟨isLocalDiffeomorphAt_coreTwist 1 (hne x hx), ho x hx⟩)
    ⟨fun x hx => (hmem _).2 ((normSq₂_coreTwist 1 x).trans_le ((hmem x).1 hx)),
      fun x _ y _ h => by
        have h := congrArg (coreTwist (-1)) h
        rwa [coreTwist_coreTwist, coreTwist_coreTwist, neg_add_cancel, coreTwist_zero,
          coreTwist_zero] at h,
      fun x hx => ⟨coreTwist (-1) x, (hmem _).2 ((normSq₂_coreTwist _ x).trans_le ((hmem x).1 hx)),
        by rw [coreTwist_coreTwist, add_neg_cancel, coreTwist_zero]⟩⟩
    ⟨1, one_pos, fun x t _ _ => by
      rw [hb, coreTwist_bicollar, zpow_one]
      exact congrArg (fun y => Clifford.bicollar (y, t)) (hf x.1 x.2).symm⟩
  have hab : (0 : ℝ) < 1 := one_pos
  obtain ⟨K, hK, e⟩ := collarAction_curveClass_mk_empty (R := ℂ) s hb A
    (isCoprime_one_left : IsCoprime 1 (0 : ℤ)) hab
  obtain ⟨K', hK', e'⟩ := collarAction_curveClass_mk_empty (R := ℂ) s hb A
    (isCoprime_one_left : IsCoprime 1 (1 : ℤ)) hab
  refine ⟨T, hT, hTL ∅ ∅ (by simp), ?_⟩
  have hKK' : Subtype.val '' (K' : Set s.lower) =
      coreTwist 1 '' (Subtype.val '' (K : Set s.lower)) := by
    rw [hK, hK', image_image, image_image, image_image]
    ext x
    constructor
    · rintro ⟨⟨_, t⟩, ⟨⟨z, rfl⟩, ht⟩, rfl⟩
      refine ⟨((z, 1), t), ⟨⟨z, by simp⟩, ht⟩, ?_⟩
      exact (coreTwist_bicollar 1 _ _ _).trans (by simp [collar])
    · rintro ⟨⟨_, t⟩, ⟨⟨z, rfl⟩, ht⟩, rfl⟩
      refine ⟨((z, z), t), ⟨⟨z, by simp⟩, ht⟩, ?_⟩
      exact ((coreTwist_bicollar 1 _ _ _).trans (by simp [collar])).symm
  have h1 := skeinOperator_torusCurve_one_mk_empty (R := ℂ) s hl hb A 1
  have h2 : ∀ q : ℤ, skeinOperator s ℂ A (curveClass Surface.torusOrientation ℂ A (torusCurve 1 q))
      (BHMVSpace.ofLink s ℂ A ∅) = BHMVSpace.mk s ℂ A (BHMVSpace.collarAction s ℂ A
        (curveClass Surface.torusOrientation ℂ A (torusCurve 1 q))
          (SkeinModule.mk s.lowerOrientation ℂ A ∅)) := fun q => s.skeinOperator_mk ℂ A _ _
  refine Eq.trans ?_ h1
  rw [h2, e]
  refine (hTL K K' hKK').trans ?_
  exact ((h2 1).trans (congrArg (BHMVSpace.mk s ℂ A) e')).symm

end FurtherNotions.MappingCylinder
