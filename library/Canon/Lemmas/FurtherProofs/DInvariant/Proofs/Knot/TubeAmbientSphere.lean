import Canon.Lemmas.Manifold3.OrientedSurgeryTwist
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Knot.TubeAmbient
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Knot.TubeFraming

/-!
# Uniqueness of framed tubes in the 3-sphere

Two tubes `A` and `B` of a link in the 3-sphere that preserve orientation differ by a twist and an
orientation-preserving diffeomorphism of the sphere
(`FurtherProofs.DInvariant.Knot.Tube.exists_diffeomorph_twist`), and the number of twists on a
component is the difference of the linking numbers of the component with its parallels in `B` and in
`A` (`FurtherProofs.DInvariant.Knot.Tube.exists_diffeomorph_twist_sphere`). In particular two such
tubes whose parallels have the same linking numbers with the components, two tubes for the same
framing of the link, correspond under an orientation-preserving diffeomorphism of the sphere on
their solid tori
(`FurtherProofs.DInvariant.Knot.Tube.exists_diffeomorph_of_sphereLinkingNumber_eq`). -/

open scoped Manifold ContDiff

open Metric

namespace FurtherProofs.DInvariant.Knot.Tube

open _root_.Knot _root_.Knot.Tube

open FurtherProofs.DInvariant

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

open _root_.FundamentalGroup in
/-- Two orientation-preserving tubes of a link in the 3-sphere whose solid tori correspond, as
parametrized, under a homeomorphism of the sphere have parallels with the same linking numbers
with the components. -/
theorem sphereLinkingNumber_corePair_eq_of_homeomorph {A B : Tube L}
    (hA : A.PreservesOrientation (Manifold.sphereOrientation 3))
    (hB : B.PreservesOrientation (Manifold.sphereOrientation 3))
    (Ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hΞ : ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → Ξ (A i (t, w)) = B i (t, w)) (i : Fin n) :
    (B.corePair i).sphereLinkingNumber 0 1 = (A.corePair i).sphereLinkingNumber 0 1 := by
  have hL : ∀ t, Ξ (L i t) = L i t := fun t => by
    have h := hΞ i t 0 (by simp)
    rwa [A.core, B.core] at h
  have hmem : ∀ x, x ∈ (Set.range (L i))ᶜ ↔ Ξ x ∈ (Set.range (L i))ᶜ := by
    intro x
    refine not_congr ⟨?_, ?_⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t, (hL t).symm⟩
    · rintro ⟨t, ht⟩
      exact ⟨t, Ξ.injective (by rw [hL, ht])⟩
  let h : ↥(Set.range (L i))ᶜ ≃ₜ ↥(Set.range (L i))ᶜ := Ξ.subtype hmem
  let e : FundamentalGroup ↥(Set.range (L i))ᶜ (A.framingBase i) ≃*
      FundamentalGroup ↥(Set.range (L i))ᶜ (h (A.framingBase i)) :=
    MulEquiv.ofBijective (FundamentalGroup.map (h : C(↥(Set.range (L i))ᶜ, ↥(Set.range (L i))ᶜ)) _)
      (FundamentalGroup.map_homeomorph_bijective h _)
  let l : Path (h (A.framingBase i)) (h (A.framingBase i)) := (A.parallelLoop i).map h.continuous
  let μ : Path (h (A.framingBase i)) (h (A.framingBase i)) := (A.meridianLoop i).map h.continuous
  have hlp : ∀ s : unitInterval, (l s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      B i (2 * Real.pi * s, 1) := fun s => hΞ i _ 1 (by simp)
  have hμp : ∀ s : unitInterval, (μ s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      B i (0, Complex.exp (2 * Real.pi * s * Complex.I)) := fun s => by
    refine hΞ i 0 _ ?_
    have e1 : (2 * (Real.pi : ℂ) * ((s : ℝ) : ℂ) * Complex.I) =
        ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [e1, Complex.norm_exp_ofReal_mul_I]
  have hdetA := (preservesOrientation_sphere_iff A).1 hA i (0, 0)
  have hdetB := (preservesOrientation_sphere_iff B).1 hB i (0, 0)
  have h1 : Abelianization.of (fromPath (Path.Homotopic.Quotient.mk l)) =
      e.abelianizationCongr
        (Abelianization.of (fromPath (Path.Homotopic.Quotient.mk (A.parallelLoop i)))) := by
    rw [abelianizationCongr_of]
    rfl
  have h2 : Abelianization.of (fromPath (Path.Homotopic.Quotient.mk μ)) =
      e.abelianizationCongr
        (Abelianization.of (fromPath (Path.Homotopic.Quotient.mk (A.meridianLoop i)))) := by
    rw [abelianizationCongr_of]
    rfl
  have key : ∀ a : ℤ, (B.corePair i).sphereLinkingNumber 0 1 = a ↔
      (A.corePair i).sphereLinkingNumber 0 1 = a := by
    intro a
    rw [← B.abelianization_eq_meridian_zpow_iff_of_frameDet_pos i hdetB l μ hlp hμp a,
      ← A.abelianization_eq_meridian_zpow_iff_of_frameDet_pos i hdetA (A.parallelLoop i)
        (A.meridianLoop i) (fun _ => rfl) (fun _ => rfl) a, h1, h2, ← map_zpow,
      (MulEquiv.injective _).eq_iff]
  exact (key _).2 rfl

/-- **Uniqueness of tubes in the 3-sphere, ambient form.**  Let `A` and `B` be tubes of the same
link in the 3-sphere that preserve orientation.  An orientation-preserving diffeomorphism of the
sphere carries the solid tori of `A`, twisted on each component by the difference of the linking
numbers of the component with its parallel in `B` and in `A`, onto the solid tori of `B`, as
parametrized. -/
theorem exists_diffeomorph_twist_sphere (A B : Tube L)
    (hA : A.PreservesOrientation (Manifold.sphereOrientation 3))
    (hB : B.PreservesOrientation (Manifold.sphereOrientation 3)) :
    ∃ Ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Ξ ∧
      ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 →
        Ξ (A.twist (fun i => (B.corePair i).sphereLinkingNumber 0 1 -
          (A.corePair i).sphereLinkingNumber 0 1) i (t, w)) = B i (t, w) := by
  obtain ⟨S, G, k, ε, Ξ, -, hG, hAG, hε, hΞo, hΞ⟩ := A.exists_diffeomorph_twist B
  have hε' : ∀ i, ε i = true := fun i =>
    (hε i).2 fun t => coreDet_pos_of_preservesOrientation hA hB i (hG i) (hAG i) t
  have hΞ' : ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → Ξ (A.twist k i (t, w)) = B i (t, w) := by
    intro i t w hw
    have h := hΞ i t w hw
    rw [hε' i] at h
    exact h
  have hA' : (A.twist k).PreservesOrientation (Manifold.sphereOrientation 3) := fun i =>
    twist_preserves k (hA i)
  have hk : k = fun i => (B.corePair i).sphereLinkingNumber 0 1 -
      (A.corePair i).sphereLinkingNumber 0 1 := funext fun i => by
    have h1 := sphereLinkingNumber_corePair_eq_of_homeomorph hA' hB Ξ.toHomeomorph hΞ' i
    rw [sphereLinkingNumber_corePair_twist_of_preservesOrientation hA k i] at h1
    linarith
  rw [← hk]
  exact ⟨Ξ, hΞo _, hΞ'⟩

/-- **Uniqueness of framed tubes in the 3-sphere.**  Two tubes of a link in the 3-sphere that
preserve orientation and whose parallels have the same linking numbers with the components
correspond under an orientation-preserving diffeomorphism of the sphere on their solid tori, as
parametrized. -/
theorem exists_diffeomorph_of_sphereLinkingNumber_eq (A B : Tube L)
    (hA : A.PreservesOrientation (Manifold.sphereOrientation 3))
    (hB : B.PreservesOrientation (Manifold.sphereOrientation 3))
    (h : ∀ i, (A.corePair i).sphereLinkingNumber 0 1 = (B.corePair i).sphereLinkingNumber 0 1) :
    ∃ Ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Ξ ∧
      ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → Ξ (A i (t, w)) = B i (t, w) := by
  obtain ⟨Ξ, hΞo, hΞ⟩ := A.exists_diffeomorph_twist_sphere B hA hB
  refine ⟨Ξ, hΞo, fun i t w hw => ?_⟩
  have h1 := hΞ i t w hw
  rw [twist_apply, h i, sub_self] at h1
  simpa using h1

end FurtherProofs.DInvariant.Knot.Tube
