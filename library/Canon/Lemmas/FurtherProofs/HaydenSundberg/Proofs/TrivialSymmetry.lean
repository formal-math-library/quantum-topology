/-
Diffeomorphisms of a hyperbolic knot that induce the identity of its group.
-/
import Canon.Knot.BallSurface
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.ExteriorIsotopy.Isotopy
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.NearKnot.Inner
import Canon.Lemmas.FurtherProofs.SmoothIsotopy.Proofs.Chart

/-!
# Diffeomorphisms of a hyperbolic knot with trivial action on its group

A diffeomorphism of the 3-sphere that keeps a hyperbolic knot and induces the identity of its group
up to a path is joined to the identity by a smooth family of diffeomorphisms that keep the knot.

## Main results

* `FurtherProofs.HaydenSundberg.exists_isotopy_of_isRealizedBy_id`
* `FurtherProofs.HaydenSundberg.hasTrivialSymmetryGroup_of_isRealizedBy_id`
-/

open scoped Manifold ContDiff Topology
open Set Metric Knot FundamentalGroup

noncomputable section

namespace FurtherProofs.HaydenSundberg

/-- The 3-sphere. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- An isotopy with support off a set keeps the set. -/
theorem exists_pairIsotopy_of_isIsotopicToIdIn {S : Set S3} {f : S3 → S3}
    (hf : Canon.IsIsotopicToIdIn (𝓡 3) Sᶜ f) : ∃ Φ, IsPairIsotopy S Φ ∧ Φ 1 = f := by
  obtain ⟨Φ, hΦ, hΦs, h0, h1, D, -, hDS, hD⟩ := hf
  exact ⟨Φ, ⟨hΦ, hΦs, h0, fun t => (image_congr fun x hx => hD t x fun h => hDS h hx).trans
    (image_id S)⟩, h1⟩

/-- A diffeomorphism of the 3-sphere that keeps a hyperbolic knot and induces the identity of its
group up to a path is joined to the identity by a smooth family of diffeomorphisms that keep the
knot. -/
theorem exists_isotopy_of_isRealizedBy_id {K : Link (𝓡 3) S3 1} (hK : K.IsHyperbolic)
    {f : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} (hf : f '' K.carrier = K.carrier)
    {h : C(K.complement, K.complement)} (hh : ∀ x, (h x : S3) = f x) {x : K.complement}
    (hx : IsRealizedBy (MonoidHom.id (FundamentalGroup K.complement x)) h) :
    ∃ ψ : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × S3 => ψ p.1 p.2) ∧
      ψ 0 = Diffeomorph.refl (𝓡 3) _ ∞ ∧ ψ 1 = f ∧ ∀ t, ψ t '' K.carrier = K.carrier := by
  obtain ⟨Φ, g, h', hΦ, hΦg, hg, hh', hx'⟩ := exists_pairIsotopy_of_isRealizedBy_id
    (fun _ hT _ => conj_parallelClass_ne_inv_of_isHyperbolic hK hT) hf hh hx
  obtain ⟨χ, hχ, N, hN, hgχ⟩ := exists_pairIsotopy_isIsotopicToIdRel hg hh' hx'
  obtain ⟨Ψ, hΨ, hΨ1⟩ := exists_pairIsotopy_of_isIsotopicToIdIn
    (SmoothIsotopy.isIsotopicToIdIn_sphere ⟨_, K.apply_mem_carrier 0 0⟩ K.isClosed_carrier hN _ hgχ)
  have hall := (hΨ.trans hχ).trans hΦ
  refine ⟨_, hall.contMDiff, Diffeomorph.ext hall.zero, Diffeomorph.ext fun y => ?_, hall.image_eq⟩
  show Φ 1 (χ 1 (Ψ 1 y)) = f y
  rw [hΨ1, ← hΦg]
  exact congrArg _ ((χ 1).apply_symm_apply _)

/-- A hyperbolic knot has trivial symmetry group if every diffeomorphism that keeps it induces the
identity of its group up to a path. -/
theorem hasTrivialSymmetryGroup_of_isRealizedBy_id {K : Link (𝓡 3) S3 1} (hK : K.IsHyperbolic)
    (H : ∀ f : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3, f '' K.carrier = K.carrier →
      ∀ f₀ : C(K.complement, K.complement), (∀ x, (f₀ x : S3) = f x) →
      ∀ x, IsRealizedBy (MonoidHom.id (FundamentalGroup K.complement x)) f₀) :
    HasTrivialSymmetryGroup K := fun f hf => by
  have := K.pathConnectedSpace_complement_knot
  obtain ⟨x⟩ := PathConnectedSpace.nonempty (X := K.complement)
  have hmem : ∀ y : K.complement, f y ∈ K.complement := fun y hy => by
    rw [← hf] at hy
    obtain ⟨z, hz, hzy⟩ := hy
    exact y.2 (f.injective hzy ▸ hz)
  exact exists_isotopy_of_isRealizedBy_id hK hf (h := ⟨fun y => ⟨f y, hmem y⟩, by fun_prop⟩)
    (fun _ => rfl) (H f hf _ (fun _ => rfl) x)

end FurtherProofs.HaydenSundberg

end
