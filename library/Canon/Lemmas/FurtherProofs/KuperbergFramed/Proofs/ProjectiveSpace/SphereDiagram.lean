/-
Framed Heegaard diagrams of the 3-sphere with one crossing.
-/
import Canon.Kuperberg.Presentation
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Manifold.QuaternionFrame
import Canon.Lemmas.FurtherProofs.KuperbergFramed.RotationRatio
import Canon.Lemmas.FurtherProofs.KuperbergFramed.RotorLift
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.FramingDegree
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.ProjectiveSpace.Oriented
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.ProjectiveSpace.RegluedCode
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.ProjectiveSpace.RegluedSpace
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Spiral.Spirals

/-!
# Framed diagrams of the 3-sphere with one crossing

The 3-sphere is glued from two solid tori by one twist of the torus, in either direction. The two
meridians are a Heegaard diagram with one crossing, and it presents framings of all classes: over a
simply connected manifold two framings differ by a map to the unit quaternions, and spirals at the
base point of the upper circle change its degree.

## Main results

* `FurtherProofs.KuperbergFramed.exists_framingHomotopic_of_code`: a diagram of a simply connected
  manifold presents framings of all classes, with the same circles.
* `FurtherProofs.KuperbergFramed.exists_isPresented_sphere_of_odd`,
  `FurtherProofs.KuperbergFramed.exists_isPresented_sphere_of_even`: two diagrams of the 3-sphere
  which present the framing by unit quaternions.
-/

open Kuperberg Manifold Manifold3 Manifold3.KKT
open IsPresentedFraming (IsPresentedIn)
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FurtherProofs.KuperbergFramed

open ProjectiveSpace

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [SimplyConnectedSpace M]
  {o : Manifold.Orientation (𝓡 3) M}
  {F F' : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {H₁ H₂ : Set M}
  {α β : Fin 1 → Circle → M} {χ : EuclideanSpace ℝ (Fin 3) → M} {X : Type*}
  {lower upper : Fin 1 → ℝ × List X} {n t : X → ℤ}

/-- **A diagram of genus one of a simply connected manifold presents framings of all classes**,
after spirals at the base point of its upper circle. -/
theorem exists_framingHomotopic_of_code
    (hc : IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t) (hp : IsPresentedIn o F H₁ H₂ α β χ)
    (hF' : IsFraming o F') :
    ∃ (G : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (e : ℤ),
      FramingHomotopic o F' G ∧ IsPresentedIn o G H₁ H₂ α β χ ∧
        IsFramedHeegaardCode o G H₁ H₂ α β lower upper (fun x => n x + 2 * e) fun x => t x - e := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨R, hR, hR1, hFR⟩ := exists_framingHomotopic_rotor hc.1 hF'
  obtain ⟨q, hq, hq1⟩ := exists_lift_rotor hR hR1
  obtain rfl : R = fun p => rotor (q p) := funext fun p => (hq1 p).2
  replace hq1 := fun x => (hq1 x).1
  obtain ⟨p, hp₀⟩ := exists_hasFramingNumber hc.1
  obtain ⟨p', hp'⟩ := exists_hasFramingNumber (isFraming_frameMul hc.1 hR fun x => by
    rw [det_rotor, hq1, one_pow]
    exact one_pos)
  obtain ⟨e, rfl, -⟩ := hp₀.exists_int hq hq1 hp'
  obtain ⟨q', hq', hq1', hG, hGp, hn⟩ := exists_spirals hc hp (fun _ => e)
    (n' := fun x => n x + 2 * e) (t' := fun x => t x - e) fun _ _ _ => ⟨rfl, rfl⟩
  have hs1 (x) : Quaternion.normSq (star (q' x) * q x) = 1 := by
    rw [map_mul, Quaternion.normSq_star, hq1', hq1, one_mul]
  have hs : frameMul (frameMul F fun x => rotor (q' x)) (fun x => rotor (star (q' x) * q x)) =
      frameMul F fun x => rotor (q x) := by
    rw [frameMul_rotor_frameMul hq1' hs1]
    simp only [← mul_assoc, Quaternion.self_mul_star, hq1', Quaternion.coe_one, one_mul]
  rw [← hs] at hp' hFR
  obtain ⟨m, hm, hG''⟩ := (hn p hp₀).exists_int (hq'.star.mul hq) hs1 hp'
  refine ⟨_, e, hFR.trans (hG'' ?_).symm, hGp, hG⟩
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul] at hm
  have : (m : ℝ) = 0 := by linarith
  exact_mod_cast this

/-- The diagrams of the 3-sphere for the two directions of the twist. -/
theorem exists_isPresented_sphere {ν : ℤ} (hν : ν = -3 ∨ ν = -2) :
    ∃ (F : (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
        EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
      (H₁ H₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (α β : Fin 1 → Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (e : ℤ),
      FramingHomotopic (sphereOrientation 3) quatFrame F ∧
      Integrals.IsFramedValue.IsPresented (sphereOrientation 3) F H₁ H₂ α β ∧
      IsFramedHeegaardCode (sphereOrientation 3) F H₁ H₂ α β (fun _ => (-(1 / 2), [0]))
        (fun _ => (1 / 2, [0])) (fun _ : Fin 1 => ν + 2 * e) fun _ => -1 - e := by
  obtain ⟨G, x, m, h, hm, hm1, f, hf, hfx, hn⟩ : ∃ (G : ℝ → ℝ) (x : Fin 1 → ℝ) (m : ℤ),
      IsTwistProfile G x ∧ G 1 - G (-1) = m * Real.log 64 ∧ m.natAbs = 1 ∧
      ∃ f : ℝ → ℝ, Continuous f ∧
        (∀ i, f (x i) * (f (x i) + deriv G (x i)) * (1 - x i ^ 2) = -1) ∧
        ((ν = -3 ∧ ∀ i, 0 < f (x i)) ∨ (ν = -2 ∧ ∀ i, f (x i) < 0)) := by
    obtain ⟨G, x, h, hG, hG₀, hG₁⟩ := exists_isTwistProfile 1
    rcases hν with rfl | rfl
    · obtain ⟨f, hf, hfx⟩ := exists_slope h (σ := 1) (one_pow 2) fun i => by simpa using hG i
      exact ⟨G, x, -1, h, by simp [hG₀, hG₁], rfl, f, hf, fun i => (hfx i).2,
        .inl ⟨rfl, fun i => by simpa using (hfx i).1⟩⟩
    · obtain ⟨f, hf, hfx⟩ := exists_slope h.comp_neg (σ := -1) (by norm_num) fun i => by
        rw [deriv_comp_neg]
        simpa using hG i.rev
      exact ⟨_, _, 1, h.comp_neg, by simp [hG₀, hG₁], rfl, f, hf, fun i => (hfx i).2,
        .inr ⟨rfl, fun i => by simpa using (hfx i).1⟩⟩
  obtain ⟨N, j₁, j₂, κ, F, H⟩ := exists_isRegluing h.toIsTwist hf
  obtain ⟨e⟩ := H.nonempty_homeomorph h.toIsTwist hm (by rintro rfl; simp at hm1)
  rw [hm1] at e
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_sphere N.orientation e
  obtain ⟨F', hF'⟩ := exists_frame_map_diffeomorph Φ F
  obtain ⟨χ, hχ⟩ := (H.isPresented h.toIsTwist hf).map_diffeomorph Φ hΦ hF'
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨F'', e, h1, h2, h3⟩ := exists_framingHomotopic_of_code
    ((H.isFramedHeegaardCode h hf hfx hn).map_diffeomorph Φ hΦ hF') hχ isFraming_quatFrame
  exact ⟨F'', _, _, _, _, e, h1, ⟨χ, h2⟩, h3⟩

/-- **The 3-sphere has a diagram with one crossing** which presents the framing by unit quaternions,
with an odd number at the crossing. -/
theorem exists_isPresented_sphere_of_odd :
    ∃ (F : (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
        EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
      (H₁ H₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (α β : Fin 1 → Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n t : Fin 1 → ℤ),
      FramingHomotopic (sphereOrientation 3) quatFrame F ∧
      Integrals.IsFramedValue.IsPresented (sphereOrientation 3) F H₁ H₂ α β ∧
      IsFramedHeegaardCode (sphereOrientation 3) F H₁ H₂ α β (fun _ => (-(1 / 2), [0]))
        (fun _ => (1 / 2, [0])) n t ∧ Odd (n 0) := by
  obtain ⟨F, H₁, H₂, α, β, e, h1, h2, h3⟩ := exists_isPresented_sphere (.inl rfl)
  exact ⟨F, H₁, H₂, α, β, _, _, h1, h2, h3, e - 2, by ring⟩

/-- **The 3-sphere has a second diagram with one crossing** which presents the framing by unit
quaternions. The total rotations of the circles are the same, but the number at the crossing is
even. -/
theorem exists_isPresented_sphere_of_even :
    ∃ (F : (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
        EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
      (H₁ H₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (α β : Fin 1 → Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n t : Fin 1 → ℤ),
      FramingHomotopic (sphereOrientation 3) quatFrame F ∧
      Integrals.IsFramedValue.IsPresented (sphereOrientation 3) F H₁ H₂ α β ∧
      IsFramedHeegaardCode (sphereOrientation 3) F H₁ H₂ α β (fun _ => (-(1 / 2), [0]))
        (fun _ => (1 / 2, [0])) n t ∧ Even (n 0) := by
  obtain ⟨F, H₁, H₂, α, β, e, h1, h2, h3⟩ := exists_isPresented_sphere (.inr rfl)
  exact ⟨F, H₁, H₂, α, β, _, _, h1, h2, h3, e - 1, by ring⟩

end FurtherProofs.KuperbergFramed

end
