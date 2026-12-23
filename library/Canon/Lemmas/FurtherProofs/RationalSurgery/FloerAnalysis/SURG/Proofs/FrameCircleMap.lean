/-
The map to the circle on the surface of a tube with tunnels around a knot in the three-sphere.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.CircleLabel
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.SurfaceCollar
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.SurfaceCircleMap

/-!
# The labelling map of the surface of a framed knot

On the surface of a positively oriented zero-framed tube with tunnels around a knot in the
three-sphere there is a map to the circle that is `1` on the lower circles, which bound discs in
the exterior, has degree zero on every closed curve that bounds a disc in the complement of the
knot, as the circles around the tunnels do, and has degree `p` on the curves of the tube that go
`p` times round the meridian.

## Main results

* `FloerAnalysis.Surgery.SurfaceCollar.exists_circleMap`: the map.
* `FloerAnalysis.Surgery.IsCircleLift.add_two_pi`: lifts grow by the degree.
-/

open scoped Manifold ContDiff Topology Real
open Set Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis.Diag

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open _root_.FloerAnalysis.Surgery
open FurtherProofs.RationalSurgery

/-- A lift along a closed curve grows by the degree in every turn. -/
theorem IsCircleLift.add_two_pi {S : Type*} [TopologicalSpace S] {f : C(S, Circle)}
    {c : C(Circle, S)} {H : ℝ → ℝ} (hH : IsCircleLift f c H) (θ : ℝ) :
    H (θ + 2 * π) = H θ + Circle.degree (f.comp c) * (2 * π) :=
  Circle.lift_add_two_pi hH.1 hH.2 θ

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {t : ℕ}
  {T : Knot.Tube K} {φ : Fin t → E3 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {oY : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] {oX : Manifold.Orientation (𝓡 2) X}
  {C : X × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- **The labelling map of a framed knot.** -/
theorem SurfaceCollar.exists_circleMap [CompactSpace X] [T2Space X]
    (h : SurfaceCollar oY T φ oX C)
    (ho : T.PreservesOrientation (Manifold.sphereOrientation 3)) (hz : T.IsZeroFramed)
    {ι : Type*} [Finite ι] (a : ι → C(Circle, X)) (ha : ∀ i, Function.Injective (a i))
    (hd : Pairwise fun i j => Disjoint (range (a i)) (range (a j)))
    (hdisc : ∀ i, ∃ D : C(closedBall (0 : ℂ) 1, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      range D ⊆ tunnelExterior T φ ∧
        ∀ (z : closedBall (0 : ℂ) 1) (v : Circle), (z : ℂ) = v → D z = level C (a i v)) :
    ∃ f : C(X, Circle), (∀ i v, f (a i v) = 1) ∧
      (∀ c : C(Circle, X),
        (∃ D : C(closedBall (0 : ℂ) 1, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
          range D ⊆ (K.complement : Set _) ∧
            ∀ (z : closedBall (0 : ℂ) 1) (v : Circle), (z : ℂ) = v → D z = level C (c v)) →
        Circle.degree (f.comp c) = 0) ∧
      ∀ (c : C(Circle, X)) (A B R : ℝ → ℝ) (p q : ℤ), Continuous A → Continuous B →
        Continuous R → (∀ s, 0 < R s) → (∀ s, R (s + 2 * π) = R s) →
        (∀ s, A (s + 2 * π) = A s + q * (2 * π)) → (∀ s, B (s + 2 * π) = B s + p * (2 * π)) →
        (∀ s, level C (c (Circle.exp s)) = T 0 (A s, R s * Complex.exp (B s * Complex.I))) →
        Circle.degree (f.comp c) = p := by
  obtain ⟨u, hu⟩ := exists_circleMap_degree_tube K T ho hz
  let j : C(X, ↥K.complement) := ⟨fun x => ⟨level C x, h.mem_complement _⟩,
    ((h.isLocalDiffeomorph.contMDiff.continuous).comp
      (continuous_id.prodMk continuous_const)).subtype_mk _⟩
  have hnull : ∀ c : C(Circle, X),
      (∃ D : C(closedBall (0 : ℂ) 1, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        range D ⊆ (K.complement : Set _) ∧
          ∀ (z : closedBall (0 : ℂ) 1) (v : Circle), (z : ℂ) = v → D z = level C (c v)) →
      Circle.degree ((u.comp j).comp c) = 0 := by
    rintro c ⟨D, hD, hDc⟩
    exact degree_comp_eq_zero_of_disc u (c := j.comp c)
      (D := ⟨fun z => ⟨D z, hD (mem_range_self z)⟩, D.continuous.subtype_mk _⟩)
      fun z v hzv => Subtype.ext (hDc z v hzv)
  obtain ⟨f, hf, hdeg⟩ := exists_circleMap_eq_one (u.comp j) a ha hd fun i => by
    obtain ⟨D, hD, hDc⟩ := hdisc i
    exact hnull _ ⟨D, hD.trans tunnelExterior_subset_complement, hDc⟩
  refine ⟨f, hf, fun c hc => (hdeg c).trans (hnull c hc), ?_⟩
  intro c A B R p q hA hB hR hR0 hRp hAp hBp hc
  exact (hdeg c).trans (hu (j.comp c) A B R p q hA hB hR hR0 hRp hAp hBp hc)

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery
