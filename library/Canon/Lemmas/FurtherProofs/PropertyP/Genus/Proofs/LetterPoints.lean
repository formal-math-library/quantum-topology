/-
Letters in the necks at the ends of the pants.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.PolarPoints
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.EndLabels
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.NeckSheets

/-!
# Letters as fibres

The neck at an end of the pants is mapped to the plane.  A letter in the neck, the product of a
point of the circle and the surface, is a fibre of this map.

## Main result

* `FurtherProofs.PropertyP.IsCylinderMap.exists_isPoint`: the letter is a fibre.
-/

open scoped Manifold ContDiff Quaternion Topology ComplexConjugate
open Set Manifold Function

noncomputable section

namespace FurtherProofs.PropertyP

variable {R : Type} [TopologicalSpace R] [ChartedSpace ℂ R] [IsManifold 𝓘(ℝ, ℂ) ∞ R]
  {α : Fin 2 → C(R, Circle)} {l : Fin 3}
  {Y : Piece (Fin 2 → ℤˣ) pairTwist} {Ψ : ℝ × (circleProductRoots α l).Cover → Y}

/-- **A letter in a neck** over the slices of the end `l` is a fibre of the map to the plane.  If
the time of the letter runs backwards (`s = -1`), then its circle is reflected. -/
theorem IsCylinderMap.exists_isPoint (h : IsCylinderMap (𝓡 4) (𝓡 3) (Fin 2 → ℤˣ) univ Ψ) {κ : ℝ}
    (hκ : 0 < κ) {c : Y → ℂ} (hc : ∀ p : ℝ × (circleProductRoots α l).Cover, c (Ψ p) =
      conj (endSense l * neckRadius (endSense l * κ * p.1) *
        endDirection l ((circleProductRoots α l).proj p.2).1))
    {s : ℤˣ} {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθ' : ∀ t, 0 < ((s : ℤ) : ℝ) * deriv θ t)
    {a r b : ℝ} (hr : 0 < r) (hb : b < 0) {p : Place Y}
    (hp : p.region = (fun z : ℝ × (circleProductRoots α l).Cover => Ψ (θ z.1, z.2)) ''
      {z | |z.1 - a| < r})
    (hp' : ∀ z : ℝ × (circleProductRoots α l).Cover, |z.1 - a| < r → p.toFun (Ψ (θ z.1, z.2)) =
      neckRadius (b * ((z.1 - a) / r)) *
        (((circleProductRoots α l).proj z.2).1 ^ (s : ℤ) : Circle) + 1) :
    ∃ w : ℂ, ‖w‖ ∈ Ioo (Real.exp (-1)) (Real.exp 1) ∧ p.IsPoint c (range Ψ) w := by
  have h1 : IsOpenMap Ψ := IsLocalDiffeomorph.isOpenMap fun p =>
    h.isLocalDiffeomorphAt isOpen_univ p trivial
  have h2 : HasStrictDerivAt θ (deriv θ a) a := hθ.contDiffAt.hasStrictDerivAt (by simp)
  have h3 : {t | |t - a| < r} ∈ 𝓝 a := Metric.ball_mem_nhds a hr
  have key : ∀ (η : ℂ) (u : ℤˣ), ‖η‖ = 1 → (∀ z : ℝ × (circleProductRoots α l).Cover,
      c (Ψ z) = η * (neckRadius (-(κ * (u : ℤ)) * z.1) *
        (((circleProductRoots α l).proj z.2).1 ^ (u : ℤ) : Circle))) →
      ∃ w : ℂ, ‖w‖ ∈ Ioo (Real.exp (-1)) (Real.exp 1) ∧ p.IsPoint c (range Ψ) w := by
    intro η u hη hc
    have hu : ((u : ℤ) : ℝ) * (u : ℤ) = 1 := by exact_mod_cast Int.units_coe_mul_self u
    refine ⟨_, ?_, Place.isPoint_of_neckRadius (s := s * u) (k := b / r)
      (ξ := fun y => ((circleProductRoots α l).proj y).1 ^ (u : ℤ)) h1
      (norm_pos_iff.1 (hη ▸ one_pos)) hc h2 ?_ h3 hp fun t ht y => ?_⟩
    · rw [norm_neg, norm_mul, hη, one_mul, Complex.norm_of_nonneg (neckRadius_pos _).le]
      exact neckRadius_mem _
    · refine (mul_pos (div_pos (mul_pos (neg_pos.2 hb) hκ) hr) (hθ' a)).trans_eq ?_
      push_cast
      linear_combination (b * κ / r * ((s : ℤ) * deriv θ a)) * hu
    · rw [hp' (t, y) ht, ← zpow_mul, Units.val_mul, mul_left_comm, Int.units_coe_mul_self, mul_one]
      congr 3
      ring_nf
  fin_cases l
  · exact key 1 1 (by simp) fun z => (hc z).trans (by simp [endSense, endDirection])
  · exact key (-1) 1 (by simp) fun z => (hc z).trans (by simp [endSense, endDirection])
  · exact key 1 (-1) (by simp) fun z => (hc z).trans (by
      simp [endSense, endDirection, ← Circle.coe_inv_eq_conj])

end FurtherProofs.PropertyP
