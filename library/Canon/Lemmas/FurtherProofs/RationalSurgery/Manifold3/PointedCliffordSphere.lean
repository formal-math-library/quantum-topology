/-
The crossing of the two circles of the standard diagram of genus one, on the unit sphere of
four-space.
-/
import Canon.Lemmas.HeegaardFloer.CliffordTorus
import Canon.Lemmas.FurtherProofs.RationalSurgery.Manifold3.PointedClifford
import Canon.Lemmas.FurtherProofs.RationalSurgery.Manifold3.PointedEquator

/-!
# The crossing chart of the standard diagram of genus one on the unit sphere of `ℝ⁴`

On the Clifford torus of the unit sphere of `EuclideanSpace ℝ (Fin 4)` the lower circle
`u ↦ (u / √2, -1 / √2)` and the upper circle `u ↦ (-1 / √2, u / √2)` meet in one point, and they
cross there: the crossing chart of the diagram in the unit sphere of `ℂ × ℂ`
(`Manifold3.isCrossingChart_cliffordChart`) is carried over by the complex coordinates of the
sphere followed by the antipodal map.

## Main results

* `Manifold3.exists_isCrossingChart_clifford_sphere`: every common point of the two circles has
  a crossing chart.
-/

open Set Topology Metric Real

namespace FurtherProofs.RationalSurgery.Manifold3

open _root_.Manifold3
open FurtherProofs.RationalSurgery

/-- **The circles of the standard diagram of genus one cross transversally.**  On the Clifford
torus of the unit sphere of `ℝ⁴`, every common point of the lower circle `u ↦ (u / √2, -1 / √2)`
and the upper circle `u ↦ (-1 / √2, u / √2)` has a crossing chart. -/
theorem exists_isCrossingChart_clifford_sphere
    {α β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hα : ∀ i u, (α i u : EuclideanSpace ℝ (Fin 4)) =
      !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, -1 / √2, 0])
    (hβ : ∀ j u, (β j u : EuclideanSpace ℝ (Fin 4)) =
      !₂[-1 / √2, 0, (u : ℂ).re / √2, (u : ℂ).im / √2]) :
    ∀ p ∈ circleSet α ∩ circleSet β, ∃ c, IsCrossingChart
      ({x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
            (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2} ∩
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
            (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2})
      (circleSet α) (circleSet β) p c := by
  obtain ⟨e, he⟩ := exists_homeomorph_sphere_complexSphere
  -- the complex coordinates of the antipodal point
  let G : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
      {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} := (Homeomorph.neg _).trans e
  have hG : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, (G x : ℂ × ℂ) =
      ((⟨-(x : EuclideanSpace ℝ (Fin 4)) 0, -(x : EuclideanSpace ℝ (Fin 4)) 1⟩ : ℂ),
        (⟨-(x : EuclideanSpace ℝ (Fin 4)) 2, -(x : EuclideanSpace ℝ (Fin 4)) 3⟩ : ℂ)) := by
    intro x
    change (e (-x) : ℂ × ℂ) = _
    rw [he, coe_neg_sphere]
    rfl
  have hn : ∀ a b : ℝ, ‖(⟨a, b⟩ : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := fun a b => by
    rw [Complex.sq_norm, Complex.normSq_mk]
    ring
  have hmul : ∀ u : Circle, ((Circle.exp π * u : Circle) : ℂ) = -(u : ℂ) := fun u => by
    rw [Circle.coe_mul, Circle.coe_exp, Complex.exp_pi_mul_I, neg_one_mul]
  have h2 : (√2 : ℝ)⁻¹ = √2 / 2 := by
    have h := Real.sq_sqrt (zero_le_two : (0 : ℝ) ≤ 2)
    have hpos : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
    field_simp
    linarith
  -- the circles in complex coordinates
  have hα' : ∀ (i : Fin 1) (u : Circle), (G (α i (Circle.exp π * u)) : ℂ × ℂ) =
      ((u : ℂ) / √2, ((1 : Circle) : ℂ) / √2) := by
    intro i u
    rw [hG, hα, hmul]
    refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [neg_div, h2]
  have hβ' : ∀ (j : Fin 1) (u : Circle), (G (β j (Circle.exp π * u)) : ℂ × ℂ) =
      (((1 : Circle) : ℂ) / √2, (u : ℂ) / √2) := by
    intro j u
    rw [hG, hβ, hmul]
    refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [neg_div, h2]
  have hc := isCrossingChart_cliffordChart
    (α := fun i u => G (α i (Circle.exp π * u))) (β := fun j u => G (β j (Circle.exp π * u)))
    hα' hβ'
  have hi := circleSet_inter_circleSet_clifford
    (α := fun i u => G (α i (Circle.exp π * u))) (β := fun j u => G (β j (Circle.exp π * u)))
    hα' hβ'
  obtain ⟨c, hc'⟩ := hc.exists_image G.symm.isEmbedding
  -- the sets carried back to the sphere
  have hcirc : ∀ γ : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      G.symm '' circleSet (fun i u => G (γ i (Circle.exp π * u))) = circleSet γ := by
    intro γ
    unfold circleSet
    rw [image_iUnion]
    refine iUnion_congr fun i => ?_
    rw [← range_comp]
    ext y
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨Circle.exp π * u, (G.symm_apply_apply _).symm⟩
    · rintro ⟨u, rfl⟩
      exact ⟨(Circle.exp π)⁻¹ * u, by
        change G.symm (G (γ i (Circle.exp π * ((Circle.exp π)⁻¹ * u)))) = γ i u
        rw [G.symm_apply_apply, mul_inv_cancel_left]⟩
  have hS : G.symm '' ({p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} |
        ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∩
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖}) =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
            (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2} ∩
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
            (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2} := by
    rw [Homeomorph.image_symm]
    ext x
    simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, hG x]
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero,
      ← pow_le_pow_iff_left₀ (norm_nonneg (⟨_, _⟩ : ℂ)) (norm_nonneg _) two_ne_zero, hn, hn,
      neg_sq, neg_sq, neg_sq, neg_sq]
  intro p hp
  rw [← hcirc α, ← hcirc β, ← image_inter G.symm.injective, hi, image_singleton] at hp
  obtain rfl : p = G.symm (HeegaardFloer.cliffordPoint 0) := hp
  rw [← hS, ← hcirc α, ← hcirc β]
  exact ⟨c, hc'⟩

end FurtherProofs.RationalSurgery.Manifold3
