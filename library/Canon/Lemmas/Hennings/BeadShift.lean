/-
The Hennings sum with every bead turned back by a full turn.
-/
import Canon.Lemmas.Hennings.Presentation

/-!
# Turning every bead back by a full turn

The power `S ^ h` of the antipode that the Hennings algorithm puts on a bead is computed with a
unit `G` (`Hennings.antipodePow`), and two half-turns less conjugate it by `G⁻¹`.  For a pivotal
unit `G` the conjugate of the bead is the bead of the conjugate legs `G⁻¹ (s j) G` and
`G⁻¹ (t j) G`.  If `G` is group-like and `R = ∑ j, s j ⊗ t j` is a universal R-matrix, then
`R (G ⊗ G) = (G ⊗ G) R`, so the conjugate legs present the same tensor `R`, and the Hennings sum
of a sliced link diagram with base points, which depends on the legs only through the tensor
(`Hennings.closureBracket.sum_eq_of_sum_tmul_eq`), is the same.  Nothing is asked of the linear
form, and the Hopf algebra need not be finite.

## Main results

* `Hennings.antipodePow_sub_two`: `S ^ (h - 2) x = G⁻¹ (S ^ h x) G`.
* `Hennings.sum_conj_tmul_conj`: the conjugates by a group-like unit of the legs of a universal
  R-matrix present the same tensor.
* `Hennings.closureBracket.sum_eq_of_bead_conj`: the sum of the products of the conjugates of
  the beads is the Hennings sum.
-/

namespace Hennings

open Diagram HopfAlgebra TensorProduct

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

/-- Two half-turns less conjugate the power of the antipode by `G⁻¹`:
`S ^ (h - 2) x = G⁻¹ (S ^ h x) G`. -/
theorem antipodePow_sub_two (G : Hˣ) (h : ℤ) (x : H) :
    antipodePow k G (h - 2) x = ↑G⁻¹ * antipodePow k G h x * ↑G := by
  have h1 : (h - 2) / 2 = h / 2 - 1 := by omega
  have h2 : (h - 2) % 2 = h % 2 := by omega
  have h3 : -(h / 2 - 1) = -(h / 2) + 1 := by ring
  have hc : ((G ^ (h / 2) : Hˣ) : H) * ↑G⁻¹ = ↑G⁻¹ * ↑(G ^ (h / 2)) := by
    rw [← Units.val_mul, ← Units.val_mul, ((Commute.refl G).inv_right.zpow_left (h / 2)).eq]
  unfold antipodePow
  rw [h1, h2, h3, zpow_sub_one, zpow_add_one, Units.val_mul, Units.val_mul, hc]
  simp only [mul_assoc]

/-- The antipode commutes with the conjugation by the inverse of a pivotal unit. -/
theorem antipode_conj {G : Hˣ} (hG : Hopf.IsPivotalElem k (G : H)) (x : H) :
    antipode k (↑G⁻¹ * x * ↑G) = ↑G⁻¹ * antipode k x * ↑G := by
  rw [antipode_mul_antidistrib, antipode_mul_antidistrib, antipode_pivotal G hG,
    antipode_pivotal_inv G hG, mul_assoc]

/-- The powers of the antipode, computed with a pivotal unit `G`, commute with the conjugation
by `G⁻¹`. -/
theorem antipodePow_conj {G : Hˣ} (hG : Hopf.IsPivotalElem k (G : H)) (h : ℤ) (x : H) :
    antipodePow k G h (↑G⁻¹ * x * ↑G) = ↑G⁻¹ * antipodePow k G h x * ↑G := by
  have hc : ∀ (n : ℤ) (y : H), ((G ^ n : Hˣ) : H) * (↑G⁻¹ * y * ↑G) * ↑(G ^ (-n)) =
      ↑G⁻¹ * (↑(G ^ n) * y * ↑(G ^ (-n))) * ↑G := fun n y => by
    have e1 : ((G ^ n : Hˣ) : H) * ↑G⁻¹ = ↑G⁻¹ * ↑(G ^ n) := by
      rw [← Units.val_mul, ← Units.val_mul, ((Commute.refl G).inv_right.zpow_left n).eq]
    have e2 : (G : H) * ↑(G ^ (-n)) = ↑(G ^ (-n)) * ↑G := by
      rw [← Units.val_mul, ← Units.val_mul, ((Commute.refl G).zpow_right (-n)).eq]
    calc ((G ^ n : Hˣ) : H) * (↑G⁻¹ * y * ↑G) * ↑(G ^ (-n))
        = ↑(G ^ n) * ↑G⁻¹ * y * (↑G * ↑(G ^ (-n))) := by simp only [mul_assoc]
      _ = ↑G⁻¹ * (↑(G ^ n) * y * ↑(G ^ (-n))) * ↑G := by
        rw [e1, e2]
        simp only [mul_assoc]
  unfold antipodePow
  split_ifs
  · exact hc _ x
  · rw [antipode_conj hG]
    exact hc _ _

variable {ι : Type*}

/-- For a pivotal unit `G`, the bead of the legs conjugated by `G⁻¹` is the conjugate of the
bead. -/
theorem closureBracket.bead_conj {G : Hˣ} (hG : Hopf.IsPivotalElem k (G : H)) (s t : ι → H)
    (w : List (List Elementary)) (f : Fin ((Sliced.dartEnds w).length / 4) → ι)
    (p : ℕ × Bool × ℤ) :
    closureBracket.bead k G (fun j => ↑G⁻¹ * s j * ↑G) (fun j => ↑G⁻¹ * t j * ↑G) w f p =
      ↑G⁻¹ * closureBracket.bead k G s t w f p * ↑G := by
  unfold closureBracket.bead
  by_cases h : p.1 < (Sliced.dartEnds w).length / 4
  · rw [dif_pos h, dif_pos h, ← antipodePow_conj hG]
    congr 1
    split_ifs
    · exact antipode_conj hG _
    · rfl
    · rfl
  · rw [dif_neg h, dif_neg h, mul_one, Units.inv_mul]

/-- The conjugates by a group-like unit `G` of the legs of a universal R-matrix
`R = ∑ j, s j ⊗ t j` present the same tensor: `R (G ⊗ G) = (G ⊗ G) R`. -/
theorem sum_conj_tmul_conj [Fintype ι] {s t : ι → H}
    (hR : Hopf.IsUniversalRMatrix k (∑ j, s j ⊗ₜ[k] t j)) {G : Hˣ}
    (hG : IsGroupLikeElem k (G : H)) :
    ∑ j, (↑G⁻¹ * s j * ↑G) ⊗ₜ[k] (↑G⁻¹ * t j * ↑G) = ∑ j, s j ⊗ₜ[k] t j := by
  have h1 : (∑ j, s j ⊗ₜ[k] t j) * ((G : H) ⊗ₜ[k] (G : H)) =
      ((G : H) ⊗ₜ[k] (G : H)) * ∑ j, s j ⊗ₜ[k] t j := by
    have h := hR.mul_comul (G : H)
    rwa [hG.comul_eq_tmul_self, TensorProduct.comm_tmul] at h
  calc ∑ j, (↑G⁻¹ * s j * ↑G) ⊗ₜ[k] (↑G⁻¹ * t j * ↑G)
      = (((G⁻¹ : Hˣ) : H) ⊗ₜ[k] ((G⁻¹ : Hˣ) : H)) *
          ((∑ j, s j ⊗ₜ[k] t j) * ((G : H) ⊗ₜ[k] (G : H))) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]
    _ = ∑ j, s j ⊗ₜ[k] t j := by
        rw [h1, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, Units.inv_mul,
          ← Algebra.TensorProduct.one_def, one_mul]

/-- If `gs` are base points of the sliced link diagram `w`, `G` is a pivotal unit and
`∑ j, s j ⊗ t j` is a universal R-matrix, the sum of the products of the conjugates by `G⁻¹` of
the beads is the Hennings sum, for every linear form. -/
theorem closureBracket.sum_eq_of_bead_conj [Fintype ι] (lam : H →ₗ[k] k) {G : Hˣ}
    (hG : Hopf.IsPivotalElem k (G : H)) {s t : ι → H}
    (hR : Hopf.IsUniversalRMatrix k (∑ j, s j ⊗ₜ[k] t j)) {w : List (List Elementary)}
    {gs : List (ℕ × Bool × ℕ)} (hgs : closureBracket.IsBasePoints w gs)
    (b : (Fin ((Sliced.dartEnds w).length / 4) → ι) → ℕ × Bool × ℤ → H)
    (hb : ∀ f p, b f p = ↑G⁻¹ * closureBracket.bead k G s t w f p * ↑G) :
    ∑ f, (gs.map fun g => lam (((Sliced.passages w g).map (b f)).prod *
        ↑(G ^ (Sliced.whitneyDegree w g - 1)))).prod =
      closureBracket.sum lam G s t w gs := by
  rw [← closureBracket.sum_eq_of_sum_tmul_eq lam G (sum_conj_tmul_conj hR hG.isGroupLikeElem) hgs]
  unfold closureBracket.sum
  refine Finset.sum_congr rfl fun f _ => ?_
  have hbf : b f = closureBracket.bead k G (fun j => ↑G⁻¹ * s j * ↑G)
      (fun j => ↑G⁻¹ * t j * ↑G) w f := by
    funext p
    rw [hb, closureBracket.bead_conj hG]
  rw [hbf]

end Hennings
