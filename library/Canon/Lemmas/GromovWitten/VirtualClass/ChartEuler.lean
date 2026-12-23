/-
The Euler classes of the charts at the vertices of a fixed map.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.EvenEuler
import Canon.Lemmas.GromovWitten.FixedMaps.VertexEuler
import Canon.Lemmas.GromovWitten.VirtualClass.PointChart
import Canon.Lemmas.GromovWitten.VirtualClass.StableVertex

/-!
# The Euler classes of the charts at the vertices

A torus acts with the weight `w` on the tangent line of the sphere at a fixed point.  At a vertex of
a fixed map there, the bundle of polar parts and constants has an equivariant Euler class.  We
compute it for the three kinds of vertices.  A cover of degree `d` that ends at the vertex has the
weight `w / d` on its tangent line there.

## Main definitions

* `GromovWitten.coverFactor`: the weights of the inner coefficients at the end of a cover.

## Main results

* `GromovWitten.eval_evenEuler_stableVertex`: a vertex with a stable curve.
* `GromovWitten.VertexChart.eval_evenEuler_ofCover`: the end of one cover.
* `GromovWitten.VertexChart.eval_evenEuler_ofNode`: a node between two covers.
-/

open Finset FurtherNotions Polynomial StableMappingClass.Moduli StableMappingClass.Recon
open scoped Nat

noncomputable section

namespace GromovWitten

open StableNodalCurve (Moduli)

variable {g n : ℕ}

/-- The product of the weights `j w / d` for `0 < j < d`. -/
def coverFactor (w : ℂ) (d : ℕ) : ℂ :=
  (d - 1)! * (w / d) ^ (d - 1)

namespace CurveBundle

/-- The Euler class of the tangent lines at a mark. -/
theorem evenEuler_tangentBundle (hg : 2 < 2 * g + n) (i : Fin n) :
    (tangentBundle (g := g) i).evenEuler (fun _ => one_pos) hg = X - C (cotangentClass i) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero i.pos.ne'
  rw [evenEuler_eq_iff, eulerPolynomial_tangentBundle, Polynomial.map_sub, map_X, map_C]
  rfl

/-- A value of the Euler class of the powers of the tangent lines at a mark. -/
theorem eval_evenEuler_power_tangentBundle (hg : 2 < 2 * g + n) (i : Fin n) {k : ℕ} (hk : 0 < k) (h)
    (a : ℂ) : (((tangentBundle (g := g) i).power k).evenEuler h hg).eval (algebraMap ℂ _ a) =
      algebraMap ℂ _ (k * a) - cotangentClass i := by
  rw [evenEuler_power _ _ (fun _ => one_pos) hk, evenEuler_tangentBundle, eval_comp, eval_mul,
    eval_C, eval_X, ← map_mul, eval_sub, eval_X, eval_C]

/-- A value of the Euler class of a trivial bundle. -/
theorem eval_evenEuler_trivial (hg : 2 < 2 * g + n) {ι : Type} [Fintype ι] {w : ι → ℕ}
    (hw : ∀ i, 0 < w i) (a : ℂ) : ((trivial g n w).evenEuler hw hg).eval (algebraMap ℂ _ a) =
      algebraMap ℂ _ ((∏ i, w i : ℕ) * a ^ Fintype.card ι) := by
  rw [evenEuler_trivial, eval_prod, Nat.cast_prod, ← Finset.card_univ, ← prod_const,
    ← prod_mul_distrib, map_prod]
  exact prod_congr rfl fun i _ => by rw [eval_mul, eval_C, eval_X, map_mul]

end CurveBundle

open CurveBundle

/-- The product of the weights of the coefficients of a polar part. -/
theorem prod_polarWeight (k p : ℕ) :
    ∏ j : Fin (p - 1), k * (p - (j + 1)) = k ^ (p - 1) * (p - 1)! := by
  rw [prod_mul_distrib, prod_const, Finset.card_univ, Fintype.card_fin, ← Nat.descFactorial_self,
    Nat.descFactorial_eq_prod_range, ← Fin.prod_univ_eq_prod_range fun j => p - 1 - j]
  simp only [Nat.sub_sub, add_comm 1]

/-- The `m`-fold cover of the torus acts at the end of a cover of degree `d` with the weight
`k = m / d`. -/
theorem weight_mul_div {m k d : ℕ} (hm : 0 < m) (hk : k * d = m) (w : ℂ) :
    (k : ℂ) * (w / m) = w / d := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_of_mul_pos_left (hk ▸ hm)).ne'
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_of_mul_pos_right (hk ▸ hm)).ne'
  rw [← hk, Nat.cast_mul]
  field_simp

/-- The Euler class of the polar parts at the marks. -/
theorem eval_evenEuler_polarBundle (hg : 2 < 2 * g + n) {μ k : Fin n → ℕ} {m : ℕ} (hm : 0 < m)
    (hk : ∀ i, k i * μ i = m) (h) (w : ℂ) :
    ((polarBundle g μ k).evenEuler h hg).eval (algebraMap ℂ _ (w / m)) =
      ∏ i, algebraMap ℂ _ (coverFactor w (μ i)) *
        (algebraMap ℂ _ (w / μ i) - cotangentClass i) := by
  refine (congrArg (eval _) (evenEuler_pi hg _ h)).trans ((eval_prod _ _ _).trans
    (prod_congr rfl fun i _ => ?_))
  have hk0 : 0 < k i := Nat.pos_of_mul_pos_right ((hk i).symm ▸ hm)
  refine (congrArg (eval _) (evenEuler_sum _ _ hg (fun j => h ⟨i, .inl j⟩)
    (fun j => h ⟨i, .inr j⟩) _)).trans (eval_mul.trans ((mul_comm _ _).trans
      (congrArg₂ (· * ·) ((eval_evenEuler_trivial hg _ _).trans (congrArg _ ?_))
        ((eval_evenEuler_power_tangentBundle hg i hk0 _ _).trans (by
          rw [weight_mul_div hm (hk i)])))))
  refine (congrArg (fun x : ℕ => (x : ℂ) * _) (prod_polarWeight (k i) (μ i))).trans ?_
  rw [Fintype.card_fin, coverFactor, ← weight_mul_div hm (hk i)]
  push_cast
  ring

/-- **The chart at a stable vertex.** -/
theorem eval_evenEuler_stableVertex (hg : 2 < 2 * g + n) {μ k : Fin n → ℕ} {N m r : ℕ}
    {z : ∀ C : StableNodalCurve g n, Fin n → C.carrier → ℂ} (hz : IsMarkCoordinates (N + 1) z)
    (hN : ∀ i, μ i ≤ N) (hμ : ∀ i, 0 < μ i) (hm : 0 < m) (hk : ∀ i, k i * μ i = m)
    (hr : r + 2 = 2 * g + n + ∑ i, μ i) (w : ℂ) :
    let X := stableVertex hg hz hN hμ hm hk hr
    (X.bundle.evenEuler X.weight_pos hg).eval (algebraMap ℂ _ (w / m)) = algebraMap ℂ _ w *
      ∏ i, algebraMap ℂ _ (coverFactor w (μ i)) *
        (algebraMap ℂ _ (w / μ i) - cotangentClass i) := by
  intro X
  refine (congrArg (eval _) (evenEuler_sum _ _ hg (fun i => X.weight_pos (.inl i))
    (fun i => X.weight_pos (.inr i)) _)).trans (eval_mul.trans ((mul_comm _ _).trans
      (congrArg₂ (· * ·) ((eval_evenEuler_trivial hg _ _).trans (congrArg _ ?_))
        (eval_evenEuler_polarBundle hg hm hk _ w))))
  rw [Fintype.card_unit, pow_one, Fintype.prod_unique]
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hm.ne')

namespace VertexChart

variable {m r : ℕ} (h : 2 < 2 * g + n) (hg : g = 0) (hn : n = 3) (hm : 0 < m)

/-- **The chart at the end of one cover.** -/
theorem eval_evenEuler_ofCover {d k : ℕ} (hk : k * d = m) (hr : r = d - 1) (w : ℂ) :
    let X := ofCover hg hn hm hk hr
    (X.bundle.evenEuler X.weight_pos h).eval (algebraMap ℂ _ (w / m)) * algebraMap ℂ _ (w / d) =
      algebraMap ℂ _ (w * coverFactor w d) := by
  intro X
  have hd : d ≠ 0 := (Nat.pos_of_mul_pos_left (hk ▸ hm)).ne'
  have hw : (d : ℂ) * (k * (w / m)) = w := by
    rw [weight_mul_div hm hk, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hd)]
  refine (congrArg (· * _) (eval_evenEuler_trivial h X.weight_pos _)).trans ?_
  rw [prod_weight_ofCover, ← map_mul, coverFactor, ← weight_mul_div hm hk,
    show Fintype.card X.coord = d - 1 from Fintype.card_fin _,
    ← Nat.mul_factorial_pred hd]
  refine congrArg _ ?_
  push_cast
  linear_combination ((d - 1)! : ℂ) * (k * (w / m)) ^ (d - 1) * hw

/-- **The chart at a node between two covers.** -/
theorem eval_evenEuler_ofNode {p q k l : ℕ} (hk : k * p = m) (hl : l * q = m) (hr : r = p + q)
    (w : ℂ) :
    let X := ofNode hg hn hm hk hl hr
    (X.bundle.evenEuler X.weight_pos h).eval (algebraMap ℂ _ (w / m)) =
      algebraMap ℂ _ (w * (coverFactor w p * coverFactor w q) * (w / p + w / q)) := by
  intro X
  refine (eval_evenEuler_trivial h X.weight_pos _).trans (congrArg _ ?_)
  rw [prod_weight_ofNode, coverFactor, coverFactor, ← weight_mul_div hm hk, ← weight_mul_div hm hl,
    show Fintype.card X.coord = (p - 1) + ((q - 1) + (1 + 1)) by
      exact (Fintype.card_sum.trans (congrArg₂ _ (Fintype.card_fin _) (Fintype.card_sum.trans
        (congrArg₂ _ (Fintype.card_fin _) Fintype.card_sum))))]
  have hw : (m : ℂ) * (w / m) = w := mul_div_cancel₀ w (Nat.cast_ne_zero.2 hm.ne')
  push_cast
  linear_combination ((p - 1)! * (k * (w / m)) ^ (p - 1) * ((q - 1)! * (l * (w / m)) ^ (q - 1)) *
    ((k + l) * (w / m)) : ℂ) * hw

end VertexChart

end GromovWitten
