/-
The rotation of a product of a surface with the circle.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.LocalDiffeomorphFibres
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Products

/-!
# The rotation of a product

The parametrization of a product by the surface and a real coordinate of period one carries the
translations of that coordinate to a free action of the circle.

## Main results

* `InstantonKnot.Marked.exists_isRotation`: a product has a rotation.
-/

open scoped Manifold ContDiff
open Set Real

namespace FurtherProofs.InstantonKnot

/-- Two real numbers give the same point of the circle exactly if they differ by an integer. -/
theorem exp_two_pi_mul_eq_iff (s t : ℝ) :
    Circle.exp (2 * π * s) = Circle.exp (2 * π * t) ↔ ∃ k : ℤ, s = t + k := by
  rw [Circle.exp_eq_exp]
  refine exists_congr fun k => ?_
  rw [show 2 * π * t + k * (2 * π) = 2 * π * (t + k) by ring]
  exact mul_right_inj' two_pi_pos.ne'

/-- Every point of the circle is `exp (2 π i t)` for some `t`. -/
theorem exp_two_pi_mul_surjective : Function.Surjective fun t : ℝ => Circle.exp (2 * π * t) :=
  fun c => ⟨Complex.arg c / (2 * π), by
    simp only [mul_div_cancel₀ _ two_pi_pos.ne', Circle.exp_arg]⟩

/-- A product has a rotation. -/
theorem Marked.exists_isRotation {A : Marked} {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    (h : InstantonKnot.IsProduct S A.surface) : ∃ act, A.IsRotation act := by
  obtain ⟨f, hf, hper, hbij, hθ⟩ := h
  have hint : ∀ p t (k : ℤ), f (p, t + k) = f (p, t) := fun p t k => by
    simpa using (show Function.Periodic (fun t => f (p, t)) 1 from hper p).int_mul k t
  have hθ' : ∀ p t, A.surface (f (p, t)) = Circle.exp (2 * π * t) := fun p t => by
    rw [hθ, Circle.coe_exp]; push_cast; ring_nf
  have hfib : ∀ x y, f x = f y → x.1 = y.1 ∧ ∃ k : ℤ, x.2 = y.2 + k := by
    rintro ⟨p, t⟩ ⟨q, s⟩ e
    obtain ⟨k, rfl⟩ := (exp_two_pi_mul_eq_iff t s).1 (Circle.ext (by rw [← hθ', ← hθ', e]))
    have hs := (⟨Int.fract_nonneg s, Int.fract_lt_one s⟩ : Int.fract s ∈ Ico (0 : ℝ) 1)
    have h := hbij.injOn (x₁ := (p, Int.fract s)) (x₂ := (q, Int.fract s)) ⟨trivial, hs⟩
      ⟨trivial, hs⟩ (by
        rw [← hint p _ ⌊s⌋, ← hint q _ ⌊s⌋, Int.fract_add_floor, ← hint p s k, e])
    exact ⟨(Prod.ext_iff.1 h).1, k, rfl⟩
  have hsurj : Function.Surjective f := fun y => (hbij.surjOn (mem_univ y)).imp fun _ hx => hx.2
  let act : Circle → A.Y → A.Y := fun c y =>
    f ((Function.surjInv hsurj y).1,
      (Function.surjInv hsurj y).2 + Function.surjInv exp_two_pi_mul_surjective c)
  have hact : ∀ s p t, act (Circle.exp (2 * π * s)) (f (p, t)) = f (p, t + s) := by
    intro s p t
    obtain ⟨h1, k, hk⟩ := hfib _ _ (Function.surjInv_eq hsurj (f (p, t)))
    obtain ⟨l, hl⟩ := (exp_two_pi_mul_eq_iff _ s).1
      (Function.surjInv_eq exp_two_pi_mul_surjective (Circle.exp (2 * π * s)))
    change f (_, _ + _) = _
    rw [h1, hk, hl, show t + k + (s + l) = t + s + (k + l : ℤ) by push_cast; ring, hint]
  refine ⟨act, ⟨fun _ => mapsTo_univ _ _, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro y _
    obtain ⟨⟨p, t⟩, rfl⟩ := hsurj y
    simpa using hact 0 p t
  · intro b c y _
    obtain ⟨⟨p, t⟩, rfl⟩ := hsurj y
    obtain ⟨s, rfl⟩ := exp_two_pi_mul_surjective b
    obtain ⟨r, rfl⟩ := exp_two_pi_mul_surjective c
    simp only [hact]
    rw [← Circle.exp_add, ← mul_add, hact, add_assoc, add_comm s r]
  · intro c y _ e
    obtain ⟨⟨p, t⟩, rfl⟩ := hsurj y
    obtain ⟨s, rfl⟩ := exp_two_pi_mul_surjective c
    obtain ⟨-, k, hk⟩ := hfib _ _ ((hact s p t).symm.trans e)
    have := (exp_two_pi_mul_eq_iff s 0).2 ⟨k, by linarith⟩
    simpa using this
  · refine ContMDiff.contMDiffOn ?_
    refine ((Manifold.isLocalDiffeomorph_circleExp_mul two_pi_pos.ne').prodMap hf).contMDiff_of_comp
      (exp_two_pi_mul_surjective.prodMap hsurj) ?_
    have : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) (𝓡 3) ∞
        fun x : ℝ × S × ℝ => f (x.2.1, x.2.2 + x.1) :=
      hf.contMDiff.comp ((contMDiff_fst.comp contMDiff_snd).prodMk
        ((contMDiff_snd.comp contMDiff_snd).add contMDiff_fst))
    exact this.congr fun x => hact x.1 x.2.1 x.2.2
  · intro c y
    obtain ⟨⟨p, t⟩, rfl⟩ := hsurj y
    obtain ⟨s, rfl⟩ := exp_two_pi_mul_surjective c
    simp only [hact]
    rw [hθ', hθ', mul_add, Circle.exp_add, mul_comm]
    rfl

end FurtherProofs.InstantonKnot
