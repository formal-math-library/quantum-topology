/-
Linking numbers of closed curves on a twisted annulus about the great circle of the three-sphere.
-/
import Canon.Lemmas.Knot.SphereLinkingNumber
import Canon.Lemmas.Knot.TubeLinking

/-!
# Closed curves on a twisted annulus

The points of real disc coordinate of the `k` times twisted tube of the great circle form an
annulus that turns `k` times.  Disjoint closed curves on it that run `d₀` and `d₁` times round have
linking number `k d₀ d₁`: one of them is pushed off the annulus, and both are moved to multiples of
the great circle and its parallel.

* `Knot.SphereTube.linkingIntegral_annulus`: the Gauss linking integral after stereographic
  projection.
* `Knot.SphereTube.exists_sphereLinkingNumber_annulus`: the linking number.
-/

open scoped Manifold ContDiff
open Metric Real

noncomputable section

namespace Knot.SphereTube

/-- The last coordinate of a point of the tube is not that of the pole. -/
theorem tubeFun_three_ne_one (k : ℤ) (p : ℝ × ℂ) : tubeFun k p 3 ≠ 1 := by
  intro h
  have hn := norm_tubeFun k p
  have h2 : tubeFun k p 0 ^ 2 + tubeFun k p 1 ^ 2 = ((rho p)⁻¹) ^ 2 := by
    simp only [tubeFun, PiLp.smul_apply, smul_eq_mul, mul_pow, ← mul_add]
    simp
  have h3 := norm_sq_eq_sum_four (tubeFun k p)
  rw [hn, h] at h3
  have := inv_pos.2 (rho_pos p)
  nlinarith [sq_nonneg (tubeFun k p 2)]

/-- The tube in the stereographic projection. -/
def spaceTube (k : ℤ) (p : ℝ × ℂ) : EuclideanSpace ℝ (Fin 3) := stereoProj (tubeFun k p)

/-- The tube in the stereographic projection is smooth. -/
theorem contDiff_spaceTube (k : ℤ) : ContDiff ℝ ∞ (spaceTube k) := by
  have h := contDiff_euclidean.1 (contDiff_tubeFun k)
  refine ContDiff.smul (f := fun p => (1 - tubeFun k p 3)⁻¹)
    ((contDiff_const.sub (h 3)).inv fun p => sub_ne_zero.2 (tubeFun_three_ne_one k p).symm) ?_
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  exacts [h 0, h 1, h 2]

/-- Whole turns do not change the point of the tube. -/
theorem spaceTube_add (k d : ℤ) (t : ℝ) (w : ℂ) :
    spaceTube k (t + d * (2 * π), w) = spaceTube k (t, w) := by
  have h : Function.Periodic (fun t => tubeFun k (t, w)) (2 * π) := fun t =>
    tubeFun_add_two_pi k t w
  exact congrArg stereoProj (h.int_mul d t)

/-- Points of the tube with the same projection have the same disc coordinate. -/
theorem tubeFun_eq_of_spaceTube_eq {k : ℤ} {p q : ℝ × ℂ} (h : spaceTube k p = spaceTube k q) :
    tubeFun k p = tubeFun k q := by
  rw [← stereoInv_stereoProj (norm_tubeFun k p) (tubeFun_three_ne_one k p),
    ← stereoInv_stereoProj (norm_tubeFun k q) (tubeFun_three_ne_one k q)]
  exact congrArg (fun x => (stereoInv x : EuclideanSpace ℝ (Fin 4))) h

/-- Disjoint closed curves on the annulus that turns `k` times have Gauss linking integral
`4πk d₀ d₁`, where `d₀` and `d₁` count how often they run round. -/
theorem linkingIntegral_annulus (k : ℤ) {θ₀ θ₁ w₀ w₁ : ℝ → ℝ} (hθ₀ : ContDiff ℝ 2 θ₀)
    (hθ₁ : ContDiff ℝ 2 θ₁) (hw₀ : ContDiff ℝ 2 w₀) (hw₁ : ContDiff ℝ 2 w₁) {d₀ d₁ : ℤ}
    (hd₀ : ∀ t, θ₀ (t + 2 * π) = θ₀ t + d₀ * (2 * π))
    (hd₁ : ∀ t, θ₁ (t + 2 * π) = θ₁ t + d₁ * (2 * π))
    (hp₀ : Function.Periodic w₀ (2 * π)) (hp₁ : Function.Periodic w₁ (2 * π))
    (hne : ∀ s t, tubeFun k (θ₀ s, (w₀ s : ℂ)) ≠ tubeFun k (θ₁ t, (w₁ t : ℂ))) :
    linkingIntegral (fun s => spaceTube k (θ₀ s, (w₀ s : ℂ)))
      (fun t => spaceTube k (θ₁ t, (w₁ t : ℂ))) = d₀ * d₁ * (4 * π * k) := by
  have hF := contDiff_spaceTube k
  have hF1 : ∀ w : ℂ, ContDiff ℝ 1 fun t : ℝ => spaceTube k (t, w) := fun w =>
    (hF.of_le ENat.LEInfty.out).comp (contDiff_id.prodMk contDiff_const)
  have hper : ∀ w : ℂ, Function.Periodic (fun t : ℝ => spaceTube k (t, w)) (2 * π) := fun w t => by
    simpa using spaceTube_add k 1 t w
  have hne01 : ∀ s t, spaceTube k (s, 1) ≠ spaceTube k (t, 0) := fun s t h =>
    one_ne_zero (tubeFun_injective k (tubeFun_eq_of_spaceTube_eq h)).1
  have key := linkingIntegral_eq_of_contDiff_family
    (g₁ := fun u t => spaceTube k ((1 - u) * θ₀ t + u * (d₀ * t),
      (((1 - u) * w₀ t + u : ℝ) : ℂ) + ((u * (1 - u) : ℝ) : ℂ) * Complex.I))
    (g₂ := fun u t => spaceTube k ((1 - u) * θ₁ t + u * (d₁ * t), (((1 - u) * w₁ t : ℝ) : ℂ)))
    ?_ ?_ ?_ ?_ ?_ 0 1
  · simp only [sub_zero, one_mul, zero_mul, add_zero, sub_self, mul_zero, zero_add,
      Complex.ofReal_zero, Complex.ofReal_one] at key
    rw [key, linkingIntegral_comp_int_mul (c := fun t => spaceTube k (t, 1))
      (d := fun t => spaceTube k (t, 0)) (hF1 1) (hF1 0) (hper 1) (hper 0) hne01,
      linkingIntegral_symm (hF1 1) (hF1 0) hne01,
      ← linkingIntegral_stereoProj_greatCircle_parallel k]
    congr 2
    · funext s
      rw [spaceTube, tubeFun_zero]
    · funext t
      rw [spaceTube, tubeFun_one]
  · refine (hF.of_le ENat.LEInfty.out).comp (ContDiff.prodMk (by fun_prop) ?_)
    exact (Complex.ofRealCLM.contDiff.comp (by fun_prop :
      ContDiff ℝ 2 fun p : ℝ × ℝ => (1 - p.1) * w₀ p.2 + p.1)).add
        ((Complex.ofRealCLM.contDiff.comp (by fun_prop :
          ContDiff ℝ 2 fun p : ℝ × ℝ => p.1 * (1 - p.1))).mul contDiff_const)
  · exact (hF.of_le ENat.LEInfty.out).comp (ContDiff.prodMk (by fun_prop)
      (Complex.ofRealCLM.contDiff.comp (by fun_prop :
        ContDiff ℝ 2 fun p : ℝ × ℝ => (1 - p.1) * w₁ p.2)))
  · intro u t
    show spaceTube k _ = spaceTube k _
    rw [← spaceTube_add k d₀ ((1 - u) * θ₀ t + u * (d₀ * t)), hp₀, hd₀]
    congr 2
    ring
  · intro u t
    show spaceTube k _ = spaceTube k _
    rw [← spaceTube_add k d₁ ((1 - u) * θ₁ t + u * (d₁ * t)), hp₁, hd₁]
    congr 2
    ring
  · intro u s t h
    have h1 := tubeFun_eq_of_spaceTube_eq h
    have h2 := (tubeFun_injective k h1).1
    have him := congrArg Complex.im h2
    have hre := congrArg Complex.re h2
    simp at him hre
    rcases him with rfl | him
    · refine hne s t ?_
      simpa using h1
    · obtain rfl : u = 1 := by linarith
      simp at hre

/-- Two curves of a link that are the ends of a family of closed curves on the annulus that turns
`k` times have linking number `k` times a square. -/
theorem exists_sphereLinkingNumber_annulus (k : ℤ)
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
    {c : ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hc : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ c)
    (hp : ∀ u t, c (u, t + 2 * π) = c (u, t))
    (hA : ∀ p, ∃ θ w : ℝ, tubeMap k (θ, (w : ℂ)) = c p) (h0 : ∀ t, L 0 t = c (0, t))
    (h1 : ∀ t, L 1 t = c (1, t)) : ∃ d : ℤ, L.sphereLinkingNumber 0 1 = k * d ^ 2 := by
  let C : ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun p => c (p.2.re, p.1)
  have hC : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ C := hc.comp
    ((Complex.reCLM.contDiff.comp contDiff_snd).prodMk contDiff_fst).contMDiff
  obtain ⟨g, hg⟩ := (tube k).exists_continuous_lift_to_coordinates 0 ⟨C, hC.continuous⟩
    fun p => by
      obtain ⟨θ, w, h⟩ := hA (p.2.re, p.1)
      exact ⟨_, h⟩
  have hgs : ContDiff ℝ ∞ g := (tube k).contDiff_of_apply_comp 0 g.continuous (by
    rw [show (fun p => tube k 0 (g p)) = C from funext hg]
    exact hC)
  obtain ⟨d, hd⟩ := (tube k).exists_int_of_apply_comp_eq 0 g.continuous
    (g' := fun p : ℝ × ℂ => g (p.1 + 2 * π, p.2))
    (g.continuous.comp ((continuous_fst.add continuous_const).prodMk continuous_snd))
    fun p => by rw [hg, hg]; exact (hp p.2.re p.1).symm
  have hreal : ∀ p, ((g p).2.re : ℂ) = (g p).2 := fun p => by
    obtain ⟨θ, w, h⟩ := hA (p.2.re, p.1)
    have h' := (tubeMap_injective k ((hg p).trans h.symm)).1
    rw [h']
    simp
  have hcg : ∀ u t : ℝ, (c (u, t) : EuclideanSpace ℝ (Fin 4)) =
      tubeFun k ((g (t, (u : ℂ))).1, ((g (t, (u : ℂ))).2.re : ℂ)) := fun u t => by
    rw [hreal]
    exact congrArg Subtype.val (hg (t, (u : ℂ))).symm
  have hL : ∀ i t, (L i t : EuclideanSpace ℝ (Fin 4)) =
      tubeFun k ((g (t, ((i : ℕ) : ℂ))).1, ((g (t, ((i : ℕ) : ℂ))).2.re : ℂ)) := fun i t => by
    fin_cases i
    · simpa [h0] using hcg 0 t
    · simpa [h1] using hcg 1 t
  have hgu : ∀ i : ℂ, ContDiff ℝ 2 fun t : ℝ => g (t, i) := fun i =>
    (hgs.of_le ENat.LEInfty.out).comp (contDiff_id.prodMk contDiff_const)
  refine ⟨d, ?_⟩
  rw [L.sphereLinkingNumber_of_forall_ne_spherePole (fun i t h => ?_) (by decide)]
  · have hi := linkingIntegral_annulus k
      (θ₀ := fun t => (g (t, ((0 : ℕ) : ℂ))).1) (θ₁ := fun t => (g (t, ((1 : ℕ) : ℂ))).1)
      (w₀ := fun t => (g (t, ((0 : ℕ) : ℂ))).2.re) (w₁ := fun t => (g (t, ((1 : ℕ) : ℂ))).2.re)
      (hgu _).fst (hgu _).fst (Complex.reCLM.contDiff.comp (hgu _).snd)
      (Complex.reCLM.contDiff.comp (hgu _).snd) (d₀ := d) (d₁ := d)
      (fun t => congrArg Prod.fst (hd (t, _))) (fun t => congrArg Prod.fst (hd (t, _)))
      (fun t => ?_) (fun t => ?_) fun s t h => ?_
    · simp only [hL]
      refine (congrArg (fun x => round (x / (4 * π))) hi).trans ?_
      rw [show (d : ℝ) * d * (4 * π * k) / (4 * π) = ((k * d ^ 2 : ℤ) : ℝ) by
        push_cast
        field_simp, round_intCast]
    · simpa using congrArg (fun x : ℝ × ℂ => x.2.re) (hd (t, _))
    · simpa using congrArg (fun x : ℝ × ℂ => x.2.re) (hd (t, _))
    · have h' : L 0 s = L 1 t := Subtype.ext (by rw [hL, hL]; exact h)
      exact absurd (L.injective h').1 (by decide)
  · exact tubeFun_three_ne_one k _ (by rw [← hL i t, h]; simp [spherePole])

end Knot.SphereTube
