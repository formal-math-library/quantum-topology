/-
Maps to the circle made constant along the lines of a collar.
-/
import Canon.Lemmas.Manifold.EmbeddedPushforward
import Canon.Lemmas.Manifold.PeriodExact
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CircleMaps
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Topology.Homotopy.Lifting

/-!
# Maps to the circle on a collar

Along the lines of a collar a map to the circle changes by the exponential of a function.  So it can
be multiplied by the exponential of a function on the whole manifold to become constant along these
lines.

## Main results

* `FurtherProofs.InstantonKnot.exists_exp_mul_line`
* `FurtherProofs.InstantonKnot.contMDiff_of_mul_exp`
* `FurtherProofs.InstantonKnot.exists_isCircleMap_collar`
-/

open scoped Manifold ContDiff unitInterval
open Set Topology
open FurtherProofs.PropertyP (IsCircleMap)

namespace FurtherProofs.InstantonKnot

/-- Along the lines of a product a map to the circle is multiplied by the exponential of a function
that vanishes on the base. -/
theorem exists_exp_mul_line {S : Type*} [TopologicalSpace S] {g : S × ℝ → ℂ} (hg : Continuous g)
    (h1 : ∀ x, ‖g x‖ = 1) : ∃ b : S × ℝ → ℝ, Continuous b ∧ (∀ p, b (p, 0) = 0) ∧
      ∀ p t, g (p, t) = g (p, 0) * Complex.exp (b (p, t) * .I) := by
  let c : C(S × ℝ, Circle) := ⟨fun x => ⟨g x, mem_sphere_zero_iff_norm.2 (h1 x)⟩,
    hg.subtype_mk _⟩
  let H : C(I × (S × ℝ), Circle) := ⟨fun q => c (q.2.1, q.1 * q.2.2) / c (q.2.1, 0), by fun_prop⟩
  have h0 : ∀ a, H (0, a) = Circle.exp (ContinuousMap.const (S × ℝ) (0 : ℝ) a) := fun a => by
    simp [H]
  let L := Circle.isCoveringMap_exp.liftHomotopy H _ h0
  have hL : ∀ a, Circle.exp (L (1, a)) = c a / c (a.1, 0) := fun a =>
    (congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H _ h0) (1, a)).trans (by simp [H])
  refine ⟨fun a => L (1, a) - L (1, (a.1, 0)), by fun_prop, fun p => sub_self _, fun p t => ?_⟩
  have h2 : c (p, t) = Circle.exp (L (1, (p, t)) - L (1, (p, 0))) * c (p, 0) := by
    rw [Circle.exp_sub, hL, hL]
    simp
  show ((c (p, t) : Circle) : ℂ) = _
  rw [h2, Circle.coe_mul, Circle.coe_exp, mul_comm]
  rfl

/-- A continuous function is smooth if its exponential carries one smooth map to the circle to
another. -/
theorem contMDiff_of_mul_exp {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} (hf : Continuous f) {g g' : M → ℂ} (hg : ContMDiff J 𝓘(ℝ, ℂ) ∞ g)
    (hg' : ContMDiff J 𝓘(ℝ, ℂ) ∞ g') (h1 : ∀ x, ‖g x‖ = 1)
    (h : ∀ x, g' x = g x * Complex.exp (f x * .I)) : ContMDiff J 𝓘(ℝ) ∞ f := by
  have h2 : ContMDiff J 𝓘(ℝ) ∞ fun x => f x / (2 * Real.pi) :=
    Manifold.contMDiff_of_contMDiff_exp J (hf.div_const _) <|
      (((Complex.conjCLE.contDiff.comp contDiff_fst).mul contDiff_snd :
        ContDiff ℝ ∞ fun p : ℂ × ℂ => (starRingEnd ℂ) p.1 * p.2).contMDiff.comp
          (hg.prodMk_space hg')).congr fun x => by
        show _ = (starRingEnd ℂ) (g x) * g' x
        rw [h, ← mul_assoc, Complex.conj_mul', h1, Complex.ofReal_div]
        push_cast
        rw [mul_div_cancel₀ _ (by simp [Real.pi_ne_zero]), one_pow, one_mul]
  exact ((contDiff_id.mul (contDiff_const (c := 2 * Real.pi))).contMDiff.comp h2).congr fun x =>
    (div_mul_cancel₀ _ Real.two_pi_pos.ne').symm

/-- **Maps to the circle on a collar.**  A map to the circle is made constant along the lines of a
collar, inside its class. -/
theorem exists_isCircleMap_collar {S Y : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [CompactSpace S]
    [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [T2Space Y] {u : S × ℝ → Y} (hu : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ u)
    (hue : IsOpenEmbedding u) {θ : Y → ℂ} (hθ : IsCircleMap θ) {e : S → ℂ}
    (he : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ e) {κ : C(S, ℝ)}
    (hκ : ∀ p, e p = θ (u (p, 0)) * Complex.exp (κ p * .I)) :
    ∃ k : C(Y, ℝ), IsCircleMap (fun y => θ y * Complex.exp (k y * .I)) ∧
      (∀ p, k (u (p, 0)) = κ p) ∧
        ∀ p, ∀ t ∈ Icc (-1 : ℝ) 1, θ (u (p, t)) * Complex.exp (k (u (p, t)) * .I) = e p := by
  obtain ⟨b, hb, hb0, hbu⟩ := exists_exp_mul_line (hθ.contMDiff.continuous.comp hue.continuous)
    fun x => hθ.norm_eq_one _
  have hs : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) ∞ fun x => θ (u x) :=
    hθ.contMDiff.comp hu.contMDiff
  have hs0 : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun p => θ (u (p, 0)) :=
    hs.comp (contMDiff_id.prodMk contMDiff_const)
  have hκs : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ κ :=
    contMDiff_of_mul_exp κ.continuous hs0 he (fun p => hθ.norm_eq_one _) hκ
  have hbs : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ b :=
    contMDiff_of_mul_exp hb (hs0.comp contMDiff_fst) hs (fun p => hθ.norm_eq_one _)
      fun x => hbu x.1 x.2
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let f : S × ℝ → ℝ := fun x => χ x.2 * (κ x.1 - b x)
  have hf : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ f :=
    (χ.contDiff.contMDiff.comp contMDiff_snd).mul ((hκs.comp contMDiff_fst).sub hbs)
  have hk := Manifold.contMDiff_extend_zero hu hue.injective hf
    (isCompact_univ.prod (isCompact_closedBall (0 : ℝ) 2)) fun x hx => by
      have h2 : χ x.2 = 0 := χ.zero_of_le_dist (by simpa using hx : _ < _).le
      rw [show f x = χ x.2 * _ from rfl, h2, zero_mul]
  have hfk : ∀ x, Function.extend u f 0 (u x) = f x := hue.injective.extend_apply _ _
  have hχ : ∀ t ∈ Icc (-1 : ℝ) 1, χ t = 1 := fun t ht =>
    χ.one_of_mem_closedBall (by simpa [abs_le] using ht)
  refine ⟨⟨_, hk.continuous⟩, hθ.mul (.exp hk), fun p => (hfk _).trans ?_, fun p t ht => ?_⟩
  · rw [show f (p, 0) = χ 0 * (κ p - b (p, 0)) from rfl, hχ 0 (by simp), hb0, sub_zero, one_mul]
  · show θ (u (p, t)) * Complex.exp (Function.extend u f 0 (u (p, t)) * .I) = e p
    rw [hfk, show f (p, t) = χ t * (κ p - b (p, t)) from rfl, hχ t ht, one_mul, hκ,
      show θ (u (p, t)) = _ from hbu p t, mul_assoc, ← Complex.exp_add, ← add_mul,
      ← Complex.ofReal_add, add_sub_cancel]
    rfl

end FurtherProofs.InstantonKnot
