/-
Families of links of the solid torus given by lifts of their components.
-/
import Canon.Lemmas.FurtherTheory.TangleClosure.SeamDirection
import Canon.Lemmas.FloerLinks.GrigsbyNi.Seam.TwistMap
import Canon.Lemmas.Knot.OrientedImage

/-!
# Annular isotopies of lifted links

A link of the open solid torus lifts to curves in `D × ℝ`, and a smooth family of such curves is
an annular isotopy.  A link with the points and the directions of another one is annularly
isotopic to it.

## Main definitions

* `FurtherTheory.TangleClosure.IsTube`: curves in `D × ℝ` that lift the components of a link.

## Main results

* `FurtherTheory.TangleClosure.exists_isTubeLift`: a link of the open solid torus has lifts.
* `FurtherTheory.TangleClosure.annularIsotopic_of_isTube`: families of lifts are isotopies.
* `FurtherTheory.TangleClosure.annularIsotopic_of_carrier_eq`: links with the same points.
-/

open Set Filter Topology
open Real (cos sin)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

namespace TangleClosure

open Knot FloerLinks.GrigsbyNi.Braiding FloerLinks.GrigsbyNi.Seam

variable {m : ℕ} {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}

/-- Immersed curves over the open disc that return after `2π`, up to a whole height, and meet
each other and themselves, up to whole heights, only then. -/
structure IsTube (e : Fin m → ℝ → ℂ × ℝ) : Prop where
  contDiff : ∀ j, ContDiff ℝ ∞ (e j)
  norm_lt : ∀ j t, ‖(e j t).1‖ < 1
  period : ∀ j t, ∃ k : ℤ, e j (t + 2 * Real.pi) = ((e j t).1, (e j t).2 + k)
  deriv_ne_zero : ∀ j t, deriv (e j) t ≠ 0
  injective : ∀ i j s t (k : ℤ), e i s = ((e j t).1, (e j t).2 + k) →
    i = j ∧ ∃ l : ℤ, s - t = l * (2 * Real.pi)

/-- The lifts of a link are such curves. -/
theorem isTube_of_isTubeLift {e : Fin m → ℝ → ℂ × ℝ} (h : IsTubeLift L e) : IsTube e where
  contDiff := h.contDiff
  norm_lt := h.norm_lt
  period j t := by
    obtain ⟨h1, k, hk⟩ := h.exists_add_period j t
    exact ⟨k, Prod.ext h1 hk⟩
  deriv_ne_zero := h.deriv_ne_zero
  injective i j s t k he := L.injective <| by
    rw [h.apply_eq, h.apply_eq]
    exact (closureMap_eq_iff (h.norm_lt i s) (h.norm_lt j t)).2 ⟨by rw [he], k, by rw [he]⟩

/-- **Such curves lift a link.** -/
theorem IsTube.exists_link {e : Fin m → ℝ → ℂ × ℝ} (h : IsTube e) :
    ∃ L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m, IsTubeLift L e := by
  refine ⟨Link.ofContDiff (fun j t => closureMap (e j t))
    (fun j => contDiff_closureMap.comp (h.contDiff j)) (fun j t => ?_) (fun j t => ?_)
    (fun i j s t hst => ?_), h.contDiff, h.norm_lt, fun j t => rfl⟩
  · obtain ⟨k, hk⟩ := h.period j t
    show closureMap (e j (t + 2 * Real.pi)) = closureMap (e j t)
    rw [hk, closureMap_add_int]
  · exact deriv_closureMap_comp_ne_zero ((h.contDiff j).differentiable (by simp) t)
      (h.norm_lt j t) (h.deriv_ne_zero j t)
  · obtain ⟨h1, k, hk⟩ := (closureMap_eq_iff (h.norm_lt i s) (h.norm_lt j t)).1 hst
    exact h.injective i j s t k (Prod.ext h1 hk)

/-- **A smooth family of lifts is an annular isotopy.** -/
theorem annularIsotopic_of_isTube {e : ℝ → Fin m → ℝ → ℂ × ℝ}
    (hsm : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => e p.1 j p.2) (h : ∀ u, IsTube (e u))
    (hL : IsTubeLift L (e 0)) (hL' : IsTubeLift L' (e 1)) : L.AnnularIsotopic L' := by
  choose F hF using fun u => (h u).exists_link
  refine ⟨1, F, fun j => Link.contMDiff_prod_iff_contDiff.2 ?_, ?_, ?_, fun u => (hF u).isAnnular⟩
  · rw [show (fun p : ℝ × ℝ => F p.1 j p.2) = fun p => closureMap (e p.1 j p.2) from
      funext fun p => (hF p.1).apply_eq j p.2]
    exact contDiff_closureMap.comp (hsm j)
  · ext i t
    rw [(hF 0).apply_eq, ← hL.apply_eq]
    rfl
  · ext i t
    rw [(hF 1).apply_eq, ← hL'.apply_eq]

/-- The disc coordinate of the chart is continuous in space. -/
theorem continuous_closureChart_fst : Continuous fun v => (closureChart 0 v).1 := by
  have hc : ∀ i, Continuous fun v : EuclideanSpace ℝ (Fin 3) => v i := fun i =>
    (contDiff_euclidean.1 (contDiff_id (𝕜 := ℝ) (n := ∞)) i).continuous
  have hX : Continuous (chartX 0) :=
    ((hc 0).mul continuous_const).add ((hc 1).mul continuous_const)
  have hY : Continuous (chartY 0) :=
    ((hc 0).neg.mul continuous_const).add ((hc 1).mul continuous_const)
  exact (Complex.continuous_ofReal.comp (continuous_const.mul
    ((((hX.pow 2).add (hY.pow 2)).sqrt).sub continuous_const))).add
    ((Complex.continuous_ofReal.comp (continuous_const.sub (continuous_const.mul (hc 2)))).mul
      continuous_const)

/-- **A link of the open solid torus has lifts.** -/
theorem exists_isTubeLift (hL : ∀ j t, ∃ p : ℂ × ℝ, ‖p.1‖ < 1 ∧ L j t = closureMap p) :
    ∃ e, IsTubeLift L e := by
  choose p hp hpe using hL
  have hann : L.IsAnnular := fun j t => by
    rw [hpe]
    exact closureMap_mem_thickenedAnnulus (hp j t)
  choose θ hθ using exists_isAngle hann
  have hz : ∀ j t, (closureChart 0 (L j t)).1 = (p j t).1 := fun j t => by
    have hr := closureRadius_pos (hp j t)
    have hsq : chartX 0 (closureMap (p j t)) ^ 2 + chartY 0 (closureMap (p j t)) ^ 2 =
        (3 / 2 + (p j t).1.re / 2) ^ 2 := by
      rw [chartX_closureMap, chartY_closureMap, mul_pow, mul_pow, ← mul_add,
        Real.cos_sq_add_sin_sq, mul_one]
    have h2 : closureMap (p j t) 2 = 1 / 2 - (p j t).1.im / 2 := by simp [closureMap]
    rw [hpe, closureChart, hsq, Real.sqrt_sq hr.le, h2]
    refine Complex.ext ?_ ?_
    · simp; ring
    · simp; ring
  set e : Fin m → ℝ → ℂ × ℝ := fun j t =>
    ((closureChart 0 (L j t)).1, θ j t / (2 * Real.pi)) with he
  have hlt : ∀ j t, ‖(e j t).1‖ < 1 := fun j t => by
    simp only [he, hz]
    exact hp j t
  have happly : ∀ j t, L j t = closureMap (e j t) := fun j t => by
    have hr := closureRadius_pos (hp j t)
    obtain ⟨r, hr', hx, hy⟩ := (hθ j).2 t
    have h0 : (3 / 2 + (p j t).1.re / 2) * cos (2 * Real.pi * (p j t).2) = r * cos (θ j t) := by
      refine Eq.trans ?_ hx
      simp [hpe, closureMap]
    have h1 : (3 / 2 + (p j t).1.re / 2) * sin (2 * Real.pi * (p j t).2) = r * sin (θ j t) := by
      refine Eq.trans ?_ hy
      simp [hpe, closureMap]
    obtain rfl : r = 3 / 2 + (p j t).1.re / 2 := by
      refine (pow_left_inj₀ hr'.le hr.le two_ne_zero).1 ?_
      linear_combination -((3 / 2 + (p j t).1.re / 2) * cos (2 * Real.pi * (p j t).2) +
        r * cos (θ j t)) * h0 - ((3 / 2 + (p j t).1.re / 2) * sin (2 * Real.pi * (p j t).2) +
        r * sin (θ j t)) * h1 + (3 / 2 + (p j t).1.re / 2) ^ 2 *
        Real.sin_sq_add_cos_sq (2 * Real.pi * (p j t).2) - r ^ 2 * Real.sin_sq_add_cos_sq (θ j t)
    have h2 : 2 * Real.pi * (θ j t / (2 * Real.pi)) = θ j t := by field_simp
    rw [hpe j t, closureMap, closureMap, h0, h1]
    simp only [he, hz, h2]
  have hc : ∀ j, Continuous (e j) := fun j =>
    (continuous_closureChart_fst.comp (L.contDiff j).continuous).prodMk ((hθ j).1.div_const _)
  refine ⟨e, fun j => contDiff_iff_contDiffAt.2 fun t => ?_, hlt, happly⟩
  have hχ : ContDiffAt ℝ ∞ (closureChart (e j t).2) (L j t) := by
    rw [happly]
    exact contDiffAt_closureChart (chartX_closureMap_pos (hlt j t) (by simp))
  refine (hχ.comp t (L.contDiff j).contDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [(hc j).continuousAt.eventually
    (eventually_closureChart_closureMap (hlt j t))] with s hs
  rw [Function.comp_apply, happly, hs]

/-- Two links with the same points have equally many components. -/
theorem card_eq_of_carrier_eq {m' : ℕ} {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m'}
    (h : L.carrier = K.carrier) : m = m' := by
  have key : ∀ {k l : ℕ} (A : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k)
      (B : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l), A.carrier = B.carrier → k ≤ l := by
    intro k l A B hAB
    have hex : ∀ i, ∃ j, range (B j) ⊆ range (A i) := fun i => by
      obtain ⟨j, t, hjt⟩ := Link.mem_carrier.1 (hAB ▸ A.apply_mem_carrier i 0)
      obtain ⟨i', hi'⟩ := A.exists_subset_range_of_subset_carrier
        (isPreconnected_range (B.contDiff j).continuous) (range_nonempty _)
        (hAB ▸ range_subset_iff.2 (B.apply_mem_carrier j))
      obtain ⟨s, hs⟩ := hi' ⟨t, rfl⟩
      obtain rfl := (A.injective (hs.trans hjt)).1
      exact ⟨j, hi'⟩
    choose f hf using hex
    refine (Fintype.card_fin k) ▸ (Fintype.card_fin l) ▸ Fintype.card_le_of_injective f
      fun i i' hii => ?_
    obtain ⟨s, hs⟩ := hf i ⟨0, rfl⟩
    obtain ⟨s', hs'⟩ := hf i' ⟨0, rfl⟩
    rw [hii] at hs
    exact (A.injective (hs.trans hs'.symm)).1
  exact le_antisymm (key L K h) (key K L h.symm)

/-- **Links with the same points and the same directions are annularly isotopic.** -/
theorem annularIsotopic_of_carrier_eq (hL : L.IsAnnular) (h : L.carrier = L'.carrier)
    (hdir : ∀ i, ∃ j s t, L' i s = L j t ∧ SameRay ℝ (deriv (L' i) s) (deriv (L j) t)) :
    L.AnnularIsotopic L' := by
  obtain ⟨σ, hσ⟩ := Link.exists_perm_range_subset_of_carrier_eq L L' h
  have hex : ∀ i, ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧
      (∀ t, φ (t + 2 * Real.pi) = φ t + 2 * Real.pi) ∧ ∀ t, L' i t = L (σ i) (φ t) := fun i => by
    refine Link.exists_reparam_of_range_subset (L.contDiff _) (L.periodic _) (L.deriv_ne_zero _)
      (fun _ _ h => (L.injective h).2) (L'.contDiff i) (L'.periodic i) (L'.deriv_ne_zero i)
      (fun _ _ h => (L'.injective h).2) (hσ i) ?_
    obtain ⟨j, s, t, hst, hray⟩ := hdir i
    obtain ⟨t', ht'⟩ := hσ i ⟨s, rfl⟩
    obtain rfl : σ i = j := (L.injective (ht'.trans hst)).1
    obtain ⟨r, hr, hre⟩ := hray.exists_pos_right (L'.deriv_ne_zero i s) (L.deriv_ne_zero _ t)
    exact ⟨s, t, hst, r, hr, hre⟩
  choose φ hφ hpos hper hφL using hex
  set τ := Real.smoothTransition with hτ
  have hψ : ∀ (u : ℝ) (i : Fin m), ContDiff ℝ ∞ fun t : ℝ => (1 - τ u) * t + τ u * φ i t :=
    fun u i => (contDiff_const.mul contDiff_id).add (contDiff_const.mul (hφ i))
  have hψpos : ∀ (u : ℝ) (i : Fin m) (t : ℝ),
      0 < deriv (fun t : ℝ => (1 - τ u) * t + τ u * φ i t) t := fun u i t => by
    have hd : HasDerivAt (fun t : ℝ => (1 - τ u) * t + τ u * φ i t)
        ((1 - τ u) * 1 + τ u * deriv (φ i) t) t :=
      ((hasDerivAt_id t).const_mul _).add
        (((hφ i).differentiable (by simp) t).hasDerivAt.const_mul _)
    rw [hd.deriv]
    rcases (Real.smoothTransition.le_one u).lt_or_eq with h1 | h1
    · have := mul_nonneg (Real.smoothTransition.nonneg u) (hpos i t).le
      linarith
    · simp only [hτ, h1]
      linarith [hpos i t]
  have hψper : ∀ (u : ℝ) (i : Fin m) (t : ℝ), (1 - τ u) * (t + 2 * Real.pi) +
      τ u * φ i (t + 2 * Real.pi) = (1 - τ u) * t + τ u * φ i t + 2 * Real.pi := fun u i t => by
    rw [hper]
    ring
  refine ⟨σ, fun u => (L.reindex σ).reparam (fun i t => (1 - τ u) * t + τ u * φ i t) (hψ u)
    (hψpos u) (hψper u), fun i => Link.contMDiff_prod_iff_contDiff.2 ?_, ?_, ?_, fun u i t => ?_⟩
  · have hτc : ContDiff ℝ ∞ fun p : ℝ × ℝ => τ p.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    exact (L.contDiff (σ i)).comp (((contDiff_const.sub hτc).mul contDiff_snd).add
      (hτc.mul ((hφ i).comp contDiff_snd)))
  · ext i t
    simp [hτ, Real.smoothTransition.zero]
  · ext i t
    simp [hτ, Real.smoothTransition.one, hφL]
  · exact hL _ _

end TangleClosure

end FurtherTheory

end
