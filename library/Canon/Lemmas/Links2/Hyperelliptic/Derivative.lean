/-
The derivatives of the affine coordinates of a Riemann surface.
-/
import Canon.Lemmas.Links2.Hyperelliptic.Model
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.InjectiveDeriv
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# The derivatives of affine coordinates

At each point of an affine piece of a surface one of the coordinates is a local coordinate.  On the
curve `y ^ 2 = p(x)` one has `2 y dy = p'(x) dx`.
-/

open Polynomial Set Filter Topology Manifold

open scoped ContDiff

namespace Published2.Hyperelliptic

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ}

/-- A holomorphic function is a holomorphic function of every chart. -/
theorem differentiableAt_comp_symm {f : S → ℂ} {z : S} {t : ℂ} (ht : t ∈ (chartAt ℂ z).target)
    (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f ((chartAt ℂ z).symm t)) :
    DifferentiableAt ℂ (f ∘ (chartAt ℂ z).symm) t := by
  have : IsManifold 𝓘(ℂ) 1 S := .of_le (n := ω) (by simp)
  exact mdifferentiableAt_iff_differentiableAt.1
    (hf.comp t (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ z) ht))

/-- The difference quotients of a polynomial in one of its variables. -/
theorem exists_slope (f : MvPolynomial (Fin 2) ℂ) (i : Fin 2) :
    ∃ k : (Fin 2 → ℂ) × ℂ → ℂ, Continuous k ∧ (∀ w, k (w, w i) = (f.pderiv i).eval w) ∧
      ∀ w b, f.eval (Function.update w i b) - f.eval w = (b - w i) * k (w, b) := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨0, continuous_const, by simp, by simp⟩
  | add p q hp hq =>
    obtain ⟨k, hk, hk', hk''⟩ := hp
    obtain ⟨l, hl, hl', hl''⟩ := hq
    refine ⟨k + l, hk.add hl, fun w => by simp [hk', hl'], fun w b => ?_⟩
    simp only [map_add, Pi.add_apply]
    linear_combination hk'' w b + hl'' w b
  | mul_X p j hp =>
    obtain ⟨k, hk, hk', hk''⟩ := hp
    rcases eq_or_ne j i with rfl | hij
    · refine ⟨fun w => w.2 * k w + p.eval w.1, (continuous_snd.mul hk).add
        ((MvPolynomial.continuous_eval p).comp continuous_fst),
        fun w => by simp [hk', add_comm], fun w b => ?_⟩
      simp only [map_mul, MvPolynomial.eval_X, Function.update_self]
      linear_combination b * hk'' w b
    · refine ⟨fun w => w.1 j * k w, by fun_prop,
        fun w => by simp [hk', MvPolynomial.pderiv_X_of_ne hij], fun w b => ?_⟩
      simp only [map_mul, MvPolynomial.eval_X, Function.update_of_ne hij]
      linear_combination w j * hk'' w b

/-- On a nonsingular curve the function `x` is a local coordinate where `∂f / ∂Y ≠ 0`, and `y` is
one where `∂f / ∂X ≠ 0`. -/
theorem IsAffinePiece.deriv_ne_zero {f : MvPolynomial (Fin 2) ℂ} {U : Set S} {x y : S → ℂ}
    (h : IsAffinePiece f U x y) {z : S} (hz : z ∈ U) {i j : Fin 2} (hij : j ≠ i)
    (hf : (f.pderiv i).eval ![x z, y z] ≠ 0) :
    deriv ((fun t => ![x t, y t] j) ∘ (chartAt ℂ z).symm) (chartAt ℂ z z) ≠ 0 := by
  let c (t : S) : Fin 2 → ℂ := ![x t, y t]
  obtain ⟨k, hk, hk', hk''⟩ := exists_slope f i
  have hc (j : Fin 2) : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun t => c t j) U := by
    fin_cases j
    exacts [h.mdifferentiableOn_x, h.mdifferentiableOn_y]
  have hc' : ContinuousAt c z :=
    continuousAt_pi.2 fun j => (hc j).continuousOn.continuousAt (h.isOpen.mem_nhds hz)
  obtain ⟨N, hN, hkN⟩ : ∃ N ∈ 𝓝 z, ∀ s ∈ N, ∀ t ∈ N, k (c s, c t i) ≠ 0 := by
    have h1 : ContinuousAt (fun q : S × S => k (c q.1, c q.2 i)) (z, z) :=
      hk.continuousAt.comp (hc'.fst'.prodMk (((continuous_apply i).continuousAt.comp hc').snd'))
    have h2 := h1.eventually_ne ((hk' (c z)).trans_ne hf)
    rw [nhds_prod_eq] at h2
    exact eventually_prod_self_iff.1 h2
  have hinj : InjOn (fun t => c t j) (U ∩ N) := fun s hs t ht hst => by
    have h1 : Function.update (c s) i (c t i) = c t := by
      funext l
      rcases eq_or_ne l i with rfl | hl
      · exact Function.update_self ..
      · obtain rfl : l = j := by omega
        rw [Function.update_of_ne hl]
        exact hst
    have h2 := hk'' (c s) (c t i)
    rw [h1, show f.eval (c t) = 0 from h.bijOn_curve.mapsTo ht.1,
      show f.eval (c s) = 0 from h.bijOn_curve.mapsTo hs.1, sub_self, zero_eq_mul] at h2
    rw [sub_eq_zero.1 (h2.resolve_right (hkN s hs.2 t ht.2)), Function.update_eq_self] at h1
    exact h.bijOn_curve.injOn hs.1 ht.1 h1
  have hz' : (chartAt ℂ z).symm (chartAt ℂ z z) = z :=
    (chartAt ℂ z).left_inv (mem_chart_source ℂ z)
  refine StableMappingClass.Moduli.deriv_ne_zero_of_injOn ((chartAt ℂ z).isOpen_inter_preimage_symm
    (h.isOpen.inter (isOpen_interior (s := N)))) (fun t ht => ?_) (fun s hs t ht hst => ?_)
    ⟨mem_chart_target ℂ z, ?_⟩
  · exact (differentiableAt_comp_symm ht.1 ((hc j _ ht.2.1).mdifferentiableAt
      (h.isOpen.mem_nhds ht.2.1))).differentiableWithinAt
  · exact (chartAt ℂ z).symm.injOn hs.1 ht.1 (hinj ⟨hs.2.1, interior_subset hs.2.2⟩
      ⟨ht.2.1, interior_subset ht.2.2⟩ hst)
  · rw [mem_preimage, hz']
    exact ⟨hz, mem_interior_iff_mem_nhds.2 hN⟩

variable {p : ℂ[X]} {U V : Set S} {x y u v : S → ℂ} {E : Equation g}

/-- On the curve `y ^ 2 = p(x)` one has `2 y dy = p'(x) dx`. -/
theorem IsAffinePiece.two_mul_deriv (h : IsAffinePiece (curvePolynomial p) U x y) {z : S} {t : ℂ}
    (ht : t ∈ (chartAt ℂ z).target) (hU : (chartAt ℂ z).symm t ∈ U) :
    2 * y ((chartAt ℂ z).symm t) * deriv (y ∘ (chartAt ℂ z).symm) t =
      p.derivative.eval (x ((chartAt ℂ z).symm t)) * deriv (x ∘ (chartAt ℂ z).symm) t := by
  have hx := differentiableAt_comp_symm ht
    ((h.mdifferentiableOn_x _ hU).mdifferentiableAt (h.isOpen.mem_nhds hU))
  have hy := differentiableAt_comp_symm ht
    ((h.mdifferentiableOn_y _ hU).mdifferentiableAt (h.isOpen.mem_nhds hU))
  have h₁ : (fun s => (y ∘ (chartAt ℂ z).symm) s ^ 2) =ᶠ[𝓝 t]
      fun s => p.eval ((x ∘ (chartAt ℂ z).symm) s) := by
    filter_upwards [((chartAt ℂ z).continuousAt_symm ht).eventually_mem (h.isOpen.mem_nhds hU)]
      with s hs using h.mem _ hs
  have h₂ := (hy.hasDerivAt.pow 2).congr_of_eventuallyEq h₁.symm
  have h₃ := h₂.unique ((p.hasDerivAt _).comp t hx.hasDerivAt)
  simpa using h₃

/-- The derivative of `u = 1 / x` in a chart. -/
theorem IsModel.hasDerivAt_u (h : IsModel E U V x y u v) {z : S} (hU : z ∈ U) (hV : z ∈ V) :
    HasDerivAt (u ∘ (chartAt ℂ z).symm)
      (-deriv (x ∘ (chartAt ℂ z).symm) (chartAt ℂ z z) / x z ^ 2) (chartAt ℂ z z) := by
  have hz := mem_chart_source ℂ z
  have ht := (chartAt ℂ z).map_source hz
  have hzt := (chartAt ℂ z).left_inv hz
  have hx : DifferentiableAt ℂ (x ∘ (chartAt ℂ z).symm) (chartAt ℂ z z) :=
    differentiableAt_comp_symm ht (by
      rw [hzt]
      exact (h.affine.mdifferentiableOn_x z hU).mdifferentiableAt (h.affine.isOpen.mem_nhds hU))
  have h₁ := hx.hasDerivAt.inv (by
    rw [Function.comp_apply, hzt]
    exact (h.mem_iff z hU).1 hV)
  rw [Function.comp_apply, hzt] at h₁
  refine h₁.congr_of_eventuallyEq ?_
  filter_upwards [((chartAt ℂ z).continuousAt_symm ht).eventually_mem
    ((h.affine.isOpen.inter h.infinity.isOpen).mem_nhds (by rw [hzt]; exact ⟨hU, hV⟩))] with t ht
  exact (h.eq_change _ ht).1

end Published2.Hyperelliptic
