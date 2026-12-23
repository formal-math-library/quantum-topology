/-
Limits of functionals on a module that are linear over converging homomorphisms.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Limits of functionals on a finite module

Let `M` be a finite module over a `ℂ`-algebra `A`.  The functionals on the fibres of `M` at points
of `A` are the functionals on `M` that are linear over these points.  They converge if they do so on
elements that depend on the point and that span the fibre at the limit.

## Main results

* `GromovWitten.tendsto_apply_of_span`
-/

open Filter Topology

namespace GromovWitten

variable {A M : Type*} [CommRing A] [Algebra ℂ A] [AddCommGroup M] [Module A M] [Module.Finite A M]
  {α : Type*} {l : Filter α} {p : α → A →ₐ[ℂ] ℂ} {p₀ : A →ₐ[ℂ] ℂ} {μ : α → M →+ ℂ} {μ₀ : M →+ ℂ}
  {S : Type*} {J : S → Type*} [∀ s, Fintype (J s)] {x : ∀ s, J s → M} {b : ∀ s, J s → α → ℂ}
  {b₀ : ∀ s, J s → ℂ}

/-- **Functionals converge on a finite module** if they converge on enough elements: `μ a` is linear
over the point `p a`, the points tend to `p₀`, and the elements `∑ j, b₀ s j • x s j` span the fibre
of the module at `p₀`. -/
theorem tendsto_apply_of_span (hp : ∀ c, Tendsto (fun a => p a c) l (𝓝 (p₀ c)))
    (hμ : ∀ a c y, μ a (c • y) = p a c * μ a y) (hμ₀ : ∀ c y, μ₀ (c • y) = p₀ c * μ₀ y)
    (hb : ∀ s j, Tendsto (b s j) l (𝓝 (b₀ s j)))
    (h : ∀ s, Tendsto (fun a => ∑ j, b s j a * μ a (x s j)) l (𝓝 (∑ j, b₀ s j * μ₀ (x s j))))
    (hspan : ∀ ν : M →+ ℂ, (∀ c y, ν (c • y) = p₀ c * ν y) →
      (∀ s, ∑ j, b₀ s j * ν (x s j) = 0) → ν = 0) (y : M) :
    Tendsto (fun a => μ a y) l (𝓝 (μ₀ y)) := by
  obtain ⟨G, hG⟩ := Module.Finite.fg_top (R := A) (M := M)
  refine tendsto_iff_ultrafilter _ _ _ |>.2 fun U hU => ?_
  -- the functionals, divided by numbers that make them bounded
  let N (ν : M →+ ℂ) : ℝ := 1 + ∑ g ∈ G, ‖ν g‖
  have hN (ν : M →+ ℂ) : 1 ≤ N ν :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  let c (a : α) : ℝ := (N (μ a))⁻¹
  have hc (a) : 0 < c a := inv_pos.2 (one_pos.trans_le (hN _))
  have h1 (g) (hg : g ∈ G) : ∃ m, Tendsto (fun a => (c a : ℂ) * μ a g) U (𝓝 m) := by
    have hb (a) : ‖(c a : ℂ) * μ a g‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc a).le,
        inv_mul_le_one₀ (one_pos.trans_le (hN _))]
      exact (Finset.single_le_sum (f := fun g => ‖μ a g‖) (fun _ _ => norm_nonneg _) hg).trans
        (le_add_of_nonneg_left zero_le_one)
    obtain ⟨m, -, hm⟩ := (isCompact_closedBall (0 : ℂ) 1).ultrafilter_le_nhds
      (U.map fun a => (c a : ℂ) * μ a g) (le_principal_iff.2 (Ultrafilter.mem_map.2
        (univ_mem' fun a => mem_closedBall_zero_iff.2 (hb a))))
    exact ⟨m, hm⟩
  obtain ⟨r, ⟨hr0, -⟩, hr⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).ultrafilter_le_nhds (U.map c)
    (le_principal_iff.2 (Ultrafilter.mem_map.2 (univ_mem' fun a =>
      ⟨(hc a).le, inv_le_one_of_one_le₀ (hN _)⟩)))
  replace hr : Tendsto c U (𝓝 r) := hr
  have h2 (y : M) : ∃ m, Tendsto (fun a => (c a : ℂ) * μ a y) U (𝓝 m) := by
    induction hG.ge (Submodule.mem_top (x := y)) using Submodule.span_induction with
    | mem g hg => exact h1 g hg
    | zero => exact ⟨0, by simp only [map_zero, mul_zero, tendsto_const_nhds]⟩
    | add y z _ _ hy hz =>
      obtain ⟨m, hm⟩ := hy
      obtain ⟨m', hm'⟩ := hz
      exact ⟨m + m', by simpa only [map_add, mul_add] using hm.add hm'⟩
    | smul d y _ hy =>
      obtain ⟨m, hm⟩ := hy
      exact ⟨p₀ d * m, by simpa only [hμ, mul_left_comm] using ((hp d).mono_left hU).mul hm⟩
  choose ν hν using h2
  have hadd (y z) : ν (y + z) = ν y + ν z :=
    tendsto_nhds_unique (hν _) (((hν y).add (hν z)).congr fun a => by rw [map_add, mul_add])
  have hsmul (d y) : ν (d • y) = p₀ d * ν y :=
    tendsto_nhds_unique (hν _) ((((hp d).mono_left hU).mul (hν y)).congr fun a => by
      rw [hμ, mul_left_comm])
  have hrc : Tendsto (fun a => (c a : ℂ)) U (𝓝 r) := (Complex.continuous_ofReal.tendsto r).comp hr
  -- the limit is a multiple of `μ₀`
  have h3 (y) : ν y = r * μ₀ y := by
    refine sub_eq_zero.1 (DFunLike.congr_fun (hspan (AddMonoidHom.mk' ν hadd -
      (AddMonoidHom.mulLeft (r : ℂ)).comp μ₀) (fun d y => ?_) fun s => ?_) y)
    · change ν (d • y) - r * μ₀ (d • y) = p₀ d * (ν y - r * μ₀ y)
      rw [hsmul, hμ₀, mul_sub, mul_left_comm]
    · change ∑ j, b₀ s j * (ν (x s j) - r * μ₀ (x s j)) = 0
      simp only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero]
      refine tendsto_nhds_unique (f := fun a => ∑ j, b s j a * (c a * μ a (x s j)))
        (tendsto_finsetSum _ fun j _ => ((hb s j).mono_left hU).mul (hν _)) ?_
      simpa only [Finset.mul_sum, mul_left_comm] using hrc.mul ((h s).mono_left hU)
  have h4 : r * N μ₀ = 1 := by
    have h5 : Tendsto (fun a => c a + ∑ g ∈ G, ‖(c a : ℂ) * μ a g‖) U
        (𝓝 (r + ∑ g ∈ G, ‖ν g‖)) := hr.add (tendsto_finsetSum _ fun g _ => (hν g).norm)
    have h6 (a) : c a + ∑ g ∈ G, ‖(c a : ℂ) * μ a g‖ = 1 := by
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc a).le, ← Finset.mul_sum]
      rw [← mul_one_add]
      exact inv_mul_cancel₀ (one_pos.trans_le (hN _)).ne'
    simp only [h6] at h5
    rw [tendsto_nhds_unique tendsto_const_nhds h5]
    simp only [h3, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, ← Finset.mul_sum]
    exact mul_one_add _ _
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (left_ne_zero_of_mul (h4.trans_ne one_ne_zero))
  have h5 := (hν y).div hrc hr'
  rw [h3, mul_div_cancel_left₀ _ hr'] at h5
  exact h5.congr fun a => mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (hc a).ne')

end GromovWitten
