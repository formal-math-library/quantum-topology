/-
Gluing changes of parameter: local reparametrisation of a curve along another one, and smooth
monotone functions with two prescribed germs.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.Tangle.Reparam
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Gluing changes of parameter

One-variable calculus for changes of parameter of smooth curves.

* `MonotoneInterpolation.exists_contDiff_deriv_pos_between`: two germs of smooth functions with
  positive derivative at `t₀ < t₁`, the value of the first at `t₀` below the value of the second
  at `t₁`, are germs of one smooth function with positive derivative on the whole line.

Smoothness of a germ means smoothness at all points near the base point: in Mathlib a function
can be of class `C^∞` at a point without being so on any neighbourhood of it.
-/

open Set Filter
open scoped ContDiff Topology

namespace FurtherProofs.RationalSurgery.MonotoneInterpolation

open _root_.MonotoneInterpolation
open FurtherProofs.RationalSurgery

/-- A function that is smooth near `t₀` with positive derivative at `t₀` agrees on a closed
interval round `t₀` with an increasing diffeomorphism of the line. -/
theorem exists_isIncrDiffeo_eqOn_of_eventually {f : ℝ → ℝ} {t₀ : ℝ}
    (hf : ∀ᶠ t in 𝓝 t₀, ContDiffAt ℝ ∞ f t) (hd : 0 < deriv f t₀) :
    ∃ r > 0, ∃ g : ℝ → ℝ, TangleB.IsIncrDiffeo g ∧ EqOn g f (Icc (t₀ - r) (t₀ + r)) := by
  obtain ⟨U, hU, hUo, ht₀U⟩ := eventually_nhds_iff.1 hf
  have hfU : ContDiffOn ℝ ∞ f U := fun t ht => (hU t ht).contDiffWithinAt
  have hf' : ContDiffOn ℝ ∞ (deriv f) U := hfU.deriv_of_isOpen hUo le_rfl
  have hV : IsOpen (U ∩ deriv f ⁻¹' Ioi 0) :=
    hf'.continuousOn.isOpen_inter_preimage hUo isOpen_Ioi
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV t₀ ⟨ht₀U, hd⟩
  have hI : Icc (t₀ - ε / 2) (t₀ + ε / 2) ⊆ U ∩ deriv f ⁻¹' Ioi 0 := by
    intro t ht
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  obtain ⟨g, hg, hgf⟩ := TangleB.IsIncrDiffeo.exists_extension (by linarith) hUo
    (hI.trans inter_subset_left) hfU fun t ht => (hI ht).2
  exact ⟨ε / 2, by positivity, g, hg, hgf⟩

/-- **Two germs of increasing functions are germs of one increasing function.**  Let `t₀ < t₁`,
let `ψ₀` be smooth near `t₀` and `ψ₁` smooth near `t₁`, with positive derivatives at these points
and `ψ₀ t₀ < ψ₁ t₁`.  Then there is a smooth function on the line with everywhere positive
derivative that agrees with `ψ₀` near `t₀` and with `ψ₁` near `t₁`. -/
theorem exists_contDiff_deriv_pos_between {t₀ t₁ : ℝ} (ht : t₀ < t₁) {ψ₀ ψ₁ : ℝ → ℝ}
    (h₀ : ∀ᶠ t in 𝓝 t₀, ContDiffAt ℝ ∞ ψ₀ t) (h₁ : ∀ᶠ t in 𝓝 t₁, ContDiffAt ℝ ∞ ψ₁ t)
    (hs : ψ₀ t₀ < ψ₁ t₁) (d₀ : 0 < deriv ψ₀ t₀) (d₁ : 0 < deriv ψ₁ t₁) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧ φ =ᶠ[𝓝 t₀] ψ₀ ∧ φ =ᶠ[𝓝 t₁] ψ₁ := by
  -- the germs as increasing diffeomorphisms of the line
  obtain ⟨r₀, hr₀, g₀, hg₀, hgψ₀⟩ := exists_isIncrDiffeo_eqOn_of_eventually h₀ d₀
  obtain ⟨r₁, hr₁, g₁, hg₁, hgψ₁⟩ := exists_isIncrDiffeo_eqOn_of_eventually h₁ d₁
  have hg₀t : g₀ t₀ = ψ₀ t₀ := hgψ₀ ⟨by linarith, by linarith⟩
  have hg₁t : g₁ t₁ = ψ₁ t₁ := hgψ₁ ⟨by linarith, by linarith⟩
  -- the middle function: a line of small positive slope between the two values
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = (ψ₁ t₁ - ψ₀ t₀) / (2 * (t₁ - t₀)) := ⟨_, rfl⟩
  have hepos : 0 < e := by
    rw [he]
    exact div_pos (by linarith) (by linarith)
  have hemul : e * (t₁ - t₀) = (ψ₁ t₁ - ψ₀ t₀) / 2 := by
    have hne : t₁ - t₀ ≠ 0 := (sub_pos.2 ht).ne'
    rw [he]
    field_simp
  obtain ⟨M, hM⟩ : ∃ M : ℝ → ℝ,
      M = fun t => (ψ₀ t₀ + ψ₁ t₁) / 2 + e * (t - (t₀ + t₁) / 2) := ⟨_, rfl⟩
  have hMc : ContDiff ℝ ∞ M := by
    rw [hM]
    fun_prop
  have hMd : ∀ t, deriv M t = e := by
    intro t
    have : HasDerivAt M (e * 1) t := by
      rw [hM]
      exact (((hasDerivAt_id t).sub_const _).const_mul e).const_add _
    rw [this.deriv, mul_one]
  have hM₀ : g₀ t₀ < M t₀ := by
    rw [hg₀t, hM]
    change ψ₀ t₀ < (ψ₀ t₀ + ψ₁ t₁) / 2 + e * (t₀ - (t₀ + t₁) / 2)
    nlinarith
  have hM₁ : M t₁ < g₁ t₁ := by
    rw [hg₁t, hM]
    change (ψ₀ t₀ + ψ₁ t₁) / 2 + e * (t₁ - (t₀ + t₁) / 2) < ψ₁ t₁
    nlinarith
  -- the inequalities persist near the two points
  have hev₀ : ∀ᶠ t in 𝓝 t₀, g₀ t < M t :=
    (hg₀.contDiff.continuous.continuousAt.prodMk hMc.continuous.continuousAt).eventually
      (isOpen_lt continuous_fst continuous_snd |>.mem_nhds hM₀)
  have hev₁ : ∀ᶠ t in 𝓝 t₁, M t < g₁ t :=
    (hMc.continuous.continuousAt.prodMk hg₁.contDiff.continuous.continuousAt).eventually
      (isOpen_lt continuous_fst continuous_snd |>.mem_nhds hM₁)
  obtain ⟨η₀, hη₀, hη₀'⟩ := Metric.eventually_nhds_iff.1 hev₀
  obtain ⟨η₁, hη₁, hη₁'⟩ := Metric.eventually_nhds_iff.1 hev₁
  obtain ⟨ρ₀, hρ₀⟩ : ∃ ρ₀ : ℝ, ρ₀ = min (η₀ / 2) ((t₁ - t₀) / 4) := ⟨_, rfl⟩
  obtain ⟨ρ₁, hρ₁⟩ : ∃ ρ₁ : ℝ, ρ₁ = min (η₁ / 2) ((t₁ - t₀) / 4) := ⟨_, rfl⟩
  have hρ₀pos : 0 < ρ₀ := by
    rw [hρ₀]
    exact lt_min (by positivity) (by linarith)
  have hρ₁pos : 0 < ρ₁ := by
    rw [hρ₁]
    exact lt_min (by positivity) (by linarith)
  have hρ₀η : ρ₀ ≤ η₀ / 2 := hρ₀ ▸ min_le_left _ _
  have hρ₁η : ρ₁ ≤ η₁ / 2 := hρ₁ ▸ min_le_left _ _
  have hρ₀t : ρ₀ ≤ (t₁ - t₀) / 4 := hρ₀ ▸ min_le_right _ _
  have hρ₁t : ρ₁ ≤ (t₁ - t₀) / 4 := hρ₁ ▸ min_le_right _ _
  -- first gluing: from `g₀` to the middle function, to the right of `t₀`
  obtain ⟨φ₁, hφ₁c, hφ₁d, hφ₁l, hφ₁r⟩ := exists_contDiff_deriv_pos_of_le
    (a := t₀ + ρ₀ / 2) (b := t₀ + ρ₀) (by linarith) isOpen_univ isOpen_univ
    (subset_univ _) (subset_univ _) hg₀.contDiff.contDiffOn hMc.contDiffOn
    (fun t _ => hg₀.deriv_pos t) (fun t _ => by rw [hMd]; exact hepos)
    (fun t ht => (hη₀' (by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2])).le)
  -- second gluing: from there to `g₁`, to the left of `t₁`
  obtain ⟨φ, hφc, hφd, hφl, hφr⟩ := exists_contDiff_deriv_pos_of_le
    (a := t₁ - ρ₁) (b := t₁ - ρ₁ / 2) (by linarith) isOpen_univ isOpen_univ
    (subset_univ _) (subset_univ _) hφ₁c.contDiffOn hg₁.contDiff.contDiffOn
    (fun t _ => hφ₁d t) (fun t _ => hg₁.deriv_pos t)
    (fun t ht => by
      rw [hφ₁r t (by linarith [ht.1])]
      exact (hη₁' (by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [ht.1, ht.2])).le)
  refine ⟨φ, hφc, hφd, ?_, ?_⟩
  · have hmem : Ioo (t₀ - min r₀ (ρ₀ / 2)) (t₀ + min r₀ (ρ₀ / 2)) ∈ 𝓝 t₀ :=
      Ioo_mem_nhds (by linarith [lt_min hr₀ (half_pos hρ₀pos)])
        (by linarith [lt_min hr₀ (half_pos hρ₀pos)])
    filter_upwards [hmem] with t ht
    have h1 := min_le_left r₀ (ρ₀ / 2)
    have h2 := min_le_right r₀ (ρ₀ / 2)
    rw [hφl t (by linarith [ht.2]), hφ₁l t (by linarith [ht.2])]
    exact hgψ₀ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · have hmem : Ioo (t₁ - min r₁ (ρ₁ / 2)) (t₁ + min r₁ (ρ₁ / 2)) ∈ 𝓝 t₁ :=
      Ioo_mem_nhds (by linarith [lt_min hr₁ (half_pos hρ₁pos)])
        (by linarith [lt_min hr₁ (half_pos hρ₁pos)])
    filter_upwards [hmem] with t ht
    have h1 := min_le_left r₁ (ρ₁ / 2)
    have h2 := min_le_right r₁ (ρ₁ / 2)
    rw [hφr t (by linarith [ht.1])]
    exact hgψ₁ ⟨by linarith [ht.1], by linarith [ht.2]⟩

end FurtherProofs.RationalSurgery.MonotoneInterpolation
