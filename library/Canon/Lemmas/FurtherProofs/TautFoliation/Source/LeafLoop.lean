/-
Closed curves in the leaves of a Lipschitz foliation are smooth immersed curves.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.LipschitzFoliation
import Mathlib.Algebra.Order.Round

/-!
# Leaf loops as smooth curves

A leaf loop is defined in the charts of a flow atlas.  In the smooth structure of a Lipschitz
foliation it is a smooth immersed curve in the kernel of the form.

## Main definitions

* `FurtherProofs.TautFoliation.curveVelocity γ t`: the velocity of a curve.

## Main results

* `FurtherProofs.TautFoliation.IsLeafLoop.contMDiff`, `IsLeafLoop.apply_velocity` and
  `IsLeafLoop.velocity_ne_zero`
* `FurtherProofs.TautFoliation.IsLeafLoop.eventually_forall`: what holds near a time holds at all
  times at which the loop is near the same point.
-/

open Filter Manifold Set
open scoped ContDiff Topology
open GaugeAnalysis.ContactExistence (Space3)

noncomputable section

namespace FurtherProofs.TautFoliation

variable {M : Type*} [TopologicalSpace M] {S : Set (OpenPartialHomeomorph M (Plane × Line))}
  {γ : ℝ → M}

/-- Near a time, a leaf loop is a curve in a plaque. -/
theorem IsLeafLoop.exists_plaque (hγ : IsLeafLoop S γ) (t : ℝ) :
    ∃ φ ∈ S, γ t ∈ φ.source ∧ ContDiffAt ℝ ∞ (fun s => (φ (γ s)).1) t ∧
      deriv (fun s => (φ (γ s)).1) t ≠ 0 ∧
      γ =ᶠ[𝓝 t] (fun u => φ.symm (u, (φ (γ t)).2)) ∘ fun s => (φ (γ s)).1 := by
  obtain ⟨φ, hφ, hev, hd, hne⟩ := hγ.exists_chart t
  refine ⟨φ, hφ, hev.self_of_nhds.1, hd, hne, ?_⟩
  filter_upwards [hev] with s hs
  rw [Function.comp_apply, ← hs.2, Prod.mk.eta, φ.left_inv hs.1]

/-- Times at which a leaf loop is at the same point differ by an integer. -/
theorem IsLeafLoop.exists_eq_add_of_eq (hγ : IsLeafLoop S γ) {t t' : ℝ} (h : γ t = γ t') :
    ∃ n : ℤ, t' = t + n := by
  have hf (r : ℝ) : γ (Int.fract r) = γ r := by
    have := hγ.periodic.sub_zsmul_eq (x := r) ⌊r⌋
    rwa [zsmul_one] at this
  have h1 := hγ.injOn ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
    ⟨Int.fract_nonneg t', Int.fract_lt_one t'⟩ ((hf t).trans (h.trans (hf t').symm))
  refine ⟨⌊t'⌋ - ⌊t⌋, ?_⟩
  rw [Int.fract, Int.fract] at h1
  push_cast
  linarith

/-- A statement on the times of a leaf loop that holds near `t₀`, and has the period of the loop,
holds at all times at which the loop is near its point at the time `t₀`. -/
theorem IsLeafLoop.eventually_forall [T2Space M] (hγ : IsLeafLoop S γ) (hc : Continuous γ)
    {P : ℝ → Prop} {t₀ : ℝ} (h : ∀ᶠ t in 𝓝 t₀, P t) (hP : ∀ t (n : ℤ), P (t + n) → P t) :
    ∀ᶠ x in 𝓝 (γ t₀), ∀ t, γ t = x → P t := by
  obtain ⟨U, hU, hUo, ht₀⟩ := eventually_nhds_iff.1 h
  have h1 : IsClosed (γ '' (Icc (t₀ - 1 / 2) (t₀ + 1 / 2) \ U)) :=
    ((isCompact_Icc.diff hUo).image hc).isClosed
  have h2 : γ t₀ ∉ γ '' (Icc (t₀ - 1 / 2) (t₀ + 1 / 2) \ U) := by
    rintro ⟨t, ⟨ht, htU⟩, he⟩
    obtain ⟨n, hn⟩ := hγ.exists_eq_add_of_eq he
    have hn0 : n = 0 := by
      have h2 : (-1 : ℝ) < n := by linarith [ht.2]
      have h3 : (n : ℝ) < 1 := by linarith [ht.1]
      have h4 : -1 < n := by exact_mod_cast h2
      have h5 : n < 1 := by exact_mod_cast h3
      lia
    rw [hn0, Int.cast_zero, add_zero] at hn
    exact htU (hn ▸ ht₀)
  filter_upwards [h1.isOpen_compl.mem_nhds h2] with x hx t ht
  have h3 : γ (t - round (t - t₀)) = x := by
    have h3 := hγ.periodic.sub_zsmul_eq (x := t) (round (t - t₀))
    rwa [zsmul_one, ht] at h3
  have h4 := abs_le.1 (abs_sub_round (t - t₀))
  have h5 : t - round (t - t₀) ∈ U := by
    by_contra h5
    exact hx ⟨_, ⟨⟨by linarith [h4.1], by linarith [h4.2]⟩, h5⟩, h3⟩
  exact hP t (-round (t - t₀)) (by simpa [sub_eq_add_neg] using hU _ h5)

variable [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M] {Z : (x : M) → TangentSpace (𝓡 3) x}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- Leaf loops are smooth. -/
theorem IsLeafLoop.contMDiff (h : IsLipschitzFoliation S Z α) (hγ : IsLeafLoop S γ) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ := fun t => by
  obtain ⟨φ, hφ, ht, hd, -, he⟩ := hγ.exists_plaque t
  exact ((h.contMDiffAt_plaque φ hφ _ (φ.map_source ht)).comp t
    hd.contMDiffAt).congr_of_eventuallyEq he

variable (γ) in
/-- The velocity of a curve. -/
def curveVelocity (t : ℝ) : Space3 := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ)

/-- The form vanishes on the velocity of a leaf loop. -/
theorem IsLeafLoop.apply_velocity (h : IsLipschitzFoliation S Z α) (hγ : IsLeafLoop S γ) (t : ℝ) :
    α (γ t) (fun _ => curveVelocity γ t) = 0 := by
  obtain ⟨φ, hφ, ht, hd, -, he⟩ := hγ.exists_plaque t
  have h1 := h.apply_plaque φ hφ _ (φ.map_source ht) (deriv (fun s => (φ (γ s)).1) t)
  have h2 : curveVelocity γ t = mfderiv 𝓘(ℝ, Plane) (𝓡 3) (fun u => φ.symm (u, (φ (γ t)).2))
      (φ (γ t)).1 (deriv (fun s => (φ (γ s)).1) t) := by
    rw [curveVelocity, he.mfderiv_eq, mfderiv_comp t
      ((h.contMDiffAt_plaque φ hφ _ (φ.map_source ht)).mdifferentiableAt (by simp))
      (hd.contMDiffAt.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    rfl
  rw [h2]
  have h3 : ∀ (x y : M), x = y → ∀ v : Space3, α x (fun _ => v) = 0 → α y (fun _ => v) = 0 := by
    rintro x _ rfl v hv
    exact hv
  exact h3 _ _ (φ.left_inv ht) _ h1

/-- The velocity of a leaf loop is not zero. -/
theorem IsLeafLoop.velocity_ne_zero (h : IsLipschitzFoliation S Z α) (hγ : IsLeafLoop S γ) (t : ℝ) :
    curveVelocity γ t ≠ 0 := fun h0 => by
  obtain ⟨φ, hφ, ht, hd, hne, -⟩ := hγ.exists_plaque t
  refine hne ?_
  have h1 := ((h.contMDiffOn_fst φ hφ).contMDiffAt (φ.open_source.mem_nhds ht)).mdifferentiableAt
    (by simp)
  have h2 := mfderiv_comp t h1 ((hγ.contMDiff h).mdifferentiableAt (by simp))
  rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv]
  exact (DFunLike.congr_fun h2 (1 : ℝ)).trans
    ((congrArg (mfderiv (𝓡 3) 𝓘(ℝ, Plane) (fun x => (φ x).1) (γ t)) h0).trans (map_zero _))

end FurtherProofs.TautFoliation
