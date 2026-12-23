import Canon.Lemmas.FurtherTheory.StolzTeichner.ChartModel
import Canon.Lemmas.FurtherTheory.StolzTeichner.CoreSpinors
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The pairing of spinors is well defined

The integral of the product of two spinors over the core of a collar over the point does not depend
on the closed curves that run through the core.

## Main results

* `FurtherTheory.Collar.IsPairing.unique`: the value of the integral is unique.
-/

open TopologicalSpace Set Filter
open scoped Topology

noncomputable section

namespace FurtherTheory

open CSManifold

theorem CSManifold.HasValue.mem {M : CSManifold.{0}} {U : Opens M.space} {a : M.functions U}
    {x : M.space} {c : ℂ} (h : M.HasValue a x c) : x ∈ U := by
  obtain ⟨V, hV, hx, -⟩ := h (c + 1) (by simp)
  exact hV hx

namespace Collar

variable {S : CSManifold.{0}} {Y : Collar S} {a b : Y.core.oddFunctions ⊤}

/-- Closed curves `γ i` of length `ℓ i` run once through the core of a collar, with the positive
side on their left, and `F i` is the product of the coefficients of two spinors along them. -/
structure Curves (Y : Collar S) (a b : Y.core.oddFunctions ⊤) (k : ℕ) (ℓ : Fin k → ℝ)
    (γ : Fin k → ℝ → Y.core.space) (F : Fin k → ℝ → ℂ) : Prop where
  pos : ∀ i, 0 < ℓ i
  periodic : ∀ i, Function.Periodic (γ i) (ℓ i)
  bijOn : BijOn (fun p : Fin k × ℝ => γ p.1 p.2) {p | p.2 ∈ Ico 0 (ℓ p.1)} univ
  exists_coord : ∀ i t, ∀ c ∈ Y.atlas, Y.incl (γ i t) ∈ c.domain → ∃ ε v : ℝ, (ε = 1 ∨ ε = -1) ∧
    (∀ᶠ r in 𝓝 t, Y.total.HasValue c.coords.z (Y.incl (γ i r)) ↑(v + ε * r)) ∧
    (∀ᶠ y in 𝓝 (Y.incl (γ i t)), y ∈ Y.plus → ∃ z, Y.total.HasValue c.coords.z y z ∧
      0 < ε * z.im) ∧
    ∃ f g, HasCoefficient a.1 (Y.incl.pullback c.domain c.coords.θ) (γ i t) f ∧
      HasCoefficient b.1 (Y.incl.pullback c.domain c.coords.θ) (γ i t) g ∧ F i t = f * g * ε

theorem isPairing_iff {w : ℂ} : Y.IsPairing a b w ↔ S.IsPoint ∧ ∃ (k : ℕ) (ℓ : Fin k → ℝ)
    (γ : Fin k → ℝ → Y.core.space) (F : Fin k → ℝ → ℂ), Y.Curves a b k ℓ γ F ∧
      w = ∑ i, ∫ t in 0..ℓ i, F i t :=
  and_congr_right' <| exists₄_congr fun _ _ _ _ =>
    ⟨fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨⟨fun i => (h₁ i).1, fun i => (h₁ i).2, h₂, h₃⟩, h₄⟩,
      fun ⟨h, h₄⟩ => ⟨fun i => ⟨h.pos i, h.periodic i⟩, h.bijOn, h.exists_coord, h₄⟩⟩

namespace Curves

variable {k : ℕ} {ℓ : Fin k → ℝ} {γ : Fin k → ℝ → Y.core.space} {F : Fin k → ℝ → ℂ}
  {k' : ℕ} {ℓ' : Fin k' → ℝ} {γ' : Fin k' → ℝ → Y.core.space} {F' : Fin k' → ℝ → ℂ}

theorem exists_eq (h : Y.Curves a b k ℓ γ F) (y : Y.core.space) : ∃ i t, γ i t = y := by
  obtain ⟨p, -, hp⟩ := h.bijOn.surjOn (mem_univ y)
  exact ⟨p.1, p.2, hp⟩

theorem eq_of_eq (h : Y.Curves a b k ℓ γ F) {i j : Fin k} {t u : ℝ} (e : γ i t = γ j u) :
    i = j ∧ ∃ n : ℤ, u = t + n * ℓ i := by
  have key : ∀ i t, ∃ n : ℤ, t + n * ℓ i ∈ Ico 0 (ℓ i) ∧ γ i (t + n * ℓ i) = γ i t := fun i t =>
    ⟨-toIcoDiv (h.pos i) 0 t, by
      have := toIcoMod_mem_Ico (h.pos i) 0 t
      rw [toIcoMod, zsmul_eq_mul, zero_add] at this
      simpa [← sub_eq_add_neg] using this, by
      simpa [← sub_eq_add_neg] using
        (h.periodic i).sub_int_mul_eq (toIcoDiv (h.pos i) 0 t) (x := t)⟩
  obtain ⟨n, hn, en⟩ := key i t
  obtain ⟨m, hm, em⟩ := key j u
  have := h.bijOn.injOn (x₁ := (i, t + n * ℓ i)) (x₂ := (j, u + m * ℓ j)) hn hm
    (en.trans (e.trans em.symm))
  obtain ⟨rfl, h2⟩ := Prod.mk.inj this
  refine ⟨rfl, n - m, ?_⟩
  push_cast
  linarith

variable (hS : S.IsPoint)

include hS

/-- Two systems of curves agree near a common point. -/
theorem eventually_eq (h : Y.Curves a b k ℓ γ F) (h' : Y.Curves a b k' ℓ' γ' F') {i : Fin k}
    {j : Fin k'} {t u : ℝ} (e : γ i t = γ' j u) :
    (∀ᶠ r in 𝓝 (0 : ℝ), γ i (t + r) = γ' j (u + r)) ∧ F i t = F' j u := by
  obtain ⟨c, hc, hyc⟩ := Y.exists_chart (Y.incl (γ i t))
  obtain ⟨ε, v, hε, hz, hp, f, g, hf, hg, hF⟩ := h.exists_coord i t c hc hyc
  obtain ⟨ε', v', hε', hz', hp', f', g', hf', hg', hF'⟩ := h'.exists_coord j u c hc (e ▸ hyc)
  obtain rfl : ε = ε' := by
    have h1 := (mem_closure_iff_frequently.1 (Y.core_subset_closure
      ⟨γ i t, rfl⟩).1).and_eventually (hp.and (e.symm ▸ hp'))
    obtain ⟨y, hy, h2, h3⟩ := h1.exists
    obtain ⟨z, hz, h2⟩ := h2 hy
    obtain ⟨z', hz', h3⟩ := h3 hy
    obtain rfl := hz.unique hz.mem hz'
    rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> first | rfl | (exfalso; linarith)
  have ht : Tendsto (fun r : ℝ => t + r) (𝓝 0) (𝓝 t) := by
    simpa using (continuous_const_add t).tendsto (0 : ℝ)
  have hu : Tendsto (fun r : ℝ => u + r) (𝓝 0) (𝓝 u) := by
    simpa using (continuous_const_add u).tendsto (0 : ℝ)
  have hv : v + ε * t = v' + ε * u := by
    have h1 := hz.self_of_nhds
    have h2 := hz'.self_of_nhds
    rw [e] at h1
    exact_mod_cast h1.unique h1.mem h2
  constructor
  · filter_upwards [ht.eventually hz, hu.eventually hz'] with r h1 h2
    have h3 : v + ε * (t + r) = v' + ε * (u + r) := by linarith
    have h4 := (Y.isOpenEmbedding c hc).isOpenEmbedding_position.injective
      (a₁ := ⟨_, h1.mem⟩) (a₂ := ⟨_, h2.mem⟩) (by
        rw [PlaneChart.position_eq _ h1, PlaneChart.position_eq _ h2]
        exact Prod.ext (hS.2.2.some.uniq _ |>.trans (hS.2.2.some.uniq _).symm)
          (congrArg Complex.ofReal h3))
    exact Y.isEmbedding_incl.1.injective (congrArg Subtype.val h4)
  · rw [← e] at hf' hg'
    rw [hF, hF', hasCoefficient_unique hS hc hyc hf hf', hasCoefficient_unique hS hc hyc hg hg']

/-- Two curves with a common point agree everywhere. -/
theorem eq_add (h : Y.Curves a b k ℓ γ F) (h' : Y.Curves a b k' ℓ' γ' F') {i : Fin k}
    {j : Fin k'} {t u : ℝ} (e : γ i t = γ' j u) (r : ℝ) : γ i (t + r) = γ' j (u + r) := by
  let A : Set ℝ := {r | γ i (t + r) = γ' j (u + r)}
  have h0 : ∀ r₀ : ℝ, Tendsto (fun r => r - r₀) (𝓝 r₀) (𝓝 0) := fun r₀ => by
    simpa using (continuous_sub_right r₀).tendsto r₀
  have hA : IsClopen A := by
    refine ⟨isClosed_iff_frequently.2 fun r₀ hr₀ => ?_, isOpen_iff_eventually.2 fun r₀ hr₀ => ?_⟩
    · obtain ⟨j', u', e'⟩ := h'.exists_eq (γ i (t + r₀))
      obtain ⟨r, hr, h1⟩ := (hr₀.and_eventually
        ((h0 r₀).eventually (h.eventually_eq hS h' e'.symm).1)).exists
      have h2 : γ' j (u + r) = γ' j' (u' + (r - r₀)) := by
        rw [← h1, ← show γ i (t + r) = γ' j (u + r) from hr]
        ring_nf
      obtain ⟨rfl, n, hn⟩ := h'.eq_of_eq h2
      have h3 : u' = u + r₀ + n * ℓ' j := by linarith
      change γ i (t + r₀) = γ' j (u + r₀)
      rw [← e', h3, (h'.periodic j).int_mul n]
    · filter_upwards [(h0 r₀).eventually (h.eventually_eq hS h' hr₀).1] with r hr
      change γ i (t + r) = γ' j (u + r)
      have e1 : t + r₀ + (r - r₀) = t + r := by ring
      have e2 : u + r₀ + (r - r₀) = u + r := by ring
      rwa [e1, e2] at hr
  have := hA.eq_univ ⟨0, show γ i (t + 0) = γ' j (u + 0) by rwa [add_zero, add_zero]⟩
  exact (this ▸ mem_univ r : r ∈ A)

theorem length_eq (h : Y.Curves a b k ℓ γ F) (h' : Y.Curves a b k' ℓ' γ' F') {i : Fin k}
    {j : Fin k'} {t u : ℝ} (e : γ i t = γ' j u) : ℓ i = ℓ' j := by
  have key : ∀ {k k' : ℕ} {ℓ : Fin k → ℝ} {γ : Fin k → ℝ → Y.core.space} {F : Fin k → ℝ → ℂ}
      {ℓ' : Fin k' → ℝ} {γ' : Fin k' → ℝ → Y.core.space} {F' : Fin k' → ℝ → ℂ}
      (h : Y.Curves a b k ℓ γ F) (h' : Y.Curves a b k' ℓ' γ' F') {i : Fin k} {j : Fin k'}
      {t u : ℝ} (e : γ i t = γ' j u), ℓ' j ≤ ℓ i := by
    intro k k' ℓ γ F ℓ' γ' F' h h' i j t u e
    have h1 : γ' j u = γ' j (u + ℓ i) := by
      rw [← h.eq_add hS h' e, h.periodic i, e]
    obtain ⟨-, n, hn⟩ := h'.eq_of_eq h1
    have h2 : ℓ i = n * ℓ' j := by linarith
    have h3 : 0 < (n : ℝ) := by
      have := h.pos i
      rw [h2] at this
      exact (mul_pos_iff_of_pos_right (h'.pos j)).1 this
    have h4 : (1 : ℝ) ≤ n := by exact_mod_cast (show 0 < n by exact_mod_cast h3)
    rw [h2]
    exact le_mul_of_one_le_left (h'.pos j).le h4
  exact le_antisymm (key h' h e.symm) (key h h' e)

/-- The integrals along two curves with a common point agree. -/
theorem integral_eq (h : Y.Curves a b k ℓ γ F) (h' : Y.Curves a b k' ℓ' γ' F') {i : Fin k}
    {j : Fin k'} {t u : ℝ} (e : γ i t = γ' j u) :
    ∫ r in 0..ℓ i, F i r = ∫ r in 0..ℓ' j, F' j r := by
  have h1 : ∀ r, F i r = F' j (r + (u - t)) := fun r => (h.eventually_eq hS h' (by
    have := h.eq_add hS h' e (r - t)
    ring_nf at this ⊢
    exact this)).2
  have h2 : Function.Periodic (F' j) (ℓ' j) := fun r =>
    (h'.eventually_eq hS h' (h'.periodic j r)).2
  simp only [h1]
  rw [intervalIntegral.integral_comp_add_right, h.length_eq hS h' e, zero_add, add_comm,
    h2.intervalIntegral_add_eq (u - t) 0, zero_add]

end Curves

/-- The integral of the product of two spinors over the core is unique. -/
theorem IsPairing.unique (hS : S.IsPoint) {w w' : ℂ} (hw : Y.IsPairing a b w)
    (hw' : Y.IsPairing a b w') : w = w' := by
  obtain ⟨-, k, ℓ, γ, F, h, rfl⟩ := isPairing_iff.1 hw
  obtain ⟨-, k', ℓ', γ', F', h', rfl⟩ := isPairing_iff.1 hw'
  choose σ τ hσ using fun i => h'.exists_eq (γ i 0)
  refine Fintype.sum_bijective σ ⟨fun i j hij => ?_, fun j => ?_⟩ _ _ fun i =>
    h.integral_eq hS h' (hσ i).symm
  · have e1 := h.eq_add hS h' (hσ i).symm (τ j - τ i)
    have e2 := hσ j
    rw [add_sub_cancel, hij, e2] at e1
    exact (h.eq_of_eq e1).1
  · obtain ⟨i, t, e⟩ := h.exists_eq (γ' j 0)
    have e1 := h.eq_add hS h' (hσ i).symm t
    rw [zero_add, e] at e1
    exact ⟨i, (h'.eq_of_eq e1).1.symm⟩

end Collar

end FurtherTheory

end
