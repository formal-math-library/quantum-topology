/-
Curves near a base path: an embedding criterion and straight-line isotopies.
-/
import Canon.Lemmas.Knot.SegmentIsotopy
import Canon.Lemmas.Knot.Isotopy
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Topology.Order.Compact

/-!
# Curves near a base path

A *base path* is a family `p : Fin n → ℝ → F` of continuous closed curves of period `2π` in a real
inner product space, not necessarily smooth (for instance a polygon).  This file studies the smooth
closed curves that stay close to a base path and move in the same directions, and shows that they
form links that are all isotopic to each other.

* `Knot.MonoRate q w m lo hi`: on `[lo, hi]` the path `q` advances in the direction `w` at rate at
  least `m`.
* `Knot.DirNear q g ρ`: the velocity of `g` at `x` has a positive component along every direction
  in which `q` advances at a positive rate on `[x - ρ, x + ρ]`.
* `Knot.IsNear p ρ ε g`: the family `g` stays within `ε` of `p` and is `DirNear` to it.
* `Knot.FarSep f δ c`: points of the family `f` with parameters `δ`-apart modulo the period, or on
  different curves, are at distance at least `c`.
* `Knot.LocDir q δ`: on every interval of length `δ` the path `q` advances in some direction.

The main results are `Knot.exists_farSep` (an injective family is `FarSep`, uniformly over a compact
space of parameters), `Knot.IsNear.injective` and `Knot.IsNear.deriv_ne_zero` (a family near a base
path is an embedding), `Knot.Link.isotopic_of_isNear` (two links near the same base path are
isotopic).
-/

open scoped Manifold ContDiff InnerProductSpace

namespace Knot

section Norm

variable {E : Type*} [NormedAddCommGroup E] {n : ℕ}

/-- `FarSep f δ c` says that two points of the family of closed curves `f` lie at distance at
least `c` as soon as they are on different curves, or their parameters are at least `δ` apart
modulo the period `2π`. -/
def FarSep (f : Fin n → ℝ → E) (δ c : ℝ) : Prop :=
  ∀ i j s t, (i ≠ j ∨ ∀ k : ℤ, δ ≤ |s - t - k * (2 * Real.pi)|) → c ≤ ‖f i s - f j t‖

/-- A finite family of positive numbers has a positive lower bound. -/
theorem exists_pos_forall_le_of_finite {ι : Type*} [Finite ι] (m : ι → ℝ) (hm : ∀ i, 0 < m i) :
    ∃ c, 0 < c ∧ ∀ i, c ≤ m i := by
  cases isEmpty_or_nonempty ι
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min m
    exact ⟨m i₀, hm i₀, hi₀⟩

/-- A periodic function takes the same value at a parameter and at its representative in the
interval `[0, 2π)`. -/
theorem periodic_toIcoMod {α : Type*} {f : ℝ → α} (hf : Function.Periodic f (2 * Real.pi))
    (t : ℝ) : f (toIcoMod Real.two_pi_pos 0 t) = f t := by
  rw [← self_sub_toIcoDiv_zsmul]
  exact hf.sub_zsmul_eq _

/-- **Far separation.**  Let `f a`, for `a` in a compact space, be families of closed curves of
period `2π` that depend continuously on `a` and are injective: two parameters have the same image
only if they are the same point of the same circle.  Then for every `δ > 0` there is `c > 0` such
that every `f a` keeps points on different curves, or with parameters `δ`-apart modulo the period,
at distance at least `c`. -/
theorem exists_farSep {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (f : K → Fin n → ℝ → E) (hcont : ∀ i, Continuous fun x : K × ℝ => f x.1 i x.2)
    (hper : ∀ a i, Function.Periodic (f a i) (2 * Real.pi))
    (hinj : ∀ a i j s t, f a i s = f a j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    {δ : ℝ} (hδ : 0 < δ) : ∃ c, 0 < c ∧ ∀ a, FarSep (f a) δ c := by
  have hπ : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  -- the compact set of pairs of parameters that are `δ`-apart
  have key : ∀ ij : Fin n × Fin n, ∃ c, 0 < c ∧ ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      (ij.1 ≠ ij.2 ∨ (δ ≤ |s - t| ∧ δ ≤ |s - t - 2 * Real.pi| ∧ δ ≤ |s - t + 2 * Real.pi|)) →
        c ≤ ‖f a ij.1 s - f a ij.2 t‖ := by
    rintro ⟨i, j⟩
    let S : Set (K × ℝ × ℝ) := {x | x.2.1 ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ∧
      x.2.2 ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ∧ (i ≠ j ∨ (δ ≤ |x.2.1 - x.2.2| ∧
        δ ≤ |x.2.1 - x.2.2 - 2 * Real.pi| ∧ δ ≤ |x.2.1 - x.2.2 + 2 * Real.pi|))}
    have hSsub : S ⊆ Set.univ ×ˢ (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
      fun x hx => ⟨Set.mem_univ _, hx.1, hx.2.1⟩
    have hcl3 : IsClosed {x : K × ℝ × ℝ | i ≠ j ∨ (δ ≤ |x.2.1 - x.2.2| ∧
        δ ≤ |x.2.1 - x.2.2 - 2 * Real.pi| ∧ δ ≤ |x.2.1 - x.2.2 + 2 * Real.pi|)} := by
      have h1 : Continuous fun x : K × ℝ × ℝ => x.2.1 := continuous_snd.fst
      have h2 : Continuous fun x : K × ℝ × ℝ => x.2.2 := continuous_snd.snd
      by_cases hij : i = j
      · have : {x : K × ℝ × ℝ | i ≠ j ∨ (δ ≤ |x.2.1 - x.2.2| ∧
            δ ≤ |x.2.1 - x.2.2 - 2 * Real.pi| ∧ δ ≤ |x.2.1 - x.2.2 + 2 * Real.pi|)} =
            {x : K × ℝ × ℝ | δ ≤ |x.2.1 - x.2.2|} ∩ ({x | δ ≤ |x.2.1 - x.2.2 - 2 * Real.pi|} ∩
              {x | δ ≤ |x.2.1 - x.2.2 + 2 * Real.pi|}) := by
          ext x
          simp [hij]
        rw [this]
        exact (isClosed_le continuous_const (h1.sub h2).abs).inter
          ((isClosed_le continuous_const ((h1.sub h2).sub continuous_const).abs).inter
            (isClosed_le continuous_const ((h1.sub h2).add continuous_const).abs))
      · have : {x : K × ℝ × ℝ | i ≠ j ∨ (δ ≤ |x.2.1 - x.2.2| ∧
            δ ≤ |x.2.1 - x.2.2 - 2 * Real.pi| ∧ δ ≤ |x.2.1 - x.2.2 + 2 * Real.pi|)} = Set.univ := by
          ext x
          simp [hij]
        rw [this]
        exact isClosed_univ
    have hSclosed : IsClosed S := by
      have h1 : Continuous fun x : K × ℝ × ℝ => x.2.1 := continuous_snd.fst
      have h2 : Continuous fun x : K × ℝ × ℝ => x.2.2 := continuous_snd.snd
      exact (isClosed_Icc.preimage h1).inter ((isClosed_Icc.preimage h2).inter hcl3)
    have hScompact : IsCompact S :=
      (isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc)).of_isClosed_subset hSclosed hSsub
    have hd : Continuous fun x : K × ℝ × ℝ => ‖f x.1 i x.2.1 - f x.1 j x.2.2‖ := by
      have h1 : Continuous fun x : K × ℝ × ℝ => f x.1 i x.2.1 :=
        (hcont i).comp (continuous_fst.prodMk continuous_snd.fst)
      have h2 : Continuous fun x : K × ℝ × ℝ => f x.1 j x.2.2 :=
        (hcont j).comp (continuous_fst.prodMk continuous_snd.snd)
      exact (h1.sub h2).norm
    rcases S.eq_empty_or_nonempty with hS | hS
    · refine ⟨1, one_pos, fun a s hs t ht h => ?_⟩
      have : (a, s, t) ∈ S := ⟨hs, ht, h⟩
      rw [hS] at this
      exact absurd this (Set.notMem_empty _)
    · obtain ⟨x₀, hx₀, hmin⟩ := hScompact.exists_isMinOn hS hd.continuousOn
      refine ⟨‖f x₀.1 i x₀.2.1 - f x₀.1 j x₀.2.2‖, ?_, fun a s hs t ht h => ?_⟩
      · rw [norm_pos_iff, sub_ne_zero]
        intro heq
        obtain ⟨hij, k, hk⟩ := hinj _ _ _ _ _ heq
        obtain ⟨h1, h2, h3⟩ := hx₀
        rcases h3 with h3 | ⟨h3, h4, h5⟩
        · exact h3 hij
        · have hk1 : (k : ℝ) * (2 * Real.pi) ≤ 2 * Real.pi := by
            rw [← hk]
            exact sub_le_iff_le_add.2 (le_add_of_le_of_nonneg h1.2 h2.1)
          have hk2 : -(2 * Real.pi) ≤ (k : ℝ) * (2 * Real.pi) := by
            rw [← hk]
            exact neg_le_iff_add_nonneg.2 (sub_le_iff_le_add.1 (sub_le_sub h1.1 h2.2))
          have hk3 : (k : ℝ) ≤ 1 := by
            by_contra hcon
            push Not at hcon
            nlinarith
          have hk4 : (-1 : ℝ) ≤ k := by
            by_contra hcon
            push Not at hcon
            nlinarith
          have hk5 : k ≤ 1 := by exact_mod_cast hk3
          have hk6 : -1 ≤ k := by exact_mod_cast hk4
          have hk7 : k = -1 ∨ k = 0 ∨ k = 1 := by omega
          rcases hk7 with rfl | rfl | rfl
          · have : x₀.2.1 - x₀.2.2 + 2 * Real.pi = 0 := by
              rw [hk]
              push_cast
              ring
            rw [this, abs_zero] at h5
            linarith
          · have : x₀.2.1 - x₀.2.2 = 0 := by
              rw [hk]
              push_cast
              ring
            rw [this, abs_zero] at h3
            linarith
          · have : x₀.2.1 - x₀.2.2 - 2 * Real.pi = 0 := by
              rw [hk]
              push_cast
              ring
            rw [this, abs_zero] at h4
            linarith
      · exact hmin (show (a, s, t) ∈ S from ⟨hs, ht, h⟩)
  choose c hc0 hc using key
  obtain ⟨c₀, hc₀, hc₀le⟩ := exists_pos_forall_le_of_finite c hc0
  refine ⟨c₀, hc₀, fun a i j s t h => ?_⟩
  set s₀ := toIcoMod hπ 0 s with hs₀
  set t₀ := toIcoMod hπ 0 t with ht₀
  have hs₀mem : s₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
    have := toIcoMod_mem_Ico hπ 0 s
    rw [zero_add] at this
    exact ⟨this.1, this.2.le⟩
  have ht₀mem : t₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
    have := toIcoMod_mem_Ico hπ 0 t
    rw [zero_add] at this
    exact ⟨this.1, this.2.le⟩
  have hfs : f a i s₀ = f a i s := periodic_toIcoMod (hper a i) s
  have hft : f a j t₀ = f a j t := periodic_toIcoMod (hper a j) t
  have hs₀eq : s₀ = s - toIcoDiv hπ 0 s • (2 * Real.pi) := (self_sub_toIcoDiv_zsmul hπ 0 s).symm
  have ht₀eq : t₀ = t - toIcoDiv hπ 0 t • (2 * Real.pi) := (self_sub_toIcoDiv_zsmul hπ 0 t).symm
  rw [← hfs, ← hft]
  refine (hc₀le (i, j)).trans (hc (i, j) a s₀ hs₀mem t₀ ht₀mem ?_)
  rcases h with h | h
  · exact Or.inl h
  · refine Or.inr ⟨?_, ?_, ?_⟩
    · have := h (toIcoDiv hπ 0 s - toIcoDiv hπ 0 t)
      have e : s₀ - t₀ = s - t - ((toIcoDiv hπ 0 s - toIcoDiv hπ 0 t : ℤ) : ℝ) * (2 * Real.pi) := by
        rw [hs₀eq, ht₀eq]
        simp only [zsmul_eq_mul]
        push_cast
        ring
      rw [e]
      exact this
    · have := h (toIcoDiv hπ 0 s - toIcoDiv hπ 0 t + 1)
      have e : s₀ - t₀ - 2 * Real.pi =
          s - t - ((toIcoDiv hπ 0 s - toIcoDiv hπ 0 t + 1 : ℤ) : ℝ) * (2 * Real.pi) := by
        rw [hs₀eq, ht₀eq]
        simp only [zsmul_eq_mul]
        push_cast
        ring
      rw [e]
      exact this
    · have := h (toIcoDiv hπ 0 s - toIcoDiv hπ 0 t - 1)
      have e : s₀ - t₀ + 2 * Real.pi =
          s - t - ((toIcoDiv hπ 0 s - toIcoDiv hπ 0 t - 1 : ℤ) : ℝ) * (2 * Real.pi) := by
        rw [hs₀eq, ht₀eq]
        simp only [zsmul_eq_mul]
        push_cast
        ring
      rw [e]
      exact this

/-- **Embedding criterion.**  Let the family `f` be far separated at the scale `δ` with constant
`c`, and let `g` be a family of closed curves within `c / 2` of `f` that takes different values at
different parameters less than `δ` apart on one curve.  Then `g` is injective: two parameters have
the same image only if they are the same point of the same circle. -/
theorem eq_of_farSep_of_close {f g : Fin n → ℝ → E} {δ c : ℝ} (hf : FarSep f δ c)
    (hper : ∀ i, Function.Periodic (g i) (2 * Real.pi))
    (hclose : ∀ i t, ‖g i t - f i t‖ < c / 2)
    (hloc : ∀ i s t, s < t → t ≤ s + δ → g i s ≠ g i t) :
    ∀ i j s t, g i s = g j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  intro i j s t heq
  have hlt : ‖f i s - f j t‖ < c := by
    have e : f i s - f j t = (g j t - f j t) - (g i s - f i s) := by
      rw [heq]
      abel
    rw [e]
    calc ‖(g j t - f j t) - (g i s - f i s)‖ ≤ ‖g j t - f j t‖ + ‖g i s - f i s‖ := norm_sub_le _ _
      _ < c / 2 + c / 2 := add_lt_add (hclose j t) (hclose i s)
      _ = c := add_halves _
  have hnot : ¬ (i ≠ j ∨ ∀ k : ℤ, δ ≤ |s - t - k * (2 * Real.pi)|) := fun h =>
    absurd (hf i j s t h) (not_le.2 hlt)
  push Not at hnot
  obtain ⟨hij, k, hk⟩ := hnot
  subst hij
  refine ⟨rfl, k, ?_⟩
  have hgt : g i (t + k * (2 * Real.pi)) = g i t := (hper i).int_mul k t
  rw [abs_lt] at hk
  by_contra hne
  rcases lt_or_gt_of_ne (show s ≠ t + k * (2 * Real.pi) from fun h => hne (by linarith)) with h | h
  · exact hloc i s (t + k * (2 * Real.pi)) h (by linarith) (by rw [hgt]; exact heq)
  · exact hloc i (t + k * (2 * Real.pi)) s h (by linarith) (by rw [hgt]; exact heq.symm)

end Norm

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}

/-- On the interval `[lo, hi]` the path `q` advances in the direction `w` at rate at least `m`:
the `w`-coordinate of `q` grows by at least `m * (b - a)` between any two parameters `a ≤ b` of the
interval. -/
def MonoRate (q : ℝ → F) (w : F) (m lo hi : ℝ) : Prop :=
  ∀ a b, lo ≤ a → a ≤ b → b ≤ hi → m * (b - a) ≤ ⟪q b - q a, w⟫_ℝ

/-- A rate of advance on an interval holds on every smaller interval. -/
theorem MonoRate.mono {q : ℝ → F} {w : F} {m lo hi lo' hi' : ℝ} (h : MonoRate q w m lo hi)
    (hlo : lo ≤ lo') (hhi : hi' ≤ hi) : MonoRate q w m lo' hi' :=
  fun a b ha hab hb => h a b (hlo.trans ha) hab (hb.trans hhi)

/-- A path that advances at a positive rate in some direction on an interval takes different
values at different parameters of the interval. -/
theorem MonoRate.ne {q : ℝ → F} {w : F} {m lo hi : ℝ} (h : MonoRate q w m lo hi) (hm : 0 < m)
    {a b : ℝ} (ha : lo ≤ a) (hab : a < b) (hb : b ≤ hi) : q a ≠ q b := by
  intro heq
  have h1 := h a b ha hab.le hb
  rw [heq, sub_self, inner_zero_left] at h1
  have h2 : 0 < m * (b - a) := mul_pos hm (sub_pos.2 hab)
  linarith

/-- `DirNear q g ρ` says that the curve `g` moves in the directions of the path `q`: whenever `q`
advances at a positive rate in a direction `w` on the interval `[x - ρ, x + ρ]`, the velocity of
`g` at `x` has a positive component along `w`. -/
def DirNear (q g : ℝ → F) (ρ : ℝ) : Prop :=
  ∀ x w m, 0 < m → MonoRate q w m (x - ρ) (x + ρ) → 0 < ⟪deriv g x, w⟫_ℝ

/-- `IsNear p ρ ε g` says that the family of curves `g` is near the base path `p`: it stays within
distance `ε` of `p`, parameter by parameter, and each curve moves in the directions of the
corresponding path of `p` seen at the scale `ρ`. -/
def IsNear (p : Fin n → ℝ → F) (ρ ε : ℝ) (g : Fin n → ℝ → F) : Prop :=
  (∀ i t, ‖g i t - p i t‖ ≤ ε) ∧ ∀ i, DirNear (p i) (g i) ρ

/-- `LocDir q δ` says that on every interval of length `δ` the path `q` advances at a positive rate
in some direction. -/
def LocDir (q : ℝ → F) (δ : ℝ) : Prop :=
  ∀ s, ∃ w m, 0 < m ∧ MonoRate q w m s (s + δ)

/-- A differentiable curve whose velocity has a positive component along a fixed direction on an
interval advances in this direction between the two ends of the interval. -/
theorem inner_lt_inner_of_deriv_pos {g : ℝ → F} (hg : Differentiable ℝ g) {w : F} {s t : ℝ}
    (hst : s < t) (h : ∀ τ ∈ Set.Icc s t, 0 < ⟪deriv g τ, w⟫_ℝ) : ⟪g s, w⟫_ℝ < ⟪g t, w⟫_ℝ := by
  have hd : ∀ τ, HasDerivAt (fun x => ⟪g x, w⟫_ℝ) ⟪deriv g τ, w⟫_ℝ τ := by
    intro τ
    have h1 := (hg τ).hasDerivAt.inner ℝ (hasDerivAt_const τ w)
    simpa using h1
  have hmono : StrictMonoOn (fun x => ⟪g x, w⟫_ℝ) (Set.Icc s t) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc s t) ?_ ?_
    · exact fun x _ => (hd x).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hd x).deriv]
      exact h x ⟨hx.1.le, hx.2.le⟩
  exact hmono (Set.left_mem_Icc.2 hst.le) (Set.right_mem_Icc.2 hst.le) hst

/-- A differentiable curve whose velocity has a positive component along a fixed direction on an
interval takes different values at the two ends of the interval. -/
theorem ne_of_inner_deriv_pos {g : ℝ → F} (hg : Differentiable ℝ g) {w : F} {s t : ℝ}
    (hst : s < t) (h : ∀ τ ∈ Set.Icc s t, 0 < ⟪deriv g τ, w⟫_ℝ) : g s ≠ g t := by
  intro heq
  have := inner_lt_inner_of_deriv_pos hg hst h
  simp only [heq, lt_self_iff_false] at this

/-- A family near a base path stays near it when the scale and the distance are increased. -/
theorem IsNear.mono {p g : Fin n → ℝ → F} {ρ ρ' ε ε' : ℝ} (h : IsNear p ρ ε g) (hρ : ρ ≤ ρ')
    (hε : ε ≤ ε') : IsNear p ρ' ε' g :=
  ⟨fun i t => (h.1 i t).trans hε, fun i x w m hm hmono =>
    h.2 i x w m hm (hmono.mono (by linarith) (by linarith))⟩

/-- The families near a base path form a convex set: a convex combination of two differentiable
families near a base path is near it. -/
theorem IsNear.segment {p g₀ g₁ : Fin n → ℝ → F} {ρ ε : ℝ} (h₀ : IsNear p ρ ε g₀)
    (h₁ : IsNear p ρ ε g₁) (hd₀ : ∀ i, Differentiable ℝ (g₀ i))
    (hd₁ : ∀ i, Differentiable ℝ (g₁ i)) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    IsNear p ρ ε (fun i t => (1 - a) • g₀ i t + a • g₁ i t) := by
  obtain ⟨ha0, ha1⟩ := ha
  refine ⟨fun i t => ?_, fun i x w m hm hmono => ?_⟩
  · have e : (1 - a) • g₀ i t + a • g₁ i t - p i t =
        (1 - a) • (g₀ i t - p i t) + a • (g₁ i t - p i t) := by
      module
    rw [e]
    calc ‖(1 - a) • (g₀ i t - p i t) + a • (g₁ i t - p i t)‖
        ≤ ‖(1 - a) • (g₀ i t - p i t)‖ + ‖a • (g₁ i t - p i t)‖ := norm_add_le _ _
      _ = (1 - a) * ‖g₀ i t - p i t‖ + a * ‖g₁ i t - p i t‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha0,
            Real.norm_of_nonneg (sub_nonneg.2 ha1)]
      _ ≤ (1 - a) * ε + a * ε :=
          add_le_add (mul_le_mul_of_nonneg_left (h₀.1 i t) (sub_nonneg.2 ha1))
            (mul_le_mul_of_nonneg_left (h₁.1 i t) ha0)
      _ = ε := by ring
  · have hd : HasDerivAt (fun t => (1 - a) • g₀ i t + a • g₁ i t)
        ((1 - a) • deriv (g₀ i) x + a • deriv (g₁ i) x) x :=
      ((hd₀ i x).hasDerivAt.const_smul (1 - a)).add ((hd₁ i x).hasDerivAt.const_smul a)
    rw [hd.deriv, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have h0 := h₀.2 i x w m hm hmono
    have h1 := h₁.2 i x w m hm hmono
    rcases ha1.lt_or_eq with h | h
    · have : 0 ≤ a * ⟪deriv (g₁ i) x, w⟫_ℝ := mul_nonneg ha0 h1.le
      have : 0 < (1 - a) * ⟪deriv (g₀ i) x, w⟫_ℝ := mul_pos (sub_pos.2 h) h0
      linarith
    · rw [h]
      simpa using h1

/-- **A family near a base path is injective.**  Let the base path `p` be far separated at the
scale `δ` with constant `c`, and advance in some direction on every interval of length
`δ + 2ρ`.  Then a differentiable family of closed curves near `p` at the scale `ρ` and within
less than `c / 2` takes the same value at two parameters only if they are the same point of the
same circle. -/
theorem IsNear.injective {p g : Fin n → ℝ → F} {δ' δ c ρ ε : ℝ} (hδ' : δ + 2 * ρ ≤ δ')
    (hfar : FarSep p δ c) (hloc : ∀ i, LocDir (p i) δ') (hε : ε < c / 2)
    (hg : ∀ i, Differentiable ℝ (g i)) (hper : ∀ i, Function.Periodic (g i) (2 * Real.pi))
    (hnear : IsNear p ρ ε g) :
    ∀ i j s t, g i s = g j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  refine eq_of_farSep_of_close hfar hper (fun i t => (hnear.1 i t).trans_lt hε) ?_
  intro i s t hst ht
  obtain ⟨w, m, hm, hmono⟩ := hloc i (s - ρ)
  refine ne_of_inner_deriv_pos (hg i) hst (fun τ hτ => hnear.2 i τ w m hm (hmono.mono ?_ ?_))
  · linarith [hτ.1]
  · linarith [hτ.2]

/-- **A family near a base path is immersed.**  If the base path advances in some direction on
every interval of length at least `2ρ`, the velocity of a family near it at the scale `ρ` vanishes
nowhere. -/
theorem IsNear.deriv_ne_zero {p g : Fin n → ℝ → F} {δ' ρ ε : ℝ} (hδ' : 2 * ρ ≤ δ')
    (hloc : ∀ i, LocDir (p i) δ') (hnear : IsNear p ρ ε g) (i : Fin n) (t : ℝ) :
    deriv (g i) t ≠ 0 := by
  obtain ⟨w, m, hm, hmono⟩ := hloc i (t - ρ)
  have h := hnear.2 i t w m hm (hmono.mono le_rfl (by linarith))
  intro h0
  rw [h0, inner_zero_left] at h
  exact lt_irrefl _ h

namespace Link

/-- A smooth family of closed curves near a base path that is far separated and advances in some
direction on every short interval is a link. -/
theorem exists_of_isNear {p g : Fin n → ℝ → F} {δ' δ c ρ ε : ℝ} (hδ : 0 < δ)
    (hδ' : δ + 2 * ρ ≤ δ') (hfar : FarSep p δ c) (hloc : ∀ i, LocDir (p i) δ') (hε : ε < c / 2)
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) (hper : ∀ i, Function.Periodic (g i) (2 * Real.pi))
    (hnear : IsNear p ρ ε g) : ∃ L : Link 𝓘(ℝ, F) F n, ∀ i t, L i t = g i t :=
  ⟨ofContDiff g hg hper (IsNear.deriv_ne_zero (by linarith) hloc hnear)
    (IsNear.injective hδ' hfar hloc hε (fun i => (hg i).differentiable (by simp)) hper hnear),
    fun _ _ => rfl⟩

/-- **Links near the same base path are isotopic.**  Two links near a base path that is far
separated and advances in some direction on every short interval are joined by the straight-line
isotopy: all its stages are near the base path, hence links. -/
theorem isotopic_of_isNear {p : Fin n → ℝ → F} {δ' δ c ρ ε : ℝ} (hδ : 0 < δ)
    (hδ' : δ + 2 * ρ ≤ δ') (hfar : FarSep p δ c) (hloc : ∀ i, LocDir (p i) δ') (hε : ε < c / 2)
    (L L' : Link 𝓘(ℝ, F) F n) (hL : IsNear p ρ ε L) (hL' : IsNear p ρ ε L') :
    L.IsotopicB L' := by
  have hd : ∀ (M : Link 𝓘(ℝ, F) F n) (i : Fin n), Differentiable ℝ (M i) := fun M i =>
    (M.contDiff i).differentiable (by simp)
  refine isotopic_of_segment L L' (fun a ha i t => ?_) (fun a ha i j s t h => ?_)
  · have hn := hL.segment hL' (hd L) (hd L') ha
    have h := IsNear.deriv_ne_zero ((le_add_of_nonneg_left hδ.le).trans hδ') hloc hn i t
    rwa [deriv_segment] at h
  · have hn := hL.segment hL' (hd L) (hd L') ha
    refine IsNear.injective hδ' hfar hloc hε
      (fun i => ((hd L i).const_smul _).add ((hd L' i).const_smul _)) (fun i t => ?_) hn i j s t h
    show (1 - a) • L i (t + 2 * Real.pi) + a • L' i (t + 2 * Real.pi) = _
    rw [L.periodic i t, L'.periodic i t]
    rfl

end Link

/-- `NearIso p L` says that the link `L` is the isotopy class of the base path `p`: every link
that is near `p`, at some fixed positive scale and distance, is isotopic to `L`. -/
def NearIso (p : Fin n → ℝ → F) (L : Link 𝓘(ℝ, F) F n) : Prop :=
  ∃ ρ, 0 < ρ ∧ ∃ ε, 0 < ε ∧ ∀ L' : Link 𝓘(ℝ, F) F n, IsNear p ρ ε L' → L'.IsotopicB L

/-- The isotopy class of a base path is closed under isotopy. -/
theorem NearIso.isotopic {p : Fin n → ℝ → F} {L L' : Link 𝓘(ℝ, F) F n} (h : NearIso p L)
    (hL : L.IsotopicB L') : NearIso p L' := by
  obtain ⟨ρ, hρ, ε, hε, H⟩ := h
  exact ⟨ρ, hρ, ε, hε, fun M hM => (H M hM).trans hL⟩

end Knot
