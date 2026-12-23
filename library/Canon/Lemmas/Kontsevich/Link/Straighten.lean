/-
Straightening a link inside a window of a component: a Morse link is one step apart from a link
whose component is a straight segment near a parameter.
-/
import Canon.Lemmas.Kontsevich.Link.WindowCurve
import Canon.Lemmas.Kontsevich.Invariance.Straighten

/-!
# Straightening a link in a window

The link form of `Kontsevich.Invariance.exists_straight`.  Inside a window of the component `i`
of a Morse link on which the height is strictly monotone, the component can be made a straight
segment near the middle of the window, by a family of curves that stay inside the window, near
the component, graphs over the same direction of the plane and with strictly monotone heights:
the straightening of the knot of the component (`Invariance.exists_straightening`).  The other
components stand still, and the family is a step of links
(`Kontsevich.LinkInvariance.MorseStep.of_window_curves`).

## Main results

* `Kontsevich.LinkInvariance.exists_straight`: the straightening of a link in a window.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Kontsevich

namespace LinkInvariance

variable {k : ℕ}

/-- **Straightening.**  Let the component `i` of the Morse link `L₀` with pairwise different
critical values have a window around `s₀` on which it is a graph over the direction `(ν₀, ν₁)`
of the plane, its height is strictly monotone and within `η` of `c₀`.  Then for every `κ > 0`
the link `L₀` is one step apart from a Morse link `L` with pairwise different critical values
whose component `i` is a straight segment with velocity `V` at the parameters within `ρK` of
`s₀`, that is a modification of `L₀` inside the window that stays within `κ` of `L₀`, and whose
height on the component `i` is still strictly monotone on the window. -/
theorem exists_straight {L₀ : Link3 k} {i : Fin k} {s₀ r ν₀ ν₁ d c₀ η σ : ℝ}
    (hB : IsWindowBase L₀ i s₀ r d c₀ η) (hM : L₀.IsMorse) (hS : HasDistinctCriticalValues L₀)
    (hg : ∀ s, |s - s₀| ≤ r →
      0 < deriv (fun x => L₀ i x 0) s * ν₀ + deriv (fun x => L₀ i x 1) s * ν₁)
    (hh : ∀ s, |s - s₀| ≤ r → 0 < σ * deriv (L₀.height i) s)
    (hl : ∀ s, |s - s₀| ≤ r → |L₀.height i s - c₀| < η) {κ : ℝ} (hκ : 0 < κ) :
    ∃ (L : Link3 k) (ρK : ℝ) (V : EuclideanSpace ℝ (Fin 3)), 0 < ρK ∧ ρK ≤ r / 2 ∧
      MorseStep L₀ L ∧ L.IsMorse ∧ HasDistinctCriticalValues L ∧
      (∀ s, |s - s₀| ≤ ρK → L i s = L i s₀ + (s - s₀) • V) ∧
      IsWindowModif L₀ L i s₀ r ν₀ ν₁ κ c₀ η ∧
      ∀ s, |s - s₀| ≤ r → 0 < σ * deriv (L.height i) s := by
  set K₀ : Knot3 := L₀.component i with hK₀
  have hγ : ContDiff ℝ ∞ (K₀ 0) := contMDiff_iff_contDiff.1 (K₀.contMDiff 0)
  obtain ⟨c, B, M, hB0, hM0, hc⟩ := Invariance.exists_straightening hγ s₀
  have hr := hB.base.r_pos
  have hr1 := hB.base.r_lt
  have hd := hB.base.d_pos
  -- the coordinates of the velocity of the knot
  have hco : ∀ (a : Fin 3) (s : ℝ), deriv (fun x => K₀ 0 x a) s = deriv (K₀ 0) s a :=
    fun a s => (deriv_euclidean_apply (hγ.differentiable (by simp) s) a).symm
  have hcont : ∀ a : Fin 3, Continuous fun s => deriv (fun x => K₀ 0 x a) s := by
    intro a
    have e : (fun s => deriv (fun x => K₀ 0 x a) s) = fun s => deriv (K₀ 0) s a :=
      funext fun s => hco a s
    rw [e]
    exact (EuclideanSpace.proj a).continuous.comp (hγ.continuous_deriv (by simp))
  have hcoord0 : ∀ a : Fin 3, Continuous fun s => K₀ 0 s a := fun a =>
    (EuclideanSpace.proj a).continuous.comp hγ.continuous
  -- positive lower bounds on the window
  obtain ⟨mg, hmg0, hmg⟩ := Invariance.exists_pos_le_on_window
    (f := fun s => deriv (fun x => K₀ 0 x 0) s * ν₀ + deriv (fun x => K₀ 0 x 1) s * ν₁)
    (((hcont 0).mul continuous_const).add ((hcont 1).mul continuous_const)) hr.le hg
  obtain ⟨mh, hmh0, hmh⟩ := Invariance.exists_pos_le_on_window
    (f := fun s => σ * deriv (fun x => K₀ 0 x 2) s) (continuous_const.mul (hcont 2)) hr.le hh
  obtain ⟨ml, hml0, hml⟩ := Invariance.exists_pos_le_on_window (f := fun s => η - |K₀ 0 s 2 - c₀|)
    (continuous_const.sub (continuous_abs.comp ((hcoord0 2).sub continuous_const))) hr.le
    (fun s hs => sub_pos.mpr (hl s hs))
  -- the radius of the straightening
  obtain ⟨μ, hμ0, hμg, hμh, hμκ, hμd, hμl⟩ : ∃ μ : ℝ, 0 < μ ∧ μ ≤ mg ∧ μ ≤ mh ∧ μ ≤ κ ∧
      μ ≤ d ∧ μ ≤ ml :=
    ⟨min (min mg mh) (min (min κ d) ml), by positivity,
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  set A : ℝ := B * (|ν₀| + |ν₁| + |σ| + 1) with hA
  have hA0 : 0 ≤ A := by positivity
  set ρ : ℝ := min (3 * r / 4) (μ / (A + M + 1)) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρr : ρ ≤ 3 * r / 4 := min_le_left _ _
  have hρ1 : ρ ≤ 1 := by linarith
  have hρμ : ρ * (A + M + 1) ≤ μ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hAρ : A * ρ < μ := by nlinarith
  have hMρ : M * ρ ^ 2 < μ := by nlinarith [mul_nonneg hM0 hρ0.le]
  obtain ⟨hcs, hc0, hcout, hcstr, hcdist, hcder⟩ := hc ρ hρ0 hρ1
  have hBρ : 0 ≤ B * ρ := mul_nonneg hB0 hρ0.le
  have hAeq : B * ρ * |ν₀| + B * ρ * |ν₁| + B * ρ * |σ| + B * ρ = A * ρ := by rw [hA]; ring
  -- the coordinates of the velocities of the curves of the family
  have hcoord : ∀ τ s (a : Fin 3), ∃ e : ℝ,
      deriv (fun x => c ρ τ x a) s = deriv (fun x => K₀ 0 x a) s + e ∧ |e| ≤ B * ρ := by
    intro τ s a
    obtain ⟨v, hv, hvn⟩ := hcder τ s
    refine ⟨v a, ?_, (PiLp.norm_apply_le v a).trans hvn⟩
    rw [← deriv_euclidean_apply hv.differentiableAt a, hv.deriv, hco a s]
    rfl
  have heq : ∀ τ s, 3 * r / 4 ≤ |s - s₀| → c ρ τ s = K₀ 0 s := fun τ s hs =>
    hcout τ s (hρr.trans hs)
  have hg' : ∀ τ s, |s - s₀| ≤ r →
      0 < deriv (fun x => c ρ τ x 0) s * ν₀ + deriv (fun x => c ρ τ x 1) s * ν₁ := by
    intro τ s hs
    obtain ⟨e0, h0, he0⟩ := hcoord τ s 0
    obtain ⟨e1, h1, he1⟩ := hcoord τ s 1
    rw [h0, h1]
    have b0 : |e0 * ν₀| ≤ B * ρ * |ν₀| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right he0 (abs_nonneg _)
    have b1 : |e1 * ν₁| ≤ B * ρ * |ν₁| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right he1 (abs_nonneg _)
    have := hmg s hs
    have := (abs_le.mp b0).1
    have := (abs_le.mp b1).1
    have := mul_nonneg hBρ (abs_nonneg σ)
    linarith
  have hh' : ∀ τ s, |s - s₀| ≤ r → 0 < σ * deriv (fun x => c ρ τ x 2) s := by
    intro τ s hs
    obtain ⟨e2, h2, he2⟩ := hcoord τ s 2
    rw [h2]
    have b2 : |σ * e2| ≤ B * ρ * |σ| := by
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right he2 (abs_nonneg _)
    have := hmh s hs
    have := (abs_le.mp b2).1
    have := mul_nonneg hBρ (abs_nonneg ν₀)
    have := mul_nonneg hBρ (abs_nonneg ν₁)
    linarith
  have hclose' : ∀ τ s, dist (c ρ τ s) (K₀ 0 s) ≤ M * ρ ^ 2 := fun τ s => by
    rw [dist_eq_norm]
    exact hcdist τ s
  have hl' : ∀ τ s, |s - s₀| ≤ r → |c ρ τ s 2 - c₀| < η := by
    intro τ s hs
    have h1 : |c ρ τ s 2 - K₀ 0 s 2| ≤ M * ρ ^ 2 := by
      have := (PiLp.norm_apply_le (c ρ τ s - K₀ 0 s) 2).trans (hcdist τ s)
      simpa using this
    have := hml s hs
    have := abs_sub_le (c ρ τ s 2) (K₀ 0 s 2) c₀
    linarith
  have hM' : ∀ τ s, |s - s₀| ≤ r → deriv (fun x => c ρ τ x 2) s = 0 →
      deriv (deriv fun x => c ρ τ x 2) s ≠ 0 := by
    intro τ s hs h0
    have := hh' τ s hs
    rw [h0, mul_zero] at this
    exact absurd this (lt_irrefl 0)
  have hS' : ∀ τ s s', |s - s₀| ≤ r → |s' - s₀| ≤ r → deriv (fun x => c ρ τ x 2) s = 0 →
      deriv (fun x => c ρ τ x 2) s' = 0 → c ρ τ s 2 = c ρ τ s' 2 → s = s' := by
    intro τ s s' hs _ h0
    have := hh' τ s hs
    rw [h0, mul_zero] at this
    exact absurd this (lt_irrefl 0)
  -- the straightened link
  have hc1 : ContDiff ℝ ∞ (c ρ 1) := hcs.comp (contDiff_const.prodMk contDiff_id)
  have hMd : M * ρ ^ 2 < d := hMρ.trans_le hμd
  obtain ⟨L, hL, hLo⟩ := exists_link_of_window_curve hB hc1 (heq 1) (hg' 1)
    (fun s => (hclose' 1 s).trans_lt hMd)
  have hstep : MorseStep L₀ L :=
    MorseStep.of_window_curves hB hM hS hcs heq hg' (fun τ s => (hclose' τ s).trans_lt hMd) hl'
      hM' hS' zero_le_one (fun s _ => (hc0 s).symm) (fun _ _ _ => rfl) hL hLo
  have hML := isMorse_of_window_curve hB hM hS hc1 (heq 1) (hl' 1) (hM' 1) (hS' 1) hL hLo
  have hπ : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hLd : ∀ s, |s - s₀| ≤ r → ∀ a : Fin 3,
      deriv (fun x => L i x a) s = deriv (fun x => c ρ 1 x a) s := by
    intro s hs a
    apply Filter.EventuallyEq.deriv_eq
    have hopen : IsOpen {x : ℝ | |x - s₀| < Real.pi} :=
      isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
    filter_upwards [hopen.mem_nhds (show |s - s₀| < Real.pi by linarith)] with x hx
    rw [hL x (le_of_lt hx)]
  have hper : ∀ (s : ℝ) (n : ℤ), L i (s + n * (2 * Real.pi)) = L i s ∧
      K₀ 0 (s + n * (2 * Real.pi)) = K₀ 0 s := fun s n =>
    ⟨(L.periodic i).int_mul n s, (K₀.periodic 0).int_mul n s⟩
  refine ⟨L, ρ / 2, deriv (K₀ 0) s₀, by positivity, by linarith, hstep, hML.1, hML.2, ?_,
    ⟨⟨?_, ?_, ?_, ?_⟩, hLo⟩, ?_⟩
  · intro s hs
    rw [hL s (by linarith), hL s₀ (by rw [sub_self, abs_zero]; positivity), hcstr s hs,
      hcstr s₀ (by rw [sub_self, abs_zero]; positivity), sub_self, zero_smul, add_zero]
  · intro s hs
    obtain ⟨n, hn⟩ := exists_int_abs_add_sub_le_pi s s₀
    show L i s = K₀ 0 s
    rw [← (hper s n).1, ← (hper s n).2, hL _ hn, heq 1 _ (hs n)]
  · intro s hs
    show 0 < deriv (fun x => L i x 0) s * ν₀ + deriv (fun x => L i x 1) s * ν₁
    rw [hLd s hs 0, hLd s hs 1]
    exact hg' 1 s hs
  · intro s
    obtain ⟨n, hn⟩ := exists_int_abs_add_sub_le_pi s s₀
    show dist (L i s) (K₀ 0 s) < κ
    rw [← (hper s n).1, ← (hper s n).2, hL _ hn]
    exact (hclose' 1 _).trans_lt (hMρ.trans_le hμκ)
  · intro s hs
    have e : L.height i s = c ρ 1 s 2 := by
      rw [← hL s (by linarith)]
      rfl
    show |L.height i s - c₀| < η
    rw [e]
    exact hl' 1 s hs
  · intro s hs
    have e : deriv (L.height i) s = deriv (fun x => c ρ 1 x 2) s := hLd s hs 2
    rw [e]
    exact hh' 1 s hs

end LinkInvariance

end Kontsevich

end
