/-
Closed curves that follow a given curve over the period around a window of a component of a
link: they give links, Morse with pairwise different critical values, and families of them are
steps.
-/
import Canon.Lemmas.Kontsevich.Link.Window
import Canon.Lemmas.Kontsevich.Invariance.WindowCurve

/-!
# Curves on a window of a component of a link

A curve that coincides with the component `i` of a link `L₀` outside the inner part of a window
describes a change of the link inside the window.  What is known for knots
(`Canon/Lemmas/Kontsevich/Invariance/WindowCurve.lean`) gives the knot that follows the curve;
since the curve stays nearer to the component than the inner part of the window is to the other
components, this knot and the other components of `L₀` form a link.  It is a Morse link with
pairwise different critical values when this holds for the curve on the window and for `L₀`,
and a family of such curves gives a step between its links.

## Main results

* `Kontsevich.LinkInvariance.exists_link_of_window_curve`: the link that follows a curve.
* `Kontsevich.LinkInvariance.isMorse_of_window_curve`: it is Morse, with pairwise different
  critical values.
* `Kontsevich.LinkInvariance.MorseStep.of_window_curves`: the step of a family of curves.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Kontsevich

namespace LinkInvariance

variable {k : ℕ}

/-- Every parameter has a translate by a multiple of the period within `π` of a given one. -/
theorem exists_int_abs_add_sub_le_pi (s s₀ : ℝ) :
    ∃ n : ℤ, |s + n * (2 * Real.pi) - s₀| ≤ Real.pi := by
  refine ⟨-round ((s - s₀) / (2 * Real.pi)), ?_⟩
  have h := Analysis.abs_sub_two_pi_mul_round_sub_le s s₀
  have heq : s + ((-round ((s - s₀) / (2 * Real.pi)) : ℤ) : ℝ) * (2 * Real.pi) - s₀ =
      s - 2 * Real.pi * round ((s - s₀) / (2 * Real.pi)) - s₀ := by
    push_cast
    ring
  rw [heq]
  exact h

section Core

variable {L₀ L : Link3 k} {i : Fin k} {s₀ r : ℝ} {c : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- A link that follows, over the period around `s₀`, a curve which coincides with the component
`i` of `L₀` at distance at least `3 r / 4` from `s₀`, coincides with `L₀` at the parameters
without a translate in the inner part of the window. -/
theorem eq_of_forall_le (hL : ∀ s, |s - s₀| ≤ Real.pi → L i s = c s)
    (heq : ∀ s, 3 * r / 4 ≤ |s - s₀| → c s = L₀ i s) {s : ℝ}
    (hs : ∀ n : ℤ, 3 * r / 4 ≤ |s + n * (2 * Real.pi) - s₀|) : L i s = L₀ i s := by
  obtain ⟨n, hn⟩ := exists_int_abs_add_sub_le_pi s s₀
  rw [← (L.periodic i).int_mul n s, hL _ hn, heq _ (hs n), (L₀.periodic i).int_mul n s]

/-- Such a link coincides with `L₀` near every parameter without a translate in the open
window. -/
theorem eventuallyEq_of_forall_le (hL : ∀ s, |s - s₀| ≤ Real.pi → L i s = c s)
    (heq : ∀ s, 3 * r / 4 ≤ |s - s₀| → c s = L₀ i s) (hr : 0 < r) {s : ℝ}
    (hs : ∀ n : ℤ, r ≤ |s + n * (2 * Real.pi) - s₀|) : L i =ᶠ[nhds s] L₀ i := by
  have hopen : IsOpen {x : ℝ | |x - s| < r / 4} :=
    isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
  have hmem : s ∈ {x : ℝ | |x - s| < r / 4} := by
    show |s - s| < r / 4
    rw [sub_self, abs_zero]
    linarith
  filter_upwards [hopen.mem_nhds hmem] with x hx
  refine eq_of_forall_le hL heq fun n => ?_
  have h1 := hs n
  have h2 : |s + n * (2 * Real.pi) - s₀| ≤ |x + n * (2 * Real.pi) - s₀| + |x - s| := by
    have h3 : s + n * (2 * Real.pi) - s₀ = x + n * (2 * Real.pi) - s₀ - (x - s) := by ring
    rw [h3]
    exact abs_sub _ _
  have h4 : |x - s| < r / 4 := hx
  linarith

end Core

/-- A smooth curve that coincides with the component `i` of the link `L₀` outside the inner part
of a window, is a graph over a direction of the plane on the window and is nearer to the
component than the inner part of the window is to the rest of the link, closes up to a link: a
link whose component `i` follows the curve over the period around the window, the other
components being those of `L₀`. -/
theorem exists_link_of_window_curve {L₀ : Link3 k} {i : Fin k} {s₀ r d c₀ η : ℝ}
    (hB : IsWindowBase L₀ i s₀ r d c₀ η) {c : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hc : ContDiff ℝ ∞ c) (heq : ∀ s, 3 * r / 4 ≤ |s - s₀| → c s = L₀ i s) {ν₀ ν₁ : ℝ}
    (hg : ∀ s, |s - s₀| ≤ r →
      0 < deriv (fun x => c x 0) s * ν₀ + deriv (fun x => c x 1) s * ν₁)
    (hclose : ∀ s, dist (c s) (L₀ i s) < d) :
    ∃ L : Link3 k, (∀ s, |s - s₀| ≤ Real.pi → L i s = c s) ∧
      ∀ j, j ≠ i → ∀ s, L j s = L₀ j s := by
  obtain ⟨K, hK⟩ := Invariance.exists_knot_of_window_curve hB.base hc heq hg hclose
  -- the knot does not meet the other components
  have hdisj : ∀ s, ∀ j, j ≠ i → ∀ t, K 0 s ≠ L₀ j t := by
    intro s j hj t
    obtain ⟨n, hn⟩ := exists_int_abs_add_sub_le_pi s s₀
    rw [← (K.periodic 0).int_mul n s, hK _ hn]
    by_cases h34 : |s + n * (2 * Real.pi) - s₀| ≤ 3 * r / 4
    · intro h
      have h1 := hB.sep_other _ h34 j hj t
      have h2 := hclose (s + n * (2 * Real.pi))
      rw [h, dist_comm] at h2
      linarith
    · rw [not_le] at h34
      rw [heq _ h34.le]
      exact fun h => hj (L₀.injective h).1.symm
  obtain ⟨L, hLi, hLo⟩ := exists_link_update L₀ i (K.contDiff 0) (K.periodic 0)
    (K.deriv_ne_zero 0) (fun s t h => (K.injective h).2) hdisj
  exact ⟨L, fun s hs => by rw [hLi, hK s hs], hLo⟩

/-- A link whose component `i` follows, over the period around a window of the Morse link `L₀`
with pairwise different critical values, a curve that coincides with the component outside the
inner part of the window, and whose other components are those of `L₀`, is a Morse link with
pairwise different critical values if on the window the heights of the curve are within `η` of
`c₀`, its critical points are nondegenerate and its critical values are pairwise different. -/
theorem isMorse_of_window_curve {L₀ : Link3 k} {i : Fin k} {s₀ r d c₀ η : ℝ}
    (hB : IsWindowBase L₀ i s₀ r d c₀ η) (hM₀ : L₀.IsMorse) (hS₀ : HasDistinctCriticalValues L₀)
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : ContDiff ℝ ∞ c)
    (heq : ∀ s, 3 * r / 4 ≤ |s - s₀| → c s = L₀ i s)
    (hl : ∀ s, |s - s₀| ≤ r → |c s 2 - c₀| < η)
    (hM : ∀ s, |s - s₀| ≤ r → deriv (fun x => c x 2) s = 0 →
      deriv (deriv fun x => c x 2) s ≠ 0)
    (hS : ∀ s s', |s - s₀| ≤ r → |s' - s₀| ≤ r → deriv (fun x => c x 2) s = 0 →
      deriv (fun x => c x 2) s' = 0 → c s 2 = c s' 2 → s = s')
    {L : Link3 k} (hL : ∀ s, |s - s₀| ≤ Real.pi → L i s = c s)
    (hLo : ∀ j, j ≠ i → ∀ s, L j s = L₀ j s) :
    L.IsMorse ∧ HasDistinctCriticalValues L := by
  have hr0 := hB.base.r_pos
  have hr1 := hB.base.r_lt
  have hpi := Real.two_le_pi
  obtain ⟨hKM, hKS⟩ := Invariance.isMorse_of_window_curve hB.base (isMorse_component hM₀ i)
    (hS₀.component i) hc heq hl hM hS (K := L.component i) hL
  have hht : ∀ j, j ≠ i → L.height j = L₀.height j := fun j hj => funext fun s => by
    show L j s 2 = L₀ j s 2
    rw [hLo j hj s]
  -- a critical value of the component is not a critical value of another component
  have cross : ∀ j, j ≠ i → ∀ s s', deriv (L.height i) s = 0 → deriv (L₀.height j) s' = 0 →
      L.height i s ≠ L₀.height j s' := by
    intro j hj s s' hs hs' hss'
    by_cases h : ∃ n : ℤ, |s + n * (2 * Real.pi) - s₀| ≤ r
    · obtain ⟨n, hn⟩ := h
      have h1 : L.height i s = c (s + n * (2 * Real.pi)) 2 := by
        show L i s 2 = _
        rw [← (L.periodic i).int_mul n s, hL _ (by linarith)]
      have h2 := hl _ hn
      have h3 := hB.level_other j hj s' hs'
      rw [← hss', h1] at h3
      linarith
    · simp only [not_exists, not_le] at h
      have hE : L.height i =ᶠ[nhds s] L₀.height i :=
        (eventuallyEq_of_forall_le hL heq hr0 fun n => (h n).le).mono fun x hx => by
          show L i x 2 = L₀ i x 2
          rw [hx]
      have h1 : deriv (L₀.height i) s = 0 := hE.deriv_eq ▸ hs
      have h2 : L₀.height i s = L₀.height j s' := hE.self_of_nhds ▸ hss'
      exact hj (hS₀ i j s s' h1 hs' h2).1.symm
  refine ⟨fun j t ht => ?_, fun j j' s s' hs hs' hss' => ?_⟩
  · by_cases hj : j = i
    · subst hj
      exact hKM 0 t ht
    · rw [hht j hj] at ht ⊢
      exact hM₀ j t ht
  · by_cases hj : j = i <;> by_cases hj' : j' = i
    · subst hj
      subst hj'
      exact ⟨rfl, hKS s s' hs hs' hss'⟩
    · subst hj
      rw [hht j' hj'] at hs' hss'
      exact absurd hss' (cross j' hj' s s' hs hs')
    · subst hj'
      rw [hht j hj] at hs hss'
      exact absurd hss'.symm (cross j hj s' s hs' hs)
    · rw [hht j hj] at hs hss'
      rw [hht j' hj'] at hs' hss'
      exact hS₀ j j' s s' hs hs' hss'

/-- A jointly smooth family of curves that coincide with the component `i` of the Morse link
`L₀` with pairwise different critical values outside the inner part of a window, are graphs over
one direction of the plane on the window, are nearer to the component than the inner part of the
window is to the rest of the link, and whose heights on the window are within `η` of `c₀`, with
nondegenerate critical points and pairwise different critical values, gives a step between the
links that follow its curves at two times. -/
theorem MorseStep.of_window_curves {L₀ : Link3 k} {i : Fin k} {s₀ r d c₀ η : ℝ}
    (hB : IsWindowBase L₀ i s₀ r d c₀ η) (hM₀ : L₀.IsMorse) (hS₀ : HasDistinctCriticalValues L₀)
    {c : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} (hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => c p.1 p.2)
    (heq : ∀ τ s, 3 * r / 4 ≤ |s - s₀| → c τ s = L₀ i s) {ν₀ ν₁ : ℝ}
    (hg : ∀ τ s, |s - s₀| ≤ r →
      0 < deriv (fun x => c τ x 0) s * ν₀ + deriv (fun x => c τ x 1) s * ν₁)
    (hclose : ∀ τ s, dist (c τ s) (L₀ i s) < d)
    (hl : ∀ τ s, |s - s₀| ≤ r → |c τ s 2 - c₀| < η)
    (hM : ∀ τ s, |s - s₀| ≤ r → deriv (fun x => c τ x 2) s = 0 →
      deriv (deriv fun x => c τ x 2) s ≠ 0)
    (hS : ∀ τ s s', |s - s₀| ≤ r → |s' - s₀| ≤ r → deriv (fun x => c τ x 2) s = 0 →
      deriv (fun x => c τ x 2) s' = 0 → c τ s 2 = c τ s' 2 → s = s')
    {a b : ℝ} (hab : a ≤ b) {L L' : Link3 k}
    (hL : ∀ s, |s - s₀| ≤ Real.pi → L i s = c a s) (hLo : ∀ j, j ≠ i → ∀ s, L j s = L₀ j s)
    (hL' : ∀ s, |s - s₀| ≤ Real.pi → L' i s = c b s)
    (hLo' : ∀ j, j ≠ i → ∀ s, L' j s = L₀ j s) : MorseStep L L' := by
  have hr0 := hB.base.r_pos
  have hr1 := hB.base.r_lt
  have hpi := Real.two_le_pi
  -- the difference of the curves and the component, made periodic
  have hB₀ : ContDiff ℝ ∞ fun p : ℝ × ℝ => c p.1 p.2 - L₀ i p.2 :=
    hc.sub ((L₀.contDiff i).comp contDiff_snd)
  obtain ⟨B, hBs, hBper, hBeq⟩ := Analysis.exists_periodic_eq_window
    (B₀ := fun τ s => c τ s - L₀ i s) hB₀ (s₀ := s₀) (r := 3 * r / 4) (by linarith)
    fun τ s hs => by rw [heq τ s hs, sub_self]
  have hγs : ContDiff ℝ ∞ fun p : ℝ × ℝ => L₀ i p.2 + B p.1 p.2 :=
    ((L₀.contDiff i).comp contDiff_snd).add hBs
  have hper : ∀ τ, Function.Periodic (fun s => L₀ i s + B τ s) (2 * Real.pi) := fun τ s => by
    show L₀ i (s + 2 * Real.pi) + B τ (s + 2 * Real.pi) = L₀ i s + B τ s
    rw [L₀.periodic i s, hBper τ s]
  have hγc : ∀ τ s, |s - s₀| ≤ Real.pi → L₀ i s + B τ s = c τ s := fun τ s hs => by
    rw [hBeq τ s hs, add_sub_cancel]
  have hcτ : ∀ τ, ContDiff ℝ ∞ (c τ) := fun τ => hc.comp (contDiff_const.prodMk contDiff_id)
  -- a link that follows a curve of the family has the closed curve of its time as component
  have hext : ∀ (M : Link3 k) (τ : ℝ), (∀ s, |s - s₀| ≤ Real.pi → M i s = c τ s) →
      ∀ s, M i s = L₀ i s + B τ s := by
    intro M τ hMc s
    obtain ⟨n, hn⟩ := exists_int_abs_add_sub_le_pi s s₀
    rw [← (M.periodic i).int_mul n s, hMc _ hn, ← hγc τ _ hn]
    exact (hper τ).int_mul n s
  -- the link of every time
  have hlink : ∀ τ, ∃ M : Link3 k, (∀ s, M i s = L₀ i s + B τ s) ∧
      (∀ j, j ≠ i → ∀ s, M j s = L₀ j s) ∧ M.IsMorse ∧ HasDistinctCriticalValues M := by
    intro τ
    obtain ⟨M, hMc, hMo⟩ := exists_link_of_window_curve hB (hcτ τ) (heq τ) (hg τ) (hclose τ)
    obtain ⟨h1, h2⟩ := isMorse_of_window_curve hB hM₀ hS₀ (hcτ τ) (heq τ) (hl τ) (hM τ) (hS τ)
      hMc hMo
    exact ⟨M, hext M τ hMc, hMo, h1, h2⟩
  have hheight : ∀ τ (M : Link3 k), (∀ s, M i s = L₀ i s + B τ s) →
      M.height i = fun x => (L₀ i x + B τ x) 2 := fun τ M hMi => funext fun x => by
    show M i x 2 = _
    rw [hMi x]
  have hheighto : ∀ (M : Link3 k), (∀ j, j ≠ i → ∀ s, M j s = L₀ j s) → ∀ j, j ≠ i →
      M.height j = L₀.height j := fun M hMo j hj => funext fun x => by
    show M j x 2 = L₀ j x 2
    rw [hMo j hj x]
  refine MorseStep.of_component_curves (F := fun _ => L₀) (isSmoothFamily_const L₀) i
    (σ := id) contDiff_id (c := fun τ s => L₀ i s + B τ s) hab one_pos hγs hper ?_ ?_ ?_ ?_ ?_ ∅
    ?_ ?_ ?_ (hext L a hL) hLo (hext L' b hL') hLo'
  · intro τ _ s
    obtain ⟨M, hMi, -, -, -⟩ := hlink τ
    have h := M.deriv_ne_zero i s
    rwa [show (M i : ℝ → EuclideanSpace ℝ (Fin 3)) = fun s => L₀ i s + B τ s from
      funext hMi] at h
  · intro τ _ s t h
    obtain ⟨M, hMi, -, -, -⟩ := hlink τ
    exact (M.injective (i := i) (j := i) (by rw [hMi, hMi]; exact h)).2
  · intro τ _ s j hj t h
    obtain ⟨M, hMi, hMo, -, -⟩ := hlink τ
    exact hj (M.injective (i := i) (j := j) (by rw [hMi, hMo j hj]; exact h)).1.symm
  · intro τ _ s hs
    obtain ⟨M, hMi, -, hMM, -⟩ := hlink τ
    have h := hMM i s
    rw [hheight τ M hMi] at h
    exact h hs
  · intro τ _ j hj s hs
    exact hM₀ j s hs
  · intro τ _ _ s s' hs hs' hss'
    obtain ⟨M, hMi, -, -, hMS⟩ := hlink τ
    have h := hMS i i s s'
    rw [hheight τ M hMi] at h
    exact (h hs hs' hss').2
  · intro τ _ _ s hs j hj s' hs' hss'
    obtain ⟨M, hMi, hMo, -, hMS⟩ := hlink τ
    have h := hMS i j s s'
    rw [hheight τ M hMi, hheighto M hMo j hj] at h
    exact hj (h hs hs' hss').1.symm
  · intro τ _ _ j _ j' _ s s' hs hs' hss'
    exact hS₀ j j' s s' hs hs' hss'

end LinkInvariance

end Kontsevich

end
