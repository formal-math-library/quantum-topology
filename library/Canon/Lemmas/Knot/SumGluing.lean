/-
Gluing two families of capped curves along the unit circle.
-/
import Canon.Knot.Standard
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.StandardCurves

/-!
# Gluing families of capped curves

A curve in `ℝ³` that runs along the unit circle of the plane `z = 0` where `cos t > c₁`, with
`c₁ < 0`, and lies in `x < 0` where `cos t < 0`, can be glued to a curve that runs along the same
circle where `cos t < c₂`, with `c₂ > 0`, and lies in `x > 0` where `cos t > 0`: the glued curve
follows the first where `cos t ≤ 0` and the second where `cos t > 0`.  This file proves that if
the two curves move in smooth families with fixed collars `c₁`, `c₂`, the glued curves are knots
and form an isotopy.

## Main results

* `Knot.exists_isotopic_of_capped_families`: the glued curves at the two ends of the families are
  isotopic knots.
-/

open scoped Manifold ContDiff Topology

namespace Knot

/-- **Gluing of capped families.**  Let `Γ₁ u` and `Γ₂ u` be two jointly smooth families of
closed curves in `ℝ³` such that, for every `u` in `[0, 1]`, the curve `Γ₁ u` is the unit circle
where `cos t > c₁` and lies in `x < 0` where `cos t < 0`, the curve `Γ₂ u` is the unit circle
where `cos t < c₂` and lies in `x > 0` where `cos t > 0`, with `c₁ < 0 < c₂`, and each is immersed
and injective modulo the period on its own side.  Then the curves that follow `Γ₁ u` where
`cos t ≤ 0` and `Γ₂ u` where `cos t > 0` are knots for `u = 0` and `u = 1`, and these two knots
are isotopic. -/
theorem exists_isotopic_of_capped_families
    (Γ₁ Γ₂ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) {c₁ c₂ : ℝ} (hc₁ : c₁ < 0) (hc₂ : 0 < c₂)
    (hΓ₁ : ContDiff ℝ ∞ fun p : ℝ × ℝ => Γ₁ p.1 p.2)
    (hΓ₂ : ContDiff ℝ ∞ fun p : ℝ × ℝ => Γ₂ p.1 p.2)
    (hper₁ : ∀ u ∈ Set.Icc (0 : ℝ) 1, Function.Periodic (Γ₁ u) (2 * Real.pi))
    (hper₂ : ∀ u ∈ Set.Icc (0 : ℝ) 1, Function.Periodic (Γ₂ u) (2 * Real.pi))
    (hcap₁ : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ t, c₁ < Real.cos t → Γ₁ u t = unknotCurve t)
    (hcap₂ : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ t, Real.cos t < c₂ → Γ₂ u t = unknotCurve t)
    (hside₁ : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ t, Real.cos t < 0 → (Γ₁ u t) 0 < 0)
    (hside₂ : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ t, 0 < Real.cos t → 0 < (Γ₂ u t) 0)
    (hderiv₁ : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ t, Real.cos t < 0 → deriv (Γ₁ u) t ≠ 0)
    (hderiv₂ : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ t, 0 < Real.cos t → deriv (Γ₂ u) t ≠ 0)
    (hinj₁ : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ s t, Real.cos s < 0 → Real.cos t < 0 →
      Γ₁ u s = Γ₁ u t → ∃ j : ℤ, s - t = j * (2 * Real.pi))
    (hinj₂ : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ s t, 0 < Real.cos s → 0 < Real.cos t →
      Γ₂ u s = Γ₂ u t → ∃ j : ℤ, s - t = j * (2 * Real.pi)) :
    ∃ K K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      (∀ t, K 0 t = if Real.cos t ≤ 0 then Γ₁ 0 t else Γ₂ 0 t) ∧
        (∀ t, K' 0 t = if Real.cos t ≤ 0 then Γ₁ 1 t else Γ₂ 1 t) ∧ K.IsotopicB K' := by
  -- the families are run through by a smooth monotone function with values in `[0, 1]`
  have hσ : ∀ u : ℝ, Real.smoothTransition u ∈ Set.Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ → EuclideanSpace ℝ (Fin 3), G = fun u t =>
      if Real.cos t ≤ 0 then Γ₁ (Real.smoothTransition u) t
      else Γ₂ (Real.smoothTransition u) t := ⟨_, rfl⟩
  have hG1 : ∀ u t, Real.cos t ≤ 0 → G u t = Γ₁ (Real.smoothTransition u) t := fun u t ht => by
    rw [hG]; exact if_pos ht
  have hG2 : ∀ u t, 0 < Real.cos t → G u t = Γ₂ (Real.smoothTransition u) t := fun u t ht => by
    rw [hG]; exact if_neg (not_le.2 ht)
  -- where both descriptions apply the glued curve is the circle
  have hG1' : ∀ u t, Real.cos t < c₂ → G u t = Γ₁ (Real.smoothTransition u) t := by
    intro u t ht
    rcases le_or_gt (Real.cos t) 0 with h | h
    · exact hG1 u t h
    · rw [hG2 u t h, hcap₂ _ (hσ u) t ht, hcap₁ _ (hσ u) t (hc₁.trans h)]
  have hG2' : ∀ u t, c₁ < Real.cos t → G u t = Γ₂ (Real.smoothTransition u) t := by
    intro u t ht
    rcases le_or_gt (Real.cos t) 0 with h | h
    · rw [hG1 u t h, hcap₁ _ (hσ u) t ht, hcap₂ _ (hσ u) t (lt_of_le_of_lt h hc₂)]
    · exact hG2 u t h
  have hGm : ∀ u t, Real.cos t = 0 → G u t = unknotCurve t := by
    intro u t ht
    rw [hG1 u t ht.le, hcap₁ _ (hσ u) t (by rw [ht]; exact hc₁)]
  have hclamp : ContDiff ℝ ∞ fun p : ℝ × ℝ => (Real.smoothTransition p.1, p.2) :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have hjoint : ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 p.2 := by
    rw [contDiff_iff_contDiffAt]
    intro p
    rcases lt_or_ge (Real.cos p.2) c₂ with h | h
    · have hopen : IsOpen {q : ℝ × ℝ | Real.cos q.2 < c₂} :=
        isOpen_lt (Real.continuous_cos.comp continuous_snd) continuous_const
      refine ((hΓ₁.comp hclamp).contDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds h] with q hq
      exact hG1' q.1 q.2 hq
    · have hopen : IsOpen {q : ℝ × ℝ | c₁ < Real.cos q.2} :=
        isOpen_lt continuous_const (Real.continuous_cos.comp continuous_snd)
      refine ((hΓ₂.comp hclamp).contDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds (show c₁ < Real.cos p.2 by linarith)] with q hq
      exact hG2' q.1 q.2 hq
  have hcurve : ∀ u, ContDiff ℝ ∞ (G u) := by
    intro u
    have h : ContDiff ℝ ∞ fun t : ℝ => (u, t) := contDiff_const.prodMk contDiff_id
    exact hjoint.comp h
  have hperiodic : ∀ u, Function.Periodic (G u) (2 * Real.pi) := by
    intro u t
    rw [hG]
    simp only [Real.cos_add_two_pi, hper₁ _ (hσ u) t, hper₂ _ (hσ u) t]
  have hderiv : ∀ u t, deriv (G u) t ≠ 0 := by
    intro u t
    rcases lt_trichotomy (Real.cos t) 0 with h | h | h
    · have hopen : IsOpen {s : ℝ | Real.cos s < 0} :=
        isOpen_lt Real.continuous_cos continuous_const
      have hev : G u =ᶠ[𝓝 t] Γ₁ (Real.smoothTransition u) := by
        filter_upwards [hopen.mem_nhds h] with s hs
        exact hG1 u s hs.le
      rw [hev.deriv_eq]
      exact hderiv₁ _ (hσ u) t h
    · have hopen : IsOpen {s : ℝ | c₁ < Real.cos s ∧ Real.cos s < c₂} :=
        (isOpen_lt continuous_const Real.continuous_cos).inter
          (isOpen_lt Real.continuous_cos continuous_const)
      have hev : G u =ᶠ[𝓝 t] unknotCurve := by
        filter_upwards [hopen.mem_nhds (show c₁ < Real.cos t ∧ Real.cos t < c₂ by
          rw [h]; exact ⟨hc₁, hc₂⟩)] with s hs
        rw [hG1' u s hs.2, hcap₁ _ (hσ u) s hs.1]
      rw [hev.deriv_eq]
      exact deriv_unknotCurve_ne_zero t
    · have hopen : IsOpen {s : ℝ | 0 < Real.cos s} :=
        isOpen_lt continuous_const Real.continuous_cos
      have hev : G u =ᶠ[𝓝 t] Γ₂ (Real.smoothTransition u) := by
        filter_upwards [hopen.mem_nhds h] with s hs
        exact hG2 u s hs
      rw [hev.deriv_eq]
      exact hderiv₂ _ (hσ u) t h
  -- the first coordinate tells the two sides apart
  have hx1 : ∀ u t, Real.cos t ≤ 0 → (G u t) 0 ≤ 0 := by
    intro u t ht
    rcases lt_or_eq_of_le ht with h | h
    · rw [hG1 u t ht]
      exact (hside₁ _ (hσ u) t h).le
    · rw [hGm u t h]
      exact h.le
  have hx2 : ∀ u t, 0 < Real.cos t → 0 < (G u t) 0 := by
    intro u t ht
    rw [hG2 u t ht]
    exact hside₂ _ (hσ u) t ht
  have hinj : ∀ u s t, G u s = G u t → ∃ j : ℤ, s - t = j * (2 * Real.pi) := by
    intro u s t hst
    rcases le_or_gt (Real.cos s) 0 with hs | hs <;> rcases le_or_gt (Real.cos t) 0 with ht | ht
    · rcases lt_or_eq_of_le hs with hs' | hs' <;> rcases lt_or_eq_of_le ht with ht' | ht'
      · rw [hG1 u s hs, hG1 u t ht] at hst
        exact hinj₁ _ (hσ u) s t hs' ht' hst
      · exfalso
        have h1 : (G u s) 0 < 0 := by
          rw [hG1 u s hs]
          exact hside₁ _ (hσ u) s hs'
        rw [hst, hGm u t ht'] at h1
        have h2 : (unknotCurve t) 0 = Real.cos t := rfl
        rw [h2, ht'] at h1
        exact lt_irrefl _ h1
      · exfalso
        have h1 : (G u t) 0 < 0 := by
          rw [hG1 u t ht]
          exact hside₁ _ (hσ u) t ht'
        rw [← hst, hGm u s hs'] at h1
        have h2 : (unknotCurve s) 0 = Real.cos s := rfl
        rw [h2, hs'] at h1
        exact lt_irrefl _ h1
      · rw [hGm u s hs', hGm u t ht'] at hst
        exact unknotCurve_injective hst
    · exfalso
      have h1 := hx1 u s hs
      have h2 := hx2 u t ht
      rw [hst] at h1
      linarith
    · exfalso
      have h1 := hx1 u t ht
      have h2 := hx2 u s hs
      rw [← hst] at h1
      linarith
    · rw [hG2 u s hs, hG2 u t ht] at hst
      exact hinj₂ _ (hσ u) s t hs ht hst
  have hlink : ∀ u, ∃ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      ∀ t, L 0 t = G u t := fun u =>
    ⟨Link.ofContDiff (fun _ => G u) (fun _ => hcurve u) (fun _ => hperiodic u)
      (fun _ => hderiv u) (fun i j s t h => ⟨Subsingleton.elim i j, hinj u s t h⟩), fun _ => rfl⟩
  obtain ⟨K, hK⟩ := hlink 0
  obtain ⟨K', hK'⟩ := hlink 1
  have hfin : ∀ i : Fin 1, i = 0 := fun i => Subsingleton.elim i 0
  refine ⟨K, K', fun t => ?_, fun t => ?_, ?_⟩
  · rw [hK t, hG]
    simp only [Real.smoothTransition.zero]
  · rw [hK' t, hG]
    simp only [Real.smoothTransition.one]
  · refine Link.isotopic_of_curveFamily K K' (fun u _ => G u) (fun _ => hjoint)
      (fun u _ _ => hperiodic u) (fun u _ _ t => hderiv u t)
      (fun u _ i j s t h => ⟨Subsingleton.elim i j, hinj u s t h⟩) (fun i t => ?_) fun i t => ?_
    · rw [hfin i, hK t]
    · rw [hfin i, hK' t]

end Knot
