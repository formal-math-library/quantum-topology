/-
Lemmas only: the turns of a map to the circle along the meridian of a winding frame.
-/
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.DualLift
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Family

/-!
# Turns along the meridian

A map from the surface of a winding frame to the circle may have one real argument off the lower
circles and another one off a wound family.  Their difference changes across a turn of the wound
longitude by the number of turns of the map along the meridian, whatever the shift.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.exists_turns`: the change.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer Manifold3

noncomputable section

namespace FloerAnalysis.Surgery.WindingFrame

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} (F : WindingFrame S d)

/-- **The change across the turns of the longitude.**  There is an integer `T`, the turns of the map
`θ` along the meridian, such that for each shift the difference `P` of an argument `f₁` off the
lower circles and an argument `f₂` off the wound family changes as follows: between two points of
the band of the meridian with no lower circle between their angles, the first between the turns `k`
and `k + 1` of the longitude and the second between the turns `l` and `l + 1`, by `(k - l) T`. -/
theorem exists_turns (θ : C(S, Circle)) :
    ∃ T : ℤ, ∀ {δ : ℝ} {f : ℝ → ℝ}, IsShift δ f → ∀ {f₁ f₂ : S → ℝ},
      ContinuousOn f₁ (circleSet F.lower)ᶜ → ContinuousOn f₂ (circleSet (F.wound f))ᶜ →
      (∀ p ∉ circleSet F.lower, θ p = Circle.exp (2 * π * f₁ p)) →
      (∀ p ∉ circleSet (F.wound f), θ p = Circle.exp (2 * π * f₂ p)) → ∀ {P : S → ℤ},
      (∀ p ∉ circleSet F.lower ∪ circleSet (F.wound f), f₁ p - f₂ p = P p) →
      ∀ {I : Set ℝ}, Convex ℝ I → (∀ i, ∀ r ∈ I, r ∉ F.level F.μ i) →
      ∀ {p q : ℝ × ℝ}, p.1 ∈ I → q.1 ∈ I → |p.2| < 1 → |q.2| < 1 → ∀ {k l : ℤ},
        p.1 - F.s₀ - f p.2 ∈ Ioo (k * (2 * π)) ((k + 1) * (2 * π)) →
        q.1 - F.s₀ - f q.2 ∈ Ioo (l * (2 * π)) ((l + 1) * (2 * π)) →
        P (F.band F.μ p) - P (F.band F.μ q) = (k - l) * T := by
  have hπ := Real.two_pi_pos
  have hG := F.isBand F.μ
  have hGc := hG.contMDiff.continuous
  obtain ⟨L, hL⟩ : ∃ L : C(ℝ × ℝ, ℝ), ∀ p, θ (F.band F.μ p) = Circle.exp (2 * π * L p) := by
    obtain ⟨s, hs⟩ := Circle.exp_surjective (θ (F.band F.μ (0, 0)))
    obtain ⟨M, ⟨-, hM⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
      ⟨_, θ.continuous.comp hGc⟩ ((0, 0) : ℝ × ℝ) s hs
    refine ⟨⟨fun p => M p / (2 * π), by fun_prop⟩, fun p => (congrFun hM p).symm.trans ?_⟩
    exact congrArg Circle.exp (mul_div_cancel₀ _ hπ.ne').symm
  have hint : ∀ {x y : ℝ}, Circle.exp (2 * π * x) = Circle.exp (2 * π * y) → ∃ n : ℤ, x - y = n :=
    fun h => SpinAdmissible.exists_int_of_exp_eq (congrArg _ h)
  have hconst : ∀ {A : Set (ℝ × ℝ)} {v : ℝ × ℝ → ℝ}, IsPreconnected A → ContinuousOn v A →
      (∀ p ∈ A, ∃ n : ℤ, v p = n) → ∀ {p q}, p ∈ A → q ∈ A → v p = v q :=
    fun {A v} hA hv h {p q} hp hq => SpinAdmissible.eq_of_isPreconnected_of_intValued hA hv h hp hq
  obtain ⟨T, hT⟩ := hint (x := L (2 * π, 0)) (y := L (0, 0)) (by
    rw [← hL, ← hL, ← hG.periodic 0 0, zero_add])
  have hper : ∀ p : ℝ × ℝ, L (p.1 + 2 * π, p.2) - L p = T := fun p => by
    rw [← hT]
    have := hconst (v := fun p => L (p.1 + 2 * π, p.2) - L p) isPreconnected_univ
      (by fun_prop) (fun p _ => hint (by rw [← hL, ← hL, hG.periodic])) (mem_univ p)
      (mem_univ (0, 0))
    simpa using this
  have hperk : ∀ (k : ℤ) (p : ℝ × ℝ), L (p.1 + k * (2 * π), p.2) - L p = k * T := fun k p => by
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih =>
      have h1 := hper (p.1 + k * (2 * π), p.2)
      push_cast at ih ⊢
      rw [show p.1 + (k + 1) * (2 * π) = p.1 + k * (2 * π) + 2 * π by ring]
      linarith
    | pred k ih =>
      have h1 := hper (p.1 + (-k - 1) * (2 * π), p.2)
      push_cast at ih ⊢
      rw [show p.1 + (-k - 1) * (2 * π) + 2 * π = p.1 + -k * (2 * π) by ring] at h1
      linarith
  refine ⟨T, fun {δ f} hf {f₁ f₂} hf₁ hf₂ e₁ e₂ {P} hP {I} hI hfree {p q} hp hq hp1 hq1 {k l}
    hk hl => ?_⟩
  have hfc := hf.contDiff.continuous
  -- the argument off the lower circles
  have hA : Convex ℝ (I ×ˢ Ioo (-1 : ℝ) 1) := hI.prod (convex_Ioo _ _)
  have hlow : ∀ p ∈ I ×ˢ Ioo (-1 : ℝ) 1, F.band F.μ p ∉ circleSet F.lower := fun p hp h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact hfree i p.1 hp.1 (((F.isRadial F.μ).mem_iff i p (abs_lt.2 hp.2)).1 hi)
  have h1 := hconst (v := fun p => f₁ (F.band F.μ p) - L p) hA.isPreconnected
    ((hf₁.comp hGc.continuousOn hlow).sub L.continuous.continuousOn)
    (fun p hp => hint (by rw [← e₁ _ (hlow p hp), hL])) (p := p) (q := q) ⟨hp, abs_lt.1 hp1⟩
    ⟨hq, abs_lt.1 hq1⟩
  -- the argument off the wound family
  let W : Set (ℝ × ℝ) := (fun p : ℝ × ℝ => (p.1 + F.s₀ + f p.2, p.2)) ''
    (Ioo (k * (2 * π)) ((k + 1) * (2 * π)) ×ˢ Ioo (-1 : ℝ) 1)
  have hW : IsPreconnected W := ((convex_Ioo _ _).prod (convex_Ioo _ _)).isPreconnected.image _
    (by fun_prop)
  have hWoff : ∀ p ∈ W, F.band F.μ p ∉ circleSet (F.wound f) := by
    rintro _ ⟨r, hr, rfl⟩ h
    obtain ⟨m, hm⟩ := (F.band_mem_wound_iff hf (p := (r.1 + F.s₀ + f r.2, r.2))
      (abs_lt.2 hr.2)).1 h
    have h2 : r.1 = m * (2 * π) := by linarith
    have h3 := hr.1
    rw [h2] at h3
    have h4 : (k : ℝ) < m := lt_of_mul_lt_mul_right h3.1 hπ.le
    have h5 : (m : ℝ) < k + 1 := lt_of_mul_lt_mul_right h3.2 hπ.le
    have h6 : k < m := by exact_mod_cast h4
    have h7 : m < k + 1 := by exact_mod_cast h5
    omega
  have hmem : ∀ {r : ℝ × ℝ}, |r.2| < 1 →
      r.1 - F.s₀ - f r.2 ∈ Ioo (k * (2 * π)) ((k + 1) * (2 * π)) → r ∈ W := fun {r} hr h =>
    ⟨(r.1 - F.s₀ - f r.2, r.2), ⟨h, abs_lt.1 hr⟩, Prod.ext (by simp only; ring) rfl⟩
  have hqW := hmem (r := (q.1 + (k - l : ℤ) * (2 * π), q.2)) hq1 (by
    push_cast
    exact ⟨by linarith [hl.1], by linarith [hl.2]⟩)
  have h2 := hconst (v := fun p => f₂ (F.band F.μ p) - L p) hW
    ((hf₂.comp hGc.continuousOn hWoff).sub L.continuous.continuousOn)
    (fun p hp => hint (by rw [← e₂ _ (hWoff p hp), hL])) (hmem hp1 hk) hqW
  have hqW' := hWoff _ hqW
  have h3 := hperk (k - l) q
  rw [hG.periodic_int] at hqW'
  simp only [hG.periodic_int] at h2
  have h4 : ((P (F.band F.μ p) - P (F.band F.μ q) : ℤ) : ℝ) = ((k - l) * T : ℤ) := by
    push_cast at h2 h3 ⊢
    rw [← hP _ fun h => h.elim (hlow p ⟨hp, abs_lt.1 hp1⟩) (hWoff p (hmem hp1 hk)),
      ← hP _ fun h => h.elim (hlow q ⟨hq, abs_lt.1 hq1⟩) hqW']
    linarith
  exact_mod_cast h4

end FloerAnalysis.Surgery.WindingFrame

end
