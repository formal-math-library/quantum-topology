/-
The triple point of a family of fingered links.
-/
import Canon.Lemmas.Diagram.EventTime
import Canon.Lemmas.FloerLinks.MovieDictionary.ClearThird.Crossings

/-!
# The triple point of a family of fingered links

A finger that starts away from a triple point of a moving link leaves the triple point as it is.

## Main results

* `FloerLinks.ClearThird.isTripleTime_fingerLink`: the triple point of the fingered links.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Real
open Diagram (IsTripleTime SameParam vertProj vertProjL)
open Knot (Link)

namespace FloerLinks.ClearThird

variable {n : ℕ} {A : Axes} {x : EuclideanSpace ℝ (Fin 2)} {f C χ : ℝ → ℝ}
  {F : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- Points to the left of the finger stay. -/
theorem amount_eq_zero_of_fst (hf : ∀ y ≤ 1, f y = 0) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : A.fst x p ≤ 1) : amount A x f C χ p = 0 := by
  rw [amount, hf _ hp, zero_mul, zero_mul]

/-- A finger that starts away from a triple point leaves the triple point as it is. -/
theorem isTripleTime_fingerLink (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2) {e : ℝ}
    {i j k : Fin n} {s t r : ℝ}
    (ht : IsTripleTime (fun u i τ => vertProj (F u i τ)) e i j k s t r)
    (hx : vertProj (F e i s) = x) (h : IsSlow (amount A x f C χ) A.lift)
    (hf : ∀ y ≤ 1, f y = 0) (hclean : IsClean (fingerLink h 1 (F e)))
    (htriple : ∀ l m o τ σ ρ, IsTriple (fingerLink h 1 (F e)) l m o τ σ ρ →
      IsTriple (F e) l m o τ σ ρ ∧ amount A x f C χ (F e l τ) = 0) :
    IsTripleTime (fun u i τ => vertProj (fingerLink h 1 (F u) i τ)) e i j k s t r := by
  have hj : vertProj (F e j t) = x := ht.eq₁₂.symm.trans hx
  have hk : vertProj (F e k r) = x := ht.eq₂₃.symm.trans hj
  -- near the triple point nothing changes
  have hstay : ∀ {u l τ}, A.fst x (F u l τ) ≤ 1 → fingerLink h 1 (F u) l τ = F u l τ := fun hp => by
    rw [fingerLink_apply, finger_of_eq_zero (amount_eq_zero_of_fst hf hp)]
  have h0 : ∀ {p : EuclideanSpace ℝ (Fin 3)}, vertProj p = x → A.fst x p = 0 := fun hp => by
    rw [Axes.fst, hp, sub_self, map_zero]
  have hat : ∀ {l τ}, vertProj (F e l τ) = x → fingerLink h 1 (F e) l τ = F e l τ := fun hp =>
    hstay (by rw [h0 hp]; exact zero_le_one)
  have hback : ∀ {l τ}, vertProj (fingerLink h 1 (F e) l τ) = x → vertProj (F e l τ) = x :=
    fun {l τ} hp => by
      have h1 := h0 hp
      rw [fingerLink_apply, fst_finger] at h1
      rwa [hstay (by rw [h1]; exact zero_le_one)] at hp
  have hloc : ∀ {l τ} {φ : ℝ × ℝ × ℝ × ℝ → ℝ}, vertProj (F e l τ) = x → Continuous φ →
      φ (e, s, t, r) = τ → ∀ᶠ q in 𝓝 (e, s, t, r), fingerLink h 1 (F q.1) l (φ q) = F q.1 l (φ q) :=
    fun {l τ φ} hp hφ hφ' => by
      have hc : Continuous fun q : ℝ × ℝ × ℝ × ℝ => A.fst x (F q.1 l (φ q)) :=
        A.along.continuous.comp ((vertProjL.continuous.comp
          ((hF l).continuous.comp (continuous_fst.prodMk hφ))).sub continuous_const)
      filter_upwards [hc.continuousAt.eventually_lt_const (u := 1) (by
        show A.fst x (F e l (φ (e, s, t, r))) < 1
        rw [hφ', h0 hp]
        exact one_pos)] with q hq
      exact hstay hq.le
  refine ⟨ht.not_sameParam₁₂, ht.not_sameParam₁₃, ht.not_sameParam₂₃, ?_, ?_, ?_, fun l q => ?_,
    fun l m q q' he hne => ?_, fun l q he => ?_, fun l m o q q' q'' h₁ h₂ n₁ n₂ n₃ => ?_⟩
  · simp only [hat hx, hat hj]
    exact ht.eq₁₂
  · simp only [hat hj, hat hk]
    exact ht.eq₂₃
  · have he : (fun q : ℝ × ℝ × ℝ × ℝ =>
        (vertProj (fingerLink h 1 (F q.1) i q.2.1) - vertProj (fingerLink h 1 (F q.1) j q.2.2.1),
          vertProj (fingerLink h 1 (F q.1) j q.2.2.1) -
            vertProj (fingerLink h 1 (F q.1) k q.2.2.2))) =ᶠ[𝓝 (e, s, t, r)] fun q =>
        (vertProj (F q.1 i q.2.1) - vertProj (F q.1 j q.2.2.1),
          vertProj (F q.1 j q.2.2.1) - vertProj (F q.1 k q.2.2.2)) := by
      filter_upwards [hloc hx (continuous_fst.comp continuous_snd) rfl,
        hloc hj (continuous_fst.comp (continuous_snd.comp continuous_snd)) rfl,
        hloc hk (continuous_snd.comp (continuous_snd.comp continuous_snd)) rfl] with q h₁ h₂ h₃
      simp only [Function.comp_apply] at h₁ h₂ h₃
      simp only [h₁, h₂, h₃]
    simp only [he.fderiv_eq]
    exact ht.injective_fderiv
  · rw [deriv_vertProj]
    exact hclean.velocity l q
  · rw [deriv_vertProj, deriv_vertProj]
    exact hclean.transversal l m q q' he hne
  · refine ht.sameParam_of_eq l q ((hback ?_).trans hx.symm)
    rw [he, hat hx, hx]
  · obtain ⟨h₃, h₄⟩ := htriple l m o q q' q'' ⟨h₁, h₂, n₁, n₃, n₂⟩
    have h₅ := ht.eq_of_triple l m o q q' q'' h₃.eq₁₂ h₃.eq₂₃ n₁ n₂ n₃
    show vertProj (fingerLink h 1 (F e) l q) = vertProj (fingerLink h 1 (F e) i s)
    rw [fingerLink_apply, finger_of_eq_zero h₄, hat hx]
    exact h₅

end FloerLinks.ClearThird

end
