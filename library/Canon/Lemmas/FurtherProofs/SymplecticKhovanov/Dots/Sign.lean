/-
The sign of a holomorphic disc with a condition on its centre.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.DiskSign
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.SignRatio
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.Condition

/-!
# The sign of a disc with a condition

The two equations of a condition do not depend on the frame, so a disc with the condition has at
most one sign.  Systems of orientations that differ by a sign over a class give signs that differ
by it.

## Main results

* `SeidelSmith.PointCondition.HasDotSign.unique`, `SeidelSmith.PointCondition.HasDotSign.dotSign_eq`
* `SeidelSmith.PointCondition.dotSign_eq_mul_of_hasSignRatio`
* `SeidelSmith.PointCondition.dotSign_eq_of_sign_eq`
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (HasSignRatio)

noncomputable section

namespace SeidelSmith.PointCondition

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {h : PointCondition d X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {u : C(Metric.closedBall (0 : ℂ) 1, X)} {ε ε' : ℤ}

/-- The centre lies in the strip. -/
theorem centre_mem_strip : centre ∈ HeegaardFloer.strip :=
  ⟨⟨by norm_num [centre], by norm_num [centre]⟩, mem_univ _⟩

/-- The two equations of the condition do not depend on the frame. -/
theorem border_transport {x y : X} {φ : WhitneyClass Tα Tβ x y} {r r' : StripRep d X} {q : ℝ × ℝ}
    (hr : r.IsOver φ) (hq : q ∈ HeegaardFloer.strip) (hm : r'.map q = r.map q) :
    (h.border r q).transport (r.reframe r' 0) (r'.reframe r (-0)) = h.border r' q := by
  have hf : ∀ ξ : ℝ × ℝ → Fin d → ℂ, r.frame q (r'.reframe r (-0) ξ q) = r'.frame q (ξ q) :=
    fun ξ => by
      have := DFunLike.congr_fun (hr.2.1 q hq).1 (r'.frame q (ξ q))
      simpa [StripRep.reframe] using this
  have hψ : (fun j : Fin 0 => r.reframe r' 0 (Fin.elim0 j)) = Fin.elim0 := funext fun j => j.elim0
  simp only [border, SingularInstanton.Border.transport, hf, hm, hψ]
  rfl

variable {𝒥 𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {x y : ↥(Tα ∩ Tβ)}
  {φ : WhitneyClass Tα Tβ (x : X) y} {o : CoherentOrientation 𝒥 Tα Tβ}

/-- A disc with the condition has at most one sign. -/
theorem HasDotSign.unique (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (h₁ : h.HasDotSign o J φ u ε) (h₂ : h.HasDotSign o J φ u ε') : ε = ε' := by
  obtain ⟨hm, r, hr, hmap, hlin, hb, rfl⟩ := h₁
  obtain ⟨-, r', hr', hmap', hlin', hb', rfl⟩ := h₂
  have hmm : ∀ p ∈ HeegaardFloer.strip, r'.map p = r.map (p.1, p.2 - 0) := fun p hp => by
    rw [hmap' p hp, sub_zero, hmap p hp]
  have hc : centre ∈ HeegaardFloer.strip := centre_mem_strip
  have key := o.sign_reframe φ J r (r', 0) (h.border r centre) hm hr.1 hr'.1 hmm
    (fun ξ hξ => Orientation.operator_reframe hr hr' hmm hJ hlin hlin' hξ) hb
  rw [border_transport hr.1 hc (by rw [hmap' _ hc, hmap _ hc])] at key
  exact key.symm

/-- A disc with the sign `ε` is counted as `ε`. -/
theorem HasDotSign.dotSign_eq (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (h₁ : h.HasDotSign o J φ u ε) : h.dotSign o J φ u = ε := by
  obtain ⟨hm, r, hr, -, -, hb, hε⟩ := id h₁
  rcases o.sign_eq_one_or φ J r _ hm hr.1 hb with e | e <;> rw [hε] at e <;> subst e
  · simp [dotSign, h₁]
  · have : ¬ h.HasDotSign o J φ u 1 := fun h₂ => by simpa using h₁.unique hJ h₂
    simp [dotSign, h₁, this]

/-- Systems with a ratio over a class give signs with that ratio. -/
theorem dotSign_eq_mul_of_hasSignRatio (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    {o' : CoherentOrientation 𝒥 Tα Tβ} {e : ℤˣ} (hr : HasSignRatio o o' φ e) :
    h.dotSign o' J φ u = e * h.dotSign o J φ u := by
  by_cases hex : ∃ n, h.HasDotSign o J φ u n
  · obtain ⟨n, hn⟩ := hex
    rw [hn.dotSign_eq hJ]
    obtain ⟨hm, r, h₁, h₂, h₃, hb, rfl⟩ := hn
    exact HasDotSign.dotSign_eq hJ ⟨hm, r, h₁, h₂, h₃, hb, hr J r hm h₁.1 _ hb⟩
  · have h₀ : ∀ n, ¬ h.HasDotSign o' J φ u n := by
      rintro n ⟨hm, r, h₁, h₂, h₃, hb, -⟩
      exact hex ⟨_, hm, r, h₁, h₂, h₃, hb, rfl⟩
    push Not at hex
    simp [dotSign, hex, h₀]

/-- Systems with equal signs over a class, for sets that both contain the path, give equal
signs. -/
theorem dotSign_eq_of_sign_eq {o' : CoherentOrientation 𝒥' Tα Tβ} (hJ : J ∈ 𝒥) (hJ' : J ∈ 𝒥')
    (hs : ∀ (r : StripRep d X) (b : StripBorder d), r.IsOver φ →
      b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d) →
        o'.sign φ J r b = o.sign φ J r b) :
    h.dotSign o' J φ u = h.dotSign o J φ u := by
  have hiff : ∀ n, h.HasDotSign o' J φ u n ↔ h.HasDotSign o J φ u n := fun n => by
    constructor <;> rintro ⟨-, r, h₁, h₂, h₃, hb, hn⟩
    · exact ⟨hJ, r, h₁, h₂, h₃, hb, (hs r _ h₁.1 hb).symm.trans hn⟩
    · exact ⟨hJ', r, h₁, h₂, h₃, hb, (hs r _ h₁.1 hb).trans hn⟩
  classical
  exact if_congr (hiff 1) rfl (if_congr (hiff (-1)) rfl rfl)

end SeidelSmith.PointCondition
