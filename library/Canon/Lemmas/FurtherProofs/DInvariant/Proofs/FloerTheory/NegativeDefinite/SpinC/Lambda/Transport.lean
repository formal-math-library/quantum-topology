import Canon.Lemmas.FloerAnalysis.SpinClass.LiftTransport
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Tactic.Have

/-!
# The turns of a transported lift

Maps without zeros of a circle lift to spinors, also along homotopies.  Along a homotopy let a
vector field be nowhere parallel to the maps.  The turns of its normal coordinates at the two ends,
against the transported lift at the first and any lift at the second, differ by twice the turns of
the factor between the two lifts at the second end.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_lift_circle`: lifts over a circle.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_lift_family_circle`: lifts along a
  homotopy.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_winds_spinorFactor_of_turns`: the
  difference of the turns. -/

open Set Function Metric FloerAnalysis FloerAnalysis.SpinClass EulerVect PoleDegree

open scoped Topology Real ComplexConjugate

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

/-- A map without zeros of a circle lifts to spinors. -/
theorem exists_lift_circle {n : Circle → ℝ × ℂ} (hn : Continuous n) (h0 : ∀ z, n z ≠ 0) :
    ∃ s : Circle → ℂ × ℂ, Continuous s ∧ ∀ z, IsSpinor (n z) (s z) ∧ s z ≠ 0 := by
  obtain ⟨σ, -, hσ⟩ := exists_hasPoleDegree_lift (f := fun _ : ℂ => n (Circle.exp 0))
    continuousOn_const fun _ _ => h0 _
  obtain ⟨hσp, hσ0⟩ := hσ 0 (mem_closedBall_self zero_le_one)
  have hf : Continuous fun q : ℝ × ℝ => n (Circle.exp ((1 - q.1) * q.2)) :=
    hn.comp (Circle.exp.continuous.comp (by fun_prop))
  obtain ⟨s, hs, hsp, -⟩ := exists_lift_rel (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π))
    hf.continuousOn (fun _ _ => h0 _) (continuousOn_const (c := σ 0)) fun x _ => by
      simp only [sub_self, zero_mul]
      exact ⟨hσp, hσ0⟩
  have hsn : ∀ x ∈ Icc (0 : ℝ) (2 * π), IsSpinor (n (Circle.exp x)) (s x) ∧ s x ≠ 0 := fun x hx =>
    by simpa using hsp x hx
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) (2 * π) := left_mem_Icc.2 Real.two_pi_pos.le
  have h1m : 2 * π ∈ Icc (0 : ℝ) (2 * π) := right_mem_Icc.2 Real.two_pi_pos.le
  have hend : IsSpinor (n (Circle.exp 0)) (s (2 * π)) := by
    simpa [Circle.exp_two_pi, Circle.exp_zero] using (hsn _ h1m).1
  set μ := spinorFactor (s (2 * π)) (s 0)
  have hμ : μ ≠ 0 := spinorFactor_ne_zero (h0 _) hend (hsn _ h1m).2 (hsn _ h0m).1 (hsn _ h0m).2
  set m : ℝ → ℂ := fun x => Complex.exp ((x / (2 * π) : ℝ) * Complex.log μ)
  set s' : ℝ → ℂ × ℂ := fun x => (m x * (s x).1, m x * (s x).2)
  have hs' : ContinuousOn s' (Icc 0 (2 * π)) := by
    have hm : ContinuousOn m (Icc 0 (2 * π)) := Continuous.continuousOn (by fun_prop)
    exact (hm.mul hs.fst).prodMk (hm.mul hs.snd)
  have heq : s' 0 = s' (0 + 2 * π) := by
    have h1 := eq_spinorFactor (h0 _) hend (hsn _ h1m).2 (hsn _ h0m).1
    show (m 0 * (s 0).1, m 0 * (s 0).2) = _
    rw [zero_add]
    simp only [s', m, zero_div, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul,
      div_self Real.two_pi_pos.ne', Complex.ofReal_one, Complex.exp_log hμ]
    exact h1
  have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  refine ⟨AddCircle.liftIco (2 * π) 0 s' ∘ AddCircle.homeomorphCircle'.symm,
    (AddCircle.liftIco_continuous heq (by simpa using hs')).comp
      AddCircle.homeomorphCircle'.symm.continuous, fun z => ?_⟩
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
  obtain ⟨x, hx, he⟩ := Circle.periodic_exp.exists_mem_Ico₀ Real.two_pi_pos θ
  have e : AddCircle.homeomorphCircle'.symm (Circle.exp θ) = (x : AddCircle (2 * π)) := by
    rw [Homeomorph.symm_apply_eq, AddCircle.homeomorphCircle'_apply_mk, he]
  show IsSpinor _ (AddCircle.liftIco (2 * π) 0 s' _) ∧ AddCircle.liftIco (2 * π) 0 s' _ ≠ 0
  rw [e, AddCircle.liftIco_coe_apply (by simpa using hx), he]
  obtain ⟨hx1, hx2⟩ := hsn x (Ico_subset_Icc_self hx)
  have hmx : m x ≠ 0 := Complex.exp_ne_zero _
  refine ⟨hx1.mul (m x), fun h => hx2 (Prod.ext ?_ ?_)⟩
  · exact (mul_eq_zero.1 (congrArg Prod.fst h)).resolve_left hmx
  · exact (mul_eq_zero.1 (congrArg Prod.snd h)).resolve_left hmx

/-- Maps without zeros of a circle lift along a homotopy, with any given lift at one time. -/
theorem exists_lift_family_circle {n : ℝ → Circle → ℝ × ℂ}
    (hn : ContinuousOn (uncurry n) (Icc 0 1 ×ˢ univ)) (h0 : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ z, n τ z ≠ 0)
    {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1) {t : Circle → ℂ × ℂ} (ht : Continuous t)
    (htn : ∀ z, IsSpinor (n τ₀ z) (t z) ∧ t z ≠ 0) :
    ∃ S : ℝ × Circle → ℂ × ℂ, ContinuousOn S (Icc 0 1 ×ˢ univ) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, ∀ z, IsSpinor (n τ z) (S (τ, z)) ∧ S (τ, z) ≠ 0) ∧
      ∀ z, S (τ₀, z) = t z := by
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc (0 : ℝ) 1, (1 - u) * τ + u * τ₀ ∈ Icc (0 : ℝ) 1 :=
    fun u hu τ hτ => ⟨by nlinarith [hu.1, hu.2, hτ.1, hτ₀.1],
      by nlinarith [hu.1, hu.2, hτ.2, hτ₀.2]⟩
  obtain ⟨S, hS, hSp, hrel⟩ := exists_lift_rel
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_univ (X := Circle)))
    (f := fun p : ℝ × (ℝ × Circle) => n ((1 - p.1) * p.2.1 + p.1 * τ₀) p.2.2)
    (hn.comp (f := fun p : ℝ × (ℝ × Circle) => ((1 - p.1) * p.2.1 + p.1 * τ₀, p.2.2))
      (Continuous.continuousOn (by fun_prop)) fun p hp => ⟨hmem _ hp.1 _ hp.2.1, mem_univ _⟩)
    (fun p hp => h0 _ (hmem _ hp.1 _ hp.2.1) _) (ht.comp continuous_snd).continuousOn
    (fun q _ => by simpa using htn q.2)
  refine ⟨S, hS, fun τ hτ z => by simpa using hSp (τ, z) ⟨hτ, mem_univ _⟩, fun z => ?_⟩
  exact hrel (τ₀, z) ⟨hτ₀, mem_univ _⟩ fun u _ => congrArg (fun c => n c z) (by ring)

/-- **The turns at the two ends.** -/
theorem exists_winds_spinorFactor_of_turns {Ψ : ℝ → ℝ → ℝ × ℂ}
    (hΨ0 : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ θ, Ψ τ θ ≠ 0) {S : ℝ → ℝ → ℂ × ℂ}
    (hS : ContinuousOn (uncurry S) (Icc 0 1 ×ˢ univ))
    (hSp : ∀ τ ∈ Icc (0 : ℝ) 1, Periodic (S τ) (2 * π))
    (hSn : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ θ, IsSpinor (Ψ τ θ) (S τ θ) ∧ S τ θ ≠ 0)
    {y : ℝ → ℝ → ℝ × ℂ} (hy : ContinuousOn (uncurry y) (Icc 0 1 ×ˢ univ))
    (hyp : ∀ τ ∈ Icc (0 : ℝ) 1, Periodic (y τ) (2 * π))
    (hy0 : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ θ, ∀ r : ℝ, y τ θ ≠ r • Ψ τ θ)
    {s : ℝ → ℂ × ℂ} (hs : Continuous s) (hsp : Periodic s (2 * π))
    (hsn : ∀ θ, IsSpinor (Ψ 1 θ) (s θ) ∧ s θ ≠ 0) {m₀ m₁ : ℤ}
    (hm₀ : Winds (fun θ => normal (S 0 θ) (y 0 θ)) m₀)
    (hm₁ : Winds (fun θ => normal (s θ) (y 1 θ)) m₁) :
    ∃ k : ℤ, m₀ = 2 * k + m₁ ∧ Winds (fun θ => spinorFactor (s θ) (S 1 θ)) k := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hW : Winds (fun θ => normal (S 1 θ) (y 1 θ)) m₀ :=
    winds_of_homotopy (G := fun τ θ => normal (S τ θ) (y τ θ))
      (continuous_normal.comp_continuousOn (f := fun p : ℝ × ℝ => (S p.1 p.2, y p.1 p.2))
        (hS.prodMk hy))
      (fun τ hτ θ => normal_ne_zero (hΨ0 τ hτ θ) (hSn τ hτ θ).1 (hSn τ hτ θ).2 (hy0 τ hτ θ))
      (fun τ hτ θ => by simp only [hSp τ hτ θ, hyp τ hτ θ]) hm₀
  have hS1 : Continuous (S 1) := hS.comp_continuous (f := fun θ : ℝ => ((1 : ℝ), θ))
    (continuous_const.prodMk continuous_id) fun θ => ⟨h1, mem_univ _⟩
  set φ : ℝ → ℂ := fun θ => spinorFactor (s θ) (S 1 θ) with hφ
  have hφc : Continuous φ := continuousOn_univ.1
    (continuousOn_spinorFactor hs.continuousOn hS1.continuousOn fun θ _ => (hsn θ).2)
  have hφ0 : ∀ θ, φ θ ≠ 0 := fun θ => spinorFactor_ne_zero (hΨ0 1 h1 θ) (hsn θ).1 (hsn θ).2
    (hSn 1 h1 θ).1 (hSn 1 h1 θ).2
  obtain ⟨k, hk⟩ := exists_winds hφc hφ0 fun θ => by simp only [hφ, hsp θ, hSp 1 h1 θ]
  refine ⟨k, hW.unique ?_, hk⟩
  have h := (hk.mul hk).mul hm₁
  rw [show k + k + m₁ = 2 * k + m₁ by ring] at h
  refine (funext fun θ => ?_ : (fun θ => normal (S 1 θ) (y 1 θ)) = _) ▸ h
  rw [eq_spinorFactor (hΨ0 1 h1 θ) (hsn θ).1 (hsn θ).2 (hSn 1 h1 θ).1, normal_mul]
  simp only [hφ]
  ring

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
