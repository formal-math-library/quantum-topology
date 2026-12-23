/-
Every small sphere can be spliced in at a node.
-/
import Canon.Lemmas.HeegaardFloer.SphereSplicing.SplicedMap
import Canon.Lemmas.HeegaardFloer.SphereSplicing.SplicedPotential

/-!
# Splices exist

For every smooth sphere that is constant off a disc and passes there through a node of `r`, and at
every small scale, there is a representative with the sphere spliced in, and each of these is a
splice with a suitable potential.

## Main results

* `HeegaardFloer.SphereSplicing.exists_isSplice`: splices of every sphere.
-/

open Set Filter Topology HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open StripRep (distFrom)
open scoped Manifold ContDiff

noncomputable section

namespace HeegaardFloer.SphereSplicing

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {Tα Tβ : Set X}
  {x y : X} {φ : WhitneyClass Tα Tβ x y} {r : StripRep d X} {c : ℝ × ℝ} {ρ R : ℝ}

/-- **Every sphere can be spliced in.**  For a smooth sphere that is constant off a disc there are a
number `n`, the modulus of its first Chern number, and a sign such that, for any `n` roots, at every
small enough scale there is a representative whose map is that of `r` with the sphere spliced in,
and every such representative is a splice with a suitable potential. -/
theorem exists_isSplice [NeZero d] {S : C(OnePoint ℂ, X)} {R₁ : ℝ}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hr : r.IsOver φ) (hc : IsNode J r c ρ)
    (hS : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ fun z : ℂ => S z)
    (hx₀ : ∀ z : ℂ, R₁ ≤ ‖z‖ → S z = r.map c) (h0 : 0 < R) (hR : R₁ < R) :
    ∃ (n : ℕ) (s : ℤˣ), ∀ a : Fin n → ℂ, (∀ k, ‖a k‖ < R) → ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
      (∃ (φ' : WhitneyClass Tα Tβ x y) (r' : StripRep d X),
        r'.IsOver φ' ∧ r'.map = splicedMap r (fun z => S z) c ρ ε) ∧
      ∀ (φ' : WhitneyClass Tα Tβ x y) (r' : StripRep d X), r'.IsOver φ' →
        r'.map = splicedMap r (fun z => S z) c ρ ε →
        ∃ B N, (withPotential r' B).IsOver φ' ∧ IsSplice J r (withPotential r' B) S
          (fun z => (∏ k, (z - a k)) ^ (s : ℤ)) c ρ R ε N := by
  have hc0 : distFrom c c ≤ ρ := by simpa [distFrom] using hc.pos.le
  obtain ⟨hF, hFJ⟩ := flatPath_mul_frame hr hc hc0
  obtain ⟨Θ, hΘ⟩ := exists_planeFrame hS hx₀ R
  obtain ⟨k, M, hM, hMu, ρ', hρ', hMk⟩ := exists_sphereFrame hJ hS hx₀ hΘ h0 hR
    (Ioo_subset_Icc_self (hc.interior c hc0).1) hF hFJ
  obtain ⟨n, s, rfl⟩ : ∃ (n : ℕ) (s : ℤˣ), k = n * s := by
    obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
    exacts [⟨n, 1, by simp⟩, ⟨n, -1, by simp⟩]
  refine ⟨n, s, fun a ha => ?_⟩
  obtain ⟨g, hg, hg0, ρ'', hρ'', hgρ⟩ := exists_rootsFactor ha
  have hpow : ∀ {f : ℂ → ℂ} {z : ℂ}, f z ≠ 0 → ContDiffAt ℝ ∞ f z →
      ContDiffAt ℝ ∞ (fun z => f z ^ (s : ℤ)) z := fun {f z} h hf => by
    rcases Int.units_eq_one_or s with rfl | rfl
    · simpa using hf
    · exact (hf.inv h).congr_of_eventuallyEq (Eventually.of_forall fun z => by simp)
  obtain ⟨ρ₁, hρ₁, h₁, h₂, h₃⟩ : ∃ ρ₁ < R, ρ' ≤ ρ₁ ∧ ρ'' ≤ ρ₁ ∧ ∀ k, ‖a k‖ ≤ ρ₁ := by
    obtain ⟨ρ₀, hρ₀, hle⟩ : ∃ ρ₀ < R, ∀ k, ‖a k‖ ≤ ρ₀ := by
      rcases isEmpty_or_nonempty (Fin n) with h | h
      · exact ⟨R - 1, by linarith, fun k => (h.false k).elim⟩
      · obtain ⟨k, hk⟩ := Finite.exists_max fun k => ‖a k‖
        exact ⟨‖a k‖, ha k, hk⟩
    exact ⟨max ρ' (max ρ'' ρ₀), max_lt hρ' (max_lt hρ'' hρ₀), le_max_left _ _,
      (le_max_left _ _).trans (le_max_right _ _),
      fun k => (hle k).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  set Q : ℂ → ℂ := fun z => ∏ k, (z - a k) with hQ
  have hQ0 : ∀ z, ρ₁ < ‖z‖ → Q z ≠ 0 := fun z hz => Finset.prod_ne_zero_iff.2 fun k _ h => by
    rw [sub_eq_zero.1 h] at hz
    exact (h₃ k).not_gt hz
  have hQs : Differentiable ℂ Q := by fun_prop
  have hP : ∀ z, ρ₁ < ‖z‖ → Q z ^ (s : ℤ) ≠ 0 ∧ DifferentiableAt ℂ (fun z => Q z ^ (s : ℤ)) z :=
    fun z hz => ⟨zpow_ne_zero _ (hQ0 z hz), (hQs z).zpow (Or.inl (hQ0 z hz))⟩
  obtain ⟨ε₀, hε₀, σ, ⟨hσ, hσR⟩, H⟩ := exists_spliceFrame (ρ₁ := ρ₁)
    (M := fun z => M z * firstScale d (g z ^ (s : ℤ))) (P := fun z => Q z ^ (s : ℤ))
    hJ hr hc hS hx₀ h0 hR hΘ (hM.clm_mul fun z _ =>
      ((contDiff_firstScale contDiff_id).contDiffAt.comp z
        (hpow (hg0 z) hg.contDiffAt)).contDiffWithinAt)
    (fun z hz => ⟨(hMu z hz).1.mul (isUnit_firstScale (zpow_ne_zero _ (hg0 z))), by
      rw [← mul_assoc, (hMu z hz).2, mul_assoc, mul_assoc, (commute_firstScale_mulI _).eq]⟩)
    hρ₁ (fun z hz => ⟨(hP z hz).1, hpow (hQ0 z hz) (hQs.contDiff.restrict_scalars ℝ).contDiffAt⟩)
    fun z hz hzR => by
      rw [mul_assoc, mul_assoc, firstScale_mul, ← mul_zpow, hgρ z (h₂.trans_lt hz), ← zpow_natCast,
        ← zpow_mul, ← mul_assoc]
      exact hMk z (h₁.trans_lt hz) hzR
  obtain ⟨hσR₁, hσρ₁⟩ := max_lt_iff.1 hσ
  refine ⟨ε₀, hε₀, fun ε hε => ?_⟩
  obtain ⟨hRε, N, hN, hNP⟩ := H ε hε
  refine ⟨exists_isOver_splicedMap hr hc hS hx₀ hε.1 hσR₁
    ((mul_lt_mul_of_pos_right hσR hε.1).trans hRε) (fun k => (h₃ k).trans_lt hσρ₁)
    (fun q hq => ⟨(hN q hq).1, (hN q hq).2.2⟩) hNP, fun φ' r' hr' hmap => ?_⟩
  obtain ⟨B, hB, hs⟩ := exists_isSplice_of_map hJ hr hr' hc hx₀ hε.1 hσR₁.le hσR hRε
    (fun z hz => hP z (hσρ₁.trans hz)) hN hNP (fun q hq => by rw [hmap]; exact if_pos hq)
    fun q _ hq => by rw [hmap]; exact if_neg hq.not_gt
  exact ⟨B, _, hB, hs⟩

end HeegaardFloer.SphereSplicing
