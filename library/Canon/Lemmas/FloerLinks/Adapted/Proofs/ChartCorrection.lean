/-
A chart corrected on a rim to agree there with another chart.
-/
import Canon.Lemmas.FloerLinks.Adapted.Proofs.Fitted
import Canon.Lemmas.FloerLinks.MorseFlat.DiscFixed

/-!
# Corrected charts

Two charts that take a round disc onto one disc and agree at some points of the rim differ there by
an increasing angle that fixes these points.  Extended along lenses it corrects the first chart to
the second on the whole rim, moving nothing of a given set that comes near the rim at these points
only, and nothing far away.

## Main results

* `FloerLinks.Adapted.exists_chartCorrection`: the correction.
-/

open Set Filter Topology FoamCat
open Canon (circlePlanePoint)
open FloerLinks.MorseFlat

noncomputable section

namespace FloerLinks.Adapted

variable {o c : ℝ × ℝ} {ρ r : ℝ}

/-- An increasing angle that goes round with the turns commutes with every number of turns. -/
theorem apply_add_int_turns {f : ℝ → ℝ} (hf : ∀ x, f (x + 2 * Real.pi) = f x + 2 * Real.pi)
    (x : ℝ) (k : ℤ) : f (x + k * (2 * Real.pi)) = f x + k * (2 * Real.pi) := by
  have hp : Function.Periodic (fun y => f y - y) (2 * Real.pi) := fun y => by
    simp only [hf]
    ring
  have h : f (x + k * (2 * Real.pi)) - (x + k * (2 * Real.pi)) = f x - x := hp.int_mul k x
  linarith

/-- An increasing angle that moves given angles by whole turns moves them all by as many. -/
theorem exists_forall_eq_add_turns {ι : Type*} {f : ℝ → ℝ} (hm : StrictMono f)
    (hf : ∀ x, f (x + 2 * Real.pi) = f x + 2 * Real.pi) (θ : ι → ℝ)
    (h : ∀ l, ∃ k : ℤ, f (θ l) = θ l + k * (2 * Real.pi)) :
    ∃ k : ℤ, ∀ l, f (θ l) = θ l + k * (2 * Real.pi) := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨l₀⟩⟩
  · exact ⟨0, fun l => (hι.false l).elim⟩
  choose k hk using h
  refine ⟨k l₀, fun l => ?_⟩
  have hπ := Real.two_pi_pos
  obtain ⟨m, hm₁, hm₂⟩ : ∃ m : ℤ, θ l₀ ≤ θ l + m * (2 * Real.pi) ∧
      θ l + m * (2 * Real.pi) < θ l₀ + 2 * Real.pi := by
    refine ⟨-⌊(θ l - θ l₀) / (2 * Real.pi)⌋, ?_, ?_⟩ <;> push_cast
    · linarith [(le_div_iff₀ hπ).1 (Int.floor_le ((θ l - θ l₀) / (2 * Real.pi)))]
    · linarith [(div_lt_iff₀ hπ).1 (Int.lt_floor_add_one ((θ l - θ l₀) / (2 * Real.pi)))]
  have h₁ := hm.monotone hm₁
  have h₂ := hm hm₂
  rw [apply_add_int_turns hf, hk l, hk l₀] at h₁
  rw [apply_add_int_turns hf, hf, hk l, hk l₀] at h₂
  obtain hlt | heq | hgt := lt_trichotomy (k l) (k l₀)
  · have : (k l : ℝ) + 1 ≤ k l₀ := by exact_mod_cast hlt
    nlinarith
  · rw [hk l, heq]
  · have : (k l₀ : ℝ) + 1 ≤ k l := by exact_mod_cast hgt
    nlinarith

/-- **Corrected charts.**  A chart that agrees with a second one at given angles of the rim is
corrected to agree on the whole rim by a homeomorphism that ends an isotopy, keeps the disc and
fixes a set that comes near the rim only at these angles, at most quadratically. -/
theorem exists_chartCorrection {ι : Type*} [Finite ι] {h H : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hh : ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = h x)
    (hH : ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = H x) (hρ : 0 < ρ) (hr : 0 < r)
    (himg : h '' roundDisc o ρ = roundDisc c r) (himg' : H '' roundDisc o ρ = roundDisc c r)
    (θ : ι → ℝ) (hθ : ∀ l, h (circlePlanePoint o ρ (θ l)) = H (circlePlanePoint o ρ (θ l)))
    {S : Set (ℝ × ℝ)} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hS : ∀ z ∈ S, ε₀ ≤ |ρ - √((z.1 - o.1) ^ 2 + (z.2 - o.2) ^ 2)| ∨
      ∃ l, ε₀ * ‖z - circlePlanePoint o ρ (θ l)‖ ^ 2 ≤
        |ρ - √((z.1 - o.1) ^ 2 + (z.2 - o.2) ^ 2)|) :
    ∃ K : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), (∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = K x) ∧
      EqOn (K.trans h) H (frontier (roundDisc o ρ)) ∧ (∀ z ∈ S, K z = z) ∧
      K '' roundDisc o ρ = roundDisc o ρ := by
  obtain ⟨a, hac, ham, hat, ha⟩ := exists_rimLift hh hρ hr himg
  obtain ⟨b, hbc, hbm, hbt, hb⟩ := exists_rimLift hH hρ hr himg'
  obtain ⟨a', ha'm, ha't, haa'⟩ := exists_angleInverse hac ham hat
  have ha'c : Continuous a' := ha'm.monotone.continuous_of_surjective fun y =>
    ⟨a y, ham.injective (haa' _)⟩
  obtain ⟨k, hk⟩ := exists_forall_eq_add_turns (f := a' ∘ b) (ha'm.comp hbm)
    (fun x => by simp [hbt, ha't]) θ fun l => by
      obtain ⟨k, hk⟩ := exists_turns hr.ne' ((hb (θ l)).symm.trans ((hθ l).symm.trans (ha (θ l))))
      refine ⟨k, ?_⟩
      show a' (b (θ l)) = _
      rw [hk, apply_add_int_turns ha't, add_left_inj]
      exact ham.injective (haa' _)
  -- what is far away is fixed too
  set R₀ := |o.1| + |o.2| + 4 * ρ with hR₀
  set S' := S ∪ (roundDisc o (2 * ρ))ᶜ
  obtain ⟨K, hKrim, hKS, -, hKU⟩ := exists_rimCorrection hρ θ
    (η := fun x => a' (b x) - k * (2 * Real.pi)) ((ha'c.comp hbc).sub continuous_const)
    (fun x y h => sub_lt_sub_right (ha'm (hbm h)) _) (fun x => by rw [hbt, ha't]; ring)
    (fun l => by rw [show a' (b (θ l)) = _ from hk l]; ring) (S := S') (κ := 0) (by positivity)
    (lt_min hε₀ hρ) fun z hz => by
      rcases hz with hz | hz
      · exact (hS z hz).imp ((min_le_left _ _).trans ·) fun ⟨l, hl⟩ =>
          ⟨l, (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans hl⟩
      · refine .inl ((min_le_right _ _).trans ?_)
        have h2 : 2 * ρ < √((z.1 - o.1) ^ 2 + (z.2 - o.2) ^ 2) :=
          (Real.lt_sqrt (by positivity)).2 (not_le.1 hz)
        rw [abs_sub_comm]
        exact le_trans (by linarith) (le_abs_self _)
  refine ⟨K, exists_planeIsotopy_of_fixed K (r := R₀) fun p hp => hKS p (.inr fun hp' => hp ?_),
    fun z hz => ?_, fun z hz => hKS z (.inl hz), hKU⟩
  · have h₁ : |p.1 - o.1| ≤ 2 * ρ := abs_le_of_sq_le_sq
      (le_trans (le_add_of_nonneg_right (sq_nonneg _)) hp') (by positivity)
    have h₂ : |p.2 - o.2| ≤ 2 * ρ := abs_le_of_sq_le_sq
      (le_trans (le_add_of_nonneg_left (sq_nonneg _)) hp') (by positivity)
    have h₃ := abs_sub_abs_le_abs_sub p.1 o.1
    have h₄ := abs_sub_abs_le_abs_sub p.2 o.2
    show (p.1 - 0) ^ 2 + (p.2 - 0) ^ 2 ≤ R₀ ^ 2
    rw [sub_zero, sub_zero, ← sq_abs p.1, ← sq_abs p.2]
    nlinarith [abs_nonneg p.1, abs_nonneg p.2]
  · obtain ⟨x, rfl⟩ := exists_angle hρ ((mem_frontier_iff_discFun hρ.ne').1 hz)
    rw [Homeomorph.trans_apply, hKrim, ha, hb, sub_eq_add_neg, ← neg_mul, ← Int.cast_neg,
      apply_add_int_turns hat, haa']
    simp [circlePlanePoint, Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi,
      ← sub_eq_add_neg]

end FloerLinks.Adapted

end
