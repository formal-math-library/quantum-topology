/-
Points of the line with given integral positions, and homeomorphisms of the plane between them.
-/
import Canon.Lemmas.Jordan.CutHomeomorph
import Canon.Lemmas.Skein.Spider.Drawing.Slabs

/-!
# Positions of strands

An increasing sequence of integers gives an order isomorphism of the line that carries its members
to their numbers. Two order isomorphisms of the line are joined by a homeomorphism of the plane that
is the first one below a strip and the second one above it.

* `FoamCat.Sl2.exists_orderIso`: the order isomorphism of a sequence.
* `FoamCat.Sl2.exists_blend`: the homeomorphism of the plane.
-/

open Set Jordan Skein.WebDrawing

noncomputable section

namespace FoamCat.Sl2

/-- The function that is linear between the integers, where it has the values `X`. -/
def interpolation (X : ℤ → ℤ) (x : ℝ) : ℝ := X ⌊x⌋ + Int.fract x * (X (⌊x⌋ + 1) - X ⌊x⌋)

variable {X : ℤ → ℤ}

/-- It lies between the values at the neighbouring integers. -/
theorem interpolation_mem (hX : StrictMono X) (x : ℝ) :
    interpolation X x ∈ Ico (X ⌊x⌋ : ℝ) (X (⌊x⌋ + 1)) := by
  have h : (X ⌊x⌋ : ℝ) < X (⌊x⌋ + 1) := by exact_mod_cast hX (lt_add_one _)
  have h₀ := Int.fract_nonneg x
  have h₁ := Int.fract_lt_one x
  constructor <;> unfold interpolation <;> nlinarith

/-- It is increasing. -/
theorem strictMono_interpolation (hX : StrictMono X) : StrictMono (interpolation X) := by
  intro x y hxy
  rcases (Int.floor_mono hxy.le).eq_or_lt with h | h
  · have h' : (X ⌊x⌋ : ℝ) < X (⌊x⌋ + 1) := by exact_mod_cast hX (lt_add_one _)
    have e : Int.fract x < Int.fract y := by
      rw [Int.fract, Int.fract, ← h]
      linarith
    unfold interpolation
    rw [← h]
    nlinarith
  · calc interpolation X x < X (⌊x⌋ + 1) := (interpolation_mem hX x).2
      _ ≤ X ⌊y⌋ := by exact_mod_cast hX.monotone h
      _ ≤ interpolation X y := (interpolation_mem hX y).1

/-- An increasing sequence of integers is at least as fast as the numbers. -/
theorem add_le_of_strictMono (hX : StrictMono X) (k : ℤ) (n : ℕ) : X k + n ≤ X (k + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := hX (lt_add_one (k + n : ℤ))
    rw [Nat.cast_succ, ← add_assoc k]
    omega

/-- It takes all values. -/
theorem surjective_interpolation (hX : StrictMono X) : Function.Surjective (interpolation X) := by
  intro y
  obtain ⟨k, hk, hk'⟩ : ∃ k, (X k : ℝ) ≤ y ∧ y < X (k + 1) := by
    obtain ⟨k, hk, hk'⟩ := Int.exists_greatest_of_bdd (P := fun k => X k ≤ ⌊y⌋)
      ⟨(⌊y⌋ - X 0).toNat, fun k hk => by
        by_contra! h
        have h₁ := add_le_of_strictMono hX 0 k.toNat
        rw [zero_add, Int.toNat_of_nonneg (by omega)] at h₁
        omega⟩
      ⟨-(X 0 - ⌊y⌋).toNat, by
        have h₁ := add_le_of_strictMono hX (-(X 0 - ⌊y⌋).toNat) (X 0 - ⌊y⌋).toNat
        rw [neg_add_cancel] at h₁
        omega⟩
    refine ⟨k, Int.le_floor.1 hk, ?_⟩
    by_contra! h
    have := hk' _ (Int.le_floor.2 h)
    omega
  have h : 0 < (X (k + 1) - X k : ℝ) := by linarith
  have h₀ : 0 ≤ (y - X k) / (X (k + 1) - X k) := div_nonneg (by linarith) h.le
  have h₁ : (y - X k) / (X (k + 1) - X k) < 1 := (div_lt_one h).2 (by linarith)
  have hf : ⌊(k : ℝ) + (y - X k) / (X (k + 1) - X k)⌋ = k := by
    rw [Int.floor_eq_iff]
    constructor <;> linarith
  refine ⟨k + (y - X k) / (X (k + 1) - X k), ?_⟩
  rw [interpolation, Int.fract, hf, add_sub_cancel_left, div_mul_cancel₀ _ h.ne']
  ring

/-- An increasing sequence of integers is carried to the numbers of its members. -/
theorem exists_orderIso (hX : StrictMono X) : ∃ θ : ℝ ≃o ℝ, ∀ k : ℤ, θ (X k) = k := by
  refine ⟨(StrictMono.orderIsoOfSurjective _ (strictMono_interpolation hX)
    (surjective_interpolation hX)).symm, fun k => ?_⟩
  rw [OrderIso.symm_apply_eq]
  simp [interpolation]

/-- Two order isomorphisms of the line are joined by a homeomorphism of the plane that keeps the
heights: it is the first one below the height `-2` and the second one above the height `0`. -/
theorem exists_blend (θ θ' : ℝ ≃o ℝ) : ∃ Λ : ℂ ≃ₜ ℂ, ∀ z, Λ z =
    ⟨(1 - ramp (-2) z.im) * θ z.re + ramp (-2) z.im * θ' z.re, z.im⟩ := by
  have hr := continuous_ramp (-2)
  have hθ := θ.continuous
  have hθ' := θ'.continuous
  refine exists_homeomorph_of_bijective ?_ ⟨fun z w h => ?_, fun z => ?_⟩
  · exact Complex.equivRealProdCLM.symm.continuous.comp
      (.prodMk (by fun_prop) Complex.continuous_im)
  · obtain ⟨h₁, h₂⟩ := Complex.ext_iff.1 h
    simp only at h₁ h₂
    rw [h₂] at h₁
    obtain ⟨h₃, h₄⟩ := ramp_mem (-2) w.im
    have key : ∀ {x y : ℝ}, x < y → (1 - ramp (-2) w.im) * θ x + ramp (-2) w.im * θ' x <
        (1 - ramp (-2) w.im) * θ y + ramp (-2) w.im * θ' y := fun {x y} hxy => by
      have e₁ := θ.lt_iff_lt.2 hxy
      have e₂ := θ'.lt_iff_lt.2 hxy
      rcases h₃.eq_or_lt with h | h
      · rw [← h]
        linarith
      · nlinarith
    refine Complex.ext ?_ h₂
    rcases lt_trichotomy z.re w.re with h | h | h
    exacts [absurd h₁ (key h).ne, h, absurd h₁ (key h).ne']
  · obtain ⟨h₃, h₄⟩ := ramp_mem (-2) z.im
    have hc : Continuous fun x => (1 - ramp (-2) z.im) * θ x + ramp (-2) z.im * θ' x := by fun_prop
    obtain ⟨x, hx⟩ : z.re ∈ range fun x => (1 - ramp (-2) z.im) * θ x + ramp (-2) z.im * θ' x :=
      mem_range_of_exists_le_of_exists_ge hc
      ⟨min (θ.symm z.re) (θ'.symm z.re), by
        have e₁ : θ (min (θ.symm z.re) (θ'.symm z.re)) ≤ z.re :=
          (θ.monotone (min_le_left _ _)).trans (θ.apply_symm_apply _).le
        have e₂ : θ' (min (θ.symm z.re) (θ'.symm z.re)) ≤ z.re :=
          (θ'.monotone (min_le_right _ _)).trans (θ'.apply_symm_apply _).le
        nlinarith⟩
      ⟨max (θ.symm z.re) (θ'.symm z.re), by
        have e₁ : z.re ≤ θ (max (θ.symm z.re) (θ'.symm z.re)) :=
          (θ.apply_symm_apply _).ge.trans (θ.monotone (le_max_left _ _))
        have e₂ : z.re ≤ θ' (max (θ.symm z.re) (θ'.symm z.re)) :=
          (θ'.apply_symm_apply _).ge.trans (θ'.monotone (le_max_right _ _))
        nlinarith⟩
    exact ⟨⟨x, z.im⟩, Complex.ext hx rfl⟩

end FoamCat.Sl2
