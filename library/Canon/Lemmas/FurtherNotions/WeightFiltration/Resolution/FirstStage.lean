/-
The first stage of weak resolution.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Resolution.Stage
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Nullstellensatz

/-!
# The first stage of weak resolution

The cone over a projective variety is given by equations in an affine space, on which the
one-dimensional torus acts by multiplication.

## Main results

* `FurtherNotions.WeightFiltration.exists_stage`: the punctured cone over a projective variety is the
  image of a stage.
-/

open MvPolynomial

namespace FurtherNotions.WeightFiltration

variable {κ : Type}

/-- A polynomial minus its value at a point is in the ideal of the point. -/
theorem sub_C_aeval_mem_span (x : κ → ℂ) (p : MvPolynomial κ ℂ) :
    p - C (aeval x p) ∈ Ideal.span (Set.range fun i => X i - C (x i)) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, C_add, add_sub_add_comm]
    exact add_mem hp hq
  | mul_X p i hp =>
    have : p * X i - C (aeval x (p * X i)) =
        X i * (p - C (aeval x p)) + C (aeval x p) * (X i - C (x i)) := by
      rw [map_mul, aeval_X, C_mul]
      ring
    rw [this]
    exact add_mem (Ideal.mul_mem_left _ _ hp)
      (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))

/-- The coordinates minus their values are local coordinates at each point of an affine space. -/
theorem isChart_X_sub_C (φ : MvPolynomial κ ℂ →ₐ[ℂ] ℂ) : IsChart φ fun i => X i - C (φ (X i)) := by
  have hφ : ∀ p, φ p = aeval (fun i => φ (X i)) p := fun p =>
    DFunLike.congr_fun (algHom_ext (f := φ) (g := aeval fun i => φ (X i)) fun i => by simp) p
  have hC : ∀ a, φ (C a) = a := fun a => by rw [hφ, aeval_C]; rfl
  classical
  refine ⟨fun i => by rw [map_sub, hC, sub_self], ⟨1, fun i => pderiv i, by simp, fun i => ?_,
    fun i j hij => ?_⟩, fun p hp => ⟨1, by simp, ?_⟩⟩
  · simp
  · simp [pderiv_X, hij.symm]
  · have := sub_C_aeval_mem_span (fun i => φ (X i)) p
    rwa [← hφ, hp, C_0, sub_zero, ← one_mul p] at this

/-- The stage that consists of the affine space without the origin, with the equations of a set that
is stable under multiplication by numbers. -/
noncomputable def firstStage [Fintype κ] [Nonempty κ] (Z : Set (κ → ℂ))
    (hZ : ∀ x ∈ Z, ∀ c : ℂˣ, (c : ℂ) • x ∈ Z) : Stage κ (Fintype.card κ - 1) where
  ι := κ
  fintype := inferInstance
  rank := 1
  weight _ _ := 1
  block _ := Set.univ
  weight_pos _ _ _ := one_pos
  weight_eq_zero j _ _ j' h := absurd h (by simp [Subsingleton.elim j j'])
  base := id
  weight_base _ _ := rfl
  exists_block_eq := ⟨0, by simp⟩
  ring := MvPolynomial κ ℂ
  commRing := inferInstance
  algebra := inferInstance
  coord := X
  adjoin_coord := adjoin_range_X
  act t := aeval fun i => (t 0 : ℂ) • X i
  act_coord t i := by simp
  exists_isChart φ _ := ⟨_, (Nat.add_sub_cancel' Fintype.card_pos).ge, _,
    (isChart_X_sub_C φ).comp_equiv (Fintype.equivFin κ).symm⟩
  isBounded := by
    refine ⟨1, fun y hy => ?_⟩
    obtain ⟨i, -, hi⟩ := hy.1 0
    obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun i => ‖y i‖) ⟨i, Finset.mem_univ i⟩
    have hk0 : y k ≠ 0 := fun h =>
      hi (norm_le_zero_iff.1 (by simpa [h] using hk i (Finset.mem_univ i)))
    refine ⟨fun _ => (Units.mk0 (y k) hk0)⁻¹, fun i => ?_, fun j => ⟨k, trivial, ?_⟩⟩
    · simp only [torusAct, Finset.univ_unique, Finset.prod_const, zpow_one, Finset.card_singleton,
        pow_one, Units.val_inv_eq_inv_val, Units.val_mk0, norm_mul, norm_inv]
      rw [inv_mul_le_iff₀ (norm_pos_iff.2 hk0), mul_one]
      exact hk i (Finset.mem_univ i)
    · simp [torusAct, hk0]
  eqs := vanishingIdeal ℂ Z
  act_mem_eqs t g hg x hx := by
    have : (aeval x).comp (aeval fun i => (t 0 : ℂ) • (X i : MvPolynomial κ ℂ)) =
        aeval ((t 0 : ℂ) • x) := by
      ext i
      simp
    exact (DFunLike.congr_fun this g).trans (hg _ (hZ x hx (t 0)))

/-- The image of the first stage in terms of polynomials. -/
theorem mem_image_firstStage [Fintype κ] [Nonempty κ] {Z : Set (κ → ℂ)}
    {hZ : ∀ x ∈ Z, ∀ c : ℂˣ, (c : ℂ) • x ∈ Z} {x : κ → ℂ} : x ∈ (firstStage Z hZ).image ↔
      ∃ φ : MvPolynomial κ ℂ →ₐ[ℂ] ℂ, ((Fin 1 → ∃ i ∈ Set.univ, φ (X i) ≠ 0) ∧
        ∀ g ∈ vanishingIdeal ℂ Z, φ g = 0) ∧ (fun i => φ (X i)) = x :=
  Iff.rfl

/-- **The first stage.**  The cone over a projective variety without its vertex is the image of the
zeros of a stage. -/
theorem exists_stage [Fintype κ] [Nonempty κ] {Z : Set (κ → ℂ)} (hZ : IsZariskiClosed Z)
    (hZ' : ∀ x ∈ Z, ∀ c : ℂˣ, (c : ℂ) • x ∈ Z) :
    ∃ S : Stage κ (Fintype.card κ - 1), S.image = Z \ {0} := by
  refine ⟨firstStage Z hZ', Set.ext fun x => mem_image_firstStage.trans ⟨?_, ?_⟩⟩
  · rintro ⟨φ, ⟨hφ, hφ'⟩, rfl⟩
    obtain ⟨P, hP⟩ := hZ
    have hφX : φ = aeval fun i => φ (X i) := algHom_ext fun i => by simp
    refine ⟨(hP _).2 fun p hp => ?_, fun h => ?_⟩
    · exact (DFunLike.congr_fun hφX p).symm.trans (hφ' p fun y hy => (hP y).1 hy p hp)
    · obtain ⟨i, -, hi⟩ := hφ 0
      exact hi (congr_fun h i)
  · rintro ⟨hx, hx0⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx0
    exact ⟨aeval x, ⟨fun j => ⟨i, trivial, by simpa using hi⟩, fun g hg => hg x hx⟩,
      funext fun i => by simp⟩

end FurtherNotions.WeightFiltration
