/-
Equal braiding eigenvalues on the two non-trivial summands of the square of a self-dual object.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.SelfDualSummands
import Canon.Lemmas.KazhdanWenzl.PartialTrace

/-!
# Equal eigenvalues on the two non-trivial summands

Let `X ⊗ X` be the sum of the unit object and two simple objects `A`, `B`, and let the braiding
act by one scalar `a` on both. Passing a strand across the idempotent of `A`, from above and from
below, shows that `a ^ 4 = 1`, that the braiding acts by `-a` on the unit object, that the loop
value is `-2 * a ^ 2`, and hence that the double braiding of `X` with itself is the scalar `a ^ 2`
(`TubaWenzl.HasThreeSummandSquare.scalars_of_equal`).
-/

namespace TubaWenzl

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat Module KazhdanWenzl.SelfDual

universe w v u

namespace HasThreeSummandSquare

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsTensor k C] [IsSemisimple C] [BraidedCategory C]
  {X A B : C}

/-- **Equal eigenvalues determine all scalars of the square up to a fourth root of unity.** -/
theorem scalars_of_equal (h : HasThreeSummandSquare X A B) {a l : k}
    (ha : rSymbol k X X A = a • LinearMap.id) (hb : rSymbol k X X B = a • LinearMap.id)
    (hl : rSymbol k X X (𝟙_ C) = l • LinearMap.id) [ExactPairing X X] :
    a ^ 4 = 1 ∧ η_ X X ≫ (β_ X X).hom = (-a) • η_ X X ∧
      η_ X X ≫ ε_ X X = (-(2 * a ^ 2)) • 𝟙 (𝟙_ C) ∧
      (β_ X X).hom ≫ (β_ X X).hom = a ^ 2 • 𝟙 (X ⊗ X) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have := IsLocallyFinite.hasKernels k C
  have := h.simple
  obtain ⟨d, P, Q, hE, -, ⟨r, s, hrs⟩, -⟩ := h.exists_eigenDecomposition k ha hb hl
  obtain ⟨hc, hci, hl', hd'⟩ := hE.crossing_forms_of_eq rfl
  have ha0 := hE.left_ne_zero
  have hl0 := hE.unit_ne_zero
  -- the partial trace of the idempotent of `A`
  obtain ⟨κ, hκ⟩ : ∃ κ : k, contraction P = κ • 𝟙 X :=
    by
    have := fun Z W : C => IsLocallyFinite.finite_hom (k := k) Z W
    exact ⟨_, (endomorphism_simple_eq_smul_id k (contraction P)).choose_spec.symm⟩
  have hκ0 : κ ≠ 0 := by
    intro h0
    have hr : r ≠ 0 := fun hr => hE.left_ne (by rw [← hrs, hr, zero_comp])
    have hs : s ≠ 0 := fun hs => hE.left_ne (by rw [← hrs, hs, comp_zero])
    have hi : ∀ i' : A ⟶ X ⊗ X, ∃ c : k, i' = c • s := fun i' => by
      obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' s hs).1 (h.finrank_hom_summands k).2.1 i'
      exact ⟨c, hc.symm⟩
    refine KazhdanWenzl.partialTrace_comp_ne_zero k X X (exists_bicone_simple k (A ⊗ X)) r s hr
      hi ?_
    rw [hrs]
    show (ρ_ X).inv ≫ X ◁ η_ X X ≫ (α_ X X X).inv ≫ P ▷ X ≫ (α_ X X X).hom ≫ X ◁ ε_ X X ≫
      (ρ_ X).hom = 0
    have e := hκ
    rw [h0, zero_smul, contraction, unbend] at e
    simpa using e
  have hrot : rot (cupcap X) P = κ • 𝟙 _ := by
    rw [rot_comp_coevaluation_evaluation, hκ, MonoidalLinear.smul_whiskerRight, id_whiskerRight]
  have hcoev : η_ X X ≫ (β_ X X).inv = l⁻¹ • η_ X X := by
    rw [← inv_smul_smul₀ hl0 (η_ X X ≫ (β_ X X).inv), ← Linear.smul_comp, ← hE.coev_braiding]
    simp
  have s1 := hE.crossing_slide hc hE.coev_braiding hrot (onFirst_braidings P)
  have s2 := hE.crossing_slide hci hcoev hrot (onFirst_braidings_inv P)
  rw [hc] at s1
  rw [hci] at s2
  have t1 := congrArg (· ≫ Q) s1
  have t2 := congrArg (· ≫ Q) s2
  simp only [Preadditive.add_comp, Linear.smul_comp, Category.id_comp, hE.left_right,
    hE.swap.cupcap_left, smul_zero, add_zero, zero_add, smul_smul] at t1 t2
  have h8 : a ^ 8 = 1 := by
    have e1 : (κ * a ^ 4) • Q = κ • (a ^ 4)⁻¹ • Q := by
      have f1 : (κ * a ^ 4) • Q = (-1 : k) • (rot P (cupcap X) ≫ Q) := by
        have := congrArg (fun z => (a ^ 4) • z) t1
        simp only [smul_smul, hl'] at this
        rw [show κ * a ^ 4 = a ^ 4 * (a⁻¹ * κ * a) by field_simp, this]
        congr 1
        field_simp
      have f2 : (κ * (a ^ 4)⁻¹) • Q = (-1 : k) • (rot P (cupcap X) ≫ Q) := by
        have := congrArg (fun z => ((a ^ 4)⁻¹) • z) t2
        simp only [smul_smul, hl'] at this
        rw [show κ * (a ^ 4)⁻¹ = (a ^ 4)⁻¹ * (a * κ * a⁻¹) by field_simp, this]
        congr 1
        field_simp
      rw [f1, ← f2, smul_smul]
    rw [smul_smul] at e1
    have e2 := smul_left_injective k hE.right_ne e1
    field_simp at e2
    linear_combination e2
  have h4 : a ^ 4 = 1 := by
    rcases mul_eq_zero.1 (show (a ^ 4 - 1) * (a ^ 4 + 1) = 0 by linear_combination h8) with e | e
    · linear_combination e
    · refine absurd ?_ hE.d_ne
      rw [hd']
      field_simp
      linear_combination -e
  have hla : l = -a := by
    rw [hl']
    field_simp
    linear_combination h4
  have hd2 : d = -(2 * a ^ 2) := by
    rw [hd']
    field_simp
    linear_combination h4
  refine ⟨h4, by rw [hE.coev_braiding, hla], by rw [hE.loop, hd2], ?_⟩
  conv_lhs => rw [hc]
  simp only [Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Category.comp_id, hE.cupcap_cupcap, smul_smul]
  match_scalars
  · ring
  · rw [hd2]
    field_simp
    ring

end HasThreeSummandSquare

end TubaWenzl
