/-
The cups and caps of the 2-category of `sl₂` with a constant bubble parameter are not zero.
-/
import Canon.Lemmas.KacMoody.FixedPoint.Torsion
import Canon.Lemmas.KacMoody.BubbleRescale
import Canon.Lemmas.KacMoody.DividedPowerIdempotent
import Canon.Lemmas.KacMoody.Brundan.USideInverse
import Canon.Lemmas.Bicategory.Hcomp

/-!
# The cups and caps of `sl₂` are not zero

In the 2-category `KacMoody.U` of `sl₂` over `ℚ` with all bubble parameters equal to `r`, the
rescaling to parameters `1` shows that identities are not zero
(`FoamCat.SlTwoModel.id_ne_zero`), so by the triangle identities no cup and no cap is zero.
-/

open KacMoody CategoryTheory Bicategory PresentedBicategory

namespace FoamCat.SlTwoModel

/-- The simple root of `sl₂`. -/
abbrev root : Fin 1 → ℤ := fun _ => 2

/-- The simple coroot of `sl₂`. -/
abbrev coroot : Fin 1 → ℤ →+ ℤ := fun _ => AddMonoidHom.id ℤ

/-- The zero matrix. -/
noncomputable abbrev zeroQ : Fin 1 → Fin 1 → MvPolynomial (Fin 2) ℚ := fun _ _ => 0

/-- The Cartan datum of `sl₂`. -/
abbrev datum : QuantumGroup.CartanDatum (Fin 1) :=
  ⟨fun _ _ => 2, fun _ => 1, fun _ => rfl, fun i j hij => absurd (Subsingleton.elim i j) hij,
    fun _ => Nat.one_pos, fun _ _ => rfl⟩

variable (r : ℚˣ)

/-- The identities are not zero. -/
theorem id_ne_zero {a b : U ℚ root coroot zeroQ (fun _ _ => r)} (f : a ⟶ b) : 𝟙 f ≠ 0 := by
  intro h0
  have h1 := cell_eq_zero_iff.1 ((id_eq_cell f).symm.trans h0)
  have h2 := (rescaling_bubbleScale (c := fun _ _ => r) (c' := fun _ _ => 1)
    (Fact.out (p := IsBubbleCompatible root coroot zeroQ fun _ _ => r))
    (Fact.out (p := IsBubbleCompatible root coroot zeroQ fun _ _ => 1))).rescale_mem_ideal h1
  rw [map_one] at h2
  exact FixedPoint.smul_one_notMem_rel_U ℚ ℚ _ _ (r := 1) (by simp)
    (by rw [one_smul]; exact h2)

/-- The cup `η` is not zero. -/
theorem unit_ne_zero (lam : ℤ) : U.unit ℚ root coroot zeroQ (fun _ _ => r) 0 lam ≠ 0 := by
  intro h0
  have h1 : leftZigzag (U.unit ℚ root coroot zeroQ (fun _ _ => r) 0 lam)
      (U.counit ℚ root coroot zeroQ (fun _ _ => r) 0 (lam + root 0)) =
      (λ_ (U.E ℚ root coroot zeroQ (fun _ _ => r) 0 lam (lam + root 0) rfl)).hom ≫ (ρ_ _).inv :=
    (KacMoody.adjEF zeroQ (fun _ _ _ => Set.subset_union_left) 0 lam).left_triangle
  let _ := U.grading ℚ root coroot zeroQ (fun _ _ => r) datum (fun _ _ => rfl) (fun _ => rfl)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
  simp only [h0] at h1
  dsimp only [leftZigzag, bicategoricalComp] at h1
  rw [zero_whiskerRight, Limits.zero_comp,
    eq_comm, ← cancel_mono (ρ_ _).hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Limits.zero_comp, ← cancel_epi (λ_ _).inv, Iso.inv_hom_id, Limits.comp_zero] at h1
  exact id_ne_zero r _ h1

/-- The cup `η'` is not zero. -/
theorem lunit_ne_zero (lam mu : ℤ) (hmu : lam + root 0 = mu) :
    U.lunit ℚ root coroot zeroQ (fun _ _ => r) 0 mu ≠ 0 := by
  subst hmu
  intro h0
  have h1 : leftZigzag (f := U.F ℚ root coroot zeroQ (fun _ _ => r) 0 (lam + root 0) lam
      (add_sub_cancel_right lam (root 0))) (g := U.E ℚ root coroot zeroQ (fun _ _ => r) 0 lam
      (lam + root 0) rfl) (U.lunit ℚ root coroot zeroQ (fun _ _ => r) 0 (lam + root 0))
      (U.lcounit ℚ root coroot zeroQ (fun _ _ => r) 0 lam) =
      (λ_ (U.F ℚ root coroot zeroQ (fun _ _ => r) 0 (lam + root 0) lam
        (add_sub_cancel_right lam (root 0)))).hom ≫ (ρ_ _).inv := by
    have h2 := U.leftZigzag_smul_lunit_smul_lcounit ℚ root coroot zeroQ (fun _ _ => r) 0 lam
      1 1 (one_mul 1)
    rw [one_smul, one_smul] at h2
    exact h2
  let _ := U.grading ℚ root coroot zeroQ (fun _ _ => r) datum (fun _ _ => rfl) (fun _ => rfl)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
  simp only [h0] at h1
  dsimp only [leftZigzag, bicategoricalComp] at h1
  erw [zero_whiskerRight, Limits.zero_comp,
    eq_comm, ← cancel_mono (ρ_ _).hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Limits.zero_comp, ← cancel_epi (λ_ _).inv, Iso.inv_hom_id, Limits.comp_zero] at h1
  exact id_ne_zero r _ h1

/-- The cap `ε` is not zero. -/
theorem counit_ne_zero (lam mu : ℤ) (hmu : lam + root 0 = mu) :
    U.counit ℚ root coroot zeroQ (fun _ _ => r) 0 mu ≠ 0 := by
  subst hmu
  intro h0
  have h1 : leftZigzag (U.unit ℚ root coroot zeroQ (fun _ _ => r) 0 lam)
      (U.counit ℚ root coroot zeroQ (fun _ _ => r) 0 (lam + root 0)) =
      (λ_ (U.E ℚ root coroot zeroQ (fun _ _ => r) 0 lam (lam + root 0) rfl)).hom ≫ (ρ_ _).inv :=
    (KacMoody.adjEF zeroQ (fun _ _ _ => Set.subset_union_left) 0 lam).left_triangle
  let _ := U.grading ℚ root coroot zeroQ (fun _ _ => r) datum (fun _ _ => rfl) (fun _ => rfl)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
  simp only [h0] at h1
  dsimp only [leftZigzag, bicategoricalComp] at h1
  erw [whiskerLeft_zero, Limits.comp_zero, Limits.comp_zero,
    eq_comm, ← cancel_mono (ρ_ _).hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Limits.zero_comp, ← cancel_epi (λ_ _).inv, Iso.inv_hom_id, Limits.comp_zero] at h1
  exact id_ne_zero r _ h1

/-- The cap `ε'` is not zero. -/
theorem lcounit_ne_zero (lam : ℤ) : U.lcounit ℚ root coroot zeroQ (fun _ _ => r) 0 lam ≠ 0 := by
  intro h0
  have h1 : leftZigzag (f := U.F ℚ root coroot zeroQ (fun _ _ => r) 0 (lam + root 0) lam
      (add_sub_cancel_right lam (root 0))) (g := U.E ℚ root coroot zeroQ (fun _ _ => r) 0 lam
      (lam + root 0) rfl) (U.lunit ℚ root coroot zeroQ (fun _ _ => r) 0 (lam + root 0))
      (U.lcounit ℚ root coroot zeroQ (fun _ _ => r) 0 lam) =
      (λ_ (U.F ℚ root coroot zeroQ (fun _ _ => r) 0 (lam + root 0) lam
        (add_sub_cancel_right lam (root 0)))).hom ≫ (ρ_ _).inv := by
    have h2 := U.leftZigzag_smul_lunit_smul_lcounit ℚ root coroot zeroQ (fun _ _ => r) 0 lam
      1 1 (one_mul 1)
    rw [one_smul, one_smul] at h2
    exact h2
  let _ := U.grading ℚ root coroot zeroQ (fun _ _ => r) datum (fun _ _ => rfl) (fun _ => rfl)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
  simp only [h0] at h1
  dsimp only [leftZigzag, bicategoricalComp] at h1
  erw [whiskerLeft_zero, Limits.comp_zero, Limits.comp_zero,
    eq_comm, ← cancel_mono (ρ_ _).hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Limits.zero_comp, ← cancel_epi (λ_ _).inv, Iso.inv_hom_id, Limits.comp_zero] at h1
  exact id_ne_zero r _ h1

end FoamCat.SlTwoModel
