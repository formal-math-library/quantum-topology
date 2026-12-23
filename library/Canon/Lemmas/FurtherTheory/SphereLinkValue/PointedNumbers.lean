import Canon.Lemmas.FurtherTheory.SphereLinkValue.TurnedCapValue
import Canon.Lemmas.Lyubashenko.GradedOperators
import Canon.Lemmas.TensorCat.DualCoendStructure
import Canon.Lemmas.TensorCat.VecG.CoendAntipodeMatrix

/-!
# The number of an unknot with a framing in graded vector spaces

For an abelian cocycle `(1, c)` on a finite abelian group the twist multiplies degree `g` by
`c (g, g)`, so the number of a cap with `l` twists at `∑ a_g e_g` is `∑ a_g c (g, g) ^ l`.

## Main results

* `FurtherTheory.cutNumber_turnedCap_weighted`: this number.
* `FurtherTheory.exists_antipode_weighted`: the antipode sends `∑ a_g e_g` to `∑ a_(g⁻¹) e_g`.
-/

open CategoryTheory MonoidalCategory groupCohomology TensorCat TensorCat.VecG Lyubashenko.Graded
open groupCohomology.mulAbelianCocycles₃ (toCocycle)

namespace FurtherTheory

variable {k : Type} [Field k] {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
  (ζ : mulAbelianCocycles₃ G kˣ)

/-- The twist of the coend of graded vector spaces. -/
noncomputable abbrev gradedTwist : Aut (coendObj k (toCocycle ζ)) := coendTwistIso ζ

/-- Its powers at `∑ a_g e_g`. -/
theorem weighted_comp_gradedTwist_zpow (a : G → k) (l : ℤ) :
    weighted ζ a ≫ (gradedTwist ζ ^ l).hom =
      weighted ζ fun g => a g * (ζ.1.2 g g ^ l : kˣ) := by
  induction l using Int.induction_on generalizing a with
  | zero => exact (Category.comp_id _).trans (congrArg _ (funext fun g => by simp))
  | succ l ih =>
    have h : weighted ζ a ≫ (coendTwistIso ζ).hom = weighted ζ fun g => a g * (ζ.1.2 g g : kˣ) :=
      hom_ext fun u (g : G) => mat_comp_coendTwist _ _ u g
    rw [zpow_add_one]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (gradedTwist ζ ^ (l : ℤ)).hom) h).trans
      ((ih _).trans (congrArg _ (funext fun g => ?_))))
    rw [mul_assoc, ← Units.val_mul, ← zpow_one_add, add_comm]
  | pred l ih =>
    have h : weighted ζ a ≫ (coendTwistIso ζ).inv =
        weighted ζ fun g => a g * ((ζ.1.2 g g)⁻¹ : kˣ) :=
      hom_ext fun u (g : G) => mat_comp_coendTwistIso_inv _ _ u g
    rw [zpow_sub_one]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (gradedTwist ζ ^ (-l : ℤ)).hom)
      h).trans ((ih _).trans (congrArg _ (funext fun g => ?_))))
    rw [mul_assoc, ← Units.val_mul, ← zpow_neg_one, ← zpow_add, neg_add_eq_sub, sub_eq_add_neg]

/-- The counit of the coend at `∑ a_g e_g` is `∑ a_g`. -/
theorem weighted_comp_coendCounit (a : G → k) :
    weighted ζ a ≫ coendCounit k ζ = (∑ g, a g) • 𝟙 _ := by
  apply hom_ext
  rintro ⟨⟩ ⟨⟩
  rw [mat_comp_apply, mat_smul_apply, mat_id_apply_self, mul_one]
  exact Finset.sum_congr rfl fun g _ => mul_one (a g)

/-- The number of a cap with `l` twists at `∑ a_g e_g`. -/
theorem cutNumber_turnedCap_weighted (h1 : ∀ a b c, (toCocycle ζ).1 a b c = 1) (l : ℤ)
    (a : G → k) :
    cutNumber (isRibbon_twist ζ) coendι (weighted ζ a) 1 (turnedCap l) =
      (∑ g, a g * (ζ.1.2 g g ^ l : kˣ)) • 𝟙 _ := by
  refine (cutNumber_turnedCap (isRibbon_twist ζ) isDualCoend_coendObj l
    (isCoendTwist_zpow (T := gradedTwist ζ) (fun X => coendι_comp_coendTwist ζ X) l)
      (coendι_comp_coendCounit ζ h1) _).trans ?_
  rw [← Category.assoc, weighted_comp_gradedTwist_zpow, weighted_comp_coendCounit]

/-- The antipode of the coend at `∑ a_g e_g`. -/
theorem exists_antipode_weighted (h1 : ∀ a b c, (toCocycle ζ).1 a b c = 1) :
    ∃ γ : coendObj k (toCocycle ζ) ⟶ coendObj k (toCocycle ζ),
      IsDualCoendAntipode (𝟭 (VecG k (toCocycle ζ))) (coendObj k (toCocycle ζ)) coendι γ ∧
        ∀ a, weighted ζ a ≫ γ = weighted ζ fun g => a g⁻¹ := by
  obtain ⟨γ, hγ⟩ :=
    (isDualCoend_coendObj (k := k) (ω := toCocycle ζ)).exists_isDualCoendAntipode
  obtain rfl := (isCoendAntipode_iff ζ h1 _ _).1 (hγ.isCoendAntipode
    (isDualCoendMul_coendMul ζ h1 isDualCoend_coendObj))
  refine ⟨_, hγ, fun a => hom_ext ?_⟩
  rintro ⟨⟩ (x : G)
  refine (mat_comp_apply _ _ _ _).trans ((Finset.sum_eq_single x⁻¹ (fun g _ hg => ?_)
    fun h => absurd (Finset.mem_univ _) h).trans ?_)
  · refine (congrArg _ ((mat_coendAntipode ζ g x).trans (if_neg ?_))).trans (mul_zero _)
    rintro rfl
    exact hg (inv_inv g).symm
  · exact (congrArg _ ((mat_coendAntipode ζ x⁻¹ x).trans (if_pos (inv_inv x)))).trans (mul_one _)

end FurtherTheory
