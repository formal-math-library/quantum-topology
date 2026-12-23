import Canon.Lemmas.FurtherTheory.SphereLinkValue.PointedNumbers
import Canon.Lemmas.FurtherNotions.ChainLink.Value
import Canon.Lemmas.StatementNotions.LyubashenkoRepresentation.Graded

/-!
# The number of a chain link in graded vector spaces

For an abelian cocycle `(1, c)` on a finite abelian group the number of a chain of circles at the
integral `r ∑ e_g` is a sum over the colourings of the circles by elements of the group, in which a
circle gives a power of its twist and two neighbours their pairing.

## Main results

* `ChainLink.cutNumber_chain_graded`: this number.
-/

open CategoryTheory MonoidalCategory groupCohomology TensorCat TensorCat.VecG Lyubashenko.Graded
open groupCohomology.mulAbelianCocycles₃ (toCocycle)
open FurtherTheory StatementNotions

namespace ChainLink

variable {k : Type} [Field k] {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
  {ζ : mulAbelianCocycles₃ G kˣ} (h1 : ∀ a b c, (toCocycle ζ).1 a b c = 1)

/-- The S-transformation at `∑ f_g e_g`. -/
theorem weighted_comp_sTransformMinus (r : k) (f : G → k) :
    weighted ζ f ≫ sTransformMinus (𝟭 _) (isCoendCounit_coendCounit h1)
      (isCoendMonodromy_coendMonodromyIso h1) (weighted ζ fun _ => r) =
        weighted ζ fun h => r * ∑ g, f g * (pairingScalar ζ g h : k) := by
  apply hom_ext
  rintro ⟨⟩ (h : G)
  refine (mat_comp_apply _ _ _ _).trans ((Finset.sum_congr rfl fun g _ =>
    congrArg (f g * ·) (mat_sTransformMinus h1 r g h)).trans ?_)
  exact (Finset.sum_congr rfl fun g _ => mul_left_comm _ _ _).trans (Finset.mul_sum _ _ _).symm

/-- The composite of the operators of a chain at `∑ f_g e_g`. -/
theorem foldl_weighted_comp_coendCounit (r : k) : ∀ (m : ℕ) (a : Fin (m + 1) → ℤ) (f : G → k),
    (List.ofFn a).foldl (fun v l => v ≫ sTransformMinus (𝟭 _) (isCoendCounit_coendCounit h1)
      (isCoendMonodromy_coendMonodromyIso h1) (weighted ζ fun _ => r) ≫ (gradedTwist ζ ^ l).hom)
        (weighted ζ f) ≫ coendCounit k ζ =
      (∑ g : Fin (m + 1) → G, (∑ h, f h * (pairingScalar ζ h (g 0) : k)) *
        ((∏ j, r * (ζ.1.2 (g j) (g j) ^ a j : kˣ)) *
          ∏ j : Fin m, (pairingScalar ζ (g j.castSucc) (g j.succ) : k))) • 𝟙 _
  | 0, a, f => by
    rw [List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil, ← Category.assoc,
      weighted_comp_sTransformMinus h1, weighted_comp_gradedTwist_zpow, weighted_comp_coendCounit]
    congr 1
    refine (Fintype.sum_equiv (Equiv.funUnique (Fin 1) G) _ _ fun g => ?_).symm
    simp
    ring
  | m + 1, a, f => by
    rw [List.ofFn_succ, List.foldl_cons, ← Category.assoc (weighted ζ f),
      weighted_comp_sTransformMinus h1, weighted_comp_gradedTwist_zpow,
      foldl_weighted_comp_coendCounit r m]
    congr 1
    refine Eq.trans ?_ ((Fin.consEquiv fun _ => G).sum_comp _)
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun h _ => ?_
    have e₁ : ∏ j, r * (ζ.1.2 (Fin.consEquiv (fun _ => G) (h, g) j)
        (Fin.consEquiv (fun _ => G) (h, g) j) ^ a j : kˣ) =
          r * (ζ.1.2 h h ^ a 0 : kˣ) * ∏ j, r * (ζ.1.2 (g j) (g j) ^ a j.succ : kˣ) :=
      Fin.prod_univ_succ _
    have e₂ : ∏ j : Fin (m + 1), (pairingScalar ζ (Fin.consEquiv (fun _ => G) (h, g) j.castSucc)
        (Fin.consEquiv (fun _ => G) (h, g) j.succ) : k) = pairingScalar ζ h (g 0) *
          ∏ j : Fin m, (pairingScalar ζ (g j.castSucc) (g j.succ) : k) :=
      Fin.prod_univ_succ _
    rw [e₁, e₂]
    change _ = (∑ h', f h' * (pairingScalar ζ h' h : k)) * _
    ring

include h1 in
/-- **The number of a chain link in graded vector spaces** at the integral `r ∑ e_g`. -/
theorem cutNumber_chain_graded (r : k) (m : ℕ) (a : Fin (m + 1) → ℤ) :
    cutNumber (isRibbon_twist ζ) coendι (weighted ζ fun _ => r) (m + 1) (chain m a) =
      (∑ g : Fin (m + 1) → G, (∏ j, r * (ζ.1.2 (g j) (g j) ^ a j : kˣ)) *
        ∏ j : Fin m, (pairingScalar ζ (g j.castSucc) (g j.succ) : k)) • 𝟙 _ := by
  have hp (h : G) : ∑ g : G, (if g = 1 then 1 else 0) * (pairingScalar ζ g h : k) = 1 := by
    simp [pairingScalar_eq_of_assoc ζ h1, -Units.val_mul, ζ.2.pairing_one_left]
  have hS : coendUnit (𝟭 _) coendι ≫ sTransformMinus (𝟭 _) (isCoendCounit_coendCounit h1)
      (isCoendMonodromy_coendMonodromyIso h1) (weighted ζ fun _ => r) =
        weighted ζ (fun g => if g = 1 then 1 else 0) ≫ sTransformMinus (𝟭 _)
          (isCoendCounit_coendCounit h1) (isCoendMonodromy_coendMonodromyIso h1)
            (weighted ζ fun _ => r) := by
    rw [coendUnit_comp_sTransformMinus, weighted_comp_sTransformMinus h1]
    exact congrArg _ (funext fun h => by rw [hp, mul_one])
  have h := foldl_weighted_comp_coendCounit h1 r m a fun g => if g = 1 then 1 else 0
  simp only [hp, one_mul] at h
  rw [← h, cutNumber_chain (isRibbon_twist ζ) (isCoendCounit_coendCounit h1)
    (isCoendMonodromy_coendMonodromyIso h1) (T := gradedTwist ζ)
    (fun X => coendι_comp_coendTwist ζ X), List.ofFn_succ, List.foldl_cons, List.foldl_cons,
    ← Category.assoc, hS, Category.assoc]

end ChainLink
