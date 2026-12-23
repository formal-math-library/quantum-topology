import Canon.Lemmas.FurtherTheorems.PointedHopf.ComponentPowers
import Canon.Lemmas.FurtherTheorems.PointedHopf.PowerValue
import Canon.Lemmas.FurtherTheorems.PointedHopf.RootPower

/-!
# The values of the powers of the root vectors of `U(D, λ)`

The powers of the root vectors of `U(D, λ)` are a power family.  So they have values in the group
algebra, given by a recursion from the coefficients of their coproducts, and the relations between
the powers and their values generate a Hopf ideal.

## Main definitions

* `FurtherTheorems.PointedHopf.rootPowerFamily`: the power family.

## Main statements

* `FurtherTheorems.PointedHopf.existsUnique_isRootValue`: the values.
* `FurtherTheorems.PointedHopf.IsRootValue.isHopfIdeal`: the Hopf ideal.
-/

noncomputable section

open FreeAlgebra GarsideBaxter.FiniteGeneration.Pointed
open scoped TensorProduct

namespace FurtherTheorems.PointedHopf

section Scale

variable {k Γ E : Type*} [Field k] [Monoid Γ] [Ring E] [Algebra k E] {m : ℕ}
  {c : Fin m → Fin m → k} {η : Fin m → Γ → k} {K : Γ →* E} {z : Fin m → E}

/-- Multiples of elements that commute up to scalars. -/
theorem IsSkewCommuting.smul (h : IsSkewCommuting c η K z) (u : Fin m → k) :
    IsSkewCommuting c η K fun r => u r • z r where
  group_mul a r := by rw [mul_smul_comm, h.group_mul, smul_mul_assoc, smul_comm]
  mul_mul r s := by
    rw [smul_mul_smul_comm, h.mul_mul, smul_mul_smul_comm, mul_comm (u r), smul_comm]

/-- The ordered monomials in multiples of elements. -/
theorem skewMonomial_smul (u : Fin m → k) (p : (Fin m → ℕ) × Γ) :
    skewMonomial K (fun r => u r • z r) p = (∏ r, u r ^ p.1 r) • skewMonomial K z p := by
  have h : ∀ {n : ℕ} (y : Fin n → E) (a : Fin n → k),
      (List.ofFn fun r => a r • y r).prod = (∏ r, a r) • (List.ofFn y).prod := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro y a
      rw [List.ofFn_succ, List.prod_cons, ih, List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ,
        smul_mul_smul_comm]
  simp only [skewMonomial, smul_pow, h, smul_mul_assoc]

/-- Their linear independence. -/
theorem linearIndependent_skewMonomial_smul (h : LinearIndependent k (skewMonomial K z))
    (u : Fin m → kˣ) : LinearIndependent k (skewMonomial K fun r => (u r : k) • z r) := by
  have e : skewMonomial K (fun r => (u r : k) • z r) =
      (fun p : (Fin m → ℕ) × Γ => ∏ r, u r ^ p.1 r) • skewMonomial K z := funext fun p => by
    rw [skewMonomial_smul, Pi.smul_apply', Units.smul_def]
    simp only [Units.coe_prod, Units.val_pow_eq_pow_val]
  rw [e]
  exact h.units_smul _

end Scale

variable {θ : ℕ} {Γ k : Type*} [CommGroup Γ] [Field k] {D : FiniteCartanDatum θ Γ k}
  [IsAlgClosed k] [CharZero k] [D.HasOddOrders]
  (h3 : ∀ i j m, D.cartan i j = -2 → m ≠ i → m ≠ j → D.component m = D.component i →
    orderOf (D.χ i (D.g i)) ≠ 3)
  (lam : D.LinkingParameters) {w : List (Fin θ)} (hw : D.IsLongestWord w)
include h3

/-- The generators of `U(D, λ)` are skew primitive elements with the Serre relations. -/
theorem isPrimitiveFamily : IsPrimitiveFamily (componentsOf (D.isCartanType h3) hw)
    (LinkedHopfAlgebra.group lam) (LinkedHopfAlgebra.x lam) where
  isGroupLikeElem a := ⟨LinkedHopfAlgebra.counitHom_group lam a,
    LinkedHopfAlgebra.comulHom_group lam a⟩
  comul_x i := LinkedHopfAlgebra.comulHom_x lam i
  K_mul_x := (LinkedHopfAlgebra.isRealisation (D.isCartanType h3) hw lam).K_mul
  rel := (LinkedHopfAlgebra.isRealisation (D.isCartanType h3) hw lam).rel

/-- The degree of a positive root. -/
theorem wordRoot_eq (r : Fin w.length) (i : Fin θ) : D.wordRoot w r i =
    ((componentsOf (D.isCartanType h3) hw).rootDeg (positionEquiv h3 hw r) i : ℤ) := by
  rw [PositiveComponents.rootDeg]
  by_cases hi : (componentsOf (D.isCartanType h3) hw).comp i = (positionEquiv h3 hw r).1
  · rw [dif_pos hi]
    exact PositiveComponents.wordRoot_eq_rootDegree (D := D.toDatum) (D.isCartanType h3)
      D.cartan_condition hw r ⟨i, hi⟩
  · rw [dif_neg hi]
    exact of_not_not fun h0 => hi (component_of_wordRoot_ne_zero h0)

/-- A power of an element with the exponent of a positive root. -/
theorem zpow_wordRoot_pow {M : Type*} [Group M] (a : M) (r : Fin w.length) (i : Fin θ) :
    (a ^ D.wordRoot w r i) ^ D.rootOrder w r =
      a ^ (componentsOf (D.isCartanType h3) hw).powerDeg (positionEquiv h3 hw r) i := by
  rw [wordRoot_eq h3 hw, zpow_natCast, ← pow_mul, mul_comm, PositiveComponents.powerDeg]
  exact congrArg (fun n => a ^ (n * _)) (PositiveComponents.l_position (D := D.toDatum)
    (D.isCartanType h3) D.cartan_condition hw r).symm

/-- The degree of a power in the group. -/
theorem powerGroup_eq (r : Fin w.length) : D.powerGroup w r =
    (componentsOf (D.isCartanType h3) hw).powerDegree (positionEquiv h3 hw r) :=
  (Finset.prod_pow _ _ _).symm.trans
    (Finset.prod_congr rfl fun _ _ => zpow_wordRoot_pow h3 hw _ r _)

/-- The character of a power. -/
theorem characterAt_pow_eq (r : Fin w.length) :
    D.characterAt (D.wordRoot w r) ^ D.rootOrder w r =
      ∏ i, D.χ i ^ (componentsOf (D.isCartanType h3) hw).powerDeg (positionEquiv h3 hw r) i :=
  (Finset.prod_pow _ _ _).symm.trans
    (Finset.prod_congr rfl fun i _ => zpow_wordRoot_pow h3 hw (D.χ i) r i)

/-- The powers of the root vectors as multiples of those of the positive components. -/
theorem exists_rootPower_eq_smul : ∃ c : Fin w.length → kˣ, rootPower h3 lam hw = fun r =>
    (c r : k) • lift k (LinkedHopfAlgebra.x lam)
      ((componentsOf (D.isCartanType h3) hw).rootPower (positionEquiv h3 hw r)) := by
  choose c hc using exists_rootPower_eq h3 lam hw
  exact ⟨c, funext hc⟩

/-- The powers of the root vectors commute up to scalars. -/
theorem isSkewCommuting_rootPower : IsSkewCommuting
    (fun r s => ((D.characterAt (D.wordRoot w s) ^ D.rootOrder w s)
      ((componentsOf (D.isCartanType h3) hw).powerDegree (positionEquiv h3 hw r)) : k))
    (fun r a => ((D.characterAt (D.wordRoot w r) ^ D.rootOrder w r) a : k))
    (LinkedHopfAlgebra.group lam) (rootPower h3 lam hw) := by
  obtain ⟨c, hc⟩ := exists_rootPower_eq_smul h3 lam hw
  simp only [characterAt_pow_eq h3 hw, hc]
  exact (PositiveComponents.isSkewCommuting_rootPower
    (LinkedHopfAlgebra.isRealisation (D.isCartanType h3) hw lam) _).smul _

/-- The ordered monomials in the powers of the root vectors are linearly independent. -/
theorem linearIndependent_rootPower :
    LinearIndependent k (skewMonomial (LinkedHopfAlgebra.group lam) (rootPower h3 lam hw)) := by
  obtain ⟨c, hc⟩ := exists_rootPower_eq_smul h3 lam hw
  rw [hc]
  exact linearIndependent_skewMonomial_smul (PositiveComponents.linearIndependent_skewMonomial
    (LinkedHopfAlgebra.isRealisation (D.isCartanType h3) hw lam)
    (LinkedHopfAlgebra.toHom_bijective (D.isCartanType h3) hw lam).1 _) c

/-- **The powers of the root vectors of `U(D, λ)` are a power family.** -/
def rootPowerFamily : PowerFamily k (LinkedHopfAlgebra lam) Γ w.length :=
  (isPrimitiveFamily h3 lam hw).powerFamily (exists_rootPower_eq h3 lam hw)
    (isSkewCommuting_rootPower h3 lam hw) (linearIndependent_rootPower h3 lam hw)

/-- **The coefficients of the coproduct of a power of a root vector.** -/
theorem coeff_rootPowerFamily_eq_iff {r : Fin w.length}
    {t : (Fin w.length → ℕ) × (Fin w.length → ℕ) →₀ k} :
    (rootPowerFamily h3 lam hw).coeff r = t ↔
      (∀ p ∈ t.support, p.1 ≠ 0 ∧ p.2 ≠ 0 ∧
        ∑ s, (p.1 s + p.2 s) • D.wordRoot w s = D.wordRoot w r) ∧
      Coalgebra.comul (R := k) (rootPower h3 lam hw r) = rootPower h3 lam hw r ⊗ₜ 1 +
        LinkedHopfAlgebra.group lam (D.powerGroup w r) ⊗ₜ rootPower h3 lam hw r +
          t.sum (fun p c => c • ((powerMonomial h3 lam hw p.1 *
            LinkedHopfAlgebra.group lam (∏ s, D.powerGroup w s ^ p.2 s)) ⊗ₜ
              powerMonomial h3 lam hw p.2)) := by
  have h : ∀ p : (Fin w.length → ℕ) × (Fin w.length → ℕ),
      (powerMonomial h3 lam hw p.1 *
        LinkedHopfAlgebra.group lam (∏ s, D.powerGroup w s ^ p.2 s)) ⊗ₜ[k]
          powerMonomial h3 lam hw p.2 =
      skewMonomial (LinkedHopfAlgebra.group lam) (rootPower h3 lam hw)
          (p.1, ∏ s, (rootPowerFamily h3 lam hw).g s ^ p.2 s) ⊗ₜ
        skewMonomial (LinkedHopfAlgebra.group lam) (rootPower h3 lam hw) (p.2, 1) := fun p => by
    simp only [skewMonomial, map_one, mul_one, powerGroup_eq h3 hw]
    rfl
  simp only [h]
  rw [powerGroup_eq h3 hw]
  refine ⟨?_, fun ht => (rootPowerFamily h3 lam hw).coeff_eq ht.2⟩
  obtain ⟨t', ht, e⟩ := (isPrimitiveFamily h3 lam hw).exists_comul_eq
    (exists_rootPower_eq h3 lam hw) (isSkewCommuting_rootPower h3 lam hw) r
  rw [(rootPowerFamily h3 lam hw).coeff_eq e]
  rintro rfl
  refine ⟨fun p hp => ⟨(ht hp).1, (ht hp).2.1, Finsupp.ext fun i => ?_⟩, e⟩
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, wordRoot_eq h3 hw, nsmul_eq_mul]
  exact_mod_cast (ht hp).2.2 i

/-- The recursion for the values in terms of the power family. -/
theorem isRootValue_iff {μ : Fin w.length → k} {u : Fin w.length → MonoidAlgebra k Γ} :
    IsRootValue h3 lam hw μ u ↔ ∀ r, u r =
      μ r • (1 - MonoidAlgebra.of k Γ ((rootPowerFamily h3 lam hw).g r)) -
        ((rootPowerFamily h3 lam hw).coeff r).sum fun p c =>
          (c * ∏ s, (-μ s) ^ p.1 s) • ∏ s, u s ^ p.2 s := by
  refine forall_congr' fun r => ?_
  have h : (rootPowerFamily h3 lam hw).g r = D.powerGroup w r := (powerGroup_eq h3 hw r).symm
  simp only [h, mul_neg, neg_smul, Finsupp.sum_neg, ← sub_eq_add_neg]
  constructor
  · rintro ⟨t, ht, e, hu⟩
    rwa [(coeff_rootPowerFamily_eq_iff h3 lam hw).2 ⟨ht, e⟩]
  · obtain ⟨ht, e⟩ := (coeff_rootPowerFamily_eq_iff h3 lam hw (r := r)).1 rfl
    exact fun hu => ⟨_, ht, e, hu⟩

/-- **The values of the powers of the root vectors.** -/
theorem existsUnique_isRootValue {μ : Fin w.length → k}
    (hμ : ∀ r, μ r ≠ 0 → D.characterAt (D.wordRoot w r) ^ D.rootOrder w r = 1) :
    ∃! u, IsRootValue h3 lam hw μ u := by
  simp only [isRootValue_iff h3]
  exact (rootPowerFamily h3 lam hw).existsUnique_value hμ

/-- **The relations between the powers of the root vectors and their values generate a Hopf
ideal.** -/
theorem IsRootValue.isHopfIdeal {μ : Fin w.length → k}
    (hμ : ∀ r, μ r ≠ 0 → D.characterAt (D.wordRoot w r) ^ D.rootOrder w r = 1)
    {u : Fin w.length → MonoidAlgebra k Γ} (hu : IsRootValue h3 lam hw μ u) :
    (TwoSidedIdeal.span (Set.range fun r => rootPower h3 lam hw r -
      MonoidAlgebra.lift k _ Γ (LinkedHopfAlgebra.group lam) (u r))).asIdeal.IsHopfIdeal k :=
  (rootPowerFamily h3 lam hw).isHopfIdeal_span hμ ((isRootValue_iff h3 lam hw).1 hu)

end FurtherTheorems.PointedHopf
