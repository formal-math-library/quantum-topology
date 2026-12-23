/-
Khovanov's arc algebra as the arc algebra of the crossingless matchings.
-/
import Canon.Khovanov.ArcAlgebra.Algebra
import Canon.Lemmas.Links2.ArcAlgebra.Crossingless
import Canon.Lemmas.Links2.ArcAlgebra.Labels
import Canon.Published2.ArcAlgebra

/-!
# Khovanov's arc algebra and the arc algebras of a Frobenius algebra

Khovanov's arc algebra `Hⁿ` is the arc algebra of his Frobenius algebra `ℤ[X]/(X²)` for the family
of the crossingless matchings of `2 n` points on a line.
-/

open scoped TensorProduct DualNumber

noncomputable section

namespace Published2.ArcAlgebra

attribute [local instance] KhovanovB.coalgebra KhovanovB.frobeniusAlgebra_coalgebra

variable {n : ℕ}

/-- The product of two labellings. -/
theorem mulSummand_pure {P Q : Type*} [Finite P] (c b a : P ≃ Q) (ℓ₁ : Circle c b → Bool)
    (ℓ₂ : Circle b a → Bool) :
    mulSummand ℤ ℤ[ε] c b a (LabelTensor.pure ℓ₁) (LabelTensor.pure ℓ₂) =
      ∑ ℓ', KhovanovArc.surfaceCoeff (Component.incoming c b a) (Component.outgoing c b a)
        (KhovanovArc.genusOfSaddles (Component.incoming c b a) (Component.outgoing c b a)
          fun k => Nat.card {p // Component.mk c b a p = k}) (Sum.elim ℓ₁ ℓ₂) ℓ' •
            LabelTensor.pure ℓ' := by
  refine (mulSummand_tprod ℤ ℤ[ε] c b a _ _).trans (Eq.trans ?_ (stateSum_pure _ _ _ _))
  congr 2
  funext x
  rcases x with x | x <;> rfl

/-- The coefficient of a labelling in the product of two labellings. -/
theorem evalAt_mulSummand_pure (a c d : KhovanovArc.Matching n)
    (ℓ₁ : Circle (ofMatching d) (ofMatching c) → Bool)
    (ℓ₂ : Circle (ofMatching c) (ofMatching a) → Bool)
    (ℓ' : Circle (ofMatching d) (ofMatching a) → Bool) :
    LabelTensor.evalAt ℓ' (mulSummand ℤ ℤ[ε] (ofMatching d) (ofMatching c) (ofMatching a)
        (LabelTensor.pure ℓ₁) (LabelTensor.pure ℓ₂)) =
      KhovanovArc.leftSurfaceCoeff (KhovanovArc.vertical n) (KhovanovArc.verticalState n) a c d
        (fun x => ℓ₁ (circleEquiv c d x)) (fun x => ℓ₂ (circleEquiv a c x))
        (fun x => ℓ' (circleEquiv a d x)) := by
  rw [mulSummand_pure, map_sum, leftSurfaceCoeff_eq]
  simp only [map_smul, LabelTensor.evalAt_pure, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- The coefficient of a labelling in a product. -/
theorem evalAt_mulSummand (a c d : KhovanovArc.Matching n)
    (x : Summand ℤ ℤ[ε] (ofMatching d) (ofMatching c))
    (y : Summand ℤ ℤ[ε] (ofMatching c) (ofMatching a))
    (ℓ' : Circle (ofMatching d) (ofMatching a) → Bool) :
    LabelTensor.evalAt ℓ' (mulSummand ℤ ℤ[ε] (ofMatching d) (ofMatching c) (ofMatching a) x y) =
      ∑ ℓ₁, ∑ ℓ₂, LabelTensor.evalAt ℓ₁ x * LabelTensor.evalAt ℓ₂ y *
        KhovanovArc.leftSurfaceCoeff (KhovanovArc.vertical n) (KhovanovArc.verticalState n) a c d
          (fun x => ℓ₁ (circleEquiv c d x)) (fun x => ℓ₂ (circleEquiv a c x))
          (fun x => ℓ' (circleEquiv a d x)) := by
  conv_lhs => rw [← LabelTensor.sum_evalAt_smul_pure x, ← LabelTensor.sum_evalAt_smul_pure y]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, evalAt_mulSummand_pure,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun ℓ₁ _ => Finset.sum_congr rfl fun ℓ₂ _ => by ring

/-- The coordinates of an element of the arc algebra of the crossingless matchings in the basis of
the labellings. -/
def coordinates (f : ArcAlgebra ℤ ℤ[ε] (ofMatching (n := n))) :
    KhovanovArc.Generator (KhovanovArc.vertical n) (KhovanovArc.verticalState n) → ℤ := fun v =>
  LabelTensor.evalAt (fun C => v.2 ((circleEquiv v.1.1 v.1.2).symm C)) (f v.1.2 v.1.1)

/-- The coordinates of a product. -/
theorem coordinates_mul (f g : ArcAlgebra ℤ ℤ[ε] (ofMatching (n := n))) :
    coordinates (f * g) = KhovanovArc.leftMul (KhovanovArc.vertical n) (KhovanovArc.verticalState n)
      (coordinates f) (coordinates g) := by
  funext w
  obtain ⟨⟨a, d⟩, ℓ'⟩ := w
  have hl : coordinates (f * g) ⟨(a, d), ℓ'⟩ = ∑ c, LabelTensor.evalAt
      (fun C => ℓ' ((circleEquiv a d).symm C)) (mulSummand ℤ ℤ[ε] (ofMatching d) (ofMatching c)
        (ofMatching a) (f d c) (g c a)) := map_sum _ _ _
  have hr : KhovanovArc.leftMul (KhovanovArc.vertical n) (KhovanovArc.verticalState n)
      (coordinates f) (coordinates g) ⟨(a, d), ℓ'⟩ = ∑ h, ∑ v, coordinates f h * coordinates g v *
        KhovanovArc.leftCoeff (KhovanovArc.vertical n) (KhovanovArc.verticalState n) h v
          ⟨(a, d), ℓ'⟩ := rfl
  have h1 : ∀ (c : KhovanovArc.Matching n) (ℓ₁), ∑ v, coordinates f ⟨(c, d), ℓ₁⟩ *
      coordinates g v * KhovanovArc.leftCoeff (KhovanovArc.vertical n) (KhovanovArc.verticalState n)
        ⟨(c, d), ℓ₁⟩ v ⟨(a, d), ℓ'⟩ =
      ∑ ℓ₂, coordinates f ⟨(c, d), ℓ₁⟩ * coordinates g ⟨(a, c), ℓ₂⟩ *
        KhovanovArc.leftSurfaceCoeff (KhovanovArc.vertical n) (KhovanovArc.verticalState n) a c d
          ℓ₁ ℓ₂ ℓ' := fun c ℓ₁ => by
    refine (Fintype.sum_sigma _).trans ((Fintype.sum_eq_single (a, c) fun p hp => ?_).trans
      (Finset.sum_congr rfl fun ℓ₂ _ => by rw [KhovanovArc.leftCoeff_self]))
    refine Finset.sum_eq_zero fun ℓ₂ _ => mul_eq_zero_of_right _ (dif_neg ?_)
    rintro ⟨h1, h2, -⟩
    exact hp (Prod.ext h2.symm h1)
  have h2 : ∑ h, ∑ v, coordinates f h * coordinates g v *
        KhovanovArc.leftCoeff (KhovanovArc.vertical n) (KhovanovArc.verticalState n) h v
          ⟨(a, d), ℓ'⟩ = ∑ c, ∑ ℓ₁, ∑ ℓ₂, coordinates f ⟨(c, d), ℓ₁⟩ * coordinates g ⟨(a, c), ℓ₂⟩ *
        KhovanovArc.leftSurfaceCoeff (KhovanovArc.vertical n) (KhovanovArc.verticalState n) a c d
          ℓ₁ ℓ₂ ℓ' := by
    refine (Fintype.sum_sigma _).trans ((Fintype.sum_prod_type _).trans
      (Finset.sum_congr rfl fun c _ => (Fintype.sum_eq_single d fun d' hd => ?_).trans
        (Finset.sum_congr rfl fun ℓ₁ _ => h1 c ℓ₁)))
    refine Finset.sum_eq_zero fun ℓ₁ _ => Finset.sum_eq_zero fun v _ =>
      mul_eq_zero_of_right _ (dif_neg ?_)
    rintro ⟨-, -, h2⟩
    exact hd h2.symm
  rw [hl, hr, h2]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [evalAt_mulSummand]
  refine Fintype.sum_equiv ((circleEquiv c d).symm.arrowCongr (Equiv.refl Bool)) _ _ fun ℓ₁ =>
    Fintype.sum_equiv ((circleEquiv a c).symm.arrowCongr (Equiv.refl Bool)) _ _ fun ℓ₂ => ?_
  have h3 : ∀ (b b' : KhovanovArc.Matching n) (h : ArcAlgebra ℤ ℤ[ε] (ofMatching (n := n)))
      (ℓ : Circle (ofMatching b') (ofMatching b) → Bool), coordinates h ⟨(b, b'),
        (circleEquiv b b').symm.arrowCongr (Equiv.refl Bool) ℓ⟩ = LabelTensor.evalAt ℓ (h b' b) :=
    fun b b' h ℓ => by
      unfold coordinates
      congr 2
      funext C
      exact congrArg ℓ ((circleEquiv b b').apply_symm_apply C)
  rw [h3, h3]
  congr 2
  funext C
  exact congrArg ℓ' ((circleEquiv a d).symm_apply_apply C)

/-- **Khovanov's arc algebra** is the arc algebra of his Frobenius algebra for the crossingless
matchings. -/
def khovanovEquiv (n : ℕ) :
    ArcAlgebra ℤ ℤ[ε] (ofMatching (n := n)) ≃+* KhovanovArc.ArcAlgebra n where
  toFun := coordinates
  invFun x := fun c a => ∑ ℓ : Circle (ofMatching c) (ofMatching a) → Bool,
    (x : KhovanovArc.CoordinateVector n) ⟨(a, c), fun C => ℓ (circleEquiv a c C)⟩ •
      LabelTensor.pure ℓ
  left_inv f := by
    funext c a
    refine Eq.trans ?_ (LabelTensor.sum_evalAt_smul_pure (f c a))
    refine Finset.sum_congr rfl fun ℓ _ => congrArg (· • LabelTensor.pure ℓ) ?_
    refine congrArg (fun ℓ => LabelTensor.evalAt ℓ (f c a)) (funext fun C => ?_)
    exact congrArg ℓ ((circleEquiv a c).apply_symm_apply C)
  right_inv x := by
    funext v
    obtain ⟨⟨a, c⟩, ℓ'⟩ := v
    have h1 : ∀ ℓ : Circle (ofMatching c) (ofMatching a) → Bool, LabelTensor.evalAt
        (fun C => ℓ' ((circleEquiv a c).symm C)) (LabelTensor.pure ℓ) =
          if (fun C => ℓ' ((circleEquiv a c).symm C)) = ℓ then 1 else 0 := fun ℓ =>
      LabelTensor.evalAt_pure _ _
    have h2 : (fun C => ℓ' ((circleEquiv a c).symm (circleEquiv a c C))) = ℓ' :=
      funext fun C => congrArg ℓ' ((circleEquiv a c).symm_apply_apply C)
    refine (map_sum _ _ _).trans ((Fintype.sum_eq_single _ fun ℓ hℓ => ?_).trans
      ((map_smul _ _ _).trans ((congrArg _ ((h1 _).trans (if_pos rfl))).trans
        ((smul_eq_mul _ _).trans ((mul_one _).trans ?_)))))
    · exact (map_smul _ _ _).trans ((congrArg _ ((h1 _).trans (if_neg hℓ.symm))).trans (smul_zero _))
    · exact congrArg (fun ℓ => (x : KhovanovArc.CoordinateVector n) ⟨(a, c), ℓ⟩) h2
  map_mul' := coordinates_mul
  map_add' f g := funext fun v => map_add _ _ _

end Published2.ArcAlgebra
