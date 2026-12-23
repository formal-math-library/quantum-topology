/-
The signed rank-one lasagna algebra of the case `N = 1`.
-/
import Canon.Lemmas.KhovanovStudies.LasagnaOne.Parity
import Canon.Lemmas.Lasagna.ConstantTheory
import Canon.Lemmas.Lasagna.ShiftedTheory
import Mathlib.Algebra.Ring.NegOnePow

/-!
# The lasagna algebra of one pigment

With one pigment the value of a sphere is minus one, so a diagram with surface `Σ` multiplies its
labels and the sign whose exponent is half of `χ(Σ)` with the components of the input links less
those of the output link.

## Main definitions

* `KhovanovStudies.LasagnaOne.signExponent D`: the exponent of the sign of a diagram.
* `KhovanovStudies.LasagnaOne.signedTheory R`: the lasagna algebra.
-/

open scoped Manifold ContDiff DirectSum
open Metric AlgebraicTopology Lasagna
open Lasagna.ConstantTheory

noncomputable section

namespace KhovanovStudies.LasagnaOne

section Exponent

variable {ι : Type} [Fintype ι] {L : ι → SphereLink} {T : SphereLink}

/-- Half the Euler characteristic with the components of the inputs less those of the output. -/
def signExponent (D : Diagram L T) : ℤ :=
  (eulerCharacteristic D.surface.carrier + ∑ i, (componentCount (L i) : ℤ) - componentCount T) / 2

/-- Twice the exponent. -/
theorem two_mul_signExponent (D : Diagram L T) :
    2 * signExponent D =
      eulerCharacteristic D.surface.carrier + ∑ i, (componentCount (L i) : ℤ) -
        componentCount T := by
  obtain ⟨q, hq⟩ := even_eulerCharacteristic_add_componentCount D
  unfold signExponent
  omega

/-- Radial diagrams have exponent zero. -/
theorem signExponent_of_isRadial {K : SphereLink} {D : Diagram (fun _ : Unit => K) K}
    (hD : D.IsRadial) : signExponent D = 0 := by
  simp [signExponent, ShiftedTheory.eulerCharacteristic_of_isRadial hD]

/-- Diagrams isotopic rel boundary have one exponent. -/
theorem signExponent_isotopic {D D' : Diagram L T} (h : D.IsIsotopicRel D') :
    signExponent D' = signExponent D := by
  obtain ⟨-, F, -, -, -, -, hcar, -⟩ := h
  rw [signExponent, signExponent, eulerCharacteristic_eq_of_homeomorph
    (((F 1).toHomeomorph.image D.surface.carrier).trans (Homeomorph.setCongr hcar))]

/-- Diffeomorphic diagrams have one exponent. -/
theorem signExponent_carried {ι' : Type} [Fintype ι'] {L' : ι' → SphereLink} {T' : SphereLink}
    {D : Diagram L T} {D' : Diagram L' T'}
    {f : EuclideanSpace ℝ (Fin 4) ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ EuclideanSpace ℝ (Fin 4)} {e : ι ≃ ι'}
    {g : ι → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {g₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hG : IsCarriedTo f e g D.ball L D.surface D'.ball L' D'.surface)
    (hT : T.IsMappedTo g₀ T') : signExponent D' = signExponent D := by
  rw [signExponent, signExponent, componentCount_of_isMappedTo hT, ← e.sum_comp,
    ← eulerCharacteristic_eq_of_homeomorph
      ((f.toHomeomorph.image D.surface.carrier).trans (Homeomorph.setCongr hG.1)),
    Finset.sum_congr rfl fun i _ =>
      congrArg Nat.cast (componentCount_of_isMappedTo (hG.2.2.2.2.2.2 i))]

/-- Exponents add when a diagram is inserted. -/
theorem signExponent_insertion {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] {L₁ : ι₁ → SphereLink}
    {L₂ : ι₂ → SphereLink} {K : SphereLink} (D₁ : Diagram L₁ K)
    (D₂ : Diagram (fun i : Option ι₂ => i.elim K L₂) T) (D : Diagram (Sum.elim L₁ L₂) T)
    (h : IsInsertion D₁ D₂.ball D₂.surface D.ball D.surface) :
    signExponent D = signExponent D₂ + signExponent D₁ := by
  have h₀ := two_mul_signExponent D
  have h₁ := two_mul_signExponent D₁
  have h₂ := two_mul_signExponent D₂
  rw [ShiftedTheory.eulerCharacteristic_insertion D₁ D₂ D h, Fintype.sum_sum_type] at h₀
  rw [Fintype.sum_option] at h₂
  simp only [Sum.elim_inl, Sum.elim_inr] at h₀
  simp only [Option.elim_none, Option.elim_some] at h₂
  omega

end Exponent

variable (R : Type) [CommRing R]

/-- The sign with an exponent, in the coefficients. -/
def signOf (n : ℤ) : R := ((Int.negOnePow n : ℤ) : R)

/-- Exponents add. -/
theorem signOf_add (m n : ℤ) : signOf R (m + n) = signOf R m * signOf R n := by
  simp [signOf, Int.negOnePow_add]

/-- The exponent zero. -/
theorem signOf_zero : signOf R 0 = 1 := by
  simp [signOf]

/-- Exponents of one parity have one sign. -/
theorem signOf_eq_iff_even_sub {m n : ℤ} (h : Even (m - n)) : signOf R m = signOf R n := by
  rw [signOf, signOf, (Int.negOnePow_eq_iff m n).2 h]

/-- A sign is its own inverse. -/
theorem signOf_mul_self (n : ℤ) : signOf R n * signOf R n = 1 := by
  rw [← signOf_add, signOf_eq_iff_even_sub R (n := 0) ⟨n, by ring⟩, signOf_zero]

/-- An element in the sum of bidegrees, moved to bidegree zero, after a factor. -/
theorem of_scalar_mul_prod {ι : Type} [Fintype ι] {d : ι → ℤ × ℤ} {q : ℤ × ℤ} (hq : q = ∑ i, d i)
    (s : R) (v : ∀ i, Line R (d i)) :
    DirectSum.of (Line R) q (scalar R q (s * ∏ i, coefficient R (d i) (v i))) =
      DirectSum.of (Line R) 0 (scalar R 0 (s * ∏ i, coefficient R (d i) (v i))) := by
  rcases eq_or_ne q 0 with rfl | hne
  · rfl
  · simp [prod_coefficient_eq_zero hq hne v]

/-- The product of the labels with the sign of the diagram. -/
def signedProduct {ι : Type} [Fintype ι] {L : ι → SphereLink} {T : SphereLink} (D : Diagram L T)
    (d : ι → ℤ × ℤ) :
    MultilinearMap R (fun i => Line R (d i)) (Line R (D.surface.degree 1 d)) :=
  (scalar R (D.surface.degree 1 d)).compMultilinearMap
    (signOf R (signExponent D) •
      (MultilinearMap.mkPiAlgebra R _ R).compLinearMap fun i => coefficient R (d i))

/-- Its value. -/
theorem signedProduct_apply {ι : Type} [Fintype ι] {L : ι → SphereLink} {T : SphereLink}
    (D : Diagram L T) (d : ι → ℤ × ℤ) (v : ∀ i, Line R (d i)) :
    signedProduct R D d v = scalar R (D.surface.degree 1 d)
      (signOf R (signExponent D) * ∏ i, coefficient R (d i) (v i)) := by
  simp [signedProduct, ← map_smul]

/-- The lasagna algebra with rank one in bidegree `0` on every link, a diagram multiplying the
labels and its sign. -/
def signedTheory : Theory.{0} R 1 where
  space _ p := ModuleCat.of R (Line R p)
  transport _ _ _ _ _ p := LinearEquiv.refl R _
  transport_refl' _ _ _ _ _ := rfl
  transport_trans' _ _ _ _ _ _ _ _ _ _ _ _ _ := rfl
  evaluate D d := signedProduct R D d
  evaluate_isotopic' := by
    intro ι _ _ L T D D' h d v
    simp only [signedProduct_apply]
    rw [of_scalar_mul_prod R (degree_one _ d), of_scalar_mul_prod R (degree_one _ d),
      signExponent_isotopic h]
  evaluate_natural' := by
    intro ι ι' _ _ _ _ L L' T T' D D' f e g g₀ hG _ _ _ hg₀ hT d d' v v' h
    have hc : ∀ i, coefficient R (d' (e i)) (v' (e i)) = coefficient R (d i) (v i) := fun i => by
      have := congrArg (totalCoefficient R) (h i)
      rwa [totalCoefficient_of, totalCoefficient_of] at this
    have hprod : ∏ i, coefficient R (d' i) (v' i) = ∏ i, coefficient R (d i) (v i) :=
      (e.prod_comp _).symm.trans (Finset.prod_congr rfl fun i _ => hc i)
    simp only [signedProduct_apply, LinearEquiv.refl_apply]
    by_cases hd : ∀ i, d i = 0
    swap
    · obtain ⟨i, hi⟩ := not_forall.1 hd
      rw [hprod, Finset.prod_eq_zero (Finset.mem_univ i) (coefficient_of_ne R hi (v i))]
      simp
    rw [koszulSign_eq_one fun i j _ _ => by simp [hd i], Units.val_one, one_smul,
      of_scalar_mul_prod R (degree_one _ d), of_scalar_mul_prod R (degree_one _ d'),
      signExponent_carried hG hT, hprod]
  evaluate_radial' := by
    intro K D hD p x
    simp only [signedProduct_apply]
    rw [signExponent_of_isRadial hD, signOf_zero, one_mul,
      of_scalar_prod (degree_one _ _) fun _ : Unit => x]
    simp only [Fintype.univ_ofSubsingleton, Finset.prod_singleton]
    rcases eq_or_ne p 0 with rfl | hp
    · rw [scalar_coefficient]
    · rw [coefficient_of_ne R hp, ← scalar_coefficient R p x, coefficient_of_ne R hp]
      simp
  evaluate_comp' := by
    intro ι₁ ι₂ _ _ _ _ L₁ L₂ K T D₁ D₂ D h d₁ d₂ v₁ v₂
    simp only [signedProduct_apply]
    rw [of_scalar_mul_prod R (degree_one _ _), of_scalar_mul_prod R (degree_one _ _),
      signExponent_insertion D₁ D₂ D h, signOf_add]
    congr 2
    rw [Fintype.prod_sum_type, Fintype.prod_option]
    simp only [Option.elim_none, Option.elim_some, Sum.elim_inl, Sum.elim_inr]
    have hin : coefficient R (D₁.surface.degree 1 d₁) (scalar R (D₁.surface.degree 1 d₁)
        (signOf R (signExponent D₁) * ∏ i, coefficient R (d₁ i) (v₁ i))) =
        signOf R (signExponent D₁) * ∏ i, coefficient R (d₁ i) (v₁ i) := by
      rcases eq_or_ne (D₁.surface.degree 1 d₁) 0 with h0 | hne
      · rw [h0]
        exact coefficient_scalar R _
      · simp [prod_coefficient_eq_zero (degree_one D₁.surface d₁) hne v₁]
    refine Eq.trans ?_ (congrArg (fun z => signOf R (signExponent D₂) * (z * _)) hin.symm)
    simp only [mul_assoc]
    rfl

end KhovanovStudies.LasagnaOne

end
