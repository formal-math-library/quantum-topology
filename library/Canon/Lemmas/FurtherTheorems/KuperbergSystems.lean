import Canon.Lemmas.Supplements.Kuperberg.TypedSystem
import Canon.Lemmas.Kuperberg.ExistsIntegrals
import Canon.Lemmas.Kuperberg.ObjectBridge

/-!
# The system of integrals in Kuperberg's rule

Kuperberg's rule for a framed Heegaard diagram starts with a system of integrals and cointegrals of
the Hopf object.  Two systems differ by an isomorphism of their types, and a diagram has as many
lower as upper circles, so its scalars are the same for all systems.  For the Hopf object of a
finite-dimensional Hopf algebra they are the scalars of the rule for Hopf algebras.

## Main results

* `Kuperberg.TypedIntegrals.isDiagramValue_iff`, `Kuperberg.TypedIntegrals.isFramedValue_iff`: the
  system of integrals does not matter.
* `Kuperberg.TypedIntegrals.isDiagramValue_iff_isFramedValue`,
  `Kuperberg.TypedIntegrals.isFramedValue_iff_isFramedManifoldValue`: Hopf algebras.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

universe w v u

namespace Kuperberg.TypedIntegrals

section Pow

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {H L L' : C}

/-- The isomorphism of tensor powers given by an isomorphism of objects. -/
def powIso (u : L ≅ L') : (n : ℕ) → (tensorPow L n ≅ tensorPow L' n)
  | 0 => Iso.refl _
  | n + 1 => u ⊗ᵢ powIso u n

/-- A multiple of the identity of a tensor power is carried to the same multiple. -/
theorem powIso_inv_smul_hom [Preadditive C] {k : Type*} [Semiring k] [Linear k C] (u : L ≅ L')
    {n m : ℕ} (h : n = m) (z : k) :
    (powIso u n).inv ≫ (z • eqToHom (congrArg (tensorPow L) h)) ≫ (powIso u m).hom =
      z • eqToHom (congrArg (tensorPow L') h) := by
  subst h
  simp

end Pow

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {H : C} [HopfObj H] {L L' : C}

section Carried

variable {X : Type w} (u : L ≅ L')

/-- The morphism of the lower circles for cointegrals that are carried along an isomorphism. -/
theorem lowerHom_inv_comp (e : ℤ → (L ⟶ H)) (f : X → (H ⟶ H)) (lower : List (ℤ × List X)) :
    lowerHom (fun m => u.inv ≫ e m) f lower = (powIso u _).inv ≫ lowerHom e f lower := by
  induction lower with
  | nil => exact (Category.id_comp _).symm
  | cons c cs ih =>
    show ((u.inv ≫ e c.1) ≫ _ ⊗ₘ _) ≫ _ = (u.inv ⊗ₘ (powIso u _).inv) ≫ (_ ⊗ₘ _) ≫ _
    rw [ih, Category.assoc, tensorHom_comp_tensorHom_assoc]

/-- The morphism of the upper circles for integrals that are carried along an isomorphism. -/
theorem upperHom_comp_hom (i : ℤ → (H ⟶ L)) (upper : List (ℤ × List X)) :
    upperHom (fun m => i m ≫ u.hom) upper = upperHom i upper ≫ (powIso u _).hom := by
  induction upper with
  | nil => exact (Category.comp_id _).symm
  | cons c cs ih =>
    show _ ≫ (_ ≫ i c.1 ≫ u.hom ⊗ₘ _) = (_ ≫ (_ ⊗ₘ _)) ≫ (u.hom ⊗ₘ (powIso u _).hom)
    rw [ih, Category.assoc, tensorHom_comp_tensorHom, Category.assoc]

variable {u} {P : TypedIntegrals H L} {Q : TypedIntegrals H L'}
  (hr : Q.rightIntegral = P.rightIntegral ≫ u.hom)
  (he : Q.rightCointegral = u.inv ≫ P.rightCointegral)

include hr he

/-- The phase element is the same. -/
theorem IsPhase.of_iso {a : 𝟙_ C ⟶ H} (h : P.IsPhase a) : Q.IsPhase a := by
  rw [IsPhase, hr, he, whiskerLeft_comp, Category.assoc, reassoc_of% show _ = _ from h,
    ← whisker_exchange, leftUnitor_inv_naturality_assoc, ← whiskerLeft_comp_assoc]
  simp

/-- The dual phase element is the same. -/
theorem IsDualPhase.of_iso {α : H ⟶ 𝟙_ C} (h : P.IsDualPhase α) : Q.IsDualPhase α := by
  rw [IsDualPhase, hr, he, whiskerLeft_comp, Category.assoc, reassoc_of% show _ = _ from h,
    whisker_exchange_assoc, leftUnitor_naturality_assoc]
  simp

/-- The contraction of a diagram is carried along the isomorphism of the types. -/
theorem contraction_of_iso [DecidableEq X] (a : 𝟙_ C ⟶ H) (α : H ⟶ 𝟙_ C) (f : X → (H ⟶ H))
    (lower upper : List (ℤ × List X))
    (h : (lower.flatMap Prod.snd).Perm (upper.flatMap Prod.snd)) :
    Q.contraction a α f lower upper h =
      (powIso u _).inv ≫ P.contraction a α f lower upper h ≫ (powIso u _).hom := by
  have h1 : Q.twistedIntegral a = fun m => P.twistedIntegral a m ≫ u.hom :=
    funext fun m => by simp only [twistedIntegral, hr, Category.assoc]
  have h2 : Q.twistedCointegral α = fun m => u.inv ≫ P.twistedCointegral α m :=
    funext fun m => by simp only [twistedCointegral, he, Category.assoc]
  rw [contraction, contraction, h1, h2, lowerHom_inv_comp, upperHom_comp_hom]
  simp only [Category.assoc]

end Carried

/-- A right integral `r` and a right cointegral `e` with `r ∘ e = 1` belong to a system of
integrals, if the antipode is invertible. -/
theorem exists_integrals [IsIso (𝒮 : H ⟶ H)] {r : H ⟶ 𝟙_ C} {e : 𝟙_ C ⟶ H}
    (hr : Δ ≫ r ▷ H ≫ (λ_ H).hom = r ≫ η) (he : (λ_ H).inv ≫ e ▷ H ≫ μ = ε ≫ e)
    (h : e ≫ r = 𝟙 (𝟙_ C)) :
    ∃ Q : Integrals H, Q.rightIntegral = r ∧ Q.rightCointegral = e := by
  obtain ⟨Q, ⟨h1, h2⟩, -⟩ := Supplements.TypedSystem.existsUnique_system (λ_ (𝟙_ C))
    (by rw [← cancel_epi (λ_ H).inv]; simpa [← unitors_equal] using he)
    (by rw [← cancel_mono (λ_ H).hom]; simpa [← unitors_inv_equal] using hr) h
  obtain ⟨Q, rfl⟩ := Integrals.typed_bijective.2 Q
  exact ⟨Q, h1, h2⟩

open scoped Manifold ContDiff

variable [Preadditive C] {k : Type*} [Field k] [Linear k C]
  {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace B M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
  {g : ℕ} {H₁ H₂ : Set M} {α β : Fin g → Circle → M} {z : k}

/-- The scalars of a framed Heegaard diagram for one system of integrals are scalars for every
other one. -/
theorem isDiagramValue_of_isDiagramValue (P : TypedIntegrals H L) (Q : TypedIntegrals H L')
    (h : Integrals.IsDiagramValue P k o F H₁ H₂ α β z) :
    Integrals.IsDiagramValue Q k o F H₁ H₂ α β z := by
  obtain ⟨u, ⟨hr, -, he, -⟩, -⟩ := Supplements.TypedSystem.existsUnique_iso P Q
  obtain ⟨hc, hb, hF, c, lower, upper, n, t, σ, hcode, hσ,
    a, α', S, T, el, mu, s, ha, hα, hS, hT, hel, hmu, hs, hp, hz⟩ := h
  refine ⟨hc, hb, hF, c, lower, upper, n, t, σ, hcode, ?_, a, α', S, T, el, mu, s, ha.of_iso hr he,
    hα.of_iso hr he, hS, hT, hel, hmu, hs, hp, ?_⟩
  · have h1 := BraidedCategory.braiding_naturality u.inv u.inv
    rw [hσ] at h1
    rw [← cancel_mono (u.inv ⊗ₘ u.inv), ← h1]
    simp
  · rw [contraction_of_iso hr he, hz]
    exact powIso_inv_smul_hom u (by simp) _

/-- **The system of integrals does not matter**: the scalars of a framed Heegaard diagram are the
same for all systems of integrals of the Hopf object, of any types. -/
theorem isDiagramValue_iff (P : TypedIntegrals H L) (Q : TypedIntegrals H L') :
    Integrals.IsDiagramValue P k o F H₁ H₂ α β z ↔ Integrals.IsDiagramValue Q k o F H₁ H₂ α β z :=
  ⟨isDiagramValue_of_isDiagramValue P Q, isDiagramValue_of_isDiagramValue Q P⟩

/-- The values of Kuperberg's invariant of a framed 3-manifold are the same for all systems of
integrals of the Hopf object, of any types. -/
theorem isFramedValue_iff (P : TypedIntegrals H L) (Q : TypedIntegrals H L') :
    P.IsFramedValue k o F z ↔ Q.IsFramedValue k o F z := by
  simp only [IsFramedValue, isDiagramValue_iff P Q]

section HopfAlgebra

open Hopf

variable {k : Type u} [Field k] {A : Type u} [Ring A] [HopfAlgebra k A] [Module.Finite k A] {z : k}

/-- A normalised pair of right integrals of a Hopf algebra belongs to a system of integrals of its
Hopf object. -/
theorem exists_integrals_fgObject (P : IntegralPair k A) : ∃ Q : Integrals (fgObject k A).X,
    Q.rightIntegral = fgForm P.integral ∧ Q.rightCointegral = fgVector P.cointegral := by
  obtain ⟨Q₀⟩ := nonempty_integrals k A
  have := Supplements.TypedSystem.isIso_antipode Q₀.typed
  exact exists_integrals ((comul_fgForm_whiskerRight_iff _).2 P.isRightIntegralOn)
    ((fgVector_whiskerRight_mul_iff _).2 P.isRightIntegral)
    ((fgVector_comp_fgForm_eq_id_iff _ _).2 P.integral_cointegral)

/-- **Kuperberg's rule for Hopf objects and for Hopf algebras.**  For every system of integrals of
the Hopf object of a finite-dimensional Hopf algebra `A`, of any type, the scalars of a framed
Heegaard diagram are those of the rule for `A`. -/
theorem isDiagramValue_iff_isFramedValue {L : FGModuleCat.{u} k}
    (P : TypedIntegrals (fgObject k A).X L) :
    Integrals.IsDiagramValue P k o F H₁ H₂ α β z ↔
      Kuperberg.IsFramedValue k A o F H₁ H₂ α β z := by
  constructor
  · intro h
    obtain ⟨Q⟩ := nonempty_integrals k A
    exact ((isDiagramValue_iff P Q.typed).1 h).isFramedValue_fg Q
  · rintro ⟨hc, hb, P₀, m, b, c, lower, upper, n, t, el, mu, hcode, hel, hmu, hz⟩
    obtain ⟨Q, hr, he⟩ := exists_integrals_fgObject P₀
    have hH := isHeegaardCode_of_isFramedHeegaardCode hcode
    exact (isDiagramValue_iff P Q.typed).2 (Integrals.isDiagramValue_iff.2
      ⟨hc, hb, c, lower, upper, n, t, hcode, (Integrals.isCodeValue_fg_iff hr he b lower upper n t
        hH.count_lower hH.count_upper z).2 ⟨el, mu, hel, hmu, hz⟩⟩)

/-- For every system of integrals of the Hopf object of a finite-dimensional Hopf algebra `A`, of
any type, the values of a framed 3-manifold are those of the invariant for `A`. -/
theorem isFramedValue_iff_isFramedManifoldValue {L : FGModuleCat.{u} k}
    (P : TypedIntegrals (fgObject k A).X L) :
    P.IsFramedValue k o F z ↔ IsFramedManifoldValue k A o F z := by
  obtain ⟨Q⟩ := nonempty_integrals k A
  refine (isFramedValue_iff P Q.typed).trans (Integrals.isFramedValue_iff.trans ?_)
  simp only [isDiagramValue_iff_isFramedValue]
  refine exists_congr fun F' => exists_congr fun g => exists_congr fun H₁ => exists_congr fun H₂ =>
    exists_congr fun α => exists_congr fun β => (and_iff_right_of_imp ?_).symm
  rintro ⟨-, -, -, -, _, _, _, _, _, _, _, _, _, _, h, -⟩
  exact (isHeegaardCode_of_isFramedHeegaardCode h).1

end HopfAlgebra

end Kuperberg.TypedIntegrals
