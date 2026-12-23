import Canon.Lemmas.GeometricCanonicalBasis.CommutativeClasses
import Canon.Lemmas.GeometricCanonicalBasis.ConstantClasses
import Canon.Lemmas.GeometricCanonicalBasis.PolynomialClasses

/-!
# Polynomials in the classes of lines

Let `f` be a family of lines on a scheme `X` and `p : X ⟶ S` a morphism. The polynomials in the
classes of these lines give morphisms from the constant sheaf of `S` to the shifts of the direct
image of the constant sheaf of `X`.
-/

universe u

open CategoryTheory AlgebraicGeometry MvPolynomial

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

open AdicComplex

namespace LineClass

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] {ι : Type} [Fintype ι] (c : LineClass ℓ k ι)
  {S X Y : Scheme.{u}} (t : X ⟶ Spec (.of k)) (p : X ⟶ S) {m n : ℕ}
  (f : Fin n → Matrix ι ι Γ(X, ⊤))

/-- The polynomials in the classes of a family of lines act on the direct image of the constants. -/
theorem exists_lineAction : ∃ φ : MvPolynomial (Fin n) (PadicAlgCl ℓ) →ₗ[PadicAlgCl ℓ]
    ∀ i : ℤ, ShiftedHom (constant ℓ S) (direct ℓ p) i,
      φ 1 = Pi.single 0 (ShiftedHom.mk₀ (0 : ℤ) rfl (constantUnit ℓ p)) ∧
      ∀ a g (i j : ℤ) (e : 2 + i = j),
        (φ g i).comp ((c.cls t (f a)).map (pushforward ℓ p)) e = φ (MvPolynomial.X a * g) j :=
  exists_polynomialAction (fun a => (c.cls t (f a)).map (pushforward ℓ p)) (fun a b => by
    rw [← ShiftedHom.map_comp, ← ShiftedHom.map_comp, comp_comm_constant]) _

/-- The morphisms that belong to the polynomials in the classes of a family of lines. -/
noncomputable def lineAction : MvPolynomial (Fin n) (PadicAlgCl ℓ) →ₗ[PadicAlgCl ℓ]
    ∀ i : ℤ, ShiftedHom (constant ℓ S) (direct ℓ p) i :=
  (c.exists_lineAction t p f).choose

/-- The polynomial `1` gives the map from the constants to their direct image. -/
theorem lineAction_one :
    c.lineAction t p f 1 = Pi.single 0 (ShiftedHom.mk₀ (0 : ℤ) rfl (constantUnit ℓ p)) :=
  (c.exists_lineAction t p f).choose_spec.1

/-- Multiplication by a variable is composition with the class of the line. -/
theorem lineAction_comp (a : Fin n) (g : MvPolynomial (Fin n) (PadicAlgCl ℓ)) {i j : ℤ}
    (e : 2 + i = j) : (c.lineAction t p f g i).comp ((c.cls t (f a)).map (pushforward ℓ p)) e =
      c.lineAction t p f (MvPolynomial.X a * g) j :=
  (c.exists_lineAction t p f).choose_spec.2 a g i j e

/-- Restriction to a scheme over `X`. -/
theorem lineAction_directMap {q : Y ⟶ S} (g : Y ⟶ X) (w : g ≫ p = q) (hf : ∀ a, IsLine (f a))
    (P : MvPolynomial (Fin n) (PadicAlgCl ℓ)) (i : ℤ) :
    c.lineAction t p f P i ≫ (directMap g w)⟦i⟧' =
      c.lineAction (g ≫ t) q (fun a => (f a).map g.appTop.hom) P i := by
  have h := comp_polynomialAction (φ := c.lineAction t p f) (φ' := c.lineAction (g ≫ t) q _)
    (fun a P i j e => c.lineAction_comp t p f a P e)
    (fun a P i j e => c.lineAction_comp (g ≫ t) q (fun a => (f a).map g.appTop.hom) a P e) id
    (directMap g w) (fun a => ?_) (fun i => ?_) P i
  · rwa [rename_id_apply] at h
  · rw [map_directMap, c.pullbackClass_cls g t (hf a)]
    rfl
  · rw [lineAction_one, lineAction_one]
    obtain rfl | hi := eq_or_ne i 0
    · rw [Pi.single_eq_same, Pi.single_eq_same, ← ShiftedHom.comp_mk₀ _ 0 rfl,
        ShiftedHom.mk₀_comp_mk₀, constantUnit_directMap]
    · rw [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi, Limits.zero_comp]

/-- The morphisms that belong to a polynomial with renamed variables. -/
theorem lineAction_rename (σ : Fin m → Fin n) (P : MvPolynomial (Fin m) (PadicAlgCl ℓ)) :
    c.lineAction t p f (rename σ P) = c.lineAction t p (f ∘ σ) P := by
  funext i
  have h := comp_polynomialAction
    (φ := c.lineAction t p f ∘ₗ (rename σ).toLinearMap) (φ' := c.lineAction t p (f ∘ σ))
    (x := fun a => (c.cls t (f (σ a))).map (pushforward ℓ p))
    (x' := fun a => (c.cls t (f (σ a))).map (pushforward ℓ p)) (fun a g i j e => ?_)
    (fun a g i j e => c.lineAction_comp t p _ a g e) id (𝟙 _) (fun a => ?_)
    (fun i => ?_) P i
  · rwa [rename_id_apply, CategoryTheory.Functor.map_id, Category.comp_id] at h
  · simpa using c.lineAction_comp t p f (σ a) (rename σ g) e
  · rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
    rfl
  · simp [lineAction_one]

end LineClass

end ComparisonTheorems.GeometricCanonicalBasis
