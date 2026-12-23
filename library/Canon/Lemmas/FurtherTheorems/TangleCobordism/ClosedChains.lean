import Canon.Lemmas.FurtherTheorems.TangleCobordism.FactorMatrices

/-!
# The chains of a union of two marked tangle diagrams
-/

noncomputable section

open MatrixFactorization

namespace FurtherTheorems.TangleCobordism

section chains

open KhovanovRozansky LinkMarking MvPolynomial TangleMovie

variable {a b : ℕ} {ε : Fin a ⊕ Fin b → Bool} {n : ℕ} {D : MarkedCode ε}

variable (n D) in
/-- A choice of a basis element in the mirror image of every tensor factor. -/
abbrev MirrorIndex : Type := ∀ r : D.Position, FactorGen n (mirrorKind (D.kind r))

/-- The operator on chains that changes one choice at a time by matrices. -/
def changeChain (ρ : ZMod 2 × ZMod 2)
    (M : ∀ r : D.Position, FactorGen n (D.kind r) → FactorGen n (D.kind r) →
      MvPolynomial D.Mark ℚ) : D.Chain n →ₗ[MvPolynomial D.Mark ℚ] D.Chain n :=
  (Finsupp.linearEquivFunOnFinite _ _ _).symm.toLinearMap ∘ₗ
    changeOne (passingSign (placeOrder D.positionEquiv) (fun r => bidegree n (D.kind r)) ρ) M ∘ₗ
      (Finsupp.linearEquivFunOnFinite _ _ _).toLinearMap

theorem changeChain_apply (ρ : ZMod 2 × ZMod 2)
    (M : ∀ r : D.Position, FactorGen n (D.kind r) → FactorGen n (D.kind r) →
      MvPolynomial D.Mark ℚ) (v : D.Chain n) :
    ⇑(changeChain ρ M v) = changeOne (passingSign (placeOrder D.positionEquiv)
      (fun r => bidegree n (D.kind r)) ρ) M ⇑v := rfl

end chains

section closure

open KhovanovRozansky LinkMarking MvPolynomial TangleMovie

variable {a b : ℕ} {ε : Fin a ⊕ Fin b → Bool} {X : Σ P : Diagram.PD, P.Orientation}
  {D₀ D₁ : MarkedCode ε} {m : LinkMarking X}

/-- The kinds of the factors of two marked tangle diagrams, the first one as its mirror image. -/
abbrev jointKind : D₀.Position ⊕ D₁.Position → Bool ⊕ (Unit ⊕ Unit)
  | .inl r => mirrorKind (D₀.kind r)
  | .inr r => D₁.kind r

/-- The order of the factors of a union: those of the inside first. -/
def unionOrder (D₀ D₁ : MarkedCode ε) :
    D₀.Position ⊕ D₁.Position → D₀.Position ⊕ D₁.Position → ZMod 2 :=
  jointOrder (opposite (placeOrder D₀.positionEquiv)) (placeOrder D₁.positionEquiv)

theorem isOrder_unionOrder : IsOrder (unionOrder D₀ D₁) :=
  (isOrder_placeOrder _).opposite.joint (isOrder_placeOrder _)

/-- The signs of the grading on chains. -/
def gradingChain {n : ℕ} (ρ : ZMod 2 × ZMod 2) :
    D₁.Chain n →ₗ[MvPolynomial (D₁.Mark) ℚ] D₁.Chain n :=
  (Finsupp.linearEquivFunOnFinite _ _ _).symm.toLinearMap ∘ₗ
    LinearMap.pi (fun γ =>
      gradingSign (fun r : D₁.Position => bidegree n (D₁.kind r)) ρ γ • LinearMap.proj γ) ∘ₗ
      (Finsupp.linearEquivFunOnFinite _ _ _).toLinearMap

theorem gradingChain_apply {n : ℕ} (ρ : ZMod 2 × ZMod 2) (v : D₁.Chain n)
    (γ : D₁.Index n) :
    gradingChain ρ v γ =
      gradingSign (fun r : D₁.Position => bidegree n (D₁.kind r)) ρ γ • v γ := rfl

namespace ClosureDatum

variable (c : ClosureDatum D₀ D₁ m) (n : ℕ)

theorem kind_symm : ∀ q, m.kind (c.factor.symm q) = jointKind q
  | .inl r => c.kind₀ r
  | .inr r => c.kind₁ r

/-- The basis elements of a tensor factor of the union. -/
def genEquiv (q : D₀.Position ⊕ D₁.Position) :
    FactorGen n (m.kind (c.factor.symm q)) ≃ FactorGen n (jointKind q) :=
  Equiv.cast (congrArg (FactorGen n) (c.kind_symm q))

/-- The basis of the complex of the union by choices of basis elements in the outside and in the
inside. -/
def indexEquiv : m.Index n ≃ ∀ q : D₀.Position ⊕ D₁.Position, FactorGen n (jointKind q) :=
  matchIndex c.factor (c.genEquiv n)

theorem exists_sign :
    ∃ ε : (∀ q : D₀.Position ⊕ D₁.Position, FactorGen n (jointKind q)) → ℤ,
      (∀ δ, ε δ * ε δ = 1) ∧ ∀ (ρ : ZMod 2 × ZMod 2)
        (M : ∀ r, FactorGen n (m.kind r) → FactorGen n (m.kind r) → MvPolynomial m.MarkVar ℚ),
        (∀ r x y, M r x y ≠ 0 → bidegree n (m.kind r) x + bidegree n (m.kind r) y = ρ) →
        ∀ (v : m.Index n → MvPolynomial m.MarkVar ℚ) δ,
          ε δ • changeOne (passingSign (placeOrder m.positionEquiv)
              (fun r => bidegree n (m.kind r)) ρ) M v ((c.indexEquiv n).symm δ) =
            changeOne (passingSign (unionOrder D₀ D₁)
                (fun q => bidegree n (jointKind q)) ρ)
              (fun q x y => M (c.factor.symm q) ((c.genEquiv n q).symm x)
                ((c.genEquiv n q).symm y))
              (fun δ => ε δ • v ((c.indexEquiv n).symm δ)) δ := by
  obtain ⟨ε, h₁, h₂⟩ := exists_reorder c.factor (c.genEquiv n)
    (isOrder_placeOrder m.positionEquiv)
    (isOrder_unionOrder (D₀ := D₀) (D₁ := D₁))
    (p := fun r => bidegree n (m.kind r)) (p' := fun q => bidegree n (jointKind q))
    fun q x => bidegree_cast n (c.kind_symm q) x
  exact ⟨ε, h₁, fun ρ M hM v δ => h₂ _ _ ρ M hM v δ⟩

/-- The signs of the reordering of the factors of the union. -/
def sign : (∀ q : D₀.Position ⊕ D₁.Position, FactorGen n (jointKind q)) → ℤ :=
  (c.exists_sign n).choose

theorem sign_mul_self (δ : ∀ q : D₀.Position ⊕ D₁.Position, FactorGen n (jointKind q)) :
    c.sign n δ * c.sign n δ = 1 :=
  (c.exists_sign n).choose_spec.1 δ

/-- The chains of the union as functions of a choice in the outside and in the inside. -/
def chainEquiv : m.Chain n ≃ₗ[MvPolynomial m.MarkVar ℚ]
    ((∀ q : D₀.Position ⊕ D₁.Position, FactorGen n (jointKind q)) → MvPolynomial m.MarkVar ℚ) where
  toFun v δ := c.sign n δ • v ((c.indexEquiv n).symm δ)
  map_add' v w := by
    funext δ
    simp only [Finsupp.add_apply, smul_add, Pi.add_apply]
  map_smul' x v := by
    funext δ
    simp only [Finsupp.smul_apply, RingHom.id_apply, Pi.smul_apply, smul_comm x]
  invFun F := Finsupp.equivFunOnFinite.symm fun γ =>
    c.sign n (c.indexEquiv n γ) • F (c.indexEquiv n γ)
  left_inv v := by
    refine Finsupp.ext fun γ => ?_
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Equiv.symm_apply_apply, smul_smul,
      sign_mul_self, one_smul]
  right_inv F := by
    funext δ
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Equiv.apply_symm_apply, smul_smul,
      sign_mul_self, one_smul]

theorem chainEquiv_apply (v : m.Chain n)
    (δ : ∀ q : D₀.Position ⊕ D₁.Position, FactorGen n (jointKind q)) :
    c.chainEquiv n v δ = c.sign n δ • v ((c.indexEquiv n).symm δ) := rfl

/-- Changes of one choice in the union. -/
theorem chainEquiv_changeOne {ρ : ZMod 2 × ZMod 2}
    {M : ∀ r, FactorGen n (m.kind r) → FactorGen n (m.kind r) → MvPolynomial m.MarkVar ℚ}
    (hM : ∀ r x y, M r x y ≠ 0 → bidegree n (m.kind r) x + bidegree n (m.kind r) y = ρ)
    {v w : m.Chain n} (h : ⇑w = changeOne (passingSign (placeOrder m.positionEquiv)
      (fun r => bidegree n (m.kind r)) ρ) M ⇑v) :
    c.chainEquiv n w = changeOne (passingSign (unionOrder D₀ D₁)
        (fun q => bidegree n (jointKind q)) ρ)
      (fun q x y => M (c.factor.symm q) ((c.genEquiv n q).symm x) ((c.genEquiv n q).symm y))
      (c.chainEquiv n v) := by
  funext δ
  rw [chainEquiv_apply, h]
  exact (c.exists_sign n).choose_spec.2 ρ M hM v δ

end ClosureDatum

end closure

end FurtherTheorems.TangleCobordism
