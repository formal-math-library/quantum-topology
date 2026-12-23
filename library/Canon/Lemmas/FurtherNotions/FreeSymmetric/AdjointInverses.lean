/-
Values of paragraphs in which the formal inverses of the identity symbols are read as arbitrary
adjoint inverses of the identities.
-/
import Canon.Lemmas.Bicategory.FreeSymmetric.Tautological

/-!
# Arbitrary adjoint inverses of the identity 1-cells

A model of a presentation reads the formal inverse `I_u*` of an identity symbol as the identity,
with the unitors for its unit and counit. Here `I_u*` is read as any 1-cell `j u`, and `η`, `ε` as
any invertible unit `𝟙 ≅ 𝟙 ≫ j u` and counit `j u ≫ 𝟙 ≅ 𝟙`.

* `SymMonBicat.evalSymbol₂Adj`: the values of the symbols of Table 2.5 in this reading.
* `SymMonBicat.evalSymbol₂Adj_eq`: if the unit and counit satisfy the triangle identity, these are
  the values that the isomorphisms `𝟙 ≅ j u` induce.
* `SymmetricMonoidalPresentation.forall_model_iff_forall_idInv`,
  `SymmetricMonoidalPresentation.forall_model_iff_forall_adjoint`: two paragraphs have the same
  value in every model exactly when they have the same value under all values of the generators
  and all 1-cells isomorphic to the identities, or all adjoint inverses of the identities, for
  which the relations hold.
-/

universe w v u₁ u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory

namespace SymMonBicat

variable (N : SymMonBicat.{w, v, u₁}) {G₀ : Type u} (o : G₀ → N.carrier)
  {j : ∀ a : FreeMonoidalCategory G₀, N.evalWord o a ⟶ N.evalWord o a}
  (η : ∀ a : FreeMonoidalCategory G₀, 𝟙 (N.evalWord o a) ≅ 𝟙 (N.evalWord o a) ≫ j a)
  (ε : ∀ a : FreeMonoidalCategory G₀, j a ≫ 𝟙 (N.evalWord o a) ≅ 𝟙 (N.evalWord o a))
  {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  (m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (N.evalWord o a ⟶ N.evalWord o b))

/-- The value in `N` of a symbol of Table 2.5, where the formal inverse `I_u*` of an identity
symbol is read as `j u`, its unit as `η u` and its counit as `ε u`; every other symbol has its
usual value. -/
def evalSymbol₂Adj {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (x : BinaryWord₂.Symbol G₁ f g) : N.evalSentenceWith o j m f ≅ N.evalSentenceWith o j m g :=
  match x with
  | .unit (.id a) => η a
  | .counit (.id a) => ε a
  | x => N.evalSymbol₂With o j (fun a => η a ≪≫ λ_ (j a)) m x

/-- If `j u` with the unit `η u` and the counit `ε u` is an adjoint inverse of the identity, the
symbols of Table 2.5 have the values that the isomorphism `𝟙 ≅ j u` given by `η u` induces. -/
theorem evalSymbol₂Adj_eq
    (tri : ∀ a, leftZigzagIso (η a) (ε a) =
      λ_ (𝟙 (N.evalWord o a)) ≪≫ (ρ_ (𝟙 (N.evalWord o a))).symm)
    {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (x : BinaryWord₂.Symbol G₁ f g) :
    N.evalSymbol₂Adj o η ε m x = N.evalSymbol₂With o j (fun a => η a ≪≫ λ_ (j a)) m x := by
  cases x with
  | unit x =>
    cases x with
    | id a =>
      change η a = (η a ≪≫ λ_ (j a)) ≪≫ (λ_ (j a)).symm
      simp
    | _ => rfl
  | counit x =>
    cases x with
    | id a => exact (counit_eq_of_leftZigzagIso_id (η a) (ε a) (tri a)).symm
    | _ => rfl
  | _ => rfl

/-- If `I_u*` is read as the identity with the unitors as its unit and counit, the symbols of
Table 2.5 have their usual values. -/
theorem evalSymbol₂Adj_unitor {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (x : BinaryWord₂.Symbol G₁ f g) :
    N.evalSymbol₂Adj o (j := fun _ => 𝟙 _) (fun _ => (λ_ _).symm) (fun _ => ρ_ _) m x =
      N.evalSymbol₂ o m x := by
  cases x with
  | unit x => cases x with
    | id a => exact (Iso.refl_trans _).symm
    | _ => rfl
  | counit x => cases x with
    | id a => exact (Iso.trans_refl _).symm
    | _ => rfl
  | _ => rfl

variable (j) {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b →
    BinarySentence G₁ a b → Type u}
  (t : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    (N.evalSentenceWith o j m f ⟶ N.evalSentenceWith o j m g))

/-- The value of a paragraph depends only on the values of the symbols of Table 2.5 and of the
generators. -/
theorem evalParagraphOf_congr {σ σ' : ∀ {a b : FreeMonoidalCategory G₀}
      {f g : BinarySentence G₁ a b}, BinaryWord₂.Symbol G₁ f g →
        (N.evalSentenceWith o j m f ≅ N.evalSentenceWith o j m g)}
    (h : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
      (x : BinaryWord₂.Symbol G₁ f g), σ x = σ' x)
    {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b} (p : Paragraph G₂ f g) :
    N.evalParagraphOf o j m σ t p = N.evalParagraphOf o j m σ' t p := by
  have e : @σ = @σ' := by
    funext a b f g x
    exact h x
  subst e
  rfl

end SymMonBicat

namespace SymmetricMonoidalPresentation

variable (P : SymmetricMonoidalPresentation.{u})

/-- Two paragraphs have the same value in every model of a presentation exactly when they have the
same value for all values of the generators, and all 1-cells `j u` with isomorphisms
`θ u : 𝟙 ≅ j u` as the values of the formal inverses `I_u*`, for which the relations hold. -/
theorem forall_model_iff_forall_idInv {a b : FreeMonoidalCategory P.gen₀}
    {f g : BinarySentence P.gen₁ a b} (p q : Paragraph P.gen₂ f g) :
    (∀ (N : SymMonBicat.{u, u, u}) (φ : P.Model N), φ.paragraph p = φ.paragraph q) ↔
      ∀ (N : SymMonBicat.{u, u, u}) (o : P.gen₀ → N.carrier)
        (j : ∀ a : FreeMonoidalCategory P.gen₀, N.evalWord o a ⟶ N.evalWord o a)
        (θ : ∀ a : FreeMonoidalCategory P.gen₀, 𝟙 (N.evalWord o a) ≅ j a)
        (m : ∀ {a b : FreeMonoidalCategory P.gen₀}, P.gen₁ a b →
          (N.evalWord o a ⟶ N.evalWord o b))
        (t : ∀ {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b},
          P.gen₂ f g → (N.evalSentenceWith o j m f ⟶ N.evalSentenceWith o j m g)),
        (∀ {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
          (r s : Paragraph P.gen₂ f g), P.rel r s →
            N.evalParagraphWith o j θ m t r = N.evalParagraphWith o j θ m t s) →
        N.evalParagraphWith o j θ m t p = N.evalParagraphWith o j θ m t q :=
  ⟨fun h N o j θ m t hrel => (N.evalParagraphWith_eq_iff o j θ m t p q).2 (h N
      { obj := o
        hom := m
        hom₂ := N.canonicalValue o j θ m t
        rel_eq := fun r s hrs => (N.evalParagraphWith_eq_iff o j θ m t r s).1 (hrel r s hrs) }),
    fun h N φ => h N φ.obj (fun _ => 𝟙 _) (fun _ => Iso.refl _) φ.hom φ.hom₂ φ.rel_eq⟩

/-- Two paragraphs have the same value in every model of a presentation exactly when they have the
same value for all values of the generators, and all adjoint inverses `j u` of the identities with
units `η u` and counits `ε u` as the values of the formal inverses `I_u*`, for which the
relations hold: reading `I_u*` as the identity identifies no further paragraphs. -/
theorem forall_model_iff_forall_adjoint {a b : FreeMonoidalCategory P.gen₀}
    {f g : BinarySentence P.gen₁ a b} (p q : Paragraph P.gen₂ f g) :
    (∀ (N : SymMonBicat.{u, u, u}) (φ : P.Model N), φ.paragraph p = φ.paragraph q) ↔
      ∀ (N : SymMonBicat.{u, u, u}) (o : P.gen₀ → N.carrier)
        (j : ∀ a : FreeMonoidalCategory P.gen₀, N.evalWord o a ⟶ N.evalWord o a)
        (η : ∀ a, 𝟙 (N.evalWord o a) ≅ 𝟙 (N.evalWord o a) ≫ j a)
        (ε : ∀ a, j a ≫ 𝟙 (N.evalWord o a) ≅ 𝟙 (N.evalWord o a))
        (_ : ∀ a, leftZigzagIso (η a) (ε a) =
          λ_ (𝟙 (N.evalWord o a)) ≪≫ (ρ_ (𝟙 (N.evalWord o a))).symm)
        (m : ∀ {a b : FreeMonoidalCategory P.gen₀}, P.gen₁ a b →
          (N.evalWord o a ⟶ N.evalWord o b))
        (t : ∀ {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b},
          P.gen₂ f g → (N.evalSentenceWith o j m f ⟶ N.evalSentenceWith o j m g)),
        (∀ {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
          (r s : Paragraph P.gen₂ f g), P.rel r s →
            N.evalParagraphOf o j m (N.evalSymbol₂Adj o η ε m) t r =
              N.evalParagraphOf o j m (N.evalSymbol₂Adj o η ε m) t s) →
        N.evalParagraphOf o j m (N.evalSymbol₂Adj o η ε m) t p =
          N.evalParagraphOf o j m (N.evalSymbol₂Adj o η ε m) t q := by
  constructor
  · intro h N o j η ε tri m t hrel
    have hσ := fun {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
      (r : Paragraph P.gen₂ f g) => N.evalParagraphOf_congr o j m t
        (fun x => N.evalSymbol₂Adj_eq o η ε m tri x) r
    exact (hσ p).trans (((P.forall_model_iff_forall_idInv p q).1 h N o j
      (fun a => η a ≪≫ λ_ (j a)) m t fun r s hrs =>
        (hσ r).symm.trans ((hrel r s hrs).trans (hσ s))).trans (hσ q).symm)
  · intro h N φ
    have hσ := fun {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
      (r : Paragraph P.gen₂ f g) => N.evalParagraphOf_congr φ.obj (fun _ => 𝟙 _) φ.hom φ.hom₂
        (N.evalSymbol₂Adj_unitor φ.obj φ.hom) r
    refine (hσ p).symm.trans ((h N φ.obj (fun _ => 𝟙 _) (fun _ => (λ_ _).symm) (fun _ => ρ_ _)
      (fun a => ?_) φ.hom φ.hom₂ fun r s hrs =>
        (hσ r).trans ((φ.rel_eq r s hrs).trans (hσ s).symm)).trans (hσ q))
    ext
    simp [leftZigzagIso, bicategoricalIsoComp]

end SymmetricMonoidalPresentation

end CategoryTheory.Bicategory
