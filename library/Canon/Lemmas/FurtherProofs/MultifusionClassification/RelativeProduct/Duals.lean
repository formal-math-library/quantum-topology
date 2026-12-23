/-
Adjoints and duals in relative tensor products.
-/
import Canon.HigherFusion.FusionTwo.Classification.WeakEquivalence
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.Semisimple
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Splitting.Free
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Pairs
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Product

/-!
# Adjoints and duals in relative tensor products

* `hasAdjoints_pair`: pairs of 1-morphisms with adjoints have adjoints.
* `hasDuals_relativeProduct`: a relative tensor product has duals if its factors do.
-/

universe w u v

open CategoryTheory Bicategory HigherFusion TensorCat

namespace FurtherProofs.RelativeProduct

open Cells LinearTwoCat

variable {k : Type w} [Field k] [IsAlgClosed k] {ι : Type} {E : Type v} [Category.{u} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E] [IsMultifusion k E]
  {X D : CentralCat.{w, u} k ι E} {i j : ι}

section

variable {P Q : (homCore X D i j).toTwoCat} {p : P ⟶ Q} {q : Q ⟶ P}

/-- Pairs of adjoint 1-morphisms are adjoint. -/
theorem nonempty_adjunction_pair (a : PairHom.fst p ⊣ PairHom.fst q)
    (b : PairHom.snd p ⊣ PairHom.snd q) : Nonempty (p ⊣ q) := by
  let η : 𝟙 P ⟶ p ≫ q := (PureTensor.ofPair (p := 𝟙 P) (q := p ≫ q) a.unit b.unit).toHom
  let ε : q ≫ p ⟶ 𝟙 Q := (PureTensor.ofPair (p := q ≫ p) (q := 𝟙 Q) a.counit b.counit).toHom
  have hη : IsPair η (cell a.unit) (cell b.unit) := ⟨a.unit, b.unit, rfl, rfl, rfl⟩
  have hε : IsPair ε (cell a.counit) (cell b.counit) := ⟨a.counit, b.counit, rfl, rfl, rfl⟩
  refine ⟨⟨η, ε, ?_, ?_⟩⟩
  · rw [GrayCategories.Splitting.leftZigzag_eq]
    refine ((hη.whiskerRight p).comp ((isPair_associator p q p).comp (hε.whiskerLeft p))).eq_of
      ((isPair_eqToHom (Bicategory.Strict.id_comp p)).comp
        (isPair_eqToHom (Bicategory.Strict.comp_id p).symm)) ?_ ?_ <;> rw [one_mul, one_mul]
    exacts [cell_left_triangle a, cell_left_triangle b]
  · rw [GrayCategories.Splitting.rightZigzag_eq]
    refine ((hη.whiskerLeft q).comp ((isPair_associator_inv q p q).comp
      (hε.whiskerRight q))).eq_of ((isPair_eqToHom (Bicategory.Strict.comp_id q)).comp
        (isPair_eqToHom (Bicategory.Strict.id_comp q).symm)) ?_ ?_ <;> rw [one_mul, one_mul]
    exacts [cell_right_triangle a, cell_right_triangle b]

/-- Pairs of 1-morphisms with adjoints have adjoints. -/
theorem hasAdjoints_pair (h₁ : HasAdjoints (PairHom.fst p)) (h₂ : HasAdjoints (PairHom.snd p)) :
    HasAdjoints p := by
  obtain ⟨⟨f, ⟨a⟩⟩, f', ⟨a'⟩⟩ := h₁
  obtain ⟨⟨g, ⟨b⟩⟩, g', ⟨b'⟩⟩ := h₂
  exact ⟨⟨PairHom.mk f g, nonempty_adjunction_pair a b⟩, PairHom.mk f' g',
    nonempty_adjunction_pair a' b'⟩

/-- An isomorphism from a zigzag is given by two isomorphisms. -/
theorem nonempty_iso_zigzag {P₀ P₁ P₂ P₃ P₄ P₅ : (homCore X D i j).toTwoCat} (h₁ : P₀ = P₁)
    (f : P₁ ⟶ P₂) (h₂ : P₂ = P₃) (g : P₃ ⟶ P₄) (h₃ : P₄ = P₅) {o : P₀ ⟶ P₅}
    (a : eqToHom (congrArg Pair.fst h₁) ≫ PairHom.fst f ≫ eqToHom (congrArg Pair.fst h₂) ≫
      PairHom.fst g ≫ eqToHom (congrArg Pair.fst h₃) ≅ PairHom.fst o)
    (b : eqToHom (congrArg Pair.snd h₁) ≫ PairHom.snd f ≫ eqToHom (congrArg Pair.snd h₂) ≫
      PairHom.snd g ≫ eqToHom (congrArg Pair.snd h₃) ≅ PairHom.snd o) :
    Nonempty (eqToHom h₁ ≫ f ≫ eqToHom h₂ ≫ g ≫ eqToHom h₃ ≅ o) := by
  subst h₁ h₂ h₃
  exact ⟨pairIso a b⟩

end

/-- Pairs of dual objects are dual. -/
theorem isDualPair_pair {P : (relativeProduct X D).hom i j} {Q : (relativeProduct X D).hom j i}
    (h₁ : X.toGrayCat.IsDualPair (Pair.fst P) (Pair.fst Q))
    (h₂ : D.toGrayCat.IsDualPair (Pair.snd P) (Pair.snd Q)) :
    (relativeProduct X D).IsDualPair P Q := by
  obtain ⟨ev₁, coev₁, ⟨a₁⟩, ⟨b₁⟩⟩ := h₁
  obtain ⟨ev₂, coev₂, ⟨a₂⟩, ⟨b₂⟩⟩ := h₂
  exact ⟨PairHom.mk ev₁ ev₂, PairHom.mk coev₁ coev₂, nonempty_iso_zigzag _ _ _ _ _ a₁ a₂,
    nonempty_iso_zigzag _ _ _ _ _ b₁ b₂⟩

/-- A relative tensor product has duals if its factors do. -/
theorem hasDuals_relativeProduct (hX : X.toGrayCat.HasDuals) (hD : D.toGrayCat.HasDuals) :
    (relativeProduct X D).HasDuals := fun P => by
  obtain ⟨⟨x, hx⟩, x', hx'⟩ := hX (Pair.fst P)
  obtain ⟨⟨d, hd⟩, d', hd'⟩ := hD (Pair.snd P)
  exact ⟨⟨Pair.mk x d, isDualPair_pair hx hd⟩, Pair.mk x' d', isDualPair_pair hx' hd'⟩

end FurtherProofs.RelativeProduct
