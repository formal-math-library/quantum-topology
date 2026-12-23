/-
The essential images of additive functors out of the completed categories of words.
-/
import Canon.Lemmas.CategoryTheory.KrullSchmidt.EssentialImage
import Canon.Lemmas.KacMoody.Peeling.Summands

/-!
# Essential images of functors on the completed categories of words

The endomorphisms of a summand of a sum of shifted words in `U` are algebraic over the ground field.
So an additive functor reaches every summand of a sum of objects that are retracts of its values on
words, if all morphisms between these objects come from 2-morphisms between the words.

* `Supplements.exists_iso_obj_of_words`: the statement.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits Idempotents KacMoody KacMoody.U

namespace Supplements

section Divisible

universe w' v' u'

variable {B : Type u'} [Bicategory.{w', v'} B] [∀ a b : B, Preadditive (a ⟶ b)]

/-- In a graded linear bicategory whose 2-morphisms have degrees bounded below and are
finite-dimensional modulo those divisible by endomorphisms of positive degree of an identity, an
additive functor on formal sums of shifted 1-morphisms reaches the summands of sums of objects that
are retracts of its values, if all morphisms between these objects come from 2-morphisms. -/
theorem exists_iso_obj_of_divisible [Grading B] (k : Type*) [Field k]
    [∀ a b : B, Linear k (a ⟶ b)]
    (hdeg : ∀ {a b : B} {f g : a ⟶ b} {n : ℤ} (r : k) {x : f ⟶ g},
      x ∈ Grading.deg f g n → r • x ∈ Grading.deg f g n)
    (hbdd : ∀ {a b : B} (f g : a ⟶ b), ∃ N : ℤ, ∀ n < N, Grading.deg f g n = ⊥)
    (hfin : ∀ {a b : B} (f g : a ⟶ b) (n : ℤ), ∃ S : Finset (f ⟶ g),
      ∀ x ∈ Grading.deg f g n, ∃ y ∈ Submodule.span k (S : Set (f ⟶ g)),
        x - y ∈ AddSubgroup.closure {z : f ⟶ g | ∃ (m : ℤ) (π : 𝟙 a ⟶ 𝟙 a) (η : f ⟶ g),
          0 < m ∧ π ∈ Grading.deg (𝟙 a) (𝟙 a) m ∧
            z = (λ_ f).inv ≫ π ▷ f ≫ (λ_ f).hom ≫ η})
    {a b : Shifted B} {D : Type*} [Category* D] [Preadditive D] (G : Mat_ (a ⟶ b) ⥤ D) [G.Additive]
    {ι : Type*} {W : ι → D} {Z : ι → Mat_ (a ⟶ b)} (i : ∀ j, W j ⟶ G.obj (Z j))
    (p : ∀ j, G.obj (Z j) ⟶ W j) (hip : ∀ j, i j ≫ p j = 𝟙 (W j))
    (hG : ∀ j l (η : W j ⟶ W l), ∃ f, G.map f = p j ≫ η ≫ i l) {X : Karoubi D}
    (hX : IsSumRetract (fun j => (toKaroubi D).obj (W j)) X) :
    ∃ Z', Nonempty (((functorExtension₂ _ _).obj G).obj Z' ≅ X) := by
  let : ∀ a b : Shifted B, Linear k (a ⟶ b) := Shifted.homLinear hdeg
  let : Linear k (Karoubi (Mat_ (a ⟶ b))) := Karoubi.linear k
  refine exists_iso_extension_obj k (fun Z y => ?_) G i p hip hG hX
  obtain ⟨J, -, hJn, hJf⟩ := Shifted.exists_nil_submodule_end k hdeg hbdd (fun f g n => by
    obtain ⟨S, hS⟩ := hfin f g n
    exact Grading.exists_finset_sub_mem_divisible hdeg S hS) Z
  exact isAlgebraic_of_nil J hJn y

end Divisible

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [Field k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} (c : X → I → kˣ)
  [Fact (IsBubbleCompatible α h Q c)]

variable (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))
  (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
  (ht : ∀ i j, i ≠ j → IsUnit ((Q i j).coeff (Finsupp.single 0 (-C.cartan i j).toNat)))

include hQsymm ht in
/-- **Essential images of functors on words.** An additive functor on formal sums of shifted words
reaches, from their summands, the summands of sums of objects that are retracts of its values, if
all morphisms between these objects come from 2-morphisms between words. -/
theorem exists_iso_obj_of_words :
    letI := grading k α h Q c C hα hQ0 hQ
    ∀ {a b : Shifted (U k α h Q c)} {D : Type*} [Category* D] [Preadditive D]
      (G : Mat_ (a ⟶ b) ⥤ D) [G.Additive] {ι : Type*} {W : ι → D} {Z : ι → Mat_ (a ⟶ b)}
      (i : ∀ j, W j ⟶ G.obj (Z j)) (p : ∀ j, G.obj (Z j) ⟶ W j),
      (∀ j, i j ≫ p j = 𝟙 (W j)) → (∀ j l (η : W j ⟶ W l), ∃ f, G.map f = p j ≫ η ≫ i l) →
      ∀ {X : Karoubi D}, IsSumRetract (fun j => (toKaroubi D).obj (W j)) X →
        ∃ Z', Nonempty (((functorExtension₂ _ _).obj G).obj Z' ≅ X) := by
  let _ := grading k α h Q c C hα hQ0 hQ
  intro a b D _ _ G _ ι W Z i p hip hG X hX
  have hfd := U.hbdd_hfin_of_endoFD (k := k) (α := α) (h := h) (Q := Q) (c := c) C hα hQ0
    hQ (U.endoFD_of_normallyOrdered C hα hQ0 hQ fun a br x hw =>
      U.endoFD_normallyOrdered_of_star C hα hQ0 hQ (fun s t => hQsymm t s)
        (U.star c C hα hQ0 hQ hQsymm ht) a br x hw)
  exact exists_iso_obj_of_divisible k (U.smul_mem_grading_deg C hα hQ0 hQ) hfd.1 hfd.2 G i p hip hG
    hX

end Supplements
