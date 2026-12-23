import Canon.Lemmas.FurtherNotions.AnnularCobordism.PolFaithful

/-!
# Parallel strands beside a morphism of the dotted Temperley–Lieb category

Strands are added on the right or on the left of a morphism `cⁿ ⟶ cᵐ`. Both operations are linear
functors on the powers of `c`, they take generators to generators, and they are the two whiskerings
of the monoidal structure.

## Main definitions

* `FurtherNotions.AnnularCob.rightOf`, `FurtherNotions.AnnularCob.leftOf`: a morphism with `l` more strands
  on its right or on its left.

## Main results

* `FurtherNotions.AnnularCob.rightOf_gen`, `FurtherNotions.AnnularCob.leftOf_gen`: the values on generators.
* `FurtherNotions.AnnularCob.whiskerLeft_eq_rightOf`, `FurtherNotions.AnnularCob.whiskerRight_eq_leftOf`:
  the tensor product with strands.
-/

noncomputable section

namespace FurtherNotions.AnnularCob

open CategoryTheory PresentedBicategory MonoidalCategory FoamCat FoamCat.DottedTL

variable {k : Type} [CommRing k]

/-- Strands next to each other. -/
theorem word_append (n l : ℕ) : word n ++ word l = word (n + l) :=
  List.replicate_append_replicate ..

/-- Further strands on the left. -/
theorem word_append_nil (n l : ℕ) : word l ++ word n ++ [] = word (l + n) :=
  (List.append_nil _).trans (word_append l n)

/-- A morphism with `l` more strands on its right. -/
def rightOf (l : ℕ) {n m : ℕ} (f : obj k n ⟶ obj k m) : obj k (n + l) ⟶ obj k (m + l) :=
  Hom₂.whisker [] (word l) rfl (word_append n l) (word_append m l) f

/-- A morphism with `l` more strands on its left. -/
def leftOf (l : ℕ) {n m : ℕ} (f : obj k n ⟶ obj k m) : obj k (l + n) ⟶ obj k (l + m) :=
  Hom₂.whisker (word l) [] rfl (word_append_nil n l) (word_append_nil m l) f

/-- Strands on the right of parallel strands. -/
theorem rightOf_id (l n : ℕ) : rightOf l (𝟙 (obj k n)) = 𝟙 (obj k (n + l)) :=
  (Hom₂.whisker_mk [] (word l) rfl (word_append n l) (word_append n l) _).trans
    (Hom₂.mk_congr (map_one _))

/-- Strands on the left of parallel strands. -/
theorem leftOf_id (l n : ℕ) : leftOf l (𝟙 (obj k n)) = 𝟙 (obj k (l + n)) :=
  (Hom₂.whisker_mk (word l) [] rfl (word_append_nil n l) (word_append_nil n l) _).trans
    (Hom₂.mk_congr (map_one _))

/-- Strands on the right of a composite. -/
theorem rightOf_comp (l : ℕ) {n m p : ℕ} (f : obj k n ⟶ obj k m) (g : obj k m ⟶ obj k p) :
    rightOf l (f ≫ g) = rightOf l f ≫ rightOf l g :=
  Hom₂.whisker_comp [] (word l) rfl (word_append n l) (word_append m l) (word_append p l) f g

/-- Strands on the left of a composite. -/
theorem leftOf_comp (l : ℕ) {n m p : ℕ} (f : obj k n ⟶ obj k m) (g : obj k m ⟶ obj k p) :
    leftOf l (f ≫ g) = leftOf l f ≫ leftOf l g :=
  Hom₂.whisker_comp (word l) [] rfl (word_append_nil n l) (word_append_nil m l)
    (word_append_nil p l) f g

/-- Strands on the right of a sum. -/
theorem rightOf_add (l : ℕ) {n m : ℕ} (f g : obj k n ⟶ obj k m) :
    rightOf l (f + g) = rightOf l f + rightOf l g :=
  Hom₂.whisker_add [] (word l) rfl (word_append n l) (word_append m l) f g

/-- Strands on the left of a sum. -/
theorem leftOf_add (l : ℕ) {n m : ℕ} (f g : obj k n ⟶ obj k m) :
    leftOf l (f + g) = leftOf l f + leftOf l g :=
  Hom₂.whisker_add (word l) [] rfl (word_append_nil n l) (word_append_nil m l) f g

/-- Strands on the right of a multiple. -/
theorem rightOf_smul (l : ℕ) {n m : ℕ} (c : k) (f : obj k n ⟶ obj k m) :
    rightOf l (c • f) = c • rightOf l f :=
  Hom₂.whisker_smul [] (word l) rfl (word_append n l) (word_append m l) c f

/-- Strands on the left of a multiple. -/
theorem leftOf_smul (l : ℕ) {n m : ℕ} (c : k) (f : obj k n ⟶ obj k m) :
    leftOf l (c • f) = c • leftOf l f :=
  Hom₂.whisker_smul (word l) [] rfl (word_append_nil n l) (word_append_nil m l) c f

/-- Strands on the right of the zero morphism. -/
theorem rightOf_zero (l n m : ℕ) : rightOf l (0 : obj k n ⟶ obj k m) = 0 := by
  rw [← zero_smul k (0 : obj k n ⟶ obj k m), rightOf_smul, zero_smul]

/-- Strands on the left of the zero morphism. -/
theorem leftOf_zero (l n m : ℕ) : leftOf l (0 : obj k n ⟶ obj k m) = 0 := by
  rw [← zero_smul k (0 : obj k n ⟶ obj k m), leftOf_smul, zero_smul]

/-- Strands on the right of a generator. -/
theorem rightOf_gen (l : ℕ) {n m : ℕ} (g : DottedTLGen) (a b : ℕ) (hn : a + g.dom + b = n)
    (hm : a + g.cod + b = m) (hn' : a + g.dom + (b + l) = n + l)
    (hm' : a + g.cod + (b + l) = m + l) :
    rightOf l (gen (k := k) g a b hn hm) = gen g a (b + l) hn' hm' := by
  refine (Hom₂.whisker_mk [] (word l) rfl (word_append n l) (word_append m l) _).trans
    (Hom₂.mk_congr ?_)
  rw [diagram, whisk_prod]
  simp [diagram, layer, word]

/-- Strands on the left of a generator. -/
theorem leftOf_gen (l : ℕ) {n m : ℕ} (g : DottedTLGen) (a b : ℕ) (hn : a + g.dom + b = n)
    (hm : a + g.cod + b = m) (hn' : l + a + g.dom + b = l + n) (hm' : l + a + g.cod + b = l + m) :
    leftOf l (gen (k := k) g a b hn hm) = gen g (l + a) b hn' hm' := by
  refine (Hom₂.whisker_mk (word l) [] rfl (word_append_nil n l) (word_append_nil m l) _).trans
    (Hom₂.mk_congr ?_)
  rw [diagram, whisk_prod]
  simp [diagram, layer, word]

/-- The tensor product of powers of `c`. -/
theorem tensor_obj (l n : ℕ) : obj k l ⊗ obj k n = obj k (n + l) :=
  Subtype.ext (word_append n l)

/-- **The tensor product with strands as first factor** adds strands on the right: the word of a
tensor product has the second factor first. -/
theorem whiskerLeft_eq_rightOf (l : ℕ) {n m : ℕ} (f : obj k n ⟶ obj k m) :
    eqToHom (tensor_obj l n).symm ≫ obj k l ◁ f ≫ eqToHom (tensor_obj l m) = rightOf l f := by
  obtain ⟨c, hc, rfl⟩ := exists_cell f
  rw [eqToHom_eq_cell, eqToHom_eq_cell]
  exact cell_congr ((one_mul _).trans (mul_one _))

/-- **The tensor product with strands as second factor** adds strands on the left. -/
theorem whiskerRight_eq_leftOf (l : ℕ) {n m : ℕ} (f : obj k n ⟶ obj k m) :
    eqToHom (tensor_obj n l).symm ≫ f ▷ obj k l ≫ eqToHom (tensor_obj m l) = leftOf l f := by
  obtain ⟨c, hc, rfl⟩ := exists_cell f
  rw [eqToHom_eq_cell, eqToHom_eq_cell]
  exact cell_congr ((one_mul _).trans (mul_one _))

end FurtherNotions.AnnularCob
