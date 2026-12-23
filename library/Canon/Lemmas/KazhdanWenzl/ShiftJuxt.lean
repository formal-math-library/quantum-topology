/-
Adding a factor on the left to a juxtaposition of morphisms between left-normed tensor powers,
and iterated additions of factors on the left as juxtapositions with identities.
-/
import Canon.Lemmas.KazhdanWenzl.PowerIso

/-!
# Adding factors on the left and juxtaposition

For morphisms `f`, `g` between left-normed tensor powers, `shiftL f` is `X ⊗ f` and `juxt f g`
is `f ⊗ g`, read between tensor powers. The exponents `a + b + 1` and `a + 1 + b` are equal but
not by definition, so the comparison of `shiftL (juxt f g)` with `juxt (shiftL f) g` passes
through the identifications `lpowCast` of powers with equal exponents.

* `KazhdanWenzl.lpowSucc'_lpowAdd`: coherence of the rebracketings `X ⊗ X^a ≅ X^(a+1)` and
  `X^a ⊗ X^b ≅ X^(a+b)`.
* `KazhdanWenzl.shiftL_juxt`: `shiftL (juxt f g)` is `juxt (shiftL f) g`.
* `KazhdanWenzl.eq_juxt_id_zero`, `KazhdanWenzl.shiftL_eq_juxt_id_succ`: a morphism `g` is the
  juxtaposition of the identity of `X^0` with `g`, and if `G` is the juxtaposition of the
  identity of `X^j` with `g` then `shiftL G` is that of the identity of `X^(j+1)` with `g`.
-/

namespace KazhdanWenzl

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Tensoring with an object on the left a conjugated tensor product of two morphisms, when
the conjugating isomorphisms are associative up to isomorphisms `c` and `c'`. -/
theorem whiskerLeft_tensorHom_conj {A A' B B' D D' E E' F F' G G' : C} (X : C) (s : X ⊗ A ≅ D)
    (s' : X ⊗ A' ⟶ D') (p : D ⊗ B ≅ G) (p' : D' ⊗ B' ⟶ G') (e : A ⊗ B ≅ E) (e' : A' ⊗ B' ⟶ E')
    (t : X ⊗ E ≅ F) (t' : X ⊗ E' ⟶ F') (c : F ≅ G) (c' : F' ⟶ G')
    (h : s.hom ▷ B ≫ p.hom = (α_ X A B).hom ≫ X ◁ e.hom ≫ t.hom ≫ c.hom)
    (h' : s' ▷ B' ≫ p' = (α_ X A' B').hom ≫ X ◁ e' ≫ t' ≫ c') (f : A ⟶ A') (g : B ⟶ B') :
    (t.inv ≫ X ◁ (e.inv ≫ (f ⊗ₘ g) ≫ e') ≫ t') ≫ c' =
      c.hom ≫ p.inv ≫ ((s.inv ≫ X ◁ f ≫ s') ⊗ₘ g) ≫ p' := by
  have hp : c.hom ≫ p.inv = t.inv ≫ X ◁ e.inv ≫ (α_ X A B).inv ≫ s.hom ▷ B := by
    rw [Iso.comp_inv_eq]
    simp only [Category.assoc]
    rw [h]
    simp
  have h1 : s.hom ▷ B ≫ ((s.inv ≫ X ◁ f ≫ s') ⊗ₘ g) = ((X ◁ f) ⊗ₘ g) ≫ s' ▷ B' := by
    rw [tensorHom_def, tensorHom_def, ← comp_whiskerRight_assoc, Iso.hom_inv_id_assoc,
      comp_whiskerRight, Category.assoc, Category.assoc, whisker_exchange]
  have h2 : (α_ X A B).inv ≫ ((X ◁ f) ⊗ₘ g) ≫ (α_ X A' B').hom = X ◁ (f ⊗ₘ g) := by
    monoidal
  rw [reassoc_of% hp, reassoc_of% h1, h', reassoc_of% h2]
  simp

variable (X : C)

/-- Coherence of the rebracketings `X ⊗ X^a ≅ X^(a+1)` and `X^a ⊗ X^b ≅ X^(a+b)`. -/
theorem lpowSucc'_lpowAdd (a b : ℕ) :
    (lpowSucc' X a).hom ▷ lpow X b ≫ (lpowAdd X (a + 1) b).hom =
      (α_ X (lpow X a) (lpow X b)).hom ≫ X ◁ (lpowAdd X a b).hom ≫
        (lpowSucc' X (a + b)).hom ≫ (lpowCast X (Nat.succ_add_eq_add_succ a b).symm).hom := by
  induction b with
  | zero => exact assoc_base _
  | succ b ih => exact assoc_step X _ _ _ _ _ _ ih (lpowCast_hom_whiskerRight X _ _)

variable {X}

/-- Adding a factor on the left to a juxtaposition adds it to the first morphism. -/
theorem shiftL_juxt {a a' b b' : ℕ} (f : lpow X a ⟶ lpow X a') (g : lpow X b ⟶ lpow X b') :
    shiftL (juxt f g) ≫ (lpowCast X (Nat.succ_add_eq_add_succ a' b').symm).hom =
      (lpowCast X (Nat.succ_add_eq_add_succ a b).symm).hom ≫ juxt (shiftL f) g :=
  whiskerLeft_tensorHom_conj X (lpowSucc' X a) (lpowSucc' X a').hom (lpowAdd X (a + 1) b)
    (lpowAdd X (a' + 1) b').hom (lpowAdd X a b) (lpowAdd X a' b').hom (lpowSucc' X (a + b))
    (lpowSucc' X (a' + b')).hom (lpowCast X (Nat.succ_add_eq_add_succ a b).symm)
    (lpowCast X (Nat.succ_add_eq_add_succ a' b').symm).hom (lpowSucc'_lpowAdd X a b)
    (lpowSucc'_lpowAdd X a' b') f g

/-- A morphism between tensor powers is its juxtaposition with the identity of the zeroth
power on the left. -/
theorem eq_juxt_id_zero {b b' : ℕ} (g : lpow X b ⟶ lpow X b') :
    g = (lpowCast X (Nat.zero_add b)).inv ≫ juxt (𝟙 (lpow X 0)) g ≫
      (lpowCast X (Nat.zero_add b')).hom := by
  have h1 := whiskerLeft_unit_conj (lpowAdd X 0 b) (lpowAdd X 0 b').hom
    (lpowCast X (Nat.zero_add b).symm) (lpowCast X (Nat.zero_add b').symm).hom
    (lpowAdd_zero_left_hom X b) (lpowAdd_zero_left_hom X b') g
  have h2 : juxt (𝟙 (lpow X 0)) g =
      (lpowCast X (Nat.zero_add b)).hom ≫ g ≫ (lpowCast X (Nat.zero_add b')).inv :=
    (congrArg (fun t => (lpowAdd X 0 b).inv ≫ t ≫ (lpowAdd X 0 b').hom)
      (id_tensorHom (lpow X 0) g)).trans h1
  rw [h2]
  simp

/-- If `G` is the juxtaposition of the identity of the `j`-th power with `g`, up to the
identification of powers with equal exponents, then `G` with one more factor on the left is the
juxtaposition of the identity of the next power with `g`. -/
theorem shiftL_eq_juxt_id_succ {b b' j c c' : ℕ} (g : lpow X b ⟶ lpow X b')
    (G : lpow X c ⟶ lpow X c') (hc : j + b = c) (hc' : j + b' = c')
    (hG : G = (lpowCast X hc).inv ≫ juxt (𝟙 (lpow X j)) g ≫ (lpowCast X hc').hom)
    (hc1 : j + 1 + b = c + 1) (hc1' : j + 1 + b' = c' + 1) :
    shiftL G = (lpowCast X hc1).inv ≫ juxt (𝟙 (lpow X (j + 1))) g ≫ (lpowCast X hc1').hom := by
  subst hc hc' hG
  have h1 := shiftL_juxt (𝟙 (lpow X j)) g
  rw [shiftL_id] at h1
  have h2 : juxt (𝟙 (lpow X (j + 1))) g =
      (lpowCast X hc1).hom ≫ shiftL (juxt (𝟙 (lpow X j)) g) ≫ (lpowCast X hc1').inv := by
    have h3 : (lpowCast X (Nat.succ_add_eq_add_succ j b).symm).hom ≫
        juxt (𝟙 (lpow X (j + 1))) g ≫ (lpowCast X hc1').hom = shiftL (juxt (𝟙 (lpow X j)) g) := by
      rw [← reassoc_of% h1]
      simp [lpowCast]
    rw [← h3]
    simp [lpowCast]
  rw [h2]
  simp [lpowCast]

end KazhdanWenzl
