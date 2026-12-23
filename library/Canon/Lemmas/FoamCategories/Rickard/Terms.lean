/-
The terms and differentials of Rickard complexes.
-/
import Canon.Lemmas.FoamCategories.Rickard.Square
import Canon.Lemmas.KacMoody.DividedPowerObject

/-!
# The terms and differentials of Rickard complexes

Morphisms between the images of idempotents given by a 2-morphism that they fix
(`FoamCat.idemMap`), the 2-morphisms of the cup between two blocks (`FoamCat.cupCell`) and of
the cap that closes a strand split off each of two blocks (`FoamCat.capCell`), and the vanishing
of two of these with the idempotents of the blocks between and after them.
-/

universe u v w w₁ v₁ u₁

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

section IdemMap

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]
  {a b : B} {f g l : a ⟶ b} {t t' t'' : ℤ} {e : f ⟶ f} {e' : g ⟶ g} {e'' : l ⟶ l}
  {he : e ≫ e = e} {hd : e ∈ Grading.deg f f 0} {he' : e' ≫ e' = e'}
  {hd' : e' ∈ Grading.deg g g 0} {he'' : e'' ≫ e'' = e''} {hd'' : e'' ∈ Grading.deg l l 0}

/-- The morphism between the images of two idempotents given by a 2-morphism that they fix, of
the degree of the difference of the shifts. -/
def idemMap (η : f ⟶ g) (hη : η ∈ Grading.deg f g (t - t')) (hfix : e ≫ η ≫ e' = η) :
    Shifted.idemObj f t e he hd ⟶ Shifted.idemObj g t' e' he' hd' where
  f := matOfMap (B := Shifted B) (a := Shifted.mk a) (b := Shifted.mk b)
    (f := Shifted.Hom.mk f t) (g := Shifted.Hom.mk g t') ⟨η, hη⟩
  comm := by
    change matOfMap (B := Shifted B) _ ≫ matOfMap (B := Shifted B) _ ≫
      matOfMap (B := Shifted B) _ = matOfMap (B := Shifted B) _
    rw [matOfMap_comp, matOfMap_comp]
    exact congrArg (matOfMap (B := Shifted B)) (Subtype.ext hfix)

/-- Two such morphisms compose to zero when the 2-morphisms do. -/
theorem idemMap_comp_eq_zero {η : f ⟶ g} {hη : η ∈ Grading.deg f g (t - t')}
    {hfix : e ≫ η ≫ e' = η} {η' : g ⟶ l} {hη' : η' ∈ Grading.deg g l (t' - t'')}
    {hfix' : e' ≫ η' ≫ e'' = η'} (h : η ≫ η' = 0) :
    (idemMap (he := he) (hd := hd) (he' := he') (hd' := hd') η hη hfix) ≫
      idemMap (he := he') (hd := hd') (he' := he'') (hd' := hd'') η' hη' hfix' = 0 := by
  refine Idempotents.Karoubi.hom_ext _ _ ?_
  change matOfMap (B := Shifted B) _ ≫ matOfMap (B := Shifted B) _ = 0
  rw [matOfMap_comp]
  funext x y
  exact Subtype.ext h

end IdemMap

/-- Multiples of composable morphisms whose composite is zero compose to zero. -/
theorem smul_comp_eq_zero {D : Type u₁} [Category.{v₁} D] [Preadditive D] {k : Type w}
    [CommRing k] [Linear k D] {A A' A'' B' B'' : D} {x : A ⟶ A'} {e : A' ⟶ A''} {y : A'' ⟶ B'}
    {e' : B' ⟶ B''} (r r' : k) (h : x ≫ e ≫ y ≫ e' = 0) :
    (r • x) ≫ e ≫ (r' • y) ≫ e' = 0 := by
  simp only [Linear.smul_comp, Linear.comp_smul]
  rw [h, smul_zero, smul_zero]

/-- Two idempotents fix a morphism cut down by them. -/
theorem idem_sandwich_idem {D : Type u₁} [Category.{v₁} D] {A A' : D} {e : A ⟶ A} {e' : A' ⟶ A'}
    (x : A ⟶ A') (he : e ≫ e = e) (he' : e' ≫ e' = e') :
    e ≫ (e ≫ x ≫ e') ≫ e' = e ≫ x ≫ e' := by
  simp only [Category.assoc, he', reassoc_of% he]

/-- Morphisms cut down by idempotents compose to zero when they do with the idempotents between
and after them. -/
theorem sandwich_comp_sandwich {D : Type u₁} [Category.{v₁} D] [Preadditive D] {A A' A'' : D}
    {e : A ⟶ A} {e' : A' ⟶ A'} {e'' : A'' ⟶ A''} {x : A ⟶ A'} {y : A' ⟶ A''}
    (he' : e' ≫ e' = e') (h : x ≫ e' ≫ y ≫ e'' = 0) :
    (e ≫ x ≫ e') ≫ e' ≫ y ≫ e'' = 0 := by
  simp only [Category.assoc, reassoc_of% he', h, Limits.comp_zero]

section Generic

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  [hcore : HasCoreRel α Q R] [hleft : HasLeftRel α h Q c R] {ε : ℤˣ} {i : I} {lam mu : X}
  {a b : ℕ}

omit hcore hleft in
/-- The idempotent of a product of divided powers is the 2-endomorphism of its diagram. -/
theorem divIdem_eq_toEnd (w : List (ℤˣ × I × ℕ))
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    (KacMoody.divIdem w lam mu hw : (divHom w lam mu hw : (PresentedBicategory.mk lam :
      PresentedBicategory k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R) ⟶
        PresentedBicategory.mk mu) ⟶ divHom w lam mu hw) =
      toEnd (divHom w lam mu hw : (PresentedBicategory.mk lam :
        PresentedBicategory k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R) ⟶
          PresentedBicategory.mk mu)
        (seqIdem (Ex := LeftGen I X) k α lam w []) := by
  have hm : seqIdem (Ex := LeftGen I X) k α lam w [] ∈ cells k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) lam (plainWord w) (plainWord w) :=
    seqIdem_mem_cells lam w []
  rw [toEnd_of_mem (divHom w lam mu hw : (PresentedBicategory.mk lam :
      PresentedBicategory k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R) ⟶
        PresentedBicategory.mk mu) hm]
  rfl

omit hcore hleft in
/-- The 2-morphism of the cup between two blocks. -/
def cupCell (hw₀ : lam + QuantumGroup.Udot.wtDiv α (twoBlock ε i a b) = mu)
    (hw₁ : lam + QuantumGroup.Udot.wtDiv α (twoBlock ε i (a + 1) (b + 1)) = mu) :
    (divHom _ lam mu hw₀ : (PresentedBicategory.mk lam : PresentedBicategory k (act α)
      (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R) ⟶ PresentedBicategory.mk mu) ⟶
      divHom _ lam mu hw₁ :=
  cell _ _ (cupDiagram k α lam ε i a b) (id (by
    simpa only [divHom, homMk_val, as_mk, plainWord_twoBlock] using
      cupDiagram_mem_cells (k := k) (α := α) lam ε i a b))

omit hcore hleft in
/-- The 2-morphism that splits a strand off each of two blocks and closes the two by a cap. -/
def capCell (hw₁ : lam + QuantumGroup.Udot.wtDiv α (twoBlock ε i (a + 1) (b + 1)) = mu)
    (hw₀ : lam + QuantumGroup.Udot.wtDiv α (twoBlock ε i a b) = mu) :
    (divHom _ lam mu hw₁ : (PresentedBicategory.mk lam : PresentedBicategory k (act α)
      (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R) ⟶ PresentedBicategory.mk mu) ⟶
      divHom _ lam mu hw₀ :=
  cell _ _ (capDiagram k α lam ε i a b) (id (by
    simpa only [divHom, homMk_val, as_mk, plainWord_twoBlock] using
      capDiagram_mem_cells (k := k) (α := α) lam ε i a b))

include hcore hleft

/-- Two cups, each followed by the idempotent of the blocks, compose to zero. -/
theorem cupCell_divIdem_cupCell (hQ0 : Q i i = 0)
    (hw₀ : lam + QuantumGroup.Udot.wtDiv α (twoBlock ε i a b) = mu)
    (hw₁ : lam + QuantumGroup.Udot.wtDiv α (twoBlock ε i (a + 1) (b + 1)) = mu)
    (hw₂ : lam + QuantumGroup.Udot.wtDiv α (twoBlock ε i (a + 2) (b + 2)) = mu) :
    (cupCell (R := R) (k := k) hw₀ hw₁) ≫ divIdem _ lam mu hw₁ ≫
      cupCell (a := a + 1) (b := b + 1) hw₁ hw₂ ≫ divIdem _ lam mu hw₂ = 0 := by
  rw [divIdem_eq_toEnd, divIdem_eq_toEnd]
  exact cup_idem_cup_eq_zero (R := R) hQ0
    (plainWord_twoBlock ε i (a + 1) (b + 1)) (plainWord_twoBlock ε i (a + 2) (b + 2)) _ _

/-- Two caps, with the idempotents of the blocks, compose to zero. -/
theorem capCell_divIdem_capCell (hQ0 : Q i i = 0)
    (hw₂ : lam + QuantumGroup.Udot.wtDiv α (twoBlock ε i (a + 2) (b + 2)) = mu)
    (hw₁ : lam + QuantumGroup.Udot.wtDiv α (twoBlock ε i (a + 1) (b + 1)) = mu)
    (hw₀ : lam + QuantumGroup.Udot.wtDiv α (twoBlock ε i a b) = mu) :
    (capCell (R := R) (k := k) (a := a + 1) (b := b + 1) hw₂ hw₁) ≫ divIdem _ lam mu hw₁ ≫
      capCell hw₁ hw₀ ≫ divIdem _ lam mu hw₀ = 0 := by
  rw [divIdem_eq_toEnd, divIdem_eq_toEnd]
  exact (reassoc_of% (cap_idem_cap_eq_zero (R := R) hQ0 (plainWord_twoBlock ε i a b)
    (plainWord_twoBlock ε i (a + 1) (b + 1)) (plainWord_twoBlock ε i (a + 2) (b + 2)) _ _)) _
      |>.trans Limits.zero_comp

end Generic

section Terms

variable {I : Type u} {X : Type v} [AddCommGroup X] (α : I → X) (h : I → X →+ ℤ)
  (C : QuantumGroup.CartanDatum I)

/-- Two blocks with `ε ⟨h_i, λ⟩ = b - a` lead from `λ` to its reflection. -/
theorem add_wtDiv_twoBlock {ε : ℤˣ} {i : I} {lam : X} {a b : ℕ}
    (hab : (ε : ℤ) * h i lam = (b : ℤ) - a) :
    lam + QuantumGroup.Udot.wtDiv α (twoBlock ε i a b) = lam - h i lam • α i := by
  have h1 : ((a : ℤ) - b) * (ε : ℤ) = -h i lam := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> push_cast at hab ⊢ <;> linarith
  rw [wtDiv_twoBlock, h1, neg_smul, sub_eq_add_neg]

/-- The shift of the product of two divided powers. -/
theorem divShift_twoBlock (ε : ℤˣ) (i : I) (a b : ℕ) :
    divShift C (twoBlock ε i a b) =
      -((C.d i : ℤ) * (a.choose 2 : ℤ)) + -((C.d i : ℤ) * (b.choose 2 : ℤ)) := by
  simp [divShift, twoBlock]

variable {ε : ℤˣ} {i : I} {lam : X} {a b : ℕ}

/-- Adding one strand to each block keeps the difference of the exponents. -/
theorem succ_sub_succ (hab : (ε : ℤ) * h i lam = (b : ℤ) - a) :
    (ε : ℤ) * h i lam = ((b + 1 : ℕ) : ℤ) - ((a + 1 : ℕ) : ℤ) := by
  push_cast
  linarith

end Terms

end FoamCat
