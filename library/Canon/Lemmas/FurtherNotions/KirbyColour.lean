/-
Circles around strands coloured by a Kirby colour: the open Hopf links of the representatives of a
generic degree form an invertible matrix, and circles with framing `1` and `-1` do not vanish.
-/
import Canon.Lemmas.ModifiedTrace.DualTrace
import Canon.Lemmas.ModifiedTrace.HopfLink
import Canon.Lemmas.ModifiedTrace.Ribbon
import Canon.Lemmas.Pivotal.LeftLoop
import Canon.Lemmas.Pivotal.Linear
import Canon.Lemmas.SphericalCover.Braided
import Canon.RelativeModular
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Circles with framing `1` and `-1` coloured by a Kirby colour

Let `S l` be finitely many simple objects of a ribbon category, with coefficients `d l ≠ 0`, such
that the circle coloured by the formal sum `∑ l, d l • S l` around `S i ⊗ (S j)^*` is `0` for
`i ≠ j` and `ζ / d i` times evaluation followed by coevaluation for `i = j`, with `ζ ≠ 0`.  Closing
the strand `(S j)^*` shows that the matrix of the open Hopf links of the `S l` is invertible.  Hence
the circle with framing `-1` and linking number `1`, and the circle with framing `1` and linking
number `-1`, coloured by the formal sum, do not act as zero on all the `S i`.  These are the
conditions `Δ₋ ≠ 0` and `Δ₊ ≠ 0` of Costantino, Geer and Patureau-Mirand.

* `FurtherNotions.KirbyColour.rightPartialTrace_encircle`: closing one of two strands inside a circle.
* `FurtherNotions.KirbyColour.encircle_rightDual`: a circle coloured by the dual of `X` is a circle
  coloured `X` that is clasped with the inverse braidings.
* `FurtherNotions.KirbyColour.exists_sum_smul_circle_ne_zero`: the framed circles do not vanish.
* `FurtherNotions.KirbyColour.exists_isSimple`: if one generic degree of a relative modular category
  has a simple object, then every generic degree has one.
* `FurtherNotions.KirbyColour.exists_stabilisation_ne_zero`: then the framed circles coloured by the
  Kirby colour of any generic degree do not vanish.
-/

open CategoryTheory MonoidalCategory BraidedCategory

universe w v u

namespace FurtherNotions.KirbyColour

section Pairings

open Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- A circle coloured `U` around the strands `A` and `B`, with the strand `B` closed on the right,
is a circle coloured `U` around the strand `A`, with a circle coloured `B` around it. -/
theorem rightPartialTrace_encircle_tensor (U U' A B B' : C) [ExactPairing U U']
    [ExactPairing U' U] [ExactPairing B B'] [ExactPairing B' B] :
    rightPartialTrace B B' (encircle U U' (A ⊗ B)) =
      rightPartialTrace U U' (monodromy A U ≫ A ◁ encircle B B' U) := by
  have h1 : monodromy (A ⊗ B) U = (α_ A B U).hom ≫ ((α_ A B U).inv ≫
      monodromy (A ⊗ B) U ≫ (α_ A B U).hom) ≫ (α_ A B U).inv := by simp
  have h2 : (α_ A U B).hom ≫ ((((α_ A U B).inv ≫ monodromy A U ▷ B ≫ (α_ A U B).hom) ≫
      A ◁ (β_ U B).hom) ≫ A ◁ (β_ B U).hom) ≫ (α_ A U B).inv =
      monodromy A U ▷ B ≫ (α_ A U B).hom ≫ A ◁ monodromy U B ≫ (α_ A U B).inv := by
    simp [monodromy]
  rw [encircle, h1, ← rightPartialTrace_tensor, monodromy_tensor_left,
    rightPartialTrace_cyclic (B ⊗ U) (U' ⊗ B') (U ⊗ B) (B' ⊗ U') (β_ B U).hom
      (matesAgree_braiding B B' U U'), rightPartialTrace_tensor, h2, rightPartialTrace_comp_left,
    rightPartialTrace_whiskerLeft]
  rfl

/-- A circle coloured by a two-sided dual `X'` of `X` is a circle coloured `X`, closed on the left,
that is clasped with the inverse braidings. -/
theorem encircle_dual (X X' V : C) [ExactPairing X X'] [ExactPairing X' X] :
    encircle X' X V = leftPartialTrace X X' ((β_ V X).inv ≫ (β_ X V).inv) := by
  have h1 : V ◁ η_ X' X ≫ (α_ V X' X).inv ≫ (β_ V X').hom ▷ X =
      (β_ V (𝟙_ C)).hom ≫ η_ X' X ▷ V ≫ (α_ X' X V).hom ≫ X' ◁ (β_ V X).inv ≫
        (α_ X' V X).inv := by
    rw [← braiding_naturality_right_assoc V (η_ X' X)]
    simp [braiding_tensor_right_hom]
  have h2 : (β_ X' V).hom ▷ X ≫ (α_ V X' X).hom ≫ V ◁ ε_ X X' =
      (α_ X' V X).hom ≫ X' ◁ (β_ X V).inv ≫ (α_ X' X V).inv ≫ ε_ X X' ▷ V ≫
        (β_ (𝟙_ C) V).hom := by
    rw [braiding_naturality_left (ε_ X X') V]
    simp [braiding_tensor_left_hom]
  dsimp only [encircle, rightPartialTrace, monodromy, leftPartialTrace]
  calc
    _ = (ρ_ V).inv ≫ (V ◁ η_ X' X ≫ (α_ V X' X).inv ≫ (β_ V X').hom ▷ X) ≫
          ((β_ X' V).hom ▷ X ≫ (α_ V X' X).hom ≫ V ◁ ε_ X X') ≫ (ρ_ V).hom := by
      simp
    _ = _ := by
      rw [h1, h2]
      simp

end Pairings

open RelativeModular

section Circle

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- A circle coloured `U` around the strands `A` and `B`, with the strand `B` closed on the right,
is a circle coloured `U` around the strand `A`, with a circle coloured `B` around it. -/
theorem rightPartialTrace_encircle (θ : 𝟭 C ≅ 𝟭 C) (U A B : C) :
    ModifiedTrace.rightPartialTrace θ B (encircle θ U (A ⊗ B)) =
      ModifiedTrace.rightPartialTrace θ U
        ((β_ A U).hom ≫ (β_ U A).hom ≫ A ◁ encircle θ B U) := by
  let _ := TensorCat.twistedPairing θ U
  let _ := TensorCat.twistedPairing θ B
  have h := rightPartialTrace_encircle_tensor U Uᘁ A B Bᘁ
  rw [Pivotal.monodromy, Category.assoc] at h
  exact h

/-- A circle coloured by the dual of `X` is a circle coloured `X` that is clasped with the inverse
braidings. -/
theorem encircle_rightDual {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) (X V : C) :
    encircle θ Xᘁ V =
      ModifiedTrace.rightPartialTrace θ X ((β_ X V).inv ≫ (β_ V X).inv) := by
  have h1 : ModifiedTrace.rightPartialTrace θ X ((β_ X V).inv ≫ (β_ V X).inv) =
      ModifiedTrace.leftPartialTrace θ X ((β_ V X).inv ≫ (β_ X V).inv) := by
    rw [← ModifiedTrace.rightPartialTrace_braiding_conj]
    simp
  rw [h1, ModifiedTrace.leftPartialTrace_eq hθ]
  let _ := TensorCat.twistedPairing θ X
  rw [← encircle_dual X Xᘁ V]
  exact @Pivotal.rightPartialTrace_eq_of_matesAgree C _ _ Xᘁ (Xᘁ)ᘁ X _
    (TensorCat.twistedPairing θ Xᘁ) _ _
    (ModifiedTrace.matesAgree_twistedPairing_rightDual hθ.1 X) _ _ _

end Circle

/-- Let `S l` be finitely many simple objects and `d l ≠ 0` coefficients such that the circle
coloured by `∑ l, d l • S l` around `S i ⊗ (S j)^*` is `0` for `i ≠ j` and `ζ / d i` times
evaluation followed by coevaluation for `i = j`, with `ζ ≠ 0`.  Then the circle with framing `1` and
linking number `-1` coloured by `∑ l, d l • S l` acts on some strand `S i` by a non-zero
endomorphism, and so does the circle with framing `-1` and linking number `1`. -/
theorem exists_sum_smul_circle_ne_zero {k : Type w} [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ)
    {n : ℕ} (hn : 0 < n) {S : Fin n → C} (hS : ∀ i, ModifiedTrace.IsSimple k (S i))
    {d : Fin n → k} (hd : ∀ i, d i ≠ 0) {ζ : k} (hζ : ζ ≠ 0)
    (h1 : ∀ i, ∑ l, d l • encircle θ (S l) (S i ⊗ (S i)ᘁ) =
      (ζ / d i) • (ModifiedTrace.twistedEvaluation θ (S i) ≫ η_ (S i) (S i)ᘁ))
    (h2 : ∀ i j, i ≠ j → ∑ l, d l • encircle θ (S l) (S i ⊗ (S j)ᘁ) = 0) :
    (∃ i, ∑ l, d l • ModifiedTrace.rightPartialTrace θ (S l)
      ((β_ (S l) (S i)).inv ≫ (β_ (S i) (S l)).inv ≫ S i ◁ θ.hom.app (S l)) ≠ 0) ∧
    ∃ i, ∑ l, d l • ModifiedTrace.rightPartialTrace θ (S l)
      ((β_ (S i) (S l)).hom ≫ (β_ (S l) (S i)).hom ≫ S i ◁ θ.inv.app (S l)) ≠ 0 := by
  have hsmul : ∀ (W V : C) (c : k) (f : V ⊗ W ⟶ V ⊗ W),
      ModifiedTrace.rightPartialTrace θ W (c • f) = c • ModifiedTrace.rightPartialTrace θ W f :=
    fun W V c f => @Pivotal.rightPartialTrace_smul C _ _ _ _ k _ _ _ W Wᘁ _
      (TensorCat.twistedPairing θ W) _ _ c f
  have hsum : ∀ (W V : C) (f : Fin n → (V ⊗ W ⟶ V ⊗ W)),
      ModifiedTrace.rightPartialTrace θ W (∑ l, f l) =
        ∑ l, ModifiedTrace.rightPartialTrace θ W (f l) :=
    fun W V f => @Pivotal.rightPartialTrace_sum C _ _ _ _ W Wᘁ _
      (TensorCat.twistedPairing θ W) _ _ _ Finset.univ f
  -- the open Hopf links and the twists of the simple objects
  choose a ha using fun i l => (hS i).2 (encircle θ (S l) (S i))
  choose b hb using fun i l => (hS i).2 (encircle θ (S l)ᘁ (S i))
  choose t ht using fun l => (hS l).2 (θ.hom.app (S l))
  choose t' ht' using fun l => (hS l).2 (θ.inv.app (S l))
  have htt : ∀ l, t l * t' l = 1 := fun l => (hS l).1 (by
    have h := θ.hom_inv_id_app (S l)
    simp only at ht ht'
    rw [← ht, ← ht'] at h
    simpa [smul_smul, mul_comm] using h)
  have hclose : ∀ i j l, ModifiedTrace.rightPartialTrace θ (S j)ᘁ
      (encircle θ (S l) (S i ⊗ (S j)ᘁ)) = (b l j * a i l) • 𝟙 (S i) := by
    intro i j l
    have hb' : encircle θ (S j)ᘁ (S l) = b l j • 𝟙 (S l) := (hb l j).symm
    have ha' : encircle θ (S l) (S i) = a i l • 𝟙 (S i) := (ha i l).symm
    rw [rightPartialTrace_encircle, hb', MonoidalLinear.whiskerLeft_smul,
      MonoidalCategory.whiskerLeft_id,
      Linear.comp_smul, Category.comp_id, Linear.comp_smul, hsmul, mul_smul, ← ha']
    rfl
  have hAB : Matrix.of a * Matrix.of (fun l j => d l * b l j) =
      Matrix.diagonal fun i => ζ / d i := by
    ext i j
    refine (hS i).1 ?_
    have h3 : (∑ l, a i l * (d l * b l j)) • 𝟙 (S i) =
        ModifiedTrace.rightPartialTrace θ (S j)ᘁ
          (∑ l, d l • encircle θ (S l) (S i ⊗ (S j)ᘁ)) := by
      rw [hsum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hsmul, hclose, smul_smul]
      congr 1
      ring
    simp only [Matrix.mul_apply, Matrix.of_apply]
    rw [h3]
    by_cases hij : i = j
    · subst hij
      rw [h1, hsmul, Matrix.diagonal_apply_eq]
      congr 1
      have h4 := ModifiedTrace.rightPartialTrace_cap_cup_twistedPairing hθ.1 (𝟙 (S i))
      rw [id_whiskerRight, Category.id_comp] at h4
      exact h4
    · rw [h2 i j hij, Matrix.diagonal_apply_ne _ hij, zero_smul]
      simpa using hsmul (S j)ᘁ (S i) 0 0
  have hdet : (Matrix.of a).det * (Matrix.of fun l j => d l * b l j).det ≠ 0 := by
    rw [← Matrix.det_mul, hAB, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun i _ => div_ne_zero hζ (hd i)
  constructor
  · by_contra! hall
    have h3 : Matrix.mulVec (Matrix.of fun l j => d l * b l j) (fun l => d l * t l) = 0 := by
      ext i
      refine (hS i).1 ?_
      have h4 : ∀ l, ModifiedTrace.rightPartialTrace θ (S l)
          ((β_ (S l) (S i)).inv ≫ (β_ (S i) (S l)).inv ≫ S i ◁ θ.hom.app (S l)) =
          (t l * b i l) • 𝟙 (S i) := by
        intro l
        have hb' : ModifiedTrace.rightPartialTrace θ (S l)
            ((β_ (S l) (S i)).inv ≫ (β_ (S i) (S l)).inv) = b i l • 𝟙 (S i) :=
          (encircle_rightDual hθ (S l) (S i)).symm.trans (hb i l).symm
        have ht' : θ.hom.app (S l) = t l • 𝟙 (S l) := (ht l).symm
        rw [ht', MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id,
          Linear.comp_smul, Category.comp_id, Linear.comp_smul, hsmul, hb', smul_smul]
      have h5 := congrArg (d i • ·) (hall i)
      simp only [h4, smul_smul, ← Finset.sum_smul, smul_zero] at h5
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, zero_smul]
      rw [← h5, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun l _ => by ring
    have h4 := congrFun (Matrix.eq_zero_of_mulVec_eq_zero (right_ne_zero_of_mul hdet) h3) ⟨0, hn⟩
    exact mul_ne_zero (hd _) (left_ne_zero_of_mul_eq_one (htt _)) h4
  · by_contra! hall
    have h3 : Matrix.mulVec (Matrix.of a) (fun l => d l * t' l) = 0 := by
      ext i
      refine (hS i).1 ?_
      have h4 : ∀ l, ModifiedTrace.rightPartialTrace θ (S l)
          ((β_ (S i) (S l)).hom ≫ (β_ (S l) (S i)).hom ≫ S i ◁ θ.inv.app (S l)) =
          (t' l * a i l) • 𝟙 (S i) := by
        intro l
        have ha' : ModifiedTrace.rightPartialTrace θ (S l)
            ((β_ (S i) (S l)).hom ≫ (β_ (S l) (S i)).hom) = a i l • 𝟙 (S i) := (ha i l).symm
        have ht'' : θ.inv.app (S l) = t' l • 𝟙 (S l) := (ht' l).symm
        rw [ht'', MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id,
          Linear.comp_smul, Category.comp_id, Linear.comp_smul, hsmul, ha', smul_smul]
      have h5 := hall i
      simp only [h4, smul_smul, ← Finset.sum_smul] at h5
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, zero_smul]
      rw [← h5]
      congr 1
      exact Finset.sum_congr rfl fun l _ => by ring
    have h4 := congrFun (Matrix.eq_zero_of_mulVec_eq_zero (left_ne_zero_of_mul hdet) h3) ⟨0, hn⟩
    exact mul_ne_zero (hd _) (right_ne_zero_of_mul_eq_one (htt _)) h4

section RelativeModular

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {G : Type*} [AddCommGroup G] {Z : Type*} [AddCommGroup Z] {θ : 𝟭 C ≅ 𝟭 C}
  {𝒞 : G → ObjectProperty C} {X : Set G} {σ : Z → C}

/-- If one generic degree of a relative modular category has a simple object, then every generic
degree has one: the circles coloured by the simple objects of that degree do not vanish. -/
theorem exists_isSimple (h : IsDeRenziRelativeModular k θ 𝒞 X σ) {g g' : G} (hg : g ∉ X)
    (hg' : g' ∉ X) {V : C} (hV : 𝒞 g V) (hs : ModifiedTrace.IsSimple k V) :
    ∃ W : C, 𝒞 g' W ∧ ModifiedTrace.IsSimple k W := by
  obtain ⟨t, n, S, hS, ζ, -, -, hζ, h1, h2, -⟩ := h.exists_trace
  obtain ⟨i, -, -⟩ := (h1 g hg).2 V hV hs
  by_contra! hall
  have : IsEmpty (Fin (n g')) := ⟨fun l => hall _ ((h1 g' hg').1 l).1 ((h1 g' hg').1 l).2.1⟩
  have h3 := h2 g g' hg hg' i
  rw [Finset.univ_eq_empty, Finset.sum_empty, eq_comm,
    smul_eq_zero_iff_right (div_ne_zero hζ ((h1 g hg).1 i).2.2.2)] at h3
  -- closing the strand `(S g i)^*` gives the identity of `S g i`
  have h4 : ModifiedTrace.rightPartialTrace θ (S g i)ᘁ
      (ModifiedTrace.twistedEvaluation θ (S g i) ≫ η_ (S g i) (S g i)ᘁ) = 𝟙 (S g i) := by
    have h5 := ModifiedTrace.rightPartialTrace_cap_cup_twistedPairing h.ribbon.1 (𝟙 (S g i))
    rw [id_whiskerRight, Category.id_comp] at h5
    exact h5
  have h5 : 𝟙 (S g i) = 0 := by
    rw [← h4, h3]
    simp [ModifiedTrace.rightPartialTrace]
  exact one_ne_zero (α := k) (((h1 g hg).1 i).2.1.1 (by simp [h5]))

/-- In a relative modular category with a simple object of generic degree the stabilisation scalars
of every generic degree `g` are not zero: with the trace `t` on the projective objects and
representatives `S l` of the simple objects of degree `g` up to tensoring with the objects `σ z`,
the circle with framing `1` and linking number `-1` coloured by the Kirby colour `∑ l, d(S l) • S l`
acts on some strand `S i` by a non-zero endomorphism, and so does the circle with framing `-1` and
linking number `1`. -/
theorem exists_stabilisation_ne_zero (h : IsDeRenziRelativeModular k θ 𝒞 X σ) {g₀ g : G}
    (hg₀ : g₀ ∉ X) (hg : g ∉ X) {V₀ : C} (hV₀ : 𝒞 g₀ V₀) (hs₀ : ModifiedTrace.IsSimple k V₀) :
    ∃ (t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k) (n : ℕ)
      (S : Fin n → C) (hS : ∀ l, isProjective C (S l)),
      ModifiedTrace.IsRightTrace θ (isProjective C) t ∧
      (∀ l, 𝒞 g (S l) ∧ ModifiedTrace.IsSimple k (S l)) ∧
      (∀ V : C, 𝒞 g V → ModifiedTrace.IsSimple k V → ∃! l, ∃ z : Z, Nonempty (V ≅ σ z ⊗ S l)) ∧
      (∃ i, ∑ l, t ⟨S l, hS l⟩ (𝟙 (S l)) • ModifiedTrace.rightPartialTrace θ (S l)
        ((β_ (S l) (S i)).inv ≫ (β_ (S i) (S l)).inv ≫ S i ◁ θ.hom.app (S l)) ≠ 0) ∧
      ∃ i, ∑ l, t ⟨S l, hS l⟩ (𝟙 (S l)) • ModifiedTrace.rightPartialTrace θ (S l)
        ((β_ (S i) (S l)).hom ≫ (β_ (S l) (S i)).hom ≫ S i ◁ θ.inv.app (S l)) ≠ 0 := by
  obtain ⟨V, hV, hVs⟩ := exists_isSimple h hg₀ hg hV₀ hs₀
  obtain ⟨t, n, S, hS, ζ, ht, -, hζ, h1, h2, h3⟩ := h.exists_trace
  obtain ⟨i, -, -⟩ := (h1 g hg).2 V hV hVs
  exact ⟨t, n g, S g, hS g, ht, fun l => ⟨((h1 g hg).1 l).1, ((h1 g hg).1 l).2.1⟩, (h1 g hg).2,
    exists_sum_smul_circle_ne_zero h.ribbon i.pos (fun l => ((h1 g hg).1 l).2.1)
      (fun l => ((h1 g hg).1 l).2.2.2) hζ (h2 g g hg hg) (h3 g g hg hg)⟩

end RelativeModular

end FurtherNotions.KirbyColour
