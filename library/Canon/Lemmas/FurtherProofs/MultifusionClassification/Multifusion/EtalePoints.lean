import Mathlib.CategoryTheory.Monoidal.CommMon_
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Points of separable commutative algebras

Let `A` be a commutative algebra in a symmetric monoidal category with a central copairing
`e : 𝟙 ⟶ A ⊗ A` that the product carries to the unit, as a separable commutative algebra has.  Two
points `x y : A ⟶ B` of `A` in a commutative algebra `B` have a locus of coincidence
`pair e x y : 𝟙 ⟶ B`, an idempotent, and `B ⊗ A` carries one further point.  Hence an element that
is killed by the degree of `A` gives algebras with arbitrarily many points that differ everywhere.

* `FurtherProofs.MultifusionClassification.Etale.act`: multiplication by an element.
* `FurtherProofs.MultifusionClassification.Etale.pair`: the locus of coincidence of two points.
* `FurtherProofs.MultifusionClassification.Etale.HasPoints`: algebras with points that differ
  everywhere on a non-zero element.
* `FurtherProofs.MultifusionClassification.Etale.HasPoints.succ`: one more point.
-/

universe v u

open CategoryTheory Limits MonoidalCategory MonObj

namespace FurtherProofs.MultifusionClassification.Etale

variable {S : Type u} [Category.{v} S] [MonoidalCategory S]

/-- Multiplication by an element of an algebra. -/
def act {B : S} [MonObj B] (z : 𝟙_ S ⟶ B) : B ⟶ B :=
  (ρ_ B).inv ≫ B ◁ z ≫ μ

section

variable {B : S} [MonObj B]

theorem act_comp_act (z w : 𝟙_ S ⟶ B) : act z ≫ act w = act (z ≫ act w) := by
  have h : μ[B] ≫ (ρ_ B).inv ≫ B ◁ w ≫ μ =
      (ρ_ (B ⊗ B)).inv ≫ (B ⊗ B) ◁ w ≫ (α_ B B B).hom ≫ B ◁ μ ≫ μ := by
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, mul_assoc]
  simp only [act, Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [h]
  monoidal

theorem one_comp_act (z : 𝟙_ S ⟶ B) : η ≫ act z = z := by
  rw [act, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, one_mul]
  monoidal

theorem act_one : act η[B] = 𝟙 B := by simp [act]

theorem act_comp_of_isMonHom {B' : S} [MonObj B'] (f : B ⟶ B') [IsMonHom f] (z : 𝟙_ S ⟶ B) :
    act z ≫ f = f ≫ act (z ≫ f) := by
  simp only [act, Category.assoc, IsMonHom.mul_hom, tensorHom_def,
    MonoidalCategory.whiskerLeft_comp]
  rw [rightUnitor_inv_naturality_assoc, whisker_exchange_assoc]

variable [BraidedCategory S] [IsCommMonObj B]

theorem act_eq_left (z : 𝟙_ S ⟶ B) : act z = (λ_ B).inv ≫ z ▷ B ≫ μ := by
  conv_rhs => rw [← IsCommMonObj.mul_comm B]
  rw [BraidedCategory.braiding_naturality_left_assoc, leftUnitor_inv_braiding_assoc, act]

theorem comp_act_comm (z w : 𝟙_ S ⟶ B) : z ≫ act w = w ≫ act z := by
  rw [act_eq_left w, act, leftUnitor_inv_naturality_assoc, rightUnitor_inv_naturality_assoc,
    whisker_exchange_assoc, unitors_inv_equal]

theorem act_comm (z w : 𝟙_ S ⟶ B) : act z ≫ act w = act w ≫ act z := by
  rw [act_comp_act, act_comp_act, comp_act_comm]

/-- Multiplication by an element is linear. -/
theorem act_whiskerRight_mul (z : 𝟙_ S ⟶ B) : act z ▷ B ≫ μ = μ ≫ act z := by
  have h : μ[B] ≫ (λ_ B).inv ≫ z ▷ B ≫ μ =
      (λ_ (B ⊗ B)).inv ≫ z ▷ (B ⊗ B) ≫ (α_ B B B).inv ≫ μ ▷ B ≫ μ := by
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, mul_assoc, Iso.inv_hom_id_assoc]
  rw [act_eq_left, h]
  simp only [comp_whiskerRight, Category.assoc]
  monoidal

end

section Pair

variable {A : S} [MonObj A] {B : S} [MonObj B] (e : 𝟙_ S ⟶ A ⊗ A)

/-- The locus on which two points coincide. -/
def pair (x y : A ⟶ B) : 𝟙_ S ⟶ B := e ≫ (x ⊗ₘ y) ≫ μ

theorem pair_self (hd : e ≫ μ[A] = η[A]) (x : A ⟶ B) [IsMonHom x] : pair e x x = η := by
  rw [pair, ← IsMonHom.mul_hom, reassoc_of% hd, IsMonHom.one_hom]

omit [MonObj A] in
theorem pair_comp {B' : S} [MonObj B'] (x y : A ⟶ B) (f : B ⟶ B') [IsMonHom f] :
    pair e x y ≫ f = pair e (x ≫ f) (y ≫ f) := by
  simp [pair]

variable [BraidedCategory S] [IsCommMonObj B]
  (hc : (λ_ A).inv ≫ e ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] =
      (ρ_ A).inv ≫ A ◁ e ≫ (α_ A A A).inv ≫ μ[A] ▷ A)

include hc in
theorem comp_act_pair (x y : A ⟶ B) [IsMonHom x] [IsMonHom y] :
    y ≫ act (pair e x y) = x ≫ act (pair e x y) := by
  have h := congrArg (fun t => t ≫ (x ⊗ₘ y) ≫ μ) hc
  have h1 : ((λ_ A).inv ≫ e ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]) ≫ (x ⊗ₘ y) ≫ μ =
      y ≫ act (pair e x y) := by
    have h3 : A ◁ μ[A] ≫ (x ⊗ₘ y) ≫ μ = (x ⊗ₘ (y ⊗ₘ y)) ≫ B ◁ μ ≫ μ := by
      rw [whiskerLeft_comp_tensorHom_assoc, IsMonHom.mul_hom, tensorHom_comp_whiskerLeft_assoc]
    rw [act_eq_left, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, pair,
      ← tensorHom_def_assoc]
    simp only [Category.assoc]
    rw [h3, ← associator_naturality_assoc, ← MonObj.mul_assoc, tensorHom_comp_whiskerRight_assoc,
      whiskerRight_comp_tensorHom_assoc]
  have h2 : ((ρ_ A).inv ≫ A ◁ e ≫ (α_ A A A).inv ≫ μ[A] ▷ A) ≫ (x ⊗ₘ y) ≫ μ =
      x ≫ act (pair e x y) := by
    have h3 : μ[A] ▷ A ≫ (x ⊗ₘ y) ≫ μ = ((x ⊗ₘ x) ⊗ₘ y) ≫ μ ▷ B ≫ μ := by
      rw [whiskerRight_comp_tensorHom_assoc, IsMonHom.mul_hom, tensorHom_comp_whiskerRight_assoc]
    rw [act, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, pair,
      ← tensorHom_def'_assoc]
    simp only [Category.assoc]
    rw [h3, MonObj.mul_assoc, associator_naturality_assoc, Iso.inv_hom_id_assoc,
      tensorHom_comp_whiskerLeft_assoc, whiskerLeft_comp_tensorHom_assoc]
  exact h1.symm.trans (h.trans h2)

include hc in
theorem pair_comp_act_pair (x y z : A ⟶ B) [IsMonHom x] [IsMonHom y] :
    pair e x y ≫ act (pair e y z) = pair e x y ≫ act (pair e x z) := by
  have h : ∀ a : A ⟶ B, pair e a z ≫ act (pair e x y) =
      e ≫ ((a ≫ act (pair e x y)) ⊗ₘ z) ≫ μ := fun a => by
    rw [← tensorHom_comp_whiskerRight_assoc, act_whiskerRight_mul]
    simp only [pair, Category.assoc]
  rw [comp_act_comm, comp_act_comm (pair e x y) (pair e x z), h, h, comp_act_pair e hc]

include hc in
theorem pair_symm (hd : e ≫ μ[A] = η[A]) (x y : A ⟶ B) [IsMonHom x] [IsMonHom y] :
    pair e x y = pair e y x := by
  have h : ∀ x y : A ⟶ B, IsMonHom x → IsMonHom y →
      pair e x y ≫ act (pair e y x) = pair e x y := fun x y _ _ => by
    rw [pair_comp_act_pair e hc, pair_self e hd, act_one, Category.comp_id]
  rw [← h x y ‹_› ‹_›, comp_act_comm, h y x ‹_› ‹_›]

end Pair

section Incl

variable [BraidedCategory S] (B A : S) [MonObj A] [MonObj B]

instance isMonHom_one : IsMonHom η[A] where
  mul_hom := by simp [unitors_equal]

/-- The inclusion of the first factor. -/
def inclLeft : B ⟶ B ⊗ A := (ρ_ B).inv ≫ B ◁ η[A]

/-- The inclusion of the second factor. -/
def inclRight : A ⟶ B ⊗ A := (λ_ A).inv ≫ η[B] ▷ A

instance : IsMonHom (inclLeft B A) := by unfold inclLeft; infer_instance

instance : IsMonHom (inclRight B A) := by unfold inclRight; infer_instance

theorem inclLeft_whiskerRight_mul :
    inclLeft B A ▷ (B ⊗ A) ≫ μ[B ⊗ A] = (α_ B B A).inv ≫ μ ▷ A := by
  have h : η[A] ▷ (B ⊗ A) ≫ (α_ A B A).inv ≫ (β_ A B).hom ▷ A ≫ (α_ B A A).hom ≫ B ◁ μ =
      (λ_ (B ⊗ A)).hom := by
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
      BraidedCategory.braiding_naturality_left, comp_whiskerRight_assoc,
      associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp, one_mul]
    simp
  have h2 : (μ ⊗ₘ μ) = (B ⊗ B) ◁ μ[A] ≫ μ[B] ▷ A := tensorHom_def' _ _
  simp only [inclLeft, tensorObj.mul_def, tensorμ, comp_whiskerRight, Category.assoc]
  rw [h2, associator_naturality_middle_assoc, ← associator_inv_naturality_right_assoc]
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc]
  rw [h]
  monoidal

theorem incl_mul : (inclLeft B A ⊗ₘ inclRight B A) ≫ μ[B ⊗ A] = 𝟙 (B ⊗ A) := by
  rw [tensorHom_def', Category.assoc, inclLeft_whiskerRight_mul, inclRight]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight, mul_one]
  monoidal

theorem inclLeft_act (z : 𝟙_ S ⟶ B ⊗ A) :
    inclLeft B A ≫ act z = (ρ_ B).inv ≫ B ◁ z ≫ (α_ B B A).inv ≫ μ ▷ A := by
  rw [act, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, inclLeft_whiskerRight_mul]

theorem pair_incl (e : 𝟙_ S ⟶ A ⊗ A) (x : A ⟶ B) :
    pair e (x ≫ inclLeft B A) (inclRight B A) = e ≫ x ▷ A := by
  rw [pair, ← whiskerRight_comp_tensorHom_assoc, incl_mul, Category.comp_id]

/-- Integration along the second factor. -/
def fibre (τ : A ⟶ 𝟙_ S) : B ⊗ A ⟶ B := B ◁ τ ≫ (ρ_ B).hom

omit [BraidedCategory S] [MonObj B] in
theorem comp_inclLeft_fibre (τ : A ⟶ 𝟙_ S) (q : 𝟙_ S ⟶ B) :
    q ≫ inclLeft B A ≫ fibre B A τ = (η[A] ≫ τ) ≫ q := by
  rw [inclLeft, fibre, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
  monoidal

theorem inclLeft_act_fibre (τ : A ⟶ 𝟙_ S) (z : 𝟙_ S ⟶ B ⊗ A) :
    inclLeft B A ≫ act z ≫ fibre B A τ = act (z ≫ fibre B A τ) := by
  have h : μ[B] ▷ A ≫ B ◁ τ ≫ (ρ_ B).hom = (B ⊗ B) ◁ τ ≫ (ρ_ _).hom ≫ μ := by
    rw [← whisker_exchange_assoc, rightUnitor_naturality]
  rw [← Category.assoc, inclLeft_act, fibre]
  simp only [Category.assoc]
  rw [h, act]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  monoidal

omit [BraidedCategory S] in
theorem comp_fibre_eq_one (τ : A ⟶ 𝟙_ S) (e : 𝟙_ S ⟶ A ⊗ A)
    (hτ : e ≫ A ◁ τ ≫ (ρ_ A).hom = η[A]) (x : A ⟶ B) [IsMonHom x] :
    (e ≫ x ▷ A) ≫ fibre B A τ = η := by
  rw [fibre, Category.assoc, ← whisker_exchange_assoc, rightUnitor_naturality,
    reassoc_of% hτ, IsMonHom.one_hom]

instance isMonHom_mul [IsCommMonObj B] : IsMonHom μ[B] where
  one_hom := by simp [tensorObj.one_def, ← unitors_equal]
  mul_hom := by
    simp [tensorObj.mul_def]

/-- The value of a point on functions on `B ⊗ A`. -/
def eval (y : A ⟶ B) : B ⊗ A ⟶ B := B ◁ y ≫ μ

instance [IsCommMonObj B] (y : A ⟶ B) [IsMonHom y] : IsMonHom (eval B A y) := by
  unfold eval; infer_instance

omit [BraidedCategory S] in
theorem inclLeft_eval (y : A ⟶ B) [IsMonHom y] : inclLeft B A ≫ eval B A y = 𝟙 B := by
  rw [inclLeft, eval, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, IsMonHom.one_hom]
  simp

omit [BraidedCategory S] [MonObj A] in
theorem inclRight_eval (y : A ⟶ B) : inclRight B A ≫ eval B A y = y := by
  rw [inclRight, eval, Category.assoc, ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc,
    one_mul]
  simp

end Incl

section Step

variable [SymmetricCategory S] [Preadditive S] {A : S} [MonObj A]
  [IsCommMonObj A] (e : 𝟙_ S ⟶ A ⊗ A)

/-- Some non-zero element that `t` kills lives on a commutative algebra with `N` points of `A`
that differ everywhere on it. -/
def HasPoints (t : 𝟙_ S ⟶ 𝟙_ S) (N : ℕ) : Prop :=
  ∃ (B : S) (_ : MonObj B) (_ : IsCommMonObj B) (x : Fin N → (A ⟶ B)) (q : 𝟙_ S ⟶ B),
    (∀ i, IsMonHom (x i)) ∧ q ≠ 0 ∧ t ≫ q = 0 ∧
      ∀ i j, i ≠ j → q ≫ act (pair e (x i) (x j)) = 0

variable {e}
  (hc : (λ_ A).inv ≫ e ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] =
      (ρ_ A).inv ≫ A ◁ e ≫ (α_ A A A).inv ≫ μ[A] ▷ A)
  (hd : e ≫ μ[A] = η[A]) {τ : A ⟶ 𝟙_ S} (hτ : e ≫ A ◁ τ ≫ (ρ_ A).hom = η[A])

include hc hd hτ in
theorem HasPoints.succ {N : ℕ} (h : HasPoints e (η[A] ≫ τ) N)
    (hN : ∀ {B : S} (q : 𝟙_ S ⟶ B), N • q = 0 → q = 0) : HasPoints e (η[A] ≫ τ) (N + 1) := by
  obtain ⟨B, _, _, x, q, hx, hq, htq, hxq⟩ := h
  let L := inclLeft B A
  let R := inclRight B A
  let E (i : Fin N) := pair e (x i ≫ L) R
  have hact (i j) (hij : i ≠ j) : q ≫ L ≫ act (pair e (x i ≫ L) (x j ≫ L)) = 0 := by
    rw [← pair_comp, ← act_comp_of_isMonHom, reassoc_of% hxq i j hij, zero_comp]
  have hE (i j) : act (E i) ≫ act (E j) = act (E i) ≫ act (pair e (x i ≫ L) (x j ≫ L)) := by
    have := hx i
    have := hx j
    rw [act_comp_act, act_comp_act]
    congr 1
    change pair e (x i ≫ L) R ≫ act (pair e (x j ≫ L) R) = pair e (x i ≫ L) R ≫ _
    rw [pair_symm e hc hd (x j ≫ L) R, pair_comp_act_pair e hc]
  have hself (i) : act (E i) ≫ act (E i) = act (E i) := by
    have := hx i
    rw [hE, pair_self e hd, act_one, Category.comp_id]
  have hne (i j) (hij : i ≠ j) : q ≫ L ≫ act (E i) ≫ act (E j) = 0 := by
    rw [hE, act_comm, reassoc_of% hact i j hij, zero_comp]
  let q' := q ≫ L - ∑ i, q ≫ L ≫ act (E i)
  have hcomp {Z : S} (f : B ⊗ A ⟶ Z) : q' ≫ f = q ≫ L ≫ f - ∑ i, q ≫ L ≫ act (E i) ≫ f := by
    simp [q', Preadditive.sub_comp, Preadditive.sum_comp]
  have hq' : q' ≠ 0 := by
    intro h0
    refine hq (hN q ?_)
    have h1 := hcomp (fibre B A τ)
    have h2 (i) : q ≫ L ≫ act (E i) ≫ fibre B A τ = q := by
      have := hx i
      change q ≫ inclLeft B A ≫ act (pair e (x i ≫ inclLeft B A) (inclRight B A)) ≫ _ = q
      rw [inclLeft_act_fibre, pair_incl, comp_fibre_eq_one B A τ e hτ, act_one, Category.comp_id]
    have h3 : q ≫ L ≫ fibre B A τ = 0 := (comp_inclLeft_fibre B A τ q).trans htq
    rw [h0, zero_comp, h3, Finset.sum_congr rfl fun i _ => h2 i] at h1
    simpa using h1.symm
  have h0 (i j) (hij : i ≠ j) : q' ≫ act (pair e (x i ≫ L) (x j ≫ L)) = 0 := by
    rw [hcomp, hact i j hij, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [act_comm, reassoc_of% hact i j hij, zero_comp]
  have h1 (i) : q' ≫ act (E i) = 0 := by
    rw [hcomp, Finset.sum_eq_single i (fun j _ hj => hne j i hj) (by simp), hself, sub_self]
  refine ⟨B ⊗ A, inferInstance, inferInstance,
    Fin.snoc (α := fun _ => A ⟶ B ⊗ A) (fun i => x i ≫ L) R, q', ?_, hq', ?_, ?_⟩
  · refine Fin.lastCases ?_ fun i => ?_
    · rw [Fin.snoc_last]
      exact inferInstanceAs (IsMonHom (inclRight B A))
    · have := hx i
      rw [Fin.snoc_castSucc]
      exact inferInstanceAs (IsMonHom (x i ≫ inclLeft B A))
  · have hz {Z : S} (f : B ⟶ Z) : (η[A] ≫ τ) ≫ q ≫ f = 0 := by
      rw [← Category.assoc, htq, zero_comp]
    simp only [q', Preadditive.comp_sub, Preadditive.comp_sum, hz, Finset.sum_const_zero, sub_zero]
  · refine Fin.lastCases (Fin.lastCases (fun h => absurd rfl h) fun i _ => ?_) fun i =>
      Fin.lastCases (fun _ => ?_) fun j hij => ?_
    · have := hx i
      rw [Fin.snoc_last, Fin.snoc_castSucc, pair_symm e hc hd]
      exact h1 i
    · rw [Fin.snoc_last, Fin.snoc_castSucc]
      exact h1 i
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact h0 i j fun h => hij (by rw [h])

end Step

end FurtherProofs.MultifusionClassification.Etale
