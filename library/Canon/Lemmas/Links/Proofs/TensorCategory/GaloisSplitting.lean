/-
Galois extensions and the idempotents of the tensor square.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Multifusion.EtalePoints
import Canon.Lemmas.TensorCat.Gauging.GradeProj
import Canon.Published.TensorCategory.GaloisExtension

/-!
# Galois extensions and the idempotents of the tensor square

Let `A` be a commutative algebra object of a braided category with an addition of morphisms, and `σ`
a finite family of homomorphisms from `A` to `A`.  The morphisms `s ⊗ t ↦ s σ(t)` make `A ⊗ A` a
product of copies of `A` exactly when `A ⊗ A` has the idempotents that belong to the factors of such
a product, and then there is just one family of such idempotents.  In particular a Galois extension
has exactly one such family for its group.
-/

open CategoryTheory MonoidalCategory Limits
open scoped MonObj

namespace Published.Links.GaloisSplitting

open FurtherProofs.MultifusionClassification.Etale TensorCat.Gauging

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Point

variable {B X : C} [MonObj B]

/-- The unit point multiplies as the identity. -/
theorem mulPoint_one (q : X ⟶ B) : mulPoint η[B] q = q := by
  simp [mulPoint, tensorHom_def']

/-- A homomorphism of algebras is compatible with the multiplication by points. -/
theorem mulPoint_comp {B' : C} [MonObj B'] (f : B ⟶ B') [IsMonHom f] (e : 𝟙_ C ⟶ B) (q : X ⟶ B) :
    mulPoint e q ≫ f = mulPoint (e ≫ f) (q ≫ f) := by
  simp [mulPoint]

theorem comp_mulPoint {Y : C} (f : Y ⟶ X) (e : 𝟙_ C ⟶ B) (q : X ⟶ B) :
    f ≫ mulPoint e q = mulPoint e (f ≫ q) := by
  simp only [mulPoint, tensorHom_def', MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [leftUnitor_inv_naturality_assoc]

/-- The multiplication by points is associative. -/
theorem mulPoint_mul {Y : C} (e : 𝟙_ C ⟶ B) (q : X ⟶ B) (r : Y ⟶ B) :
    mulPoint e ((q ⊗ₘ r) ≫ μ[B]) = (mulPoint e q ⊗ₘ r) ≫ μ[B] := by
  have h : B ◁ μ[B] ≫ μ[B] = (α_ B B B).inv ≫ μ[B] ▷ B ≫ μ[B] := by
    rw [MonObj.mul_assoc, Iso.inv_hom_id_assoc]
  have h1 : (mulPoint e q ⊗ₘ r) = (λ_ X).inv ▷ Y ≫ ((e ⊗ₘ q) ⊗ₘ r) ≫ μ[B] ▷ B := by
    rw [tensorHom_comp_whiskerRight, whiskerRight_comp_tensorHom]
    rfl
  rw [mulPoint, ← tensorHom_comp_whiskerLeft_assoc, h, h1, associator_inv_naturality_assoc]
  simp

section Additive

variable [Preadditive C] [MonoidalPreadditive C]

theorem zero_mulPoint (q : X ⟶ B) : mulPoint (0 : 𝟙_ C ⟶ B) q = 0 := by
  simp [mulPoint]

theorem sum_mulPoint {ι : Type*} (s : Finset ι) (e : ι → (𝟙_ C ⟶ B)) (q : X ⟶ B) :
    mulPoint (∑ i ∈ s, e i) q = ∑ i ∈ s, mulPoint (e i) q := by
  simp [mulPoint, sum_tensor, Preadditive.comp_sum, Preadditive.sum_comp]

end Additive

end Point

variable [BraidedCategory C] (A : C) [MonObj A]

/-- The product of the elements `1 ⊗ t` and `s ⊗ 1` is `s ⊗ t`, up to the braiding. -/
theorem inclRight_inclLeft_mul : (inclRight A A ⊗ₘ inclLeft A A) ≫ μ[A ⊗ A] = (β_ A A).hom := by
  have h : (inclRight A A ⊗ₘ inclLeft A A) =
      ((λ_ A).inv ⊗ₘ (ρ_ A).inv) ≫ ((η[A] ⊗ₘ 𝟙 A) ⊗ₘ (𝟙 A ⊗ₘ η[A])) := by
    simp [inclRight, inclLeft]
  have h1 : (η[A] ⊗ₘ 𝟙 A) ≫ μ[A] = (λ_ A).hom := by simp
  have h2 : (𝟙 A ⊗ₘ η[A]) ≫ μ[A] = (ρ_ A).hom := by simp
  rw [h, MonObj.tensorObj.mul_def, Category.assoc, tensorμ_natural_assoc, tensorHom_comp_tensorHom,
    h1, h2, tensorμ]
  monoidal

variable {A} [IsCommMonObj A] [Preadditive C] [MonoidalPreadditive C] {ι : Type w} [Fintype ι]
  [DecidableEq ι] {σ : ι → (A ⟶ A)} [∀ i, IsMonHom (σ i)]

omit [Fintype ι] in
/-- A point that goes to the unit or to zero under `s ⊗ t ↦ s σ(t)` multiplies as the identity or as
zero there. -/
theorem mulPoint_comp_eval {i j : ι} {e : 𝟙_ C ⟶ A ⊗ A}
    (he : e ≫ A ◁ σ j ≫ μ[A] = if i = j then η[A] else 0) {X : C} (q : X ⟶ A ⊗ A) :
    mulPoint e q ≫ A ◁ σ j ≫ μ[A] = if i = j then q ≫ A ◁ σ j ≫ μ[A] else 0 := by
  have h := mulPoint_comp (eval A A (σ j)) e q
  rw [eval, he] at h
  rw [h]
  split_ifs
  · rw [mulPoint_one]
  · rw [zero_mulPoint]

omit [∀ i, IsMonHom (σ i)] in
/-- The idempotents of a splitting decompose every element of `A ⊗ A`. -/
theorem sum_mulPoint_e (S : GaloisSplitting σ) :
    ∑ i, mulPoint (S.e i) ((A ◁ σ i ≫ μ[A]) ≫ inclLeft A A) = 𝟙 (A ⊗ A) := by
  have h : ∀ i, mulPoint (S.e i) ((A ◁ σ i ≫ μ[A]) ≫ inclLeft A A) = mulPoint (S.e i) (𝟙 _) := by
    intro i
    have h1 : mulPoint (S.e i) (inclRight A A) = mulPoint (S.e i) (σ i ≫ inclLeft A A) := S.twist i
    have h2 : μ[A] = (β_ A A).inv ≫ μ[A] := by
      rw [Iso.eq_inv_comp, IsCommMonObj.mul_comm]
    have h3 : (A ◁ σ i ≫ μ[A]) ≫ inclLeft A A =
        (β_ A A).inv ≫ ((σ i ≫ inclLeft A A) ⊗ₘ inclLeft A A) ≫ μ[A ⊗ A] := by
      rw [h2, Category.assoc, Category.assoc, IsMonHom.mul_hom,
        BraidedCategory.braiding_inv_naturality_right_assoc, whiskerRight_comp_tensorHom_assoc]
    rw [h3, ← comp_mulPoint, mulPoint_mul, ← h1, ← mulPoint_mul, inclRight_inclLeft_mul,
      comp_mulPoint, Iso.inv_hom_id]
  rw [Finset.sum_congr rfl fun i _ => h i, ← sum_mulPoint, S.sum, mulPoint_one]

/-- The morphism to `A ⊗ A` with given components. -/
def lift (S : GaloisSplitting σ) {X : C} (f : ι → (X ⟶ A)) : X ⟶ A ⊗ A :=
  ∑ i, mulPoint (S.e i) (f i ≫ inclLeft A A)

theorem lift_comp (S : GaloisSplitting σ) {X : C} (f : ι → (X ⟶ A)) (j : ι) :
    lift S f ≫ A ◁ σ j ≫ μ[A] = f j := by
  have h : inclLeft A A ≫ A ◁ σ j ≫ μ[A] = 𝟙 A := inclLeft_eval A A (σ j)
  simp only [lift, Preadditive.sum_comp, mulPoint_comp_eval (S.diag _ j), Category.assoc, h,
    Category.comp_id]
  exact Fintype.sum_ite_eq' j f

omit [∀ i, IsMonHom (σ i)] in
theorem lift_eq (S : GaloisSplitting σ) {X : C} (f : X ⟶ A ⊗ A) :
    lift S (fun i => f ≫ A ◁ σ i ≫ μ[A]) = f := by
  have h := congrArg (f ≫ ·) (sum_mulPoint_e S)
  simpa only [lift, Preadditive.comp_sum, comp_mulPoint, Category.comp_id, Category.assoc] using h

/-- A splitting makes `A ⊗ A` the product of copies of `A`. -/
def isLimit (S : GaloisSplitting σ) : IsLimit (Fan.mk (A ⊗ A) fun i => A ◁ σ i ≫ μ[A]) :=
  Fan.IsLimit.mk _ (fun s => lift S s.proj) (fun s => lift_comp S s.proj) fun _ m hm =>
    (lift_eq S m).symm.trans (congrArg (lift S) (funext hm))

omit [Fintype ι] [MonoidalPreadditive C] [Preadditive C] [DecidableEq ι] [BraidedCategory C]
  [IsCommMonObj A] [∀ i, IsMonHom (σ i)] in
/-- Two morphisms to `A ⊗ A` with the same components are equal. -/
theorem hom_ext (L : IsLimit (Fan.mk (A ⊗ A) fun i => A ◁ σ i ≫ μ[A])) {X : C} {f g : X ⟶ A ⊗ A}
    (h : ∀ i, f ≫ A ◁ σ i ≫ μ[A] = g ≫ A ◁ σ i ≫ μ[A]) : f = g :=
  Fan.IsLimit.hom_ext L f g h

/-- The splitting of a product: the idempotents are the units of the factors. -/
def splitting (L : IsLimit (Fan.mk (A ⊗ A) fun i => A ◁ σ i ≫ μ[A])) : GaloisSplitting σ :=
  let e (i : ι) : 𝟙_ C ⟶ A ⊗ A := Fan.IsLimit.lift L fun j => if i = j then η[A] else 0
  have he (i j : ι) : e i ≫ A ◁ σ j ≫ μ[A] = if i = j then η[A] else 0 := Fan.IsLimit.fac L _ j
  { e := e
    mul := fun i j => hom_ext L fun k => by
      rw [mulPoint_comp_eval (he i k), he]
      split_ifs with h1 h2 h3 h4 <;> simp_all
    sum := hom_ext L fun k => by
      have h : η[A ⊗ A] ≫ A ◁ σ k ≫ μ[A] = η[A] := IsMonHom.one_hom (eval A A (σ k))
      rw [Preadditive.sum_comp, h, Finset.sum_congr rfl fun i _ => he i k]
      exact Fintype.sum_ite_eq' k fun _ => η[A]
    twist := fun i => hom_ext L fun k => by
      have h : ((λ_ A).inv ≫ η[A] ▷ A) ≫ A ◁ σ k ≫ μ[A] = σ k := inclRight_eval A A (σ k)
      have h1 : ((ρ_ A).inv ≫ A ◁ η[A]) ≫ A ◁ σ k ≫ μ[A] = 𝟙 A := inclLeft_eval A A (σ k)
      rw [mulPoint_comp_eval (he i k), mulPoint_comp_eval (he i k), h, Category.assoc, h1,
        Category.comp_id]
      split_ifs with h2
      · rw [h2]
      · rfl
    diag := he }

/-- The morphisms `s ⊗ t ↦ s σ(t)` make `A ⊗ A` the product of copies of `A` exactly when there is a
splitting. -/
theorem nonempty_isLimit_iff :
    Nonempty (IsLimit (Fan.mk (A ⊗ A) fun i => A ◁ σ i ≫ μ[A])) ↔ Nonempty (GaloisSplitting σ) :=
  ⟨fun ⟨L⟩ => ⟨splitting L⟩, fun ⟨S⟩ => ⟨isLimit S⟩⟩

/-- There is at most one splitting. -/
theorem subsingleton : Subsingleton (GaloisSplitting σ) where
  allEq S T := by
    have h : S.e = T.e := funext fun i => hom_ext (isLimit S) fun j => by rw [S.diag, T.diag]
    cases S
    cases T
    congr

/-- A Galois extension has exactly one splitting for its group. -/
theorem nonempty_unique {G : Type w} [Group G] [Fintype G] [DecidableEq G] {σ : G →* End A}
    (h : TensorCategory.IsGaloisExtension A σ) :
    Nonempty (Unique (GaloisSplitting fun g => (σ g : A ⟶ A))) := by
  have := h.isMonHom
  have := subsingleton (σ := fun g => (σ g : A ⟶ A))
  obtain ⟨S⟩ := nonempty_isLimit_iff.1 h.nonempty_isLimit
  exact ⟨uniqueOfSubsingleton S⟩

end Published.Links.GaloisSplitting
