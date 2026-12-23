/-
Sums of composites through a class of objects, and summands up to such sums.
-/
import Canon.Lemmas.CategoryTheory.KrullSchmidt.Retract
import Canon.Lemmas.CategoryTheory.KrullSchmidt.Summand
import Canon.Lemmas.CategoryTheory.SumRetract
import Canon.Lemmas.KTheory.SplitK0

/-!
# Sums of composites through a class of objects

* `Supplements.exists_local_idempotents`: if the image of an object under a full and faithful
  functor is a sum of objects with local endomorphism rings, then its identity is a sum of
  idempotents with local corners.
* `Supplements.sumsThrough`: the sums of composites through objects of a class.
* `Supplements.isSumRetract_or_exists_complement`: where each idempotent, or its complement, is
  such a sum, each summand, or a complement of it, is a summand of a sum of objects of the class.
-/

open CategoryTheory CategoryTheory.Limits Idempotents KTheory

namespace Supplements

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

section Local

variable {C : Type*} [Category* C] [Preadditive C]

/-- An object with local endomorphism ring that is a retract of a sum of members of a family is a
retract of one of them. -/
theorem exists_retract_of_isSumRetract {ι : Type*} {X : ι → C} {P : C} (hP : IsLocalRing (End P))
    (h : IsSumRetract X P) : ∃ (i : ι) (a : P ⟶ X i) (r : X i ⟶ P), a ≫ r = 𝟙 P := by
  obtain ⟨τ, _, σ, u, v, huv⟩ := h
  obtain ⟨t, -, ht⟩ := exists_isIso_of_isIso_sum_of_isLocalRing hP Finset.univ
    (fun t => u t ≫ v t) (by rw [huv]; infer_instance)
  exact ⟨σ t, u t, v t ≫ inv (u t ≫ v t), by rw [← Category.assoc, IsIso.hom_inv_id]⟩

variable {D : Type*} [Category* D] [Preadditive D] (F : D ⥤ C) [F.Additive] [F.Full] [F.Faithful]
  [HasFiniteBiproducts C]

/-- The identity of an object whose image is a sum of objects with local endomorphism rings is a
sum of idempotents with local corners. -/
theorem exists_local_idempotents {f : D} {n : ℕ} {S : Fin n → C} (hS : ∀ i, IsLocalRing (End (S i)))
    (φ : F.obj f ≅ ⨁ S) : ∃ ε : Fin n → (f ⟶ f), (∀ j, ε j ≫ ε j = ε j) ∧ ∑ j, ε j = 𝟙 f ∧
      ∀ j, ∀ x : f ⟶ f, ε j ≫ x ≫ ε j = x → (∃ y, ε j ≫ y ≫ ε j = y ∧ x ≫ y = ε j) ∨
        ∃ y, ε j ≫ y ≫ ε j = y ∧ (ε j - x) ≫ y = ε j := by
  obtain ⟨a, b, hab, hsum⟩ : ∃ (a : ∀ j, S j ⟶ F.obj f) (b : ∀ j, F.obj f ⟶ S j),
      (∀ j, a j ≫ b j = 𝟙 (S j)) ∧ ∑ j, b j ≫ a j = 𝟙 (F.obj f) := by
    refine ⟨fun j => biproduct.ι S j ≫ φ.inv, fun j => φ.hom ≫ biproduct.π S j, by simp, ?_⟩
    calc ∑ j, (φ.hom ≫ biproduct.π S j) ≫ biproduct.ι S j ≫ φ.inv =
          φ.hom ≫ (∑ j, biproduct.π S j ≫ biproduct.ι S j) ≫ φ.inv := by
          simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
      _ = 𝟙 _ := by rw [biproduct.total, Category.id_comp, φ.hom_inv_id]
  choose ε hε using fun j => F.map_surjective (b j ≫ a j)
  have hεε : ∀ j, ε j ≫ ε j = ε j := fun j => F.map_injective (by
    simp only [F.map_comp, hε, Category.assoc, reassoc_of% (hab j)])
  have unit : ∀ (j : Fin n) (x : f ⟶ f), ε j ≫ x = x →
      IsUnit (M := End (S j)) (a j ≫ F.map x ≫ b j) → ∃ y, ε j ≫ y ≫ ε j = y ∧ x ≫ y = ε j := by
    intro j x h1 hx
    obtain ⟨z, hz⟩ := hx.exists_left_inv
    have hz' : (a j ≫ F.map x ≫ b j) ≫ (z : S j ⟶ S j) = 𝟙 (S j) := hz
    obtain ⟨y, hy⟩ := F.map_surjective (b j ≫ (z : S j ⟶ S j) ≫ a j)
    refine ⟨y, F.map_injective ?_, F.map_injective ?_⟩
    · simp only [F.map_comp, hy, hε, Category.assoc, reassoc_of% (hab j)]
    · rw [← h1, F.map_comp, F.map_comp, hy, hε]
      simp only [Category.assoc] at hz' ⊢
      rw [reassoc_of% hz']
  refine ⟨ε, hεε, F.map_injective ?_, fun j x hx => ?_⟩
  · rw [F.map_sum, F.map_id, ← hsum]
    exact Finset.sum_congr rfl fun j _ => hε j
  · have h1 : ε j ≫ x = x := by rw [← hx, reassoc_of% (hεε j)]
    have := hS j
    refine (IsLocalRing.isUnit_or_isUnit_of_add_one (R := End (S j))
      (add_sub_cancel (a j ≫ F.map x ≫ b j) (𝟙 (S j)))).imp (unit j x h1) fun h =>
        unit j (ε j - x) ?_ ?_
    · rw [Preadditive.comp_sub, hεε, h1]
    · have h2 : a j ≫ F.map (ε j - x) ≫ b j = 𝟙 (S j) - a j ≫ F.map x ≫ b j := by
        rw [F.map_sub, Preadditive.sub_comp, Preadditive.comp_sub, hε, Category.assoc, hab,
          Category.comp_id, hab]
      rw [h2]
      exact h

end Local

/-- The sums of composites through objects of `S`. -/
def sumsThrough {D : Type*} [Category* D] [Preadditive D] (S : D → Prop) (P Q : D) :
    AddSubgroup (P ⟶ Q) :=
  AddSubgroup.closure {f | ∃ Z, S Z ∧ ∃ (u : P ⟶ Z) (v : Z ⟶ Q), f = u ≫ v}

variable {D : Type*} [Category* D] [Preadditive D] {S : D → Prop}

/-- Sums of composites through objects of `S` compose with morphisms on the right. -/
theorem sumsThrough_comp_mem {P Q R : D} {z : P ⟶ Q} (hz : z ∈ sumsThrough S P Q) (x : Q ⟶ R) :
    z ≫ x ∈ sumsThrough S P R := by
  induction hz using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨Z, hZ, u, v, rfl⟩ := hz
    exact AddSubgroup.subset_closure ⟨Z, hZ, u, v ≫ x, Category.assoc _ _ _⟩
  | zero => rw [zero_comp]; exact zero_mem _
  | add z z' _ _ h h' => rw [Preadditive.add_comp]; exact add_mem h h'
  | neg z _ h => rw [Preadditive.neg_comp]; exact neg_mem h

/-- Sums of composites through objects of `S` compose with morphisms on the left. -/
theorem comp_sumsThrough_mem {P Q R : D} {z : Q ⟶ R} (hz : z ∈ sumsThrough S Q R) (x : P ⟶ Q) :
    x ≫ z ∈ sumsThrough S P R := by
  induction hz using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨Z, hZ, u, v, rfl⟩ := hz
    exact AddSubgroup.subset_closure ⟨Z, hZ, x ≫ u, v, (Category.assoc _ _ _).symm⟩
  | zero => rw [comp_zero]; exact zero_mem _
  | add z z' _ _ h h' => rw [Preadditive.comp_add]; exact add_mem h h'
  | neg z _ h => rw [Preadditive.comp_neg]; exact neg_mem h

/-- A sum of composites through objects of `S` as a sum over a finite type. -/
theorem exists_sum_of_mem_sumsThrough {P Q : D} {f : P ⟶ Q} (hf : f ∈ sumsThrough S P Q) :
    ∃ (τ : Type) (_ : Fintype τ) (Z : τ → {Z : D // S Z}) (u : ∀ t, P ⟶ (Z t).1)
      (v : ∀ t, (Z t).1 ⟶ Q), ∑ t, u t ≫ v t = f := by
  induction hf using AddSubgroup.closure_induction with
  | mem f hf =>
    obtain ⟨Z, hZ, u, v, rfl⟩ := hf
    exact ⟨PUnit, inferInstance, fun _ => ⟨Z, hZ⟩, fun _ => u, fun _ => v, by simp⟩
  | zero => exact ⟨PEmpty, inferInstance, PEmpty.elim, fun t => t.elim, fun t => t.elim, by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨τ, _, Z, u, v, rfl⟩ := hf
    obtain ⟨τ', _, Z', u', v', rfl⟩ := hg
    exact ⟨τ ⊕ τ', inferInstance, Sum.elim Z Z', fun t => match t with
      | .inl t => u t
      | .inr t => u' t, fun t => match t with
      | .inl t => v t
      | .inr t => v' t, Fintype.sum_sum_type _⟩
  | neg f _ hf =>
    obtain ⟨τ, _, Z, u, v, rfl⟩ := hf
    exact ⟨τ, inferInstance, Z, fun t => -u t, v, by simp⟩

variable {C : Type*} [Category* C] [Preadditive C] (F : D ⥤ C) [F.Additive]

/-- A summand of an object whose projection is a sum of composites through objects of `S` is a
retract of a sum of them. -/
theorem isSumRetract_of_mem_sumsThrough {f : D} {P : C} (i : P ⟶ F.obj f) (p : F.obj f ⟶ P)
    (hip : i ≫ p = 𝟙 P) {x : f ⟶ f} (hx : p ≫ i = F.map x) (hxS : x ∈ sumsThrough S f f) :
    IsSumRetract (fun z : {z : D // S z} => F.obj z.1) P := by
  obtain ⟨τ, _, Z, u, v, rfl⟩ := exists_sum_of_mem_sumsThrough hxS
  refine ⟨τ, inferInstance, Z, fun t => i ≫ F.map (u t), fun t => F.map (v t) ≫ p, ?_⟩
  calc ∑ t, (i ≫ F.map (u t)) ≫ F.map (v t) ≫ p = i ≫ F.map (∑ t, u t ≫ v t) ≫ p := by
        simp only [F.map_sum, F.map_comp, Preadditive.comp_sum, Preadditive.sum_comp,
          Category.assoc]
    _ = 𝟙 P := by
        rw [← hx]
        simp only [Category.assoc, hip, Category.comp_id]

variable [HasFiniteBiproducts C] [IsIdempotentComplete C] [F.Full] [F.Faithful]

/-- Let `X` be the image of an idempotent `c` such that each idempotent of its corner, or its
complement, is a sum of composites through objects of `S`. Then a summand of `X`, or a complement
of it, is a retract of a sum of objects of `S`. -/
theorem isSumRetract_or_exists_complement {f : D} {c : f ⟶ f}
    (hc : ∀ x : f ⟶ f, x ≫ x = x → c ≫ x ≫ c = x →
      x ∈ sumsThrough S f f ∨ c - x ∈ sumsThrough S f f)
    {X P : C} (i : X ⟶ F.obj f) (p : F.obj f ⟶ X) (hip : i ≫ p = 𝟙 X) (hpi : p ≫ i = F.map c)
    (a : P ⟶ X) (r : X ⟶ P) (har : a ≫ r = 𝟙 P) :
    IsSumRetract (fun z : {z : D // S z} => F.obj z.1) P ∨
      ∃ P', SplitK0.of X = SplitK0.of P + SplitK0.of P' ∧
        IsSumRetract (fun z : {z : D // S z} => F.obj z.1) P' := by
  obtain ⟨P', i', p', h1, h2, h3, h4⟩ := exists_complement_of_retract a r har
  obtain ⟨x, hx⟩ := F.map_surjective (p ≫ r ≫ a ≫ i)
  have hxx : x ≫ x = x := F.map_injective (by
    rw [F.map_comp, hx]
    simp only [Category.assoc, reassoc_of% hip, reassoc_of% har])
  have hcx : c ≫ x ≫ c = x := F.map_injective (by
    rw [F.map_comp, F.map_comp, hx, ← hpi]
    simp only [Category.assoc, reassoc_of% hip])
  rcases hc x hxx hcx with h | h
  · refine Or.inl (isSumRetract_of_mem_sumsThrough F (a ≫ i) (p ≫ r) ?_ ?_ h)
    · simp only [Category.assoc, reassoc_of% hip, har]
    · simp only [Category.assoc, hx]
  · refine Or.inr ⟨P', ?_, isSumRetract_of_mem_sumsThrough F (i' ≫ i) (p ≫ p') ?_ ?_ h⟩
    · exact SplitK0.of_eq_add_of_iso ⟨biprod.lift r p', biprod.desc a i',
        by rw [biprod.lift_desc, h2], by ext <;> simp [har, h1, h3, h4]⟩
    · simp only [Category.assoc, reassoc_of% hip, h1]
    · rw [F.map_sub, ← hpi, hx, eq_sub_iff_add_eq', Category.assoc]
      calc p ≫ r ≫ a ≫ i + p ≫ p' ≫ i' ≫ i = p ≫ (r ≫ a + p' ≫ i') ≫ i := by
            simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
        _ = p ≫ i := by rw [h2, Category.id_comp]

end Supplements
