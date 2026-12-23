import Canon.Lemmas.HigherCat.BarCells
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Natural maps between bar constructions

The natural maps between the bar constructions of two commutative monoids, in at least one
direction, are the homomorphisms of the monoids, applied to the labels.  So the bar construction of
the natural numbers has no automorphism but the identity.

## Main results

* `HigherCat.barSet.exists_addMonoidHom`
* `HigherCat.barSet.eq_id_of_isIso`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.barSet

variable {k : ℕ} {A B : Type u} [AddCommMonoid A] [AddCommMonoid B]

/-- A natural map acts on the label of a box by its action on the unit cube. -/
theorem app_apply (f : barSet k A ⟶ barSet k B) {m : Fin k → SimplexCategory}
    (x : (barSet k A).obj (op m)) {p q : GridVertex m} (h : p ≤ q) :
    (f.app _ x).1 p q = cubeEquiv B (f.app _ (ofCube A (x.1 p q))) := by
  let θ : (fun _ => ⦋1⦌ : Fin k → SimplexCategory) ⟶ m := fun j =>
    SimplexCategory.Hom.mk ⟨![p j, q j], by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [h j]⟩
  have hx : ofCube A (x.1 p q) = (barSet k A).map θ.op x := (cubeEquiv A).symm_apply_eq.2 rfl
  rw [hx, NatTrans.naturality_apply]
  rfl

/-- **The natural maps of bar constructions**, in at least one direction, are the homomorphisms of
the monoids, applied to the labels. -/
theorem exists_addMonoidHom (f : barSet (k + 1) A ⟶ barSet (k + 1) B) :
    ∃ φ : A →+ B, ∀ {m : Fin (k + 1) → SimplexCategory} (x : (barSet (k + 1) A).obj (op m))
      (p q : GridVertex m), (f.app _ x).1 p q = φ (x.1 p q) := by
  have h₀ : cubeEquiv B (f.app _ (ofCube A 0)) = 0 :=
    (app_apply f (zero A fun _ => ⦋0⦌) (le_refl fun _ => 0)).symm.trans
      ((f.app _ (zero A fun _ => ⦋0⦌)).2.1 _ _ ⟨0, le_rfl⟩)
  have h : ∀ {m : Fin (k + 1) → SimplexCategory} (x : (barSet (k + 1) A).obj (op m))
      (p q : GridVertex m), (f.app _ x).1 p q = cubeEquiv B (f.app _ (ofCube A (x.1 p q))) :=
    fun x p q => by
      by_cases hpq : p ≤ q
      · exact app_apply f x hpq
      · obtain ⟨i, hi⟩ := not_forall.1 hpq
        have hi := (not_le.1 hi).le
        rw [(f.app _ x).2.1 p q ⟨i, hi⟩, x.2.1 p q ⟨i, hi⟩, h₀]
  refine ⟨⟨⟨fun a => cubeEquiv B (f.app _ (ofCube A a)), h₀⟩, fun a b => ?_⟩, h⟩
  let c : Fin 2 → GridCell fun _ : Fin (k + 1) => ⦋2⦌ := fun i _ => i
  let x : (barSet (k + 1) A).obj (op fun _ => ⦋2⦌) :=
    ⟨boxSum (Pi.single (c 0) a + Pi.single (c 1) b), isBoxFunction_boxSum _⟩
  have hx : ∀ p q, x.1 p q = (if ∀ j, p j ≤ 0 ∧ 1 ≤ q j then a else 0) +
      if ∀ j, p j ≤ 1 ∧ 2 ≤ q j then b else 0 := fun p q => by
    simp only [x, boxSum, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single',
      Finset.mem_filter_univ]
    rfl
  have hs := (f.app _ x).2.2 0 (fun _ => 0) (fun _ => 2) 1 (Fin.zero_le _)
    (show (1 : Fin 3) ≤ 2 by decide)
  rw [h, h, h, hx, hx, hx] at hs
  have h01 : (1 : Fin (⦋2⦌.len + 1)) ≤ 2 := by decide
  have h12 : ¬ (2 : Fin (⦋2⦌.len + 1)) ≤ 1 := by decide
  have h10 : ¬ (1 : Fin (⦋2⦌.len + 1)) ≤ 0 := by decide
  simpa [Fin.forall_fin_succ, h01, h12, h10] using hs

/-- **The bar construction of the natural numbers has no automorphism but the identity.** -/
theorem eq_id_of_isIso (f : barSet (k + 1) ℕ ⟶ barSet (k + 1) ℕ) [IsIso f] : f = 𝟙 _ := by
  obtain ⟨φ, hφ⟩ := exists_addMonoidHom f
  have hmul : ∀ n, φ n = n * φ 1 := fun n => by simpa using map_nsmul φ n 1
  have h1 : φ 1 = 1 := by
    have h := hφ ((inv f).app _ (ofCube ℕ 1)) (fun _ => 0) fun _ => 1
    have hx : f.app _ ((inv f).app _ (ofCube ℕ 1)) = ofCube ℕ 1 :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id f) _) _
    rw [hx, hmul] at h
    exact Nat.eq_one_of_mul_eq_one_left (h.symm.trans ((cubeEquiv ℕ).right_inv 1))
  refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_)
  funext p q
  rw [hφ, hmul, h1, mul_one]
  rfl

end HigherCat.barSet
