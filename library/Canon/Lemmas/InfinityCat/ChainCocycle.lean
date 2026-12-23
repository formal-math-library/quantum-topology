import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.Tactic.Abel

/-!
# Two-cocycles on chains of arrows

A two-cocycle on the composable arrows of a category with values in a diagram of abelian groups
is cohomologous to one vanishing on the identities.  Such a cocycle gives to each triangle of
vertices of a chain a value at the last object; these values restrict along the operators and
satisfy the cocycle identity on the quadruples.

## Main definitions

* `InfinityCat.RelativeNerve.chainValue`

## Main results

* `InfinityCat.RelativeNerve.exists_normalized`
* `InfinityCat.RelativeNerve.chainValue_eq`, `InfinityCat.RelativeNerve.map_chainValue`
-/

universe v u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace InfinityCat.RelativeNerve

variable {I : Type u} [SmallCategory I] {M : I ⥤ AddCommGrpCat.{v}}
  (c : ∀ ⦃x y z : I⦄, (x ⟶ y) → (y ⟶ z) → M.obj z)
  (hc : ∀ ⦃x y z w : I⦄ (f : x ⟶ y) (g : y ⟶ z) (h : z ⟶ w),
    M.map h (c f g) - c f (g ≫ h) + c (f ≫ g) h - c g h = 0)

include hc in
/-- **A cocycle is cohomologous to one vanishing on the identities.** -/
theorem exists_normalized :
    ∃ (c' : ∀ ⦃x y z : I⦄, (x ⟶ y) → (y ⟶ z) → M.obj z) (a : ∀ ⦃x y : I⦄, (x ⟶ y) → M.obj y),
      (∀ ⦃x y z w : I⦄ (f : x ⟶ y) (g : y ⟶ z) (h : z ⟶ w),
        M.map h (c' f g) - c' f (g ≫ h) + c' (f ≫ g) h - c' g h = 0) ∧
      (∀ ⦃x y : I⦄ (f : x ⟶ y), c' f (𝟙 y) = 0 ∧ c' (𝟙 x) f = 0) ∧
      ∀ ⦃x y z : I⦄ (f : x ⟶ y) (g : y ⟶ z),
        c f g = c' f g + (M.map g (a f) - a (f ≫ g) + a g) := by
  have hcomp : ∀ {x y z : I} (f : x ⟶ y) (g : y ⟶ z) (m : M.obj x),
      M.map (f ≫ g) m = M.map g (M.map f m) := fun f g m =>
    ConcreteCategory.congr_hom (M.map_comp f g) m
  have hid : ∀ {x : I} (m : M.obj x), M.map (𝟙 x) m = m := fun m =>
    ConcreteCategory.congr_hom (M.map_id _) m
  refine ⟨fun x y z f g => c f g - M.map g (c (𝟙 y) (𝟙 y)),
    fun x y f => M.map f (c (𝟙 x) (𝟙 x)), fun x y z w f g h => ?_, fun x y f => ⟨?_, ?_⟩,
    fun x y z f g => ?_⟩
  · have e := hc f g h
    simp only [map_sub, hcomp]
    rw [← e]
    abel
  · have e := hc f (𝟙 y) (𝟙 y)
    rw [Category.comp_id (𝟙 y), Category.comp_id, hid] at e
    simp only [hid]
    rw [← e]
    abel
  · have e := hc (𝟙 x) (𝟙 x) f
    rw [Category.comp_id (𝟙 x), Category.id_comp] at e
    rw [sub_add_cancel, sub_eq_zero] at e
    simp only [e, sub_self]
  · simp only [hcomp]
    abel

/-- The value of a cochain on three vertices of a chain, at its last object; zero unless the
vertices increase. -/
def chainValue {n : ℕ} (A : ComposableArrows I n) (i j l : Fin (n + 1)) :
    M.obj (A.obj (Fin.last n)) :=
  if h : i ≤ j ∧ j ≤ l then
    M.map (A.map (homOfLE (Fin.le_last l))) (c (A.map (homOfLE h.1)) (A.map (homOfLE h.2)))
  else 0

/-- The value at increasing vertices. -/
theorem chainValue_of_le {n : ℕ} (A : ComposableArrows I n) {i j l : Fin (n + 1)} (h₁ : i ≤ j)
    (h₂ : j ≤ l) : chainValue c A i j l =
      M.map (A.map (homOfLE (Fin.le_last l)))
        (c (A.map (homOfLE h₁)) (A.map (homOfLE h₂))) :=
  dif_pos ⟨h₁, h₂⟩

/-- The values restrict along the operators. -/
theorem map_chainValue {n m : ℕ} (A : ComposableArrows I n) (θ : ⦋m⦌ ⟶ ⦋n⦌) {i j l : Fin (m + 1)}
    (h₁ : i ≤ j) (h₂ : j ≤ l) :
    M.map (A.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last m)))))
        (chainValue c ((nerve I).map θ.op A) i j l) =
      chainValue c A (θ.toOrderHom i) (θ.toOrderHom j) (θ.toOrderHom l) := by
  rw [chainValue_of_le c A (θ.toOrderHom.monotone h₁) (θ.toOrderHom.monotone h₂)]
  refine (congrArg _ (chainValue_of_le c _ h₁ h₂)).trans ?_
  refine (ConcreteCategory.congr_hom (M.map_comp _ _) _).symm.trans ?_
  exact congrArg (fun f => M.map f (c _ _))
    ((A.map_comp (homOfLE (θ.toOrderHom.monotone (Fin.le_last l)))
      (homOfLE (Fin.le_last _))).symm.trans (congrArg A.map (Subsingleton.elim _ _)))

/-- The value on a repeated last vertex. -/
theorem chainValue_self (hn : ∀ ⦃x y : I⦄ (f : x ⟶ y), c f (𝟙 y) = 0) {n : ℕ}
    (A : ComposableArrows I n) (i j : Fin (n + 1)) : chainValue c A i j j = 0 := by
  by_cases h : i ≤ j
  · rw [chainValue_of_le c A h le_rfl]
    have e : A.map (homOfLE (le_refl j)) = 𝟙 _ :=
      (congrArg A.map (Subsingleton.elim _ _)).trans (A.map_id j)
    rw [e, hn, map_zero]
  · exact dif_neg fun h' => h h'.1

include hc in
/-- The cocycle identity on four vertices. -/
theorem chainValue_eq {n : ℕ} (A : ComposableArrows I n) {i p j l : Fin (n + 1)} (h₁ : i ≤ p)
    (h₂ : p ≤ j) (h₃ : j ≤ l) : chainValue c A p j l =
      chainValue c A i p j - chainValue c A i p l + chainValue c A i j l := by
  have e := congrArg (M.map (A.map (homOfLE (Fin.le_last l))))
    (hc (A.map (homOfLE h₁)) (A.map (homOfLE h₂)) (A.map (homOfLE h₃)))
  rw [map_sub, map_add, map_sub, map_zero, ← A.map_comp, ← A.map_comp] at e
  have e₁ : M.map (A.map (homOfLE (Fin.le_last l))) (M.map (A.map (homOfLE h₃))
      (c (A.map (homOfLE h₁)) (A.map (homOfLE h₂)))) = chainValue c A i p j := by
    rw [chainValue_of_le c A h₁ h₂]
    refine (ConcreteCategory.congr_hom (M.map_comp _ _) _).symm.trans ?_
    exact congrArg (fun f => M.map f (c _ _))
      ((A.map_comp _ _).symm.trans (congrArg A.map (Subsingleton.elim _ _)))
  rw [e₁] at e
  rw [chainValue_of_le c A h₁ (h₂.trans h₃), chainValue_of_le c A (h₁.trans h₂) h₃,
    chainValue_of_le c A h₂ h₃]
  rw [sub_eq_zero] at e
  rw [← e]
  rfl

end InfinityCat.RelativeNerve

end
