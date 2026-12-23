import Canon.InfinityCat.DeltaRestriction
import Canon.Lemmas.InfinityCat.AxisCut

/-!
# The two axes of `Δ²` as pairs

An object of `Δ²` is a pair of objects of `Δ`, and the inclusions of the two axes are
`[a] ↦ ([a], [1])` and `[b] ↦ ([1], [b])`.

## Main results

* `FoundationalLemmas.GoodDelta.leftAxis_eq`, `FoundationalLemmas.GoodDelta.rightAxis_eq`
-/

universe u

open CategoryTheory Simplicial InfinityCat

namespace FoundationalLemmas.GoodDelta

/-- The object `([a], [b])` of `Δ²`. -/
abbrev pair (a b : SimplexCategory) : DeltaN.{u} 2 :=
  DeltaN.of ![a, b]

/-- The morphism of `Δ²` with the components `f` and `g`. -/
def pairHom {a a' b b' : SimplexCategory} (f : a ⟶ a') (g : b ⟶ b') :
    pair.{u} a b ⟶ pair a' b' :=
  Fin.cases f (Fin.cases g fun k => k.elim0)

/-- The components of a composite. -/
theorem pairHom_comp {a a' a'' b b' b'' : SimplexCategory} (f : a ⟶ a') (f' : a' ⟶ a'')
    (g : b ⟶ b') (g' : b' ⟶ b'') :
    pairHom.{u} f g ≫ pairHom.{u} f' g' = pairHom.{u} (f ≫ f') (g ≫ g') := by
  funext k
  fin_cases k <;> rfl

/-- The identity of a pair. -/
theorem pairHom_id (a b : SimplexCategory) : pairHom.{u} (𝟙 a) (𝟙 b) = 𝟙 (pair.{u} a b) := by
  funext k
  fin_cases k <;> rfl

/-- The inclusion of the first axis. -/
def leftAxis : DeltaN.{u} 1 ⥤ DeltaN.{u} 2 where
  obj X := pair (X.shape 0) ⦋1⦌
  map f := pairHom (f 0) (𝟙 _)
  map_id X := pairHom_id _ _
  map_comp f g := by rw [pairHom_comp, Category.comp_id]; rfl

/-- The inclusion of the second axis. -/
def rightAxis : DeltaN.{u} 1 ⥤ DeltaN.{u} 2 where
  obj X := pair ⦋1⦌ (X.shape 0)
  map f := pairHom (𝟙 _) (f 0)
  map_id X := pairHom_id _ _
  map_comp f g := by rw [pairHom_comp, Category.comp_id]; rfl

/-- The component of an identification of objects of `Δⁿ`. -/
theorem eqToHom_apply {n : ℕ} {X Y : DeltaN.{u} n} (h : X = Y) (k : Fin n) :
    (eqToHom h) k = eqToHom (congrArg (fun Z => DeltaN.shape Z k) h) := by
  subst h
  rfl

/-- An identification of objects of `Δ` keeps the values. -/
theorem val_eqToHom {a b : SimplexCategory} (h : a = b) (x : Fin (a.len + 1)) :
    ((eqToHom h).toOrderHom x : ℕ) = x := by
  subst h
  rfl

/-- Functors to `Δⁿ` with the same objects and the same values of morphisms are equal. -/
theorem functor_ext_of_val {A : Type u} [Category.{0} A] {n : ℕ} {F G : A ⥤ DeltaN.{u} n}
    (ho : ∀ X, F.obj X = G.obj X)
    (hm : ∀ {X Y : A} (f : X ⟶ Y) (k : Fin n) (x : Fin (((F.obj X).shape k).len + 1))
      (x' : Fin (((G.obj X).shape k).len + 1)), (x : ℕ) = x' →
        ((F.map f k).toOrderHom x : ℕ) = (G.map f k).toOrderHom x') : F = G := by
  refine CategoryTheory.Functor.ext ho fun X Y f => funext fun k => SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun x => Fin.ext ?_))
  change ((F.map f k).toOrderHom x : ℕ) =
    (((eqToHom (ho X)) k ≫ G.map f k ≫ (eqToHom (ho Y).symm) k).toOrderHom x : ℕ)
  rw [eqToHom_apply, eqToHom_apply]
  exact (hm f k x _ (val_eqToHom _ x).symm).trans (val_eqToHom _ _).symm

/-- The inclusion of the first axis is that of the axis `0`. -/
theorem leftAxis_eq {σ : Fin 1 ↪ Fin 2} (hσ : σ 0 = 0) :
    leftAxis.{u} = DeltaN.axes σ := by
  have h1 : ∀ i, σ i ≠ 1 := fun i => by rw [Subsingleton.elim i 0, hσ]; decide
  refine functor_ext_of_val (fun X => congrArg DeltaN.of (funext fun k => ?_)) fun {X Y} f k => ?_
  · fin_cases k
    · refine SimplexCategory.ext (Eq.symm ?_)
      have := DeltaN.len_axes_obj_apply σ X 0
      rw [hσ] at this
      exact this
    · exact SimplexCategory.ext (DeltaN.len_axes_obj_of_forall_ne σ X h1).symm
  · fin_cases k <;> intro x x' hx
    · have := DeltaN.val_axes_map_apply σ 0 f
      rw [hσ] at this
      exact (this x' x hx.symm).symm
    · exact ((DeltaN.val_axes_map_of_forall_ne σ h1 f x').trans hx.symm).symm

/-- The inclusion of the second axis is that of the axis `1`. -/
theorem rightAxis_eq {σ : Fin 1 ↪ Fin 2} (hσ : σ 0 = 1) :
    rightAxis.{u} = DeltaN.axes σ := by
  have h0 : ∀ i, σ i ≠ 0 := fun i => by rw [Subsingleton.elim i 0, hσ]; decide
  refine functor_ext_of_val (fun X => congrArg DeltaN.of (funext fun k => ?_)) fun {X Y} f k => ?_
  · fin_cases k
    · exact SimplexCategory.ext (DeltaN.len_axes_obj_of_forall_ne σ X h0).symm
    · refine SimplexCategory.ext (Eq.symm ?_)
      have := DeltaN.len_axes_obj_apply σ X 0
      rw [hσ] at this
      exact this
  · fin_cases k <;> intro x x' hx
    · exact ((DeltaN.val_axes_map_of_forall_ne σ h0 f x').trans hx.symm).symm
    · have := DeltaN.val_axes_map_apply σ 0 f
      rw [hσ] at this
      exact (this x' x hx.symm).symm

end FoundationalLemmas.GoodDelta
