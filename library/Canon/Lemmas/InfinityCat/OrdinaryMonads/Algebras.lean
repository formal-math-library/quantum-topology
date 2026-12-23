import Mathlib.CategoryTheory.Monad.Algebra

/-!
# Functors to algebras from free objects

Let `T` be a monad on a category `C`, and let `K` be a functor from the algebras of `T` to a
category `H` over `C`.  If `K` takes the free algebra on `x` to an object that is free on `x`, for
every `x`, then every object of `H` has an action of `T` on its underlying object, and this gives a
functor from `H` to the algebras over `C` that `K` is a section of.

## Main results

* `InfinityCat.OrdinaryMonads.exists_toAlgebra`: the functor.
-/

universe v u v' u' v'' u''

open CategoryTheory

namespace InfinityCat.OrdinaryMonads

section Adjunction

variable {C : Type u} [Category.{v} C] {A : Type u''} [Category.{v''} A] {L : C ⥤ A} {R : A ⥤ C}
  (adj : L ⊣ R) {H : Type u'} [Category.{v'} H] {K : A ⥤ H} {V : H ⥤ C} (w : R ⟶ K ⋙ V)

/-- The morphism of underlying objects of a morphism out of a value of `K`. -/
def underlying {a : A} {h : H} (g : K.obj a ⟶ h) : R.obj a ⟶ V.obj h :=
  w.app a ≫ V.map g

theorem underlying_map {a b : A} (f : a ⟶ b) {h : H} (g : K.obj b ⟶ h) :
    underlying w (K.map f ≫ g) = R.map f ≫ underlying w g := by
  simp [underlying]

theorem underlying_comp {a : A} {h h' : H} (g : K.obj a ⟶ h) (f : h ⟶ h') :
    underlying w (g ≫ f) = underlying w g ≫ V.map f := by
  simp [underlying]

variable {w}

/-- The values of `K` at free objects are free for the unit as soon as they are so for some
universal morphism. -/
theorem bijective_unit {x : C} (u : x ⟶ R.obj (L.obj x))
    (hu : ∀ b, Function.Bijective fun g : L.obj x ⟶ b => u ≫ R.map g) {h : H}
    (hK : Function.Bijective fun g : K.obj (L.obj x) ⟶ h => u ≫ underlying w g) :
    Function.Bijective fun g : K.obj (L.obj x) ⟶ h => adj.unit.app x ≫ underlying w g := by
  obtain ⟨s, hs⟩ := (hu (L.obj x)).2 (adj.unit.app x)
  let t := (adj.homEquiv x (L.obj x)).symm u
  have ht : adj.unit.app x ≫ R.map t = u :=
    (adj.homEquiv_unit x _ t).symm.trans ((adj.homEquiv x _).apply_symm_apply u)
  dsimp at hs ht
  have hst : s ≫ t = 𝟙 _ := (hu _).1 (by
    dsimp only
    rw [R.map_comp, reassoc_of% hs, ht, R.map_id, Category.comp_id])
  have hts : t ≫ s = 𝟙 _ := (adj.homEquiv x (L.obj x)).injective (by
    rw [adj.homEquiv_unit, adj.homEquiv_unit, R.map_comp, R.map_id]
    dsimp
    rw [reassoc_of% ht, hs, Category.comp_id])
  have key : (fun g : K.obj (L.obj x) ⟶ h => adj.unit.app x ≫ underlying w g) =
      (fun g => u ≫ underlying w g) ∘ (K.mapIso ⟨s, t, hst, hts⟩).symm.homFromEquiv :=
    funext fun g => by
      change _ = u ≫ underlying w (K.map s ≫ g)
      rw [underlying_map, reassoc_of% hs]
  rw [key]
  exact hK.comp (Equiv.bijective _)

variable (hw : ∀ (x : C) (h : H), Function.Bijective fun g : K.obj (L.obj x) ⟶ h =>
    adj.unit.app x ≫ underlying w g)

include hw in
/-- The action of a free object on an object is associative. -/
theorem map_counit_comp {h : H} (g : K.obj (L.obj (V.obj h)) ⟶ h)
    (hg : adj.unit.app (V.obj h) ≫ underlying w g = 𝟙 (V.obj h)) :
    R.map (adj.counit.app (L.obj (V.obj h))) ≫ underlying w g =
      R.map (L.map (underlying w g)) ≫ underlying w g := by
  rw [← underlying_map, ← underlying_map]
  refine congrArg (underlying w) ((hw _ _).1 ?_)
  dsimp at hg ⊢
  rw [underlying_map, underlying_map, adj.right_triangle_components_assoc,
    adj.unit_naturality_assoc, hg, Category.comp_id]

include hw in
/-- Morphisms respect the actions of free objects. -/
theorem map_comp_underlying {h h' : H} (g : K.obj (L.obj (V.obj h)) ⟶ h)
    (hg : adj.unit.app (V.obj h) ≫ underlying w g = 𝟙 (V.obj h))
    (g' : K.obj (L.obj (V.obj h')) ⟶ h')
    (hg' : adj.unit.app (V.obj h') ≫ underlying w g' = 𝟙 (V.obj h')) (φ : h ⟶ h') :
    R.map (L.map (V.map φ)) ≫ underlying w g' = underlying w g ≫ V.map φ := by
  rw [← underlying_map, ← underlying_comp]
  refine congrArg (underlying w) ((hw _ _).1 ?_)
  dsimp at hg hg' ⊢
  rw [underlying_map, underlying_comp, adj.unit_naturality_assoc, hg', reassoc_of% hg,
    Category.comp_id]

include hw in
/-- On a value of `K` the action is the counit. -/
theorem map_comp_underlying_counit (a : A) (g : K.obj (L.obj (V.obj (K.obj a))) ⟶ K.obj a)
    (hg : adj.unit.app (V.obj (K.obj a)) ≫ underlying w g = 𝟙 (V.obj (K.obj a))) :
    R.map (L.map (w.app a)) ≫ underlying w g = R.map (adj.counit.app a) ≫ w.app a := by
  have h₁ : underlying w (𝟙 (K.obj a)) = w.app a := by simp [underlying]
  rw [← h₁, ← underlying_map, ← underlying_map, h₁]
  refine congrArg (underlying w) ((hw _ _).1 ?_)
  dsimp at hg ⊢
  rw [underlying_map, underlying_map, adj.right_triangle_components_assoc, h₁]
  exact (adj.unit_naturality_assoc _ _).trans
    ((congrArg (w.app a ≫ ·) hg).trans (Category.comp_id _))

end Adjunction

variable {C : Type u} [Category.{v} C] {T : Monad C}

/-- Algebras with equal underlying objects and actions are equal. -/
theorem algebra_eq {A B : T.Algebra} (h : A.A = B.A)
    (ha : T.map (eqToHom h) ≫ B.a = A.a ≫ eqToHom h) : A = B := by
  obtain ⟨A, a, _, _⟩ := A
  obtain ⟨B, b, _, _⟩ := B
  obtain rfl : A = B := h
  obtain rfl : b = a := by simpa using ha
  rfl

/-- A functor from algebras to algebras over `C` that respects the actions is the identity. -/
theorem eq_id_of_forget (Φ : T.Algebra ⥤ T.Algebra) (h : T.forget = Φ ⋙ T.forget)
    (ha : ∀ A, T.map ((eqToHom h).app A) ≫ (Φ.obj A).a = A.a ≫ (eqToHom h).app A) :
    Φ = 𝟭 _ := by
  have h' : ∀ A, Φ.obj A = A := fun A => (algebra_eq (congrArg (fun F => F.obj A) h) (by
    have := ha A
    rwa [eqToHom_app] at this)).symm
  refine CategoryTheory.Functor.ext h' fun A B f => T.forget.map_injective ?_
  refine (CategoryTheory.Functor.congr_hom h.symm f).trans ?_
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  rfl

/-- If the images of free algebras under a functor `K` over `C` are free, then `K` is a section
of a functor to the algebras over `C`. -/
theorem exists_toAlgebra {H : Type u'} [Category.{v'} H] {K : T.Algebra ⥤ H} {V : H ⥤ C}
    (hKV : T.forget = K ⋙ V)
    (hw : ∀ (x : C) (h : H), Function.Bijective fun g : K.obj (T.free.obj x) ⟶ h =>
      T.adj.unit.app x ≫ underlying (eqToHom hKV) g) :
    ∃ Φ : H ⥤ T.Algebra, Φ ⋙ T.forget = V ∧ K ⋙ Φ = 𝟭 _ := by
  choose g hg using fun h => (hw (V.obj h) h).2 (𝟙 (V.obj h))
  let Φ : H ⥤ T.Algebra :=
    { obj := fun h =>
        { A := V.obj h
          a := underlying (eqToHom hKV) (g h)
          unit := by
            have := hg h
            rw [Monad.adj_unit] at this
            exact this
          assoc := by
            have h₁ := map_counit_comp T.adj hw _ (hg h)
            have h₂ : T.forget.map (T.adj.counit.app (T.free.obj (V.obj h))) =
                T.μ.app (V.obj h) := by
              rw [Monad.adj_counit]
              rfl
            rw [h₂] at h₁
            exact h₁ }
      map := fun {h h'} φ =>
        { f := V.map φ
          h := map_comp_underlying T.adj hw _ (hg h) _ (hg h') φ } }
  refine ⟨Φ, rfl, eq_id_of_forget _ hKV fun A => ?_⟩
  have := map_comp_underlying_counit T.adj hw A _ (hg (K.obj A))
  rw [Monad.adj_counit] at this
  exact this

end InfinityCat.OrdinaryMonads
