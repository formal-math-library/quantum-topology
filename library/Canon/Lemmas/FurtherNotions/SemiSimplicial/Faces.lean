/-
Objects with face maps are functors on the semi-simplex category.
-/
import Canon.Lemmas.CategoryTheory.Triangulated.FreeCosimplicialResolution
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Objects with face maps

A semi-simplicial object is a contravariant functor on the category of the ordinals `[n]` and their
increasing injections.  It is often given by its objects and face maps alone, which satisfy the
identities of the faces of simplices.  We show that the two are the same, also when only some of the
first levels are there.

## Main definitions

* `FurtherNotions.SemiSimplicial.Faces C P`: objects of `C` with face maps in the levels `n` with `P n`.
* `FurtherNotions.SemiSimplicial.Faces.ofFunctor`: the objects and faces of a functor.

## Main results

* `FurtherNotions.SemiSimplicial.Faces.existsUnique_functor`: they come from exactly one functor.
-/

universe v u

open CategoryTheory Opposite Simplicial SemiSimplexCategory

namespace FurtherNotions.SemiSimplicial

/-! ### Injections of ordinals -/

/-- The vertices of an injection followed by a coface. -/
theorem homEquiv_comp_semiFace {n m : ℕ} (θ : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ) (i : Fin (m + 2)) (k : Fin (n + 1)) :
    homEquiv (θ ≫ semiFace i) k = i.succAbove (homEquiv θ k) := by
  simp only [semiFace, homEquiv_comp, Equiv.apply_symm_apply]
  rfl

/-- The identities of the cofaces. -/
theorem semiFace_comp_semiFace {n : ℕ} {i j : Fin (n + 2)} (h : i ≤ j) :
    semiFace i ≫ semiFace j.succ = semiFace j ≫ semiFace i.castSucc := by
  refine toSimplexCategory.map_injective ?_
  have h1 := simplexHom_semiFace i
  have h2 := simplexHom_semiFace j
  have h3 := simplexHom_semiFace j.succ
  have h4 := simplexHom_semiFace i.castSucc
  unfold simplexHom at h1 h2 h3 h4
  rw [Functor.map_comp, Functor.map_comp, h1, h2, h3, h4]
  exact SimplexCategory.δ_comp_δ h

/-- An injection that misses `i` factors through the coface `i`. -/
theorem exists_comp_semiFace {n m : ℕ} (θ : ⦋n⦌ₛ ⟶ ⦋m + 1⦌ₛ) (i : Fin (m + 2))
    (hi : ∀ k, homEquiv θ k ≠ i) : ∃ θ' : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ, θ' ≫ semiFace i = θ := by
  obtain ⟨φ, hφ⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' (simplexHom θ) i hi
  have : Mono (φ ≫ SimplexCategory.δ i) := hφ ▸ inferInstance
  have : Mono φ := mono_of_mono φ (SimplexCategory.δ i)
  refine ⟨@homOfMono ⦋n⦌ₛ ⦋m⦌ₛ φ ‹_›, toSimplexCategory.map_injective ?_⟩
  rw [Functor.map_comp, @toSimplexCategory_map_homOfMono ⦋n⦌ₛ ⦋m⦌ₛ φ ‹_›]
  exact ((congrArg (φ ≫ ·) (simplexHom_semiFace i)).trans hφ.symm)

/-- An injection of an ordinal into itself is the identity. -/
theorem eq_id {n : ℕ} (θ : ⦋n⦌ₛ ⟶ ⦋n⦌ₛ) : θ = 𝟙 _ :=
  toSimplexCategory.map_injective (SimplexCategory.eq_id_of_mono (simplexHom θ))

/-- An injection of ordinals does not decrease the length. -/
theorem le_of_hom {n m : ℕ} (θ : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ) : n ≤ m :=
  SimplexCategory.len_le_of_mono (simplexHom θ)

/-- An injection into a longer ordinal factors through a coface. -/
theorem exists_eq_comp_semiFace {n m : ℕ} (θ : ⦋n⦌ₛ ⟶ ⦋m + 1⦌ₛ) (h : n ≠ m + 1) :
    ∃ (i : Fin (m + 2)) (θ' : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ), θ' ≫ semiFace i = θ := by
  by_contra! hc
  have hs : Function.Surjective (homEquiv θ) := fun i => by
    by_contra! hi
    obtain ⟨θ', hθ'⟩ := exists_comp_semiFace θ i hi
    exact hc i θ' hθ'
  have := Fintype.card_le_of_surjective _ hs
  simp only [Fintype.card_fin] at this
  exact h (le_antisymm (le_of_hom θ) (Nat.le_of_succ_le_succ this))

/-! ### Objects with face maps -/

/-- **Objects with face maps** in the category `C`: an object for each level `n` with `P n` and the
faces of each level, which satisfy the identities of the faces of simplices. -/
structure Faces (C : Type u) [Category.{v} C] (P : ℕ → Prop) where
  /-- The object of a level. -/
  obj : ∀ n, P n → C
  /-- The faces of a level. -/
  face : ∀ n (h : P (n + 1)) (h' : P n), Fin (n + 2) → (obj (n + 1) h ⟶ obj n h')
  face_face : ∀ n (h : P (n + 2)) (h' : P (n + 1)) (h'' : P n) (i j : Fin (n + 2)), i ≤ j →
    face (n + 1) h h' j.succ ≫ face n h' h'' i = face (n + 1) h h' i.castSucc ≫ face n h' h'' j

/-- The ordinals `[n]` with `P n` and their increasing injections. -/
abbrev Levels (P : ℕ → Prop) : Type :=
  ObjectProperty.FullSubcategory fun n : SemiSimplexCategory => P n.len

namespace Faces

variable {C : Type u} [Category.{v} C] {P : ℕ → Prop}

/-- The objects and the faces of a contravariant functor on the ordinals. -/
def ofFunctor (F : (Levels P)ᵒᵖ ⥤ C) : Faces C P where
  obj n h := F.obj (op ⟨⦋n⦌ₛ, h⟩)
  face n h h' i := F.map (ObjectProperty.homMk (semiFace i)).op
  face_face n h h' h'' i j hij := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp]
    exact congrArg (fun f => F.map (Quiver.Hom.op f))
      (ObjectProperty.hom_ext _ (semiFace_comp_semiFace hij))

variable (X : Faces C P)

/-- The morphisms `x n θ`, one for each injection `θ` from the ordinal `[n]` to `[m]`, are the
morphism `f` to the level `m` followed by the iterated faces. -/
structure IsFamily {m : ℕ} {hm : P m} {W : C} (f : W ⟶ X.obj m hm)
    (x : ∀ n (h : P n), (⦋n⦌ₛ ⟶ ⦋m⦌ₛ) → (W ⟶ X.obj n h)) : Prop where
  /-- The identity belongs to the morphism itself. -/
  id_eq : x m hm (𝟙 _) = f
  /-- The face maps compose with the cofaces. -/
  face_eq : ∀ n h h' (θ : ⦋n + 1⦌ₛ ⟶ ⦋m⦌ₛ) i,
    x n h' (semiFace i ≫ θ) = x (n + 1) h θ ≫ X.face n h h' i

variable {X}

/-- The iterated faces of a face. -/
theorem IsFamily.comp {m k : ℕ} {hm : P m} {W : C} {f : W ⟶ X.obj m hm}
    {x : ∀ n (h : P n), (⦋n⦌ₛ ⟶ ⦋m⦌ₛ) → (W ⟶ X.obj n h)} (h : X.IsFamily f x) (hk : P k)
    (φ : ⦋k⦌ₛ ⟶ ⦋m⦌ₛ) : X.IsFamily (x k hk φ) fun n h θ => x n h (θ ≫ φ) where
  id_eq := by rw [Category.id_comp]
  face_eq n h₁ h₂ θ i := by rw [Category.assoc, h.face_eq]

/-- The iterated faces after another morphism. -/
theorem IsFamily.precomp {m : ℕ} {hm : P m} {W W' : C} {f : W ⟶ X.obj m hm}
    {x : ∀ n (h : P n), (⦋n⦌ₛ ⟶ ⦋m⦌ₛ) → (W ⟶ X.obj n h)} (h : X.IsFamily f x) (g : W' ⟶ W) :
    X.IsFamily (g ≫ f) fun n h θ => g ≫ x n h θ where
  id_eq := by rw [h.id_eq]
  face_eq n h₁ h₂ θ i := by rw [h.face_eq n h₁ h₂, Category.assoc]

/-- A coface belongs to the face. -/
theorem IsFamily.semiFace_eq {m : ℕ} {hm : P (m + 1)} {W : C} {f : W ⟶ X.obj (m + 1) hm}
    {x : ∀ n (h : P n), (⦋n⦌ₛ ⟶ ⦋m + 1⦌ₛ) → (W ⟶ X.obj n h)} (h : X.IsFamily f x) (h' : P m)
    (i : Fin (m + 2)) : x m h' (semiFace i) = f ≫ X.face m hm h' i := by
  rw [← h.id_eq, ← h.face_eq, Category.comp_id]

variable (hP : ∀ n, P (n + 1) → P n)
include hP

/-- A morphism has at most one family of iterated faces. -/
theorem IsFamily.unique {m : ℕ} {hm : P m} {W : C} {f : W ⟶ X.obj m hm}
    {x y : ∀ n (h : P n), (⦋n⦌ₛ ⟶ ⦋m⦌ₛ) → (W ⟶ X.obj n h)} (hx : X.IsFamily f x)
    (hy : X.IsFamily f y) (n : ℕ) (h : P n) (θ : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ) : x n h θ = y n h θ := by
  induction m generalizing n with
  | zero =>
    obtain rfl := Nat.le_zero.1 (le_of_hom θ)
    rw [eq_id θ, hx.id_eq, hy.id_eq]
  | succ m ih =>
    by_cases hn : n = m + 1
    · subst hn
      rw [eq_id θ, hx.id_eq, hy.id_eq]
    · obtain ⟨i, θ', rfl⟩ := exists_eq_comp_semiFace θ hn
      have hx' := hx.comp (hP m hm) (semiFace i)
      have hy' := hy.comp (hP m hm) (semiFace i)
      rw [hx.semiFace_eq] at hx'
      rw [hy.semiFace_eq] at hy'
      exact ih hx' hy' n h θ'

/-- Families of iterated faces of two faces agree where the faces meet. -/
theorem eq_of_comp_semiFace_eq {m : ℕ} (hm : P (m + 1)) (hm' : P m)
    {F : ∀ n (h : P n), (⦋n⦌ₛ ⟶ ⦋m⦌ₛ) → (X.obj m hm' ⟶ X.obj n h)} (hF : X.IsFamily (𝟙 _) F)
    {n : ℕ} (h : P n) {i j : Fin (m + 2)} {θ θ' : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ}
    (hθ : θ ≫ semiFace i = θ' ≫ semiFace j) :
    X.face m hm hm' i ≫ F n h θ = X.face m hm hm' j ≫ F n h θ' := by
  wlog hij : i < j generalizing i j θ θ'
  · rcases (not_lt.1 hij).eq_or_lt with rfl | hji
    · rw [(cancel_mono (semiFace _)).1 hθ]
    · exact (this hθ.symm hji).symm
  cases m with
  | zero =>
    have h0 := congrArg (fun f => homEquiv f 0) hθ
    have hi : (i : ℕ) < j := hij
    obtain rfl : i = 0 := Fin.ext (show (i : ℕ) = 0 by omega)
    obtain rfl : j = 1 := Fin.ext (show (j : ℕ) = 1 by omega)
    simp only [homEquiv_comp_semiFace] at h0
    rw [Subsingleton.elim (α := Fin 1) (homEquiv θ 0) 0,
      Subsingleton.elim (α := Fin 1) (homEquiv θ' 0) 0] at h0
    exact absurd h0 (by decide)
  | succ m =>
    obtain ⟨k, rfl⟩ : ∃ k : Fin (m + 2), i = k.castSucc :=
      ⟨i.castPred (Fin.ne_last_of_lt hij), (Fin.castSucc_castPred _ _).symm⟩
    obtain ⟨l, rfl⟩ : ∃ l : Fin (m + 2), j = l.succ :=
      ⟨j.pred (Fin.ne_zero_of_lt hij), (Fin.succ_pred _ _).symm⟩
    have hkl : k ≤ l := Fin.castSucc_lt_succ_iff.1 hij
    have hθl : ∀ v, homEquiv θ v ≠ l := fun v e => by
      have hv := congrArg (fun f => homEquiv f v) hθ
      simp only [homEquiv_comp_semiFace, e] at hv
      rw [Fin.succAbove_castSucc_of_le _ _ hkl] at hv
      exact Fin.succAbove_ne _ _ hv.symm
    obtain ⟨φ, rfl⟩ := exists_comp_semiFace θ l hθl
    obtain rfl : φ ≫ semiFace k = θ' := by
      rw [Category.assoc, ← semiFace_comp_semiFace hkl, ← Category.assoc] at hθ
      exact (cancel_mono _).1 hθ
    have h₁ := (hF.comp (hP m hm') (semiFace l)).precomp (X.face (m + 1) hm hm' k.castSucc)
    have h₂ := (hF.comp (hP m hm') (semiFace k)).precomp (X.face (m + 1) hm hm' l.succ)
    rw [hF.semiFace_eq, Category.id_comp, ← X.face_face m hm hm' (hP m hm') k l hkl] at h₁
    rw [hF.semiFace_eq, Category.id_comp] at h₂
    exact h₁.unique hP h₂ n h φ

/-- Every level has a family of iterated faces. -/
theorem exists_isFamily (X : Faces C P) {m : ℕ} (hm : P m) :
    ∃ x : ∀ n (h : P n), (⦋n⦌ₛ ⟶ ⦋m⦌ₛ) → (X.obj m hm ⟶ X.obj n h), X.IsFamily (𝟙 _) x := by
  induction m with
  | zero =>
    refine ⟨fun n h θ => eqToHom (by cases Nat.le_zero.1 (le_of_hom θ); rfl), rfl,
      fun n h h' θ i => ?_⟩
    exact absurd (le_of_hom θ) (Nat.not_succ_le_zero n)
  | succ m ih =>
    have hm' := hP m hm
    obtain ⟨F, hF⟩ := ih hm'
    choose i θ' hθ' using fun (n : ℕ) (θ : ⦋n⦌ₛ ⟶ ⦋m + 1⦌ₛ) (h : n ≠ m + 1) =>
      exists_eq_comp_semiFace θ h
    let x (n) (h : P n) (θ : ⦋n⦌ₛ ⟶ ⦋m + 1⦌ₛ) : X.obj (m + 1) hm ⟶ X.obj n h :=
      if hn : n = m + 1 then eqToHom (by cases hn; rfl)
      else X.face m hm hm' (i n θ hn) ≫ F n h (θ' n θ hn)
    have key (n) (h : P n) (θ : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ) (j) :
        x n h (θ ≫ semiFace j) = X.face m hm hm' j ≫ F n h θ := by
      have hn : n ≠ m + 1 := (Nat.lt_succ_of_le (le_of_hom θ)).ne
      simp only [x, dif_neg hn]
      exact eq_of_comp_semiFace_eq hP hm hm' hF h (hθ' n _ hn)
    refine ⟨x, dif_pos rfl, fun n h h' θ k => ?_⟩
    by_cases hn : n + 1 = m + 1
    · obtain rfl := Nat.succ_injective hn
      have := key n h' (𝟙 _) k
      rw [Category.id_comp, hF.id_eq, Category.comp_id] at this
      rw [eq_id θ, Category.comp_id, this]
      simp [x]
    · obtain ⟨j, φ, rfl⟩ := exists_eq_comp_semiFace θ hn
      have h₁ := key n h' (semiFace k ≫ φ) j
      rw [Category.assoc] at h₁
      rw [h₁, key (n + 1) h φ j, hF.face_eq n h h', Category.assoc]

/-- The functor of objects with face maps. -/
noncomputable def toFunctor (X : Faces C P) : (Levels P)ᵒᵖ ⥤ C where
  obj n := X.obj n.unop.obj.len n.unop.property
  map {n _} θ := (exists_isFamily hP X n.unop.property).choose _ _ θ.unop.hom
  map_id n := (exists_isFamily hP X n.unop.property).choose_spec.id_eq
  map_comp {n m k} θ φ := by
    have h₁ := (exists_isFamily hP X n.unop.property).choose_spec
    have h₂ := (exists_isFamily hP X m.unop.property).choose_spec
    have h₃ := h₂.precomp ((exists_isFamily hP X n.unop.property).choose _ m.unop.property
      θ.unop.hom)
    rw [Category.comp_id] at h₃
    exact (h₁.comp m.unop.property θ.unop.hom).unique hP h₃ _ k.unop.property φ.unop.hom

/-- **Objects with face maps are functors.**  Objects and faces that satisfy the identities of the
faces of simplices come from exactly one contravariant functor on the ordinals and their increasing
injections. -/
theorem existsUnique_functor (X : Faces C P) : ∃! F : (Levels P)ᵒᵖ ⥤ C, ofFunctor F = X := by
  refine ⟨toFunctor hP X, ?_, ?_⟩
  · have h : (ofFunctor (toFunctor hP X)).face = X.face := by
      funext n h h' i
      exact ((exists_isFamily hP X h).choose_spec.semiFace_eq h' i).trans (Category.id_comp _)
    obtain ⟨o, f, hf⟩ := X
    simp only [ofFunctor, toFunctor] at h ⊢
    congr
  · rintro F rfl
    refine CategoryTheory.Functor.ext (fun _ => rfl) fun m n θ => ?_
    have h : (ofFunctor F).IsFamily (hm := m.unop.property) (𝟙 _)
        fun n h (θ : ⦋n⦌ₛ ⟶ ⦋m.unop.obj.len⦌ₛ) =>
          F.map (ObjectProperty.homMk (P := fun n : SemiSimplexCategory => P n.len)
            (X := ⟨⦋n⦌ₛ, h⟩) (Y := m.unop) θ).op := by
      refine ⟨F.map_id m, fun n h h' θ i => ?_⟩
      let a : (⟨⦋n⦌ₛ, h'⟩ : Levels P) ⟶ ⟨⦋n + 1⦌ₛ, h⟩ := ObjectProperty.homMk (semiFace i)
      let b : (⟨⦋n + 1⦌ₛ, h⟩ : Levels P) ⟶ m.unop := ObjectProperty.homMk θ
      exact F.map_comp b.op a.op
    exact (h.unique hP (exists_isFamily hP _ m.unop.property).choose_spec _ n.unop.property
      θ.unop.hom).trans ((Category.id_comp _).trans (Category.comp_id _)).symm

end Faces

end FurtherNotions.SemiSimplicial
