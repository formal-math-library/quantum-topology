import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives

/-!
# Sequences in the derived category

A functor from the ordered set of the integers is a sequence of maps. In the bounded below derived
category of an abelian category with enough injectives it comes from a sequence of maps of
complexes.

## Main results

* `FurtherNotions.sequence`: the functor of a sequence of maps.
* `FurtherNotions.exists_complexes_iso`: the sequences in the bounded below derived category come from
  complexes.
-/

open CategoryTheory Limits

namespace FurtherNotions

section Functor

variable {C : Type*} [Category* C]

section Sequence

variable {X : ℤ → C} (f : ∀ s, X s ⟶ X (s + 1))

/-- The composite of the `n` maps of a sequence from `s` on. -/
def composite : ∀ (n : ℕ) (s t : ℤ) (_ : s + n = t), X s ⟶ X t
  | 0, _, _, h => eqToHom (congrArg X (by lia))
  | n + 1, s, t, h => f s ≫ composite n (s + 1) t (by lia)

/-- Composites of successive parts of a sequence compose to the composite of the whole. -/
theorem composite_comp (m n k : ℕ) (h : m + n = k) {s t u : ℤ} (hm : s + m = t) (hn : t + n = u) :
    composite f m s t hm ≫ composite f n t u hn = composite f k s u (by lia) := by
  induction m generalizing s k with
  | zero =>
    obtain rfl : n = k := by lia
    obtain rfl : s = t := by lia
    exact Category.id_comp _
  | succ m ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := k) (by lia)
    exact (Category.assoc _ _ _).trans (congrArg (f s ≫ ·) (ih k (by lia) _))

/-- The functor of a sequence of maps. -/
@[simps obj]
def sequence : ℤ ⥤ C where
  obj := X
  map {s t} h := composite f (t - s).toNat s t (by have := leOfHom h; lia)
  map_id s := by
    have h (n : ℕ) (hn : n = 0) (h : s + n = s) : composite f n s s h = 𝟙 _ := by
      subst hn
      rfl
    exact h _ (by lia) _
  map_comp {s t u} h h' := (composite_comp f _ _ _
    (by have := leOfHom h; have := leOfHom h'; lia) _ _).symm

/-- The functor of a sequence sends the step from `s` to `s + 1` to the map `f s`. -/
theorem sequence_map (s : ℤ) : (sequence f).map (homOfLE (Int.le_add_one le_rfl)) = f s := by
  have h (n : ℕ) (hn : n = 1) (h : s + n = s + 1) : composite f n s (s + 1) h = f s := by
    subst hn
    exact Category.comp_id _
  exact h _ (by lia) _

end Sequence

/-- Maps between the terms of two sequences form a natural transformation if they commute with the
maps of the sequences. -/
theorem naturality_of_succ {F G : ℤ ⥤ C} (e : ∀ s, F.obj s ⟶ G.obj s)
    (he : ∀ s, F.map (homOfLE (Int.le_add_one le_rfl)) ≫ e (s + 1) =
      e s ≫ G.map (homOfLE (Int.le_add_one le_rfl))) {s t : ℤ} (h : s ≤ t) :
    F.map (homOfLE h) ≫ e t = e s ≫ G.map (homOfLE h) := by
  induction t, h using Int.leInduction with
  | base => simp
  | succ t hst ih =>
    rw [← homOfLE_comp hst (Int.le_add_one le_rfl), F.map_comp, G.map_comp, Category.assoc, he,
      reassoc_of% ih]

end Functor

section Derived

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A] [EnoughInjectives A]

/-- A sequence in the bounded below derived category comes from a sequence of complexes. -/
theorem exists_complexes_iso (F : ℤ ⥤ DerivedCategory.Plus A) :
    ∃ W : ℤ ⥤ CochainComplex A ℤ, Nonempty
      (W ⋙ HomotopyCategory.quotient _ _ ⋙ DerivedCategory.Qh ≅ F ⋙ DerivedCategory.Plus.ι) := by
  have h (s : ℤ) : ∃ (L : CochainComplex A ℤ) (_ : L.IsKInjective), Nonempty
      (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj L) ≅ (F.obj s).obj) := by
    obtain ⟨n, hn⟩ := (F.obj s).property
    have : (F.obj s).IsGE n := ⟨hn.1⟩
    obtain ⟨L, -, ⟨e⟩⟩ := (F.obj s).exists_injective_nonempty_iso n
    exact ⟨_, inferInstanceAs (CochainComplex.IsKInjective
      (((InjectiveObject.ι A).mapHomologicalComplex (.up ℤ)).obj L.obj)),
      ⟨DerivedCategory.Plus.ι.mapIso e⟩⟩
  choose L _ e using h
  replace e := fun s ↦ (e s).some
  have h (s : ℤ) : ∃ g : L s ⟶ L (s + 1), DerivedCategory.Qh.map
      ((HomotopyCategory.quotient _ _).map g) ≫ (e (s + 1)).hom =
        (e s).hom ≫ (F.map (homOfLE (Int.le_add_one le_rfl))).hom := by
    obtain ⟨g, hg⟩ := (CochainComplex.IsKInjective.Qh_map_bijective _ (L (s + 1))).2
      ((e s).hom ≫ (F.map (homOfLE (Int.le_add_one le_rfl))).hom ≫ (e (s + 1)).inv)
    obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective g
    exact ⟨g, by simp [hg]⟩
  choose g hg using h
  refine ⟨sequence g, ⟨NatIso.ofComponents e fun h ↦ naturality_of_succ
    (F := sequence g ⋙ HomotopyCategory.quotient _ _ ⋙ DerivedCategory.Qh)
    (G := F ⋙ DerivedCategory.Plus.ι) (fun s ↦ (e s).hom) (fun s ↦ ?_) (leOfHom h)⟩⟩
  exact (congrArg (fun a ↦ DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map a) ≫ _)
    (sequence_map g s)).trans (hg s)

end Derived

end FurtherNotions
