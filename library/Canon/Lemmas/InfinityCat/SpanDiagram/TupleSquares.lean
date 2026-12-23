import Canon.Lemmas.InfinityCat.SpanDiagram.TupleExchange

/-!
# Squares to one entry that keep universal arrows

For an entrywise functor of tuples a map to one entry keeps universal arrows of maps that fix
positions if it is a projection followed by an isomorphism of entries, or if it sees no position
and the map of the one entry is invertible.

## Main results

* `InfinityCat.PointedTuple.IsEntrywise.keepsHomUniversal_single`,
  `InfinityCat.PointedTuple.IsEntrywise.keepsHomUniversal_none`.
-/

universe u v w

open CategoryTheory SSet Simplicial Opposite Limits
open SSet.Truncated (mapHomotopyCategory)

namespace InfinityCat.PointedTuple

variable {C : Type w} [Category.{v} C]

/-- A map that fixes positions sends a position somewhere, and only one to each. -/
theorem FixesPositions.exists_index {X X' : PointedTuple C} {b : X ⟶ X'} (hb : FixesPositions b) :
    (∀ i, ∃ j, b.index i = some j) ∧ (∀ j, ∃ i, b.index i = some j) ∧
      ∀ i i' j, b.index i = some j → b.index i' = some j → i = i' := by
  obtain ⟨h, hb⟩ := hb
  obtain ⟨m, A⟩ := X
  obtain ⟨m', A'⟩ := X'
  change m = m' at h
  subst h
  replace hb : b.index = some := hb
  exact ⟨fun i => ⟨i, congrFun hb i⟩, fun j => ⟨j, congrFun hb j⟩, fun i i' j h h' =>
    (Option.some.inj ((congrFun hb i).symm.trans h)).trans
      (Option.some.inj ((congrFun hb i').symm.trans h')).symm⟩

/-- A map to one entry that sees one position is a projection followed by its map of entries. -/
theorem eq_inert_comp {X : PointedTuple C} {Z : C} (ψ : X ⟶ (constant 1).obj (op Z))
    {i : Fin X.index.card} (hi : ψ.index i = some (0 : Fin 1))
    (hu : ∀ i', ψ.index i' = some (0 : Fin 1) → i' = i) :
    ψ = X.inert i ≫ (constant 1).map (Quiver.Hom.op (ψ.map i (0 : Fin 1) hi : Z ⟶ X.obj i)) := by
  let m : Z ⟶ X.obj i := ψ.map i (0 : Fin 1) hi
  refine Hom.ext' (funext fun i' => ?_) fun i' l h h' => ?_
  · refine Eq.trans ?_ (comp_index _ _ i').symm
    by_cases he : i' = i
    · subst he
      exact hi.trans ((congrArg (fun o => Option.bind o ((constant 1).map m.op).index)
        (inert_index_self X i' 0)).trans rfl).symm
    · have hn : ψ.index i' = none := by
        by_contra hne
        obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.1 hne
        exact he (hu i' (hl.trans (congrArg some (Fin.fin_one_eq_zero l))))
      exact hn.trans ((congrArg (fun o => Option.bind o ((constant 1).map m.op).index)
        (if_neg he : (X.inert i).index i' = none)).trans rfl).symm
  · obtain rfl : l = (0 : Fin 1) := Fin.fin_one_eq_zero l
    obtain rfl := hu i' h
    refine Eq.trans ?_ (comp_map (X.inert i') ((constant 1).map m.op) (j := (0 : Fin 1))
      (inert_index_self X i' 0) rfl h').symm
    exact (Category.comp_id _).symm

variable {F : PointedTuple C ⥤ SSet.{u}}

namespace IsEntrywise

variable (hF : IsEntrywise F)

include hF

/-- The functor of an invertible map is an equivalence. -/
theorem isEquivalence_map_of_isIso {X Y : PointedTuple C} (f : X ⟶ Y) [IsIso f] :
    (mapHomotopyCategory ((truncation 2).map (F.map f))).IsEquivalence := by
  have := hF.quasicategory X
  exact isEquivalence_hoFunctor_map (isEquivalence_of_isIso (F.map f))

/-- A map to one entry that is a projection followed by an isomorphism keeps universal arrows. -/
theorem keepsHomUniversal_single {X X' : PointedTuple C} {b : X ⟶ X'} (hb : FixesPositions b)
    {Z Z' : C} (m : Z' ⟶ Z) {ψ : X ⟶ (constant 1).obj (op Z)}
    {ψ' : X' ⟶ (constant 1).obj (op Z')} (w : ψ ≫ (constant 1).map m.op = b ≫ ψ')
    {i : Fin X.index.card} {j : Fin X'.index.card} (hij : b.index i = some j)
    (hi : ψ.index i = some (0 : Fin 1)) (hu : ∀ i', ψ.index i' = some (0 : Fin 1) → i' = i)
    (hj : ψ'.index j = some (0 : Fin 1)) (hu' : ∀ j', ψ'.index j' = some (0 : Fin 1) → j' = j)
    [IsIso (ψ.map i (0 : Fin 1) hi)] [IsIso (ψ'.map j (0 : Fin 1) hj)] :
    KeepsHomUniversal (F.map b) (entryMap F m) (F.map ψ) (F.map ψ') := by
  have := fun Y => hF.quasicategory Y
  have hc : (b ≫ ψ').index i = some (0 : Fin 1) :=
    (congrArg (fun o => Option.bind o ψ'.index) hij).trans hj
  let k : Z ⟶ X.obj i := ψ.map i (0 : Fin 1) hi
  let k' : Z' ⟶ X'.obj j := ψ'.map j (0 : Fin 1) hj
  have hm : m ≫ k = k' ≫ b.map i j hij := by
    have key : ∀ (x y : X ⟶ (constant 1).obj (op Z')) (_ : x = y)
        (hx : x.index i = some (0 : Fin 1)) (hy : y.index i = some (0 : Fin 1)),
        x.map i (0 : Fin 1) hx = y.map i (0 : Fin 1) hy := by
      rintro x _ rfl hx hy
      rfl
    have hc' : (ψ ≫ (constant 1).map m.op).index i = some (0 : Fin 1) := w ▸ hc
    have h₀ := key _ _ w hc' hc
    rw [comp_map ψ ((constant 1).map m.op) hi rfl hc', comp_map b ψ' hij hj hc] at h₀
    exact h₀
  have : IsIso k := ‹IsIso (ψ.map i (0 : Fin 1) hi)›
  have : IsIso k' := ‹IsIso (ψ'.map j (0 : Fin 1) hj)›
  rw [show F.map ψ = F.map (X.inert i) ≫ F.map ((constant 1).map k.op) from
      (congrArg F.map (eq_inert_comp ψ hi hu)).trans (F.map_comp _ _),
    show F.map ψ' = F.map (X'.inert j) ≫ F.map ((constant 1).map k'.op) from
      (congrArg F.map (eq_inert_comp ψ' hj hu')).trans (F.map_comp _ _)]
  have := hF.isEquivalence_map_of_isIso ((constant 1).map k.op)
  have := hF.isEquivalence_map_of_isIso ((constant 1).map k'.op)
  refine KeepsHomUniversal.paste ?_ (hF.keepsHomUniversal_inert hb hij) fun c d α hα β hβ =>
    (isHomUniversal_iff_of_equivalences (a := F.map ((constant 1).map k.op))
      (a' := F.map ((constant 1).map k'.op)) ?_ α β hβ).2 hα
  · rw [← F.map_comp, ← F.map_comp]
    exact congrArg F.map (inert_natural b hij fun i' hi' =>
      hb.exists_index.2.2 i' i j hi' hij).symm
  · rw [← F.map_comp, ← F.map_comp]
    exact congrArg F.map (((constant 1).map_comp _ _).symm.trans
      ((congrArg (fun f => (constant 1).map f.op) hm.symm).trans ((constant 1).map_comp _ _)))

/-- A map to one entry that sees no position keeps universal arrows when the map of the entry is
invertible. -/
theorem keepsHomUniversal_none {X X' : PointedTuple C} (b : X ⟶ X') {Z Z' : C} (m : Z' ⟶ Z)
    [IsIso m] {ψ : X ⟶ (constant 1).obj (op Z)} {ψ' : X' ⟶ (constant 1).obj (op Z')}
    (hψ : ∀ i, ψ.index i = none) (hψ' : ∀ i, ψ'.index i = none) :
    KeepsHomUniversal (F.map b) (entryMap F m) (F.map ψ) (F.map ψ') := by
  have := fun Y => hF.quasicategory Y
  let E : PointedTuple C := ⟨FinPtd.of 0, Fin.elim0⟩
  let ε : ∀ T : PointedTuple C, T ⟶ E := fun T =>
    { index := fun _ => none, map := fun _ _ e => absurd e (by simp) }
  let a : ∀ T : C, E ⟶ (constant 1).obj (op T) := fun T =>
    { index := Fin.elim0, map := fun i => Fin.elim0 i }
  have hw : ε X ≫ 𝟙 E = b ≫ ε X' := Hom.ext' (funext fun i => by
      rw [comp_index, comp_index]; rcases b.index i with _ | _ <;> rfl)
      fun i j e => absurd j.2 (Nat.not_lt_zero _)
  have hε : KeepsHomUniversal (F.map b) (F.map (𝟙 E)) (F.map (ε X)) (F.map (ε X')) :=
    hF.keepsHomUniversal_of_inert ⟨rfl, rfl⟩ fun i => Fin.elim0 i
  have := hF.isEquivalence_map_of_isIso (𝟙 E)
  have := hF.isEquivalence_map_of_isIso ((constant 1).map m.op)
  rw [show ψ = ε X ≫ a Z from Hom.ext' (funext hψ) fun i l e => absurd ((hψ i).symm.trans e)
      (by simp), show ψ' = ε X' ≫ a Z' from Hom.ext' (funext hψ') fun i l e =>
        absurd ((hψ' i).symm.trans e) (by simp), F.map_comp, F.map_comp]
  refine KeepsHomUniversal.paste ?_ hε KeepsHomUniversal.of_equivalences
  rw [← F.map_comp, ← F.map_comp, hw]

end IsEntrywise

end InfinityCat.PointedTuple
