import Canon.Lemmas.InfinityCat.KeepsHomUniversal
import Canon.Lemmas.InfinityCat.PiAdjunction
import Canon.Lemmas.InfinityCat.SpanDiagram.TupleFamilies

/-!
# Base change for entrywise functors of tuples

Let `F` take a tuple to the product of the values at its entries.  Then maps that fix positions
have terminal arrows when their entries have right adjoints, an arrow is universal for such a map
exactly when its entries are, and a square keeps universal arrows when each target position with
the entries over it does.  For one target entry this follows, entry by entry, from base change for
squares of single entries and the projection formula, both read on universal arrows, if the square
is an iterated base change.

## Main definitions and results

* `InfinityCat.PointedTuple.IsEntrywise F`, `InfinityCat.PointedTuple.FixesPositions b`.
* `InfinityCat.PointedTuple.IsEntrywise.hasTerminalArrows_map`: terminal arrows.
* `InfinityCat.PointedTuple.IsEntrywise.isHomUniversal_map_iff`: universal arrows are entrywise.
* `InfinityCat.PointedTuple.IsEntrywise.keepsHomUniversal_of_fibres`: one target at a time.
* `InfinityCat.PointedTuple.IsIteratedBaseChange`, with
  `InfinityCat.PointedTuple.IsIteratedBaseChange.keepsHomUniversal`: one target.
-/

universe u v w

open CategoryTheory SSet Simplicial Opposite Limits
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace InfinityCat.PointedTuple

variable {C : Type w} [Category.{v} C] (F : PointedTuple C ⥤ SSet.{u})

/-- The values of `F` are the products of the values at the entries. -/
structure IsEntrywise : Prop where
  /-- The values are quasicategories. -/
  quasicategory : ∀ X, Quasicategory (F.obj X)
  /-- A value is the product of the values at the entries. -/
  components : ∀ X : PointedTuple C,
    IsEquivalence (Pi.lift fun i : Fin X.index.card => F.map (X.inert i))

/-- A map of tuples fixes positions if its map of positions is the identity. -/
def FixesPositions {X Y : PointedTuple C} (b : X ⟶ Y) : Prop :=
  ∃ h : X.index = Y.index, toFinPtd.map b = eqToHom h

/-- A family of maps of entries fixes positions. -/
theorem fixesPositions_entries {n : ℕ} {A A' : Fin n → C} (b : ∀ i, A' i ⟶ A i) :
    FixesPositions (entries b) :=
  ⟨rfl, rfl⟩

/-- The functor of a map of one entry. -/
abbrev entryMap {A' A : C} (g : A' ⟶ A) :
    F.obj ((constant 1).obj (op A)) ⟶ F.obj ((constant 1).obj (op A')) :=
  F.map ((constant 1).map g.op)

variable {F}

/-- The value at one entry, as a quasicategory. -/
abbrev IsEntrywise.entryQCat (hF : IsEntrywise F) (A : C) : SSet.QCat.{u} :=
  ⟨F.obj ((constant 1).obj (op A)), hF.quasicategory _⟩

/-- The functor of a map of one entry has a right adjoint. -/
def IsEntrywise.EntryHasRightAdjoint (hF : IsEntrywise F) {A' A : C} (g : A' ⟶ A) : Prop :=
  ∃ G, Nonempty (InfinityCat.Adjunction (C := hF.entryQCat A) (D := hF.entryQCat A')
    (ObjectProperty.homMk (entryMap F g)) G)

/-- A product of equivalences of categories is an equivalence. -/
theorem _root_.CategoryTheory.Functor.isEquivalence_pi {I : Type*} {A A' : I → Type*}
    [∀ i, Category (A i)] [∀ i, Category (A' i)] (G : ∀ i, A i ⥤ A' i)
    (h : ∀ i, (G i).IsEquivalence) : (Functor.pi G).IsEquivalence where
  faithful := ⟨fun {X Y} f g e => funext fun i => (G i).map_injective (congrFun e i)⟩
  full := ⟨fun {X Y} g => ⟨fun i => (G i).preimage (g i), funext fun i => (G i).map_preimage _⟩⟩
  essSurj := ⟨fun W => ⟨fun i => (G i).objPreimage (W i),
    ⟨Pi.isoMk fun i => (G i).objObjPreimageIso (W i)⟩⟩⟩

namespace IsEntrywise

variable (hF : IsEntrywise F)

include hF

/-- The functor of an identity of one entry is an equivalence. -/
theorem isEquivalence_entryMap_id (A : C) :
    (mapHomotopyCategory ((truncation 2).map (entryMap F (𝟙 A)))).IsEquivalence := by
  have := hF.quasicategory ((constant 1).obj (op A))
  exact isEquivalence_hoFunctor_map (isEquivalence_of_isIso (entryMap F (𝟙 A)))

/-- An equivalence at one entry has a right adjoint. -/
theorem entryHasRightAdjoint_of_isEquivalence {A' A : C} (g : A' ⟶ A)
    (hg : IsEquivalence (entryMap F g)) : hF.EntryHasRightAdjoint g := by
  obtain ⟨Ψ, ⟨a⟩, -⟩ := exists_adjoints_of_isEquivalence (C := hF.entryQCat A)
    (D := hF.entryQCat A') (Φ := ObjectProperty.homMk (entryMap F g)) hg
  exact ⟨Ψ, (Adjunction.nonempty_iff_bicategory _ Ψ).2 ⟨a⟩⟩

/-- **Universal arrows of a map that fixes positions are tested on the entries.** -/
theorem isHomUniversal_map_iff {X X' : PointedTuple C} {b : X ⟶ X'} (hb : FixesPositions b)
    {c : (F.obj X) _⦋0⦌} {d : (F.obj X') _⦋0⦌} (α : Edge ((F.map b).app _ c) d) :
    IsHomUniversal (F.map b) α ↔ ∀ i j (h : b.index i = some j)
      (β : Edge ((entryMap F (b.map i j h)).app _ ((F.map (X.inert i)).app _ c))
        ((F.map (X'.inert j)).app _ d)),
      β.edge = (F.map (X'.inert j)).app _ α.edge →
        IsHomUniversal (entryMap F (b.map i j h)) β := by
  obtain ⟨h, hb⟩ := hb
  obtain ⟨m, A⟩ := X
  obtain ⟨m', A'⟩ := X'
  change m = m' at h
  subst h
  replace hb : b.index = some := hb
  have := fun Z => hF.quasicategory Z
  have := isEquivalence_pi'_of_isEquivalence_pi_lift (hF.components ⟨m, A⟩)
  have := isEquivalence_pi'_of_isEquivalence_pi_lift (hF.components ⟨m, A'⟩)
  let p := fun i : Fin m.card => F.map (inert ⟨m, A⟩ i)
  let p' := fun i : Fin m.card => F.map (inert ⟨m, A'⟩ i)
  let bi := fun i : Fin m.card => entryMap F (b.map i i (congrFun hb i))
  have w : ∀ i, F.map b ≫ p' i = p i ≫ bi i := fun i => by
    simp only [p, p', bi, entryMap, ← F.map_comp]
    exact congrArg F.map (inert_natural b (congrFun hb i) fun i' hi' =>
      Option.some.inj ((congrFun hb i').symm.trans hi')).symm
  let βc : ∀ i, Edge ((bi i).app _ ((p i).app _ c)) ((p' i).app _ d) := fun i =>
    (α.map (p' i)).ofEq (ConcreteCategory.congr_hom (NatTrans.congr_app (w i) (op ⦋0⦌)) c) rfl
  refine (isHomUniversal_iff_pi p p' bi w α βc fun _ => rfl).trans
    ⟨fun hu i j hij β hβ => ?_, fun hu i => hu i i _ (βc i) rfl⟩
  obtain rfl : i = j := Option.some.inj ((congrFun hb i).symm.trans hij)
  exact (hu i).congr rfl hβ.symm

/-- **A map that fixes positions has terminal arrows** when its entries have right adjoints. -/
theorem hasTerminalArrows_map {X X' : PointedTuple C} {b : X ⟶ X'} (hb : FixesPositions b)
    (hadj : ∀ i j (h : b.index i = some j), hF.EntryHasRightAdjoint (b.map i j h)) :
    HasTerminalArrows (F.map b) := by
  obtain ⟨h, hb⟩ := hb
  obtain ⟨m, A⟩ := X
  obtain ⟨m', A'⟩ := X'
  change m = m' at h
  subst h
  replace hb : b.index = some := hb
  refine hasTerminalArrows_of_pi (Z := fun i : Fin m.card => hF.entryQCat (A i))
    (Z' := fun i => hF.entryQCat (A' i)) (F.map b) (fun i => F.map (inert ⟨m, A⟩ i))
    (fun i => F.map (inert ⟨m, A'⟩ i))
    (fun i => ObjectProperty.homMk (entryMap F (b.map i i (congrFun hb i)))) (fun i => ?_)
    (hF.components ⟨m, A⟩) (hF.components ⟨m, A'⟩) fun i => hadj i i (congrFun hb i)
  change F.map b ≫ F.map _ = F.map _ ≫ F.map _
  rw [← F.map_comp, ← F.map_comp]
  exact congrArg F.map (inert_natural b (congrFun hb i) fun i' hi' =>
    Option.some.inj ((congrFun hb i').symm.trans hi')).symm

/-- A map that fixes positions is an equivalence when its entries are. -/
theorem isEquivalence_map {X X' : PointedTuple C} {b : X ⟶ X'} (hb : FixesPositions b)
    (he : ∀ i j (h : b.index i = some j),
      (mapHomotopyCategory ((truncation 2).map (entryMap F (b.map i j h)))).IsEquivalence) :
    (mapHomotopyCategory ((truncation 2).map (F.map b))).IsEquivalence := by
  obtain ⟨h, hb⟩ := hb
  obtain ⟨m, A⟩ := X
  obtain ⟨m', A'⟩ := X'
  change m = m' at h
  subst h
  replace hb : b.index = some := hb
  have := fun Z => hF.quasicategory Z
  have := isEquivalence_pi'_of_isEquivalence_pi_lift (hF.components ⟨m, A⟩)
  have := isEquivalence_pi'_of_isEquivalence_pi_lift (hF.components ⟨m, A'⟩)
  have := Functor.isEquivalence_pi _ fun i => he i i (congrFun hb i)
  have e : mapHomotopyCategory ((truncation 2).map (F.map b)) ⋙ Functor.pi'
      (fun i => mapHomotopyCategory ((truncation 2).map (F.map (inert ⟨m, A'⟩ i)))) =
      Functor.pi' (fun i => mapHomotopyCategory ((truncation 2).map (F.map (inert ⟨m, A⟩ i)))) ⋙
        Functor.pi fun i => mapHomotopyCategory ((truncation 2).map
          (entryMap F (b.map i i (congrFun hb i)))) :=
    Functor.pi_ext _ _ fun i => (Operators.mapHomotopyCategory_congr_comp
      ((F.map_comp _ _).symm.trans ((congrArg F.map (inert_natural b (congrFun hb i) fun i' hi' =>
        Option.some.inj ((congrFun hb i').symm.trans hi')).symm).trans (F.map_comp _ _)))).trans
      (Operators.mapHomotopyCategory_congr_comp rfl).symm
  suffices (mapHomotopyCategory ((truncation 2).map (F.map b)) ⋙ Functor.pi'
      (fun i => mapHomotopyCategory ((truncation 2).map
        (F.map (inert ⟨m, A'⟩ i))))).IsEquivalence from Functor.isEquivalence_of_comp_right _
      (Functor.pi' fun i => mapHomotopyCategory ((truncation 2).map (F.map (inert ⟨m, A'⟩ i))))
  rw [e]
  infer_instance

/-- A square keeps universal arrows when its composites with the inert maps of the target do. -/
theorem keepsHomUniversal_of_inert {X X' Y Y' : PointedTuple C} {b : X ⟶ X'} {b' : Y ⟶ Y'}
    (hb' : FixesPositions b') {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (h : ∀ i j (hij : b'.index i = some j), KeepsHomUniversal (F.map b)
      (entryMap F (b'.map i j hij)) (F.map (f ≫ Y.inert i)) (F.map (f' ≫ Y'.inert j))) :
    KeepsHomUniversal (F.map b) (F.map b') (F.map f) (F.map f') := by
  intro c d α hα β hβ
  refine (hF.isHomUniversal_map_iff hb' β).2 fun i j hij γ hγ => ?_
  have hc : (F.map (f ≫ Y.inert i)).app _ c = (F.map (Y.inert i)).app _ ((F.map f).app _ c) := by
    rw [F.map_comp]
    rfl
  have hd : (F.map (f' ≫ Y'.inert j)).app _ d =
      (F.map (Y'.inert j)).app _ ((F.map f').app _ d) := by
    rw [F.map_comp]
    rfl
  refine (h i j hij α hα
    (γ.ofEq (congrArg ((entryMap F (b'.map i j hij)).app _) hc.symm) hd.symm) ?_).congr hc rfl
  refine hγ.trans ((congrArg ((F.map (Y'.inert j)).app _) hβ).trans ?_)
  rw [F.map_comp]
  rfl

/-- The inert maps keep universal arrows of maps that fix positions. -/
theorem keepsHomUniversal_inert {X X' : PointedTuple C} {b : X ⟶ X'} (hb : FixesPositions b)
    {i j} (hij : b.index i = some j) : KeepsHomUniversal (F.map b)
      (entryMap F (b.map i j hij)) (F.map (X.inert i)) (F.map (X'.inert j)) :=
  fun _ _ α hα β hβ => (hF.isHomUniversal_map_iff hb α).1 hα i j hij β hβ

/-- Selections keep universal arrows of maps that fix positions. -/
theorem keepsHomUniversal_select {X X' : PointedTuple C} {b : X ⟶ X'} (hb : FixesPositions b)
    {n : ℕ} {s : Fin n → Fin X.index.card} {s' : Fin n → Fin X'.index.card}
    (hs : Function.Injective s) (hs' : Function.Injective s')
    (g : ∀ l, X'.obj (s' l) ⟶ X.obj (s l)) (hbs : ∀ l, b.index (s l) = some (s' l))
    (hg : ∀ l, g l = b.map (s l) (s' l) (hbs l)) :
    KeepsHomUniversal (F.map b) (F.map (entries g)) (F.map (select X s hs))
      (F.map (select X' s' hs')) := by
  refine hF.keepsHomUniversal_of_inert (fixesPositions_entries g) fun l l' hl => ?_
  obtain rfl : l = l' := Option.some.inj hl
  rw [select_inert, select_inert, entries_map g l hl, hg]
  exact hF.keepsHomUniversal_inert hb (hbs l)

/-- **A square keeps universal arrows when, for each target position, the square of the entries
over it does.** -/
theorem keepsHomUniversal_of_fibres {X X' Y Y' : PointedTuple C} {b : X ⟶ X'} {b' : Y ⟶ Y'}
    (hb : FixesPositions b) (hb' : FixesPositions b') {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (w : f ≫ b' = b ≫ f')
    (h : ∀ i j (hij : b'.index i = some j) {n : ℕ} (s : Fin n → Fin X.index.card)
      (s' : Fin n → Fin X'.index.card) (_ : Function.Injective s)
      (hr : ∀ i', f.index i' = some i ↔ ∃ l, s l = i') (hbs : ∀ l, b.index (s l) = some (s' l))
      (hr' : ∀ l, f'.index (s' l) = some j),
      KeepsHomUniversal (F.map (entries fun l => b.map (s l) (s' l) (hbs l)))
        (entryMap F (b'.map i j hij))
        (F.map (collapse fun l => f.map (s l) i ((hr _).2 ⟨l, rfl⟩)))
        (F.map (collapse fun l => f'.map (s' l) j (hr' l)))) :
    KeepsHomUniversal (F.map b) (F.map b') (F.map f) (F.map f') := by
  obtain ⟨hX, hb⟩ := hb
  obtain ⟨hY, hb'⟩ := hb'
  obtain ⟨m, A⟩ := X
  obtain ⟨m', A'⟩ := X'
  obtain ⟨k, B⟩ := Y
  obtain ⟨k', B'⟩ := Y'
  change m = m' at hX
  change k = k' at hY
  subst hX hY
  replace hb : b.index = some := hb
  replace hb' : b'.index = some := hb'
  have hff : ∀ i, f.index i = f'.index i := fun i => by
    have hw : (f ≫ b').index i = (b ≫ f').index i := by rw [w]
    rw [comp_index, comp_index, hb, hb'] at hw
    simpa using hw
  refine hF.keepsHomUniversal_of_inert (b' := b') ⟨rfl, hb'⟩ fun i j hij => ?_
  obtain rfl : i = j := Option.some.inj ((congrFun hb' i).symm.trans hij)
  let e := (Fintype.equivFin {i' : Fin m.card // f.index i' = some i}).symm
  let s := fun l => (e l).1
  have hs : Function.Injective s := Subtype.val_injective.comp e.injective
  have hr : ∀ i', f.index i' = some i ↔ ∃ l, s l = i' := fun i' =>
    ⟨fun h' => ⟨e.symm ⟨i', h'⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩,
      fun ⟨l, hl⟩ => hl ▸ (e l).2⟩
  have hr' : ∀ i', f'.index i' = some i ↔ ∃ l, s l = i' := fun i' => hff i' ▸ hr i'
  rw [← select_collapse f i hs hr, ← select_collapse f' i hs hr', F.map_comp, F.map_comp]
  refine KeepsHomUniversal.paste ?_
    (hF.keepsHomUniversal_select (b := b) ⟨rfl, hb⟩ hs hs _ (fun l => congrFun hb (s l)) fun _ => rfl)
    (h i i hij s s hs hr (fun l => congrFun hb (s l)) fun l => (hr' _).2 ⟨l, rfl⟩)
  rw [← F.map_comp, ← F.map_comp]
  exact congrArg F.map (select_natural b hs hs (fun l => congrFun hb (s l)) fun i' l hl =>
    ⟨l, (Option.some.inj ((congrFun hb i').symm.trans hl)).symm⟩).symm

/-- A split into the first entry and the others keeps universal arrows when the square of the
first entry and that of the others do. -/
theorem keepsHomUniversal_splitFirst {n : ℕ} {A A' : Fin (n + 1) → C} (b : ∀ i, A' i ⟶ A i)
    {P P' : Fin 2 → C} (k : ∀ i, P' i ⟶ P i) {g₀ : P 0 ⟶ A 0} {g₀' : P' 0 ⟶ A' 0}
    {g : ∀ i : Fin n, P 1 ⟶ A i.succ} {g' : ∀ i : Fin n, P' 1 ⟶ A' i.succ}
    (w₀ : g₀' ≫ b 0 = k 0 ≫ g₀) (w₁ : ∀ i, g' i ≫ b i.succ = k 1 ≫ g i)
    (h₀ : KeepsHomUniversal (entryMap F (b 0)) (entryMap F (k 0)) (entryMap F g₀)
      (entryMap F g₀'))
    (h₁ : KeepsHomUniversal (F.map (entries fun i : Fin n => b i.succ)) (entryMap F (k 1))
      (F.map (collapse g)) (F.map (collapse g'))) :
    F.map (entries b) ≫ F.map (splitFirst g₀' g') = F.map (splitFirst g₀ g) ≫ F.map (entries k) ∧
      KeepsHomUniversal (F.map (entries b)) (F.map (entries k)) (F.map (splitFirst g₀ g))
        (F.map (splitFirst g₀' g')) := by
  refine ⟨?_, hF.keepsHomUniversal_of_inert (fixesPositions_entries k) fun i j hij => ?_⟩
  · rw [← F.map_comp, ← F.map_comp, splitFirst_entries b k w₀ w₁]
  · obtain rfl : i = j := Option.some.inj hij
    rw [entries_map k i hij]
    clear hij
    revert i
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [splitFirst_inert_zero, splitFirst_inert_zero, F.map_comp, F.map_comp]
      refine KeepsHomUniversal.paste (b' := entryMap F (b 0)) ?_ ?_ h₀
      · rw [← F.map_comp, ← F.map_comp]
        refine congrArg F.map ((inert_natural (entries b) (i := (0 : Fin (n + 1)))
          (j := (0 : Fin (n + 1))) rfl fun i' h => Option.some.inj h).symm.trans ?_)
        exact congrArg (fun g => inert (ofFn A) (0 : Fin (n + 1)) ≫ (constant 1).map g.op)
          (entries_map b 0 rfl)
      · exact entries_map b 0 rfl ▸
          hF.keepsHomUniversal_inert (fixesPositions_entries b) (i := (0 : Fin (n + 1))) rfl
    · rw [splitFirst_inert_one, splitFirst_inert_one, F.map_comp, F.map_comp]
      refine KeepsHomUniversal.paste ?_ (hF.keepsHomUniversal_select
        (fixesPositions_entries b) _ _ (fun i => b i.succ) (fun _ => rfl)
        fun l => (entries_map b l.succ _).symm) h₁
      rw [← F.map_comp, ← F.map_comp]
      exact congrArg F.map (select_entries b).symm

end IsEntrywise

variable (F)

/-- The projection formula on universal arrows, in the first factor. -/
def KeepsFoldLeft {W' W : C} (q : W' ⟶ W) : Prop :=
  KeepsHomUniversal
    (F.map (entries (pairFamily (P := ![W', W]) (Q := fun _ => W) q (𝟙 W)))) (entryMap F q)
    (F.map (collapse (W := W) (A := fun _ : Fin 2 => W) fun _ => 𝟙 W))
    (F.map (collapse (W := W') (pairFamily (P := fun _ => W') (Q := ![W', W]) (𝟙 W') q)))

/-- The projection formula on universal arrows, in the second factor. -/
def KeepsFoldRight {W' W : C} (q : W' ⟶ W) : Prop :=
  KeepsHomUniversal
    (F.map (entries (pairFamily (P := ![W, W']) (Q := fun _ => W) (𝟙 W) q))) (entryMap F q)
    (F.map (collapse (W := W) (A := fun _ : Fin 2 => W) fun _ => 𝟙 W))
    (F.map (collapse (W := W') (pairFamily (P := fun _ => W') (Q := ![W, W']) q (𝟙 W'))))

/-- A square over one target entry is an iterated base change: it is obtained by changing the
base of the target along the entries in turn, up to equivalence, each time along a square of
single entries with base change and maps with the projection formula. -/
inductive IsIteratedBaseChange : (∀ {n : ℕ} {A A' : Fin n → C} (_ : ∀ i, A' i ⟶ A i) {W W' : C}
    (_ : W' ⟶ W) (_ : ∀ i, W ⟶ A i) (_ : ∀ i, W' ⟶ A' i), Prop) where
  /-- No entry: the map of the target is an equivalence. -/
  | nil {A A' : Fin 0 → C} (b : ∀ i, A' i ⟶ A i) {W W' : C} (q : W' ⟶ W)
      (f : ∀ i, W ⟶ A i) (f' : ∀ i, W' ⟶ A' i) (hq : IsEquivalence (entryMap F q)) :
      IsIteratedBaseChange b q f f'
  /-- One entry: change the base along it, then along the others. -/
  | cons {n : ℕ} {A A' : Fin (n + 1) → C} (b : ∀ i, A' i ⟶ A i) {W W' W₁ R : C} (q : W' ⟶ W)
      (f : ∀ i, W ⟶ A i) (f' : ∀ i, W' ⟶ A' i) (p : W₁ ⟶ W) (q₁ : W' ⟶ W₁) (t : W₁ ⟶ R)
      (π : R ⟶ A 0) (e : A' 0 ⟶ R) (hpq : q₁ ≫ p = q) (hπe : e ≫ π = b 0)
      (htp : t ≫ π = p ≫ f 0) (hte : q₁ ≫ t = f' 0 ≫ e) (he : IsEquivalence (entryMap F e))
      (hbc : KeepsHomUniversal (entryMap F π) (entryMap F p) (entryMap F (f 0)) (entryMap F t))
      (hl : KeepsFoldLeft F p) (hr : KeepsFoldRight F q₁)
      (rest : IsIteratedBaseChange (fun i => b i.succ) q₁ (fun i => p ≫ f i.succ)
        fun i => f' i.succ) : IsIteratedBaseChange b q f f'

variable {F}

/-- A square of families over one target entry commutes. -/
theorem entries_collapse_eq {n : ℕ} {A A' : Fin n → C} (b : ∀ i, A' i ⟶ A i) {W W' : C}
    (q : W' ⟶ W) (f : ∀ i, W ⟶ A i) (f' : ∀ i, W' ⟶ A' i) (h : ∀ i, f' i ≫ b i = q ≫ f i) :
    F.map (entries b) ≫ F.map (collapse f') = F.map (collapse f) ≫ entryMap F q := by
  rw [← F.map_comp, ← F.map_comp, entries_collapse, collapse_comp]
  exact congrArg (fun g => F.map (collapse g)) (funext h)

namespace IsIteratedBaseChange

variable (hF : IsEntrywise F)

include hF

/-- **An iterated base change keeps universal arrows.** -/
theorem keepsHomUniversal {n : ℕ} {A A' : Fin n → C} {b : ∀ i, A' i ⟶ A i} {W W' : C}
    {q : W' ⟶ W} {f : ∀ i, W ⟶ A i} {f' : ∀ i, W' ⟶ A' i}
    (h : IsIteratedBaseChange F b q f f') (hw : ∀ i, f' i ≫ b i = q ≫ f i)
    (hb : ∀ i, hF.EntryHasRightAdjoint (b i)) :
    KeepsHomUniversal (F.map (entries b)) (entryMap F q) (F.map (collapse f))
      (F.map (collapse f')) := by
  have := fun Z => hF.quasicategory Z
  induction h with
  | nil b q f f' hq =>
    have := hF.isEquivalence_map (fixesPositions_entries b) fun i => i.elim0
    have : (mapHomotopyCategory ((truncation 2).map (entryMap F q))).IsEquivalence :=
      isEquivalence_hoFunctor_map hq
    exact KeepsHomUniversal.of_equivalences
  | @cons n A A' b W W' W₁ R q f f' p q₁ t π e hpq hπe htp hte he hbc hl hr rest ih =>
    have hid := hF.isEquivalence_entryMap_id
    let A₁ : Fin (n + 1) → C := Fin.cons R fun i => A i.succ
    let A₂ : Fin (n + 1) → C := Fin.cons R fun i => A' i.succ
    let b₁ : ∀ i, A₁ i ⟶ A i := Fin.cases π fun i => 𝟙 (A i.succ)
    let g₁ : ∀ i, A₂ i ⟶ A₁ i := Fin.cases (𝟙 R) fun i => b i.succ
    let g₂ : ∀ i, A' i ⟶ A₂ i := Fin.cases e fun i => 𝟙 (A' i.succ)
    let f₁ : ∀ i, W₁ ⟶ A₁ i := Fin.cases t fun i => p ≫ f i.succ
    let f₂ : ∀ i, W' ⟶ A₂ i := Fin.cases (q₁ ≫ t) fun i => f' i.succ
    have hw₁ : ∀ i : Fin n, f' i.succ ≫ b i.succ = q₁ ≫ p ≫ f i.succ := fun i =>
      (hw i.succ).trans ((congrArg (· ≫ f i.succ) hpq.symm).trans (Category.assoc _ _ _))
    -- the first entry changes the base
    have hS₁ : KeepsHomUniversal (F.map (entries b₁)) (entryMap F p) (F.map (collapse f))
        (F.map (collapse f₁)) := by
      let P : Fin 2 → C := fun _ => W
      have hu : splitFirst (A := A) (P := P) (f 0) (fun i => f i.succ) ≫
          collapse (fun _ : Fin 2 => 𝟙 W) = collapse f :=
        splitFirst_collapse _ _ _ _ (Category.id_comp _) fun i => Category.id_comp _
      have hd : splitFirst (A := A₁) (P := ![W₁, W]) t (fun i => f i.succ) ≫
          collapse (pairFamily (P := fun _ => W₁) (Q := ![W₁, W]) (𝟙 W₁) p) = collapse f₁ :=
        splitFirst_collapse _ _ _ _ (Category.id_comp _) fun i => rfl
      have : (mapHomotopyCategory ((truncation 2).map
          (F.map (entries fun i : Fin n => b₁ i.succ)))).IsEquivalence :=
        hF.isEquivalence_map (fixesPositions_entries _) fun i j hij => by
          obtain rfl : i = j := Option.some.inj hij
          rw [entries_map _ i hij]
          exact hid (A i.succ)
      have : (mapHomotopyCategory ((truncation 2).map
          (entryMap F (pairFamily (P := ![W₁, W]) (Q := P) p (𝟙 W) 1)))).IsEquivalence := hid W
      obtain ⟨hsq, hk⟩ := hF.keepsHomUniversal_splitFirst b₁
        (pairFamily (P := ![W₁, W]) (Q := P) p (𝟙 W)) (g₀ := f 0) (g₀' := t)
        (g := fun i => f i.succ) (g' := fun i => f i.succ) htp
        (fun i => (Category.comp_id _).trans (Category.id_comp _).symm) hbc
        KeepsHomUniversal.of_equivalences
      rw [← hu, ← hd, F.map_comp, F.map_comp]
      exact KeepsHomUniversal.paste hsq hk hl
    -- the others follow over the new base
    have hS₂ : KeepsHomUniversal (F.map (entries g₁)) (entryMap F q₁) (F.map (collapse f₁))
        (F.map (collapse f₂)) := by
      have hu : splitFirst (A := A₁) (P := fun _ => W₁) t (fun i => p ≫ f i.succ) ≫
          collapse (fun _ : Fin 2 => 𝟙 W₁) = collapse f₁ :=
        splitFirst_collapse _ _ _ _ (Category.id_comp _) fun i => Category.id_comp _
      have hd : splitFirst (A := A₂) (P := ![W₁, W']) t (fun i => f' i.succ) ≫
          collapse (pairFamily (P := fun _ => W') (Q := ![W₁, W']) q₁ (𝟙 W')) = collapse f₂ :=
        splitFirst_collapse _ _ _ _ rfl fun i => Category.id_comp _
      have : (mapHomotopyCategory ((truncation 2).map (entryMap F (g₁ 0)))).IsEquivalence := hid R
      have : (mapHomotopyCategory ((truncation 2).map (entryMap F
          (pairFamily (P := ![W₁, W']) (Q := fun _ => W₁) (𝟙 W₁) q₁ 0)))).IsEquivalence := hid W₁
      obtain ⟨hsq, hk⟩ := hF.keepsHomUniversal_splitFirst g₁
        (pairFamily (P := ![W₁, W']) (Q := fun _ => W₁) (𝟙 W₁) q₁) (g₀ := t) (g₀' := t)
        (g := fun i => p ≫ f i.succ) (g' := fun i => f' i.succ)
        ((Category.comp_id _).trans (Category.id_comp _).symm) hw₁
        KeepsHomUniversal.of_equivalences (ih hw₁ fun i => hb i.succ)
      rw [← hu, ← hd, F.map_comp, F.map_comp]
      exact KeepsHomUniversal.paste hsq hk hr
    -- the last step is an equivalence
    have he' := isEquivalence_hoFunctor_map he
    have hg₂ : ∀ i j (h : (entries g₂).index i = some j),
        IsEquivalence (entryMap F ((entries g₂).map i j h)) := fun i j h => by
      obtain rfl : i = j := Option.some.inj h
      rw [entries_map g₂ i h]
      exact Fin.cases he (fun i => isEquivalence_of_isIso (entryMap F (𝟙 (A' i.succ)))) i
    have hS₃ : KeepsHomUniversal (F.map (entries g₂)) (entryMap F (𝟙 W'))
        (F.map (collapse f₂)) (F.map (collapse f')) := by
      have := hF.isEquivalence_map (fixesPositions_entries g₂) fun i j h =>
        isEquivalence_hoFunctor_map (hg₂ i j h)
      have := hid W'
      exact KeepsHomUniversal.of_equivalences
    have hex : ∀ {n : ℕ} {B B' : Fin n → C} (g : ∀ i, B' i ⟶ B i),
        (∀ i, hF.EntryHasRightAdjoint (g i)) → ∀ d : (F.obj (ofFn B')) _⦋0⦌,
          ∃ (c : (F.obj (ofFn B)) _⦋0⦌) (β : Edge ((F.map (entries g)).app _ c) d),
            IsHomUniversal (F.map (entries g)) β := fun g hg d => by
      have ht := hF.hasTerminalArrows_map (fixesPositions_entries g) fun i j h => by
        obtain rfl : i = j := Option.some.inj h
        exact (entries_map g i h).symm ▸ hg i
      obtain ⟨c, α, h₁, h₀, hα⟩ := ht d
      exact ⟨c, Edge.mk α h₁ h₀, IsTerminalArrow.isHomUniversal ht _ hα⟩
    have hs₂ := KeepsHomUniversal.stack
      (entries_collapse_eq g₁ q₁ f₁ f₂ (Fin.cases (Category.comp_id _) hw₁))
      (entries_collapse_eq g₂ (𝟙 W') f₂ f' (Fin.cases (hte.symm.trans (Category.id_comp _).symm)
        fun i => (Category.comp_id _).trans (Category.id_comp _).symm))
      (hex g₂ fun i => entries_map g₂ i rfl ▸
        hF.entryHasRightAdjoint_of_isEquivalence _ (hg₂ i i rfl)) hS₂ hS₃
    rw [← F.map_comp, ← F.map_comp, entries_comp, ← (constant 1).map_comp, ← op_comp,
      Category.id_comp] at hs₂
    have hg : (fun i => g₂ i ≫ g₁ i) = Fin.cases (motive := fun i => A' i ⟶ A₁ i) e
        fun i => b i.succ :=
      funext (Fin.cases (Category.comp_id e) fun i => Category.id_comp _)
    rw [hg] at hs₂
    have hs₁ := KeepsHomUniversal.stack
      (entries_collapse_eq b₁ p f f₁ (Fin.cases htp fun i => Category.comp_id _))
      (entries_collapse_eq (Fin.cases (motive := fun i => A' i ⟶ A₁ i) e fun i => b i.succ) q₁ f₁
        f' (Fin.cases hte.symm hw₁))
      (hex _ (Fin.cases (hF.entryHasRightAdjoint_of_isEquivalence e he) fun i => hb i.succ))
      hS₁ hs₂
    rw [← F.map_comp, ← F.map_comp, entries_comp, ← (constant 1).map_comp, ← op_comp, hpq] at hs₁
    have hb' : (fun i => (Fin.cases (motive := fun i => A' i ⟶ A₁ i) e (fun i => b i.succ) i) ≫
        b₁ i) = b := funext (Fin.cases hπe fun i => Category.comp_id _)
    rw [hb'] at hs₁
    exact hs₁

end IsIteratedBaseChange

end InfinityCat.PointedTuple
