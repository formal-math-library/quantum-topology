import Canon.HigherCat.Duals
import Canon.Lemmas.Bordism.Higher.IntSimplex
import Canon.Lemmas.HigherCat.IteratedSpans.MappingSpans

/-!
# Strands as iterated spans

A picture of strands in a strip is a string of cells in the delooping of the iterated spans: the
spaces of maps from the parts of the strands to a space `X`. The places between the strands are the
vertices of the delooping, the heights in the strip are the places of the strings of spans. A cup,
as an example, is the span from the point to `X × X` whose space is the space of paths of `X`.

The strands are unions of simplices on five marked points, which is enough for a strand with one cup
and one cap.

## Main definitions and results

* `HigherCat.Strands m b`: strands at the heights `b` whose marked points have the labels `1, …, m`.
* `HigherCat.Strands.isCutAlong_parts`: the parts of the strands cut them along a grid.
* `HigherCat.Strands.vertex`: the cell of the delooping given by strands and a diagram of spaces.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open Supplements SSet

namespace HigherCat

noncomputable section

/-- *Strands* with five marked points at the heights `b`: the strands between two heights are a
union of simplices, each given by its marked points, and a marked point has a label, which is `0`
for the points that are left out. -/
structure Strands (m : ℕ) (b : SimplexCategory) where
  /-- The simplices between two heights. -/
  pieces (i j : Fin (b.len + 1)) : Finset (Finset (Fin 5))
  /-- The labels of the marked points. -/
  label : Fin 5 → Fin (m + 1)
  /-- The strands between two heights lie in those between lower and higher ones. -/
  mono : ∀ i' i j j', i' ≤ i → i ≤ j → j ≤ j' → ∀ C ∈ pieces i j, ∃ C' ∈ pieces i' j',
    ∀ p ∈ C, p ∈ C' := by decide
  /-- Strands are cut into a lower and an upper part. -/
  cover : ∀ i j l, i ≤ j → j ≤ l → pieces i l ⊆ pieces i j ∪ pieces j l := by decide
  /-- The lower and the upper part meet at the height of the cut. -/
  meet : ∀ i j l, i ≤ j → j ≤ l → ∀ C ∈ pieces i j, ∀ C' ∈ pieces j l,
    C ∩ C' = ∅ ∨ C ∩ C' ∈ pieces j j := by decide
  /-- Labels are constant on simplices. -/
  label_eq : ∀ i j, i ≤ j → ∀ C ∈ pieces i j, ∀ p ∈ C, ∀ q ∈ C, label p = label q := by decide

namespace Strands

section

variable {m : ℕ} {b : SimplexCategory} (T : Strands m b)

/-- The strands between two heights with labels in `V`. -/
def part (i j : Fin (b.len + 1)) (V : Set (Fin (m + 1))) :
    (nerve (Codiscrete (Fin 5))).Subcomplex where
  obj _ := {σ | ∃ C ∈ T.pieces i j, ∀ i, (σ.obj i).as ∈ C ∧ T.label (σ.obj i).as ∈ V}
  map _ _ := fun ⟨C, hC, h⟩ => ⟨C, hC, fun _ => h _⟩

theorem part_mono {i' i j j' : Fin (b.len + 1)} (hi : i' ≤ i) (h : i ≤ j) (hj : j ≤ j')
    {V V' : Set (Fin (m + 1))} (hV : V ⊆ V') : T.part i j V ≤ T.part i' j' V' := by
  rintro d σ ⟨C, hC, hσ⟩
  obtain ⟨C', hC', hCC'⟩ := T.mono _ _ _ _ hi h hj C hC
  exact ⟨C', hC', fun i => ⟨hCC' _ (hσ i).1, hV (hσ i).2⟩⟩

theorem bicartSq_part {i j l : Fin (b.len + 1)} (hij : i ≤ j) (hjl : j ≤ l)
    (V : Set (Fin (m + 1))) :
    Subcomplex.BicartSq (T.part j j V) (T.part i j V) (T.part j l V) (T.part i l V) where
  sup_eq := by
    refine le_antisymm (sup_le (T.part_mono le_rfl hij hjl le_rfl)
      (T.part_mono hij hjl le_rfl le_rfl)) ?_
    rintro d σ ⟨C, hC, hσ⟩
    exact (Finset.mem_union.1 (T.cover _ _ _ hij hjl hC)).imp (fun h => ⟨C, h, hσ⟩)
      fun h => ⟨C, h, hσ⟩
  inf_eq := by
    refine le_antisymm ?_ (le_inf (T.part_mono hij le_rfl le_rfl le_rfl)
      (T.part_mono le_rfl le_rfl hjl le_rfl))
    rintro d σ ⟨⟨C, hC, hσ⟩, C', hC', hσ'⟩
    have h := fun i => Finset.mem_inter.2 ⟨(hσ i).1, (hσ' i).1⟩
    exact ⟨_, (T.meet _ _ _ hij hjl C hC C' hC').resolve_left (Finset.ne_empty_of_mem (h 0)),
      fun i => ⟨h i, (hσ i).2⟩⟩

/-- Strands that contract to one of their marked points are contractible. -/
theorem isWeakEquivalence_toUnit_part {i j : Fin (b.len + 1)} {V : Set (Fin (m + 1))} {c : Fin 5}
    (hc : T.label c ∈ V) (hc' : ∃ C ∈ T.pieces i j, c ∈ C)
    (h : ∀ C ∈ T.pieces i j, ∀ p ∈ C, T.label p ∈ V → c ∈ C) :
    IsWeakEquivalence (toUnit (T.part i j V : SSet.{0})) := by
  let H : (T.part i j V : SSet.{0}) ⊗ Δ[1] ⟶ (T.part i j V : SSet.{0}) :=
    { app := fun d => ↾fun z => ⟨Codiscrete.functor fun a => if stdSimplex.asOrderHom z.2 a = 0 then
        (z.1.1.obj a).as else c, by
          obtain ⟨⟨σ, C, hC, hσ⟩, t⟩ := z
          refine ⟨C, hC, fun a => ?_⟩
          change (if stdSimplex.asOrderHom t a = 0 then _ else _) ∈ C ∧
            T.label (if stdSimplex.asOrderHom t a = 0 then _ else _) ∈ V
          split_ifs
          · exact hσ a
          · exact ⟨h C hC _ (hσ 0).1 (hσ 0).2, hc⟩⟩
      naturality := fun _ _ _ => rfl }
  exact isWeakEquivalence_toUnit_of_contraction H rfl (SSet.const ⟨Codiscrete.functor fun _ => c,
    hc'.imp fun C hC => ⟨hC.1, fun _ => ⟨hC.2, hc⟩⟩⟩) rfl

/-- Strands at other heights and with other labels. -/
def comap {m' : ℕ} {b' : SimplexCategory} (g : @Quiver.Hom SegalGamma _ m m') (h : b' ⟶ b) :
    Strands m' b' where
  pieces i j := T.pieces (h.toOrderHom i) (h.toOrderHom j)
  label p := g.hom.toFun (T.label p)
  mono _ _ _ _ h₁ h₂ h₃ := T.mono _ _ _ _ (h.toOrderHom.monotone h₁) (h.toOrderHom.monotone h₂)
    (h.toOrderHom.monotone h₃)
  cover _ _ _ h₁ h₂ := T.cover _ _ _ (h.toOrderHom.monotone h₁) (h.toOrderHom.monotone h₂)
  meet _ _ _ h₁ h₂ := T.meet _ _ _ (h.toOrderHom.monotone h₁) (h.toOrderHom.monotone h₂)
  label_eq _ _ h₁ C hC p hp q hq := congrArg g.hom.toFun
    (T.label_eq _ _ (h.toOrderHom.monotone h₁) C hC p hp q hq)

/-- The strands without the points that are left out lie in other strands. -/
abbrev IsPart (T₁ T₂ : Strands m b) : Prop :=
  ∀ i j, i ≤ j → ∀ C ∈ T₁.pieces i j, ∃ C' ∈ T₂.pieces i j, ∀ p ∈ C,
    T₁.label p = 0 ∨ p ∈ C' ∧ T₁.label p = T₂.label p

/-- Strands with one label that contract to a marked point at all heights. -/
abbrev IsStar (T : Strands 1 b) : Prop :=
  ∀ i j, i ≤ j → ∃ c, T.label c ≠ 0 ∧ (∃ C ∈ T.pieces i j, c ∈ C) ∧
    ∀ C ∈ T.pieces i j, ∀ p ∈ C, T.label p ≠ 0 → c ∈ C

end

section

variable {n m : ℕ} {k : Fin (n + 1) → SimplexCategory} (T : Strands m (k 0))

/-- The parts of strands for the shapes of a grid, whose first direction is the height. -/
def parts : SpanShape m k →o (nerve (Codiscrete (Fin 5))).Subcomplex where
  toFun x := T.part (x.box 0).fst (x.box 0).snd x.labels
  monotone' x _ h := T.part_mono (h.1 0).1 (x.box 0).2 (h.1 0).2 h.2

theorem parts_congr {x y : SpanShape m k} (h : x.box 0 = y.box 0) (hl : x.labels = y.labels) :
    T.parts x = T.parts y := by
  change T.part _ _ _ = T.part _ _ _
  rw [h, hl]

/-- Strands are cut along a grid. -/
theorem isCutAlong_parts : IsCutAlong T.parts where
  bicartSq {i x y z w} h := by
    by_cases hi : i = 0
    · subst hi
      obtain ⟨ly, lz, lw⟩ := h.labels
      change Subcomplex.BicartSq (T.part _ _ _) (T.part _ _ _) (T.part _ _ _) (T.part _ _ _)
      rw [h.left_fst, h.left_snd, h.right_fst, h.right_snd, ← h.place, ly, lz, lw]
      refine T.bicartSq_part ?_ ?_ _
      · exact h.left_fst.symm.le.trans ((y.box 0).2.trans h.left_snd.le)
      · exact (h.place.trans h.right_fst.symm).le.trans ((z.box 0).2.trans h.right_snd.le)
    · obtain ⟨hy, hz, hw⟩ := h.others 0 (Ne.symm hi)
      obtain ⟨ly, lz, lw⟩ := h.labels
      rw [T.parts_congr hy ly, T.parts_congr hz lz, T.parts_congr hw lw]
      exact ⟨sup_idem _, inf_idem _⟩
  eq {i x y} h hi hj hl := by
    refine T.parts_congr ?_ hl
    by_cases h0 : i = 0
    · subst h0
      have h₁ := (h.1 0).1
      have h₂ := (h.1 0).2
      have h₃ := (y.box 0).2
      exact NonemptyInterval.ext (Prod.ext (le_antisymm (h₃.trans (h₂.trans hi.ge)) h₁)
        (le_antisymm h₂ (hi.ge.trans (h₁.trans h₃))))
    · exact hj 0 (Fin.pos_iff_ne_zero.2 h0)
  existsUnique {ι} x U hU d σ := by
    rintro ⟨C, hC, h⟩
    obtain ⟨j, hj, hj'⟩ := hU _ (h 0).2
    refine ⟨j, ⟨C, hC, fun i => ⟨(h i).1, (h i).2, ?_⟩⟩, ?_⟩
    · rwa [T.label_eq _ _ (x.box 0).2 C hC _ (h i).1 _ (h 0).1]
    · rintro j' ⟨C', -, h'⟩
      exact hj' _ (h' 0).2.2

theorem IsPart.parts_le {T₁ T₂ : Strands m (k 0)} (h : T₁.IsPart T₂) : T₁.parts ≤ T₂.parts := by
  rintro x d σ ⟨C, hC, hσ⟩
  obtain ⟨C', hC', h⟩ := h _ _ (x.box 0).2 C hC
  refine ⟨C', hC', fun i => ?_⟩
  obtain h | ⟨h, h'⟩ := h _ (hσ i).1
  · exact absurd (Set.mem_of_eq_of_mem h.symm (hσ i).2) x.zero_notMem
  · exact ⟨h, Set.mem_of_eq_of_mem h'.symm (hσ i).2⟩

theorem isWeakEquivalence_homOfLE {T T' : Strands 1 (k 0)} (h : T.parts ≤ T'.parts) (hT : T.IsStar)
    (hT' : T'.IsStar) (x : SpanShape 1 k) : IsWeakEquivalence (Subcomplex.homOfLE (h x)) := by
  by_cases hx : 1 ∈ x.labels
  · have key : ∀ {T : Strands 1 (k 0)}, T.IsStar →
        IsWeakEquivalence (toUnit (T.parts x : SSet.{0})) := by
      intro T hT
      obtain ⟨c, hc, h₁, h₂⟩ := hT _ _ (x.box 0).2
      exact T.isWeakEquivalence_toUnit_part
        (Set.mem_of_eq_of_mem (Fin.eq_one_of_ne_zero _ hc) hx) h₁ fun C hC p hp hp' =>
          h₂ C hC p hp fun e => x.zero_notMem (e ▸ hp')
    refine (key hT').of_comp_right ?_
    rw [comp_toUnit]
    exact key hT
  · have e : ∀ {T : Strands 1 (k 0)}, T.parts x = ⊥ := by
      intro T
      refine eq_bot_iff.2 ?_
      rintro d σ ⟨C, hC, h⟩
      exact absurd (h 0).2 fun h' => hx (Set.mem_of_eq_of_mem (Fin.eq_one_of_ne_zero _ fun e =>
        x.zero_notMem (e ▸ h')).symm h')
    have : IsIso (Subcomplex.homOfLE (h x)) := (Subcomplex.eqToIso (e.trans e.symm)).isIso_hom
    exact isWeakEquivalence_of_isIso _

end

end Strands

variable {R : Type} [SmallCategory R] (X : R ⥤ SSet.{0}) {S : Set R}
  (hX : ∀ r, SSet.KanComplex (X.obj r)) (hS : ∀ r ∈ S, IsWeakEquivalence (toUnit (X.obj r)))

/-- The spaces of maps from the parts of strands to the values of a diagram of spaces. -/
def Strands.diagram {n m : ℕ} {k : Fin (n + 1) → SimplexCategory} (T : Strands m (k 0)) :
    EquivalenceCategory (IsSpanDiagram S m k) where
  diagram := mapDiagram T.parts X
  property := T.isCutAlong_parts.isSpanDiagram hX hS

variable (n : ℕ)

variable (S) in
/-- The objects of the iterated spans and their morphisms, as 1-morphisms and 2-morphisms of the
delooping, before the Kan replacement. -/
abbrev spanCells : SimplicialObject (SimplicialObject SSet.{1}) :=
  (deloopingSpace (Functor.curry.obj (spanNerve (n + 1) S))).cells 1

/-- The numbers of steps of the grid for the cells of level `(a, b)`. -/
abbrev cellShape (a b : SimplexCategory) (i : Fin (n + 1)) : SimplexCategory :=
  (cellIndexFunctor 1 (n + 2)).obj (a, b) i.succ

/-- The map of grids for a map of levels. -/
abbrev cellMap {a a' b b' : SimplexCategory} (θ : a' ⟶ a) (φ : b' ⟶ b) :
    cellShape n a' b' ⟶ cellShape n a b :=
  fun i => (cellIndexFunctor 1 (n + 2)).map (Prod.mkHom θ φ) i.succ

namespace Strands

variable {a a' b b' : ℕ}

/-- The cell given by strands and a diagram of spaces. -/
def vertex (T : Strands a ⦋b⦌) : ((spanCells S n _⦋a⦌) _⦋b⦌) _⦋0⦌ :=
  ComposableArrows.mk₀ (T.diagram (k := cellShape n ⦋a⦌ ⦋b⦌) X hX hS)

variable {n hX hS}

theorem spanNerve_map_mk₀ {m m' : SegalGamma} {k k' : Fin (n + 1) → SimplexCategory}
    (T : Strands m (k 0)) (g : m ⟶ m') (h : k' ⟶ k) :
    ((spanNerve (n + 1) S).map (Prod.mkHom g h.op)).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (T.diagram X hX hS)) =
        ComposableArrows.mk₀ ((T.comap g (h 0)).diagram X hX hS) :=
  ComposableArrows.ext₀ rfl

theorem spanCells_map_app (θ : ⦋a'⦌ ⟶ ⦋a⦌) :
    ((spanCells S n).map θ.op).app (op ⦋b⦌) = (spanNerve (n + 1) S).map
      (Prod.mkHom (SegalGamma.ofSimplex.map θ.op) (𝟙 (op (cellShape n ⦋a⦌ ⦋b⦌)))) ≫
        (spanNerve (n + 1) S).map
      (Prod.mkHom (𝟙 (SegalGamma.ofSimplex.obj (op ⦋a'⦌))) (cellMap n θ (𝟙 ⦋b⦌)).op) := (rfl)

theorem spanCells_obj_map (φ : ⦋b'⦌ ⟶ ⦋b⦌) :
    (spanCells S n _⦋a⦌).map φ.op = (spanNerve (n + 1) S).map
      (Prod.mkHom (SegalGamma.ofSimplex.map (𝟙 (op ⦋a⦌))) (𝟙 (op (cellShape n ⦋a⦌ ⦋b⦌)))) ≫
        (spanNerve (n + 1) S).map
      (Prod.mkHom (𝟙 (SegalGamma.ofSimplex.obj (op ⦋a⦌))) (cellMap n (𝟙 ⦋a⦌) φ).op) := (rfl)

/-- Other labels for the cell given by strands. -/
theorem map_vertex (T : Strands a ⦋b⦌) (θ : ⦋a'⦌ ⟶ ⦋a⦌) :
    (((spanCells S n).map θ.op).app (op ⦋b⦌)).app (op ⦋0⦌) (T.vertex X hX hS n) =
      (T.comap (SegalGamma.ofSimplex.map θ.op) (𝟙 ⦋b⦌)).vertex X hX hS n := by
  rw [spanCells_map_app]
  refine (congrArg (((spanNerve (n + 1) S).map _).app _) (spanNerve_map_mk₀ X
    (k := cellShape n ⦋a⦌ ⦋b⦌) T (SegalGamma.ofSimplex.map θ.op) (𝟙 _))).trans ?_
  exact spanNerve_map_mk₀ X (k := cellShape n ⦋a⦌ ⦋b⦌) (k' := cellShape n ⦋a'⦌ ⦋b⦌)
    (T.comap (SegalGamma.ofSimplex.map θ.op) (𝟙 ⦋b⦌)) (𝟙 _) (cellMap n θ (𝟙 ⦋b⦌))

/-- Other heights for the cell given by strands. -/
theorem map_vertex' (T : Strands a ⦋b⦌) (φ : ⦋b'⦌ ⟶ ⦋b⦌) :
    ((spanCells S n _⦋a⦌).map φ.op).app (op ⦋0⦌) (T.vertex X hX hS n) =
      (T.comap (SegalGamma.ofSimplex.map (𝟙 (op ⦋a⦌))) φ).vertex X hX hS n := by
  rw [spanCells_obj_map]
  refine (congrArg (((spanNerve (n + 1) S).map _).app _) (spanNerve_map_mk₀ X
    (k := cellShape n ⦋a⦌ ⦋b⦌) T (SegalGamma.ofSimplex.map (𝟙 (op ⦋a⦌))) (𝟙 _))).trans ?_
  exact spanNerve_map_mk₀ X (k := cellShape n ⦋a⦌ ⦋b⦌) (k' := cellShape n ⦋a⦌ ⦋b'⦌)
    (T.comap (SegalGamma.ofSimplex.map (𝟙 (op ⦋a⦌))) (𝟙 ⦋b⦌)) (𝟙 _) (cellMap n (𝟙 ⦋a⦌) φ)

theorem vertex_congr {T₁ T₂ : Strands a ⦋b⦌} (h₁ : T₁.IsPart T₂) (h₂ : T₂.IsPart T₁) :
    T₁.vertex X hX hS n = T₂.vertex X hX hS n :=
  congrArg ComposableArrows.mk₀ (EquivalenceCategory.ext (congrArg (mapDiagram · X)
    (le_antisymm h₁.parts_le h₂.parts_le)))

/-- Contractible strands that lie in others give cells in the same component. -/
theorem π₀_mk_vertex_eq {T₁ T₂ : Strands 1 ⦋b⦌} (h : T₁.IsPart T₂) (h₁ : T₁.IsStar)
    (h₂ : T₂.IsStar) :
    SSet.π₀.mk (T₁.vertex X hX hS n) = SSet.π₀.mk (T₂.vertex X hX hS n) := by
  let f : T₂.diagram (k := cellShape n ⦋1⦌ ⦋b⦌) X hX hS ⟶
      T₁.diagram (k := cellShape n ⦋1⦌ ⦋b⦌) X hX hS :=
    ⟨mapDiagramHom (IsPart.parts_le h) X, isWeakEquivalence_mapDiagramHom_app _ hX
      (isWeakEquivalence_homOfLE _ h₁ h₂)⟩
  exact (SSet.π₀.sound (nerve.edgeMk f)).symm

end Strands

end

end HigherCat
