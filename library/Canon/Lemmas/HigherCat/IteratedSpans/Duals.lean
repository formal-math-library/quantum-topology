import Canon.Lemmas.AdditionalLemmas.AdjunctionSimplices
import Canon.Lemmas.FurtherTheory.FusionLoops.Pinned.Marked
import Canon.Lemmas.HigherCat.AdjunctionReflection
import Canon.Lemmas.HigherCat.DeloopingSpaceKMonoidal
import Canon.Lemmas.HigherCat.IteratedSpans.Labels
import Canon.Lemmas.HigherCat.IteratedSpans.Strands

/-!
# Duals of the objects of iterated spans

Every space `X` is its own dual among the iterated spans. The unit is the span from the point to
`X × X` whose space is the space of paths of `X`, the counit is the same span from `X × X` to the
point, and their composites are spaces of maps from a strand with one cup and one cap, which is
contractible, so that they are equivalent to `X`. The same holds for diagrams of spaces.

## Main results

* `HigherCat.IsSymmetricMonoidal.isPinned_cells`: the cells of the delooping of a symmetric monoidal
  Segal space are a pinned space.
* `HigherCat.Strands.isAdjunctionCell_middle`: the adjunction of the objects, from the strands.
* `HigherCat.admitsAdjoints_deloopingSpace_spans`: the objects of the iterated spans have duals.

See more: Haugseng, *Iterated spans and classical topological field theories*.
-/

universe u

open CategoryTheory Simplicial Opposite CartesianMonoidalCategory Supplements SSet AdditionalLemmas
open FurtherTheory.FusionLoops.HigherCat FurtherTheory.FusionLoops.HigherCat.Bridge

namespace HigherCat

/-- The delooping of a symmetric monoidal Segal space has a contractible space of objects, so that
its cells are a pinned space. -/
theorem IsSymmetricMonoidal.isPinned_cells {n : ℕ}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (hA : IsSymmetricMonoidal A)
    (kA : ∀ (m : SegalGamma) K, SSet.KanComplex ((A.obj m).obj K)) :
    IsPinned ((deloopingSpace A).cells 1) := by
  have hQ := hA.isNFoldSegal_deloopingSpace kA
  have hn : 1 < n + 2 := Nat.succ_lt_succ n.succ_pos
  let σ : ((deloopingSpace A).cells 1) _⦋0⦌ ⟶ Bridge.discreteSpace PUnit.{u + 1} :=
    { app b := { app _ := ↾fun _ => PUnit.unit } }
  refine IsMarked.isPinned (σ := σ) ⟨IsNUpleSegal.isSegalSpace_cells_row hQ.1 hn,
    IsNUpleSegal.isSegalSpace_cells_column hQ.1 one_pos hn, fun b => ?_⟩
  refine IsWeakEquivalence.of_comp_right ((isWeakEquivalence_toUnit_discrete_iff PUnit.{u + 1}).2
    ⟨inferInstance⟩) ?_
  exact (congrArg IsWeakEquivalence (toUnit_unique _ _)).mp
    (hA.isWeakEquivalence_toUnit_deloopingSpace_obj _ rfl)

namespace Strands

/-- The strand from the point `1` to the point `4` with one cup and one cap, and its mirror image:
the simplices between the heights `0`, `1` and `2`. -/
def snake (u : Fin 2) : Fin 3 → Fin 3 → Finset (Finset (Fin 5)) :=
  ![![{{1}, {4}}, {{1}, {2, 3}, {4}}, ![{{1, 2}, {2, 3}, {4}}, {{1}, {2, 3}, {3, 4}}] u],
    ![∅, {{1}, {2}, {3}, {4}}, ![{{1, 2}, {3}, {4}}, {{1}, {2}, {3, 4}}] u],
    ![∅, ∅, ![{{3}, {4}}, {{1}, {2}}] u]]

/-- The strands of a snake at its middle height. -/
def middle : Strands 4 ⦋0⦌ where
  pieces _ _ := {{1}, {2}, {3}, {4}}
  label := id

/-- The lower half of the snake `1` without the point `1`. -/
def cupLeft : Strands 2 ⦋1⦌ where
  pieces i j := snake 1 (![0, 1] i) (![0, 1] j)
  label := ![0, 0, 1, 1, 2]

/-- The upper half of the snake `1` without the point `1`. -/
def capRight : Strands 2 ⦋1⦌ where
  pieces i j := snake 1 (![1, 2] i) (![1, 2] j)
  label := ![0, 0, 1, 2, 2]

/-- The lower half of the snake `0` without the point `4`. -/
def cupRight : Strands 2 ⦋1⦌ where
  pieces i j := snake 0 (![0, 1] i) (![0, 1] j)
  label := ![0, 1, 2, 2, 0]

/-- The upper half of the snake `0` without the point `4`. -/
def capLeft : Strands 2 ⦋1⦌ where
  pieces i j := snake 0 (![1, 2] i) (![1, 2] j)
  label := ![0, 1, 1, 2, 0]

/-- The snake `1` without the point `1`, with one label. -/
def snakeLeft : Strands 1 ⦋2⦌ where
  pieces := snake 1
  label := ![0, 0, 1, 1, 1]

/-- The snake `0` without the point `4`, with one label. -/
def snakeRight : Strands 1 ⦋2⦌ where
  pieces := snake 0
  label := ![0, 1, 1, 1, 0]

/-- The simplices of a snake that contain one of its two inner points. -/
def hook (u : Fin 2) : Strands 1 ⦋0⦌ where
  pieces _ _ := ![{{2}, {1, 2}, {2, 3}}, {{3}, {2, 3}, {3, 4}}] u
  label := ![![0, 1, 1, 1, 0], ![0, 0, 1, 1, 1]] u
  mono _ _ _ _ _ _ _ C hC := ⟨C, hC, fun _ => id⟩
  cover _ _ _ _ _ := Finset.subset_union_left
  meet _ _ _ _ _ := by revert u; decide
  label_eq _ _ _ := by revert u; decide

/-- One strand. -/
def strand (p : Fin 5) : Strands 1 ⦋0⦌ where
  pieces _ _ := {{p}}
  label q := if q = p then 1 else 0
  mono _ _ _ _ _ _ _ C hC := ⟨C, hC, fun _ => id⟩
  cover _ _ _ _ _ := Finset.subset_union_left
  meet _ _ _ _ _ C hC C' hC' := by simp_all
  label_eq _ _ _ C hC p hp q hq := by simp_all

variable {n : ℕ} {R : Type} [SmallCategory R] {S : Set R}

section

variable (X : R ⥤ SSet.{0}) (hX : ∀ r, SSet.KanComplex (X.obj r))
  (hS : ∀ r ∈ S, IsWeakEquivalence (toUnit (X.obj r)))

/-- **The strands of a snake** give an adjunction, with the lower halves as units and the upper
halves as counits. -/
theorem isAdjunctionCell_middle {W : SimplicialObject (SimplicialObject SSet.{1})}
    (hW : IsPinned W) (Ψ : spanCells S n ⟶ W) :
    AdmitsAdjoints.IsAdjunctionCell W
      (((Ψ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) (middle.vertex X hX hS n)) := by
  refine isAdjunctionCell_of_simplices hW Ψ (α := cupLeft.vertex X hX hS n)
    (β := capRight.vertex X hX hS n) (γ := cupRight.vertex X hX hS n)
    (δ := capLeft.vertex X hX hS n) (τ := snakeLeft.vertex X hX hS n)
    (τ' := snakeRight.vertex X hX hS n)
    (p := ((spanCells S n _⦋2⦌) _⦋0⦌).σ 0 (triangleOf _ (middle.vertex X hX hS n) 0 2 3))
    (u := ((spanCells S n _⦋1⦌) _⦋1⦌).σ 0
      ((((spanCells S n).δ 1).app (op ⦋1⦌)).app (op ⦋0⦌) (cupRight.vertex X hX hS n)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact (map_vertex' X _ _).trans ((vertex_congr X (by decide) (by decide)).trans
      (map_vertex X _ _).symm)
  · exact (map_vertex' X _ _).trans ((vertex_congr X (by decide) (by decide)).trans
      (map_vertex X _ _).symm)
  · exact (map_vertex' X _ _).trans ((vertex_congr X (by decide) (by decide)).trans
      (map_vertex X _ _).symm)
  · exact (map_vertex X _ _).trans ((vertex_congr X (by decide) (by decide)).trans
      (map_vertex X _ _).symm)
  · exact ⟨(strand 4).vertex X hX hS n, congrArg SSet.π₀.mk ((map_vertex X _ _).trans
      ((vertex_congr X (by decide) (by decide)).trans (map_vertex' X _ _).symm))⟩
  · exact ⟨(strand 2).vertex X hX hS n, congrArg SSet.π₀.mk ((map_vertex X _ _).trans
      ((vertex_congr X (by decide) (by decide)).trans (map_vertex' X _ _).symm))⟩
  · exact ⟨(strand 1).vertex X hX hS n, congrArg SSet.π₀.mk ((map_vertex X _ _).trans
      ((vertex_congr X (by decide) (by decide)).trans (map_vertex' X _ _).symm))⟩
  · exact ⟨(strand 3).vertex X hX hS n, congrArg SSet.π₀.mk ((map_vertex X _ _).trans
      ((vertex_congr X (by decide) (by decide)).trans (map_vertex' X _ _).symm))⟩
  · exact (map_vertex' X _ _).trans ((vertex_congr X (by decide) (by decide)).trans
      (map_vertex X _ _).symm)
  · exact (map_vertex' X _ _).trans ((vertex_congr X (by decide) (by decide)).trans
      (map_vertex X _ _).symm)
  · exact ⟨(hook 1).vertex X hX hS n, (congrArg SSet.π₀.mk (map_vertex' X _ _)).trans
      ((π₀_mk_vertex_eq X (by decide) (by decide) (by decide)).trans
        (congrArg SSet.π₀.mk (map_vertex' X _ _).symm))⟩
  · exact (map_vertex' X _ _).trans ((vertex_congr X (by decide) (by decide)).trans
      (map_vertex X _ _).symm)
  · exact ⟨(hook 0).vertex X hX hS n, (congrArg SSet.π₀.mk (map_vertex' X _ _)).trans
      ((π₀_mk_vertex_eq X (by decide) (by decide) (by decide)).trans
        (congrArg SSet.π₀.mk (map_vertex' X _ _).symm))⟩
  · exact (SSet.δ_comp_σ_succ_apply (i := 0) _).trans ((map_vertex X _ _).trans
      ((vertex_congr X (by decide) (by decide)).trans (map_vertex' X _ _).symm))
  · exact SSet.δ_comp_σ_self_apply (i := 0) _
  · exact (SSet.δ_comp_σ_succ_apply (i := 0) _).trans ((map_vertex X _ _).trans
      ((vertex_congr X (by decide) (by decide)).trans (map_vertex' X _ _).symm))
  · exact SSet.δ_comp_σ_self_apply (i := 0) _
  · refine (NatTrans.naturality_apply (((spanCells S n _⦋1⦌).map
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)) (SimplexCategory.σ 0).op _).trans ?_
    refine Eq.trans ?_ (NatTrans.naturality_apply (((spanCells S n).δ 1).app (op ⦋0⦌))
      (SimplexCategory.σ 0).op _).symm
    refine congrArg (((spanCells S n _⦋1⦌) _⦋0⦌).σ 0) ?_
    exact (congrArg _ (map_vertex X _ _)).trans ((map_vertex' X _ _).trans
      ((vertex_congr X (by decide) (by decide)).trans ((congrArg _ (map_vertex X _ _)).trans
        (map_vertex X _ _)).symm))
  · exact congrArg SSet.π₀.mk ((congrArg _ (map_vertex X _ _)).trans ((map_vertex' X _ _).trans
      ((vertex_congr X (by decide) (by decide)).trans (map_vertex X _ _).symm)))
  · exact congrArg SSet.π₀.mk ((congrArg _ (map_vertex X _ _)).trans ((map_vertex' X _ _).trans
      ((vertex_congr X (by decide) (by decide)).trans (map_vertex X _ _).symm)))
  · exact congrArg SSet.π₀.mk ((congrArg _ (map_vertex X _ _)).trans ((map_vertex' X _ _).trans
      ((vertex_congr X (by decide) (by decide)).trans (map_vertex X _ _).symm)))

end

theorem subsingleton_cellShape (i : Fin (n + 1)) :
    Subsingleton (NonemptyInterval (Fin ((cellShape n ⦋1⦌ ⦋0⦌ i).len + 1))) := by
  have h : cellShape n ⦋1⦌ ⦋0⦌ i = ⦋0⦌ := i.cases rfl fun _ => rfl
  have : Subsingleton (Fin (⦋0⦌.len + 1)) := inferInstanceAs (Subsingleton (Fin 1))
  rw [h]
  exact ⟨fun a b => NonemptyInterval.ext (Subsingleton.elim _ _)⟩

/-- Every object is equivalent to the spaces of maps from a strand to a diagram of spaces. -/
theorem exists_hom_strand (F : EquivalenceCategory (IsSpanDiagram S 1 (cellShape n ⦋1⦌ ⦋0⦌))) :
    ∃ (X : R ⥤ SSet.{0}) (hX : ∀ r, SSet.KanComplex (X.obj r))
      (hS : ∀ r ∈ S, IsWeakEquivalence (toUnit (X.obj r))), ∀ p,
      Nonempty (F ⟶ (strand p).diagram X hX hS) := by
  let o : SpanShape 1 (cellShape n ⦋1⦌ ⦋0⦌) := ⟨fun _ => ⊤, {1}, zero_ne_one⟩
  have ho : ∀ {x : SpanShape 1 (cellShape n ⦋1⦌ ⦋0⦌)}, 1 ∈ x.labels → o = x := fun {x} hx =>
    SpanShape.ext (funext fun i => (subsingleton_cellShape i).elim _ _)
      (Set.ext fun a => ⟨fun h => Set.mem_of_eq_of_mem h hx, fun h =>
        Fin.eq_one_of_ne_zero a fun e => x.zero_notMem (Set.mem_of_eq_of_mem e.symm h)⟩)
  refine ⟨Prod.sectR (op o) R ⋙ F.diagram, fun r => (F.property.1 r).kanComplex _,
    fun r hr => F.property.2 r hr _, fun p => ?_⟩
  have h : ∀ {x d} {σ : (nerve (Codiscrete (Fin 5))).obj d},
      σ ∈ ((strand p).parts x).obj d → o ≤ x := by
    rintro x d σ ⟨C, hC, hσ⟩
    obtain rfl := Finset.mem_singleton.1 hC
    exact (ho (Set.mem_of_eq_of_mem (if_pos (Finset.mem_singleton.1 (hσ 0).1)).symm (hσ 0).2)).le
  refine ⟨⟨toMapDiagram h F.diagram, fun ⟨x, r⟩ => ?_⟩⟩
  by_cases hx : 1 ∈ x.unop.labels
  · obtain rfl : op o = x := congrArg op (ho hx)
    have : SSet.KanComplex (F.diagram.obj (op o, r)) := (F.property.1 r).kanComplex _
    refine isWeakEquivalence_toMapDiagram_app h le_rfl ((strand p).isWeakEquivalence_toUnit_part
      (c := p) (Set.mem_of_eq_of_mem (if_pos rfl) hx) ⟨{p}, Finset.mem_singleton_self _,
        Finset.mem_singleton_self _⟩ fun C hC _ _ _ => ?_) ?_
    · exact Finset.mem_singleton.1 hC ▸ Finset.mem_singleton_self _
    · exact (congrArg IsWeakEquivalence (F.diagram.map_id _)).mpr (isWeakEquivalence_of_isIso _)
  · have hx' : x.unop.labels = ∅ := Set.eq_empty_of_forall_notMem fun a ha => hx
      (Set.mem_of_eq_of_mem (Fin.eq_one_of_ne_zero a fun e => x.unop.zero_notMem
        (Set.mem_of_eq_of_mem e.symm ha)).symm ha)
    refine ((((strand p).diagram (k := cellShape n ⦋1⦌ ⦋0⦌) (Prod.sectR (op o) R ⋙ F.diagram)
      (fun r => (F.property.1 r).kanComplex _) fun r hr => F.property.2 r hr _).property.1
        r).isWeakEquivalence_toUnit hx').of_comp_right ?_
    exact (congrArg IsWeakEquivalence (toUnit_unique _ _)).mp
      ((F.property.1 r).isWeakEquivalence_toUnit hx')

end Strands

variable {n : ℕ} {R : Type} [SmallCategory R] {S : Set R}

variable (n S) in
/-- The Kan replacement of the objects of the iterated spans and their morphisms. -/
noncomputable def spanCellsUnit : spanCells S n ⟶ (deloopingSpace (spans (n + 1) S)).cells 1 :=
  Functor.curry.map (Functor.whiskerLeft _ (Functor.whiskerLeft (cellIndexFunctor 1 (n + 2)).op
    ((deloopingSpaceFunctor (n + 1)).map
      (Functor.curry.map (Functor.whiskerLeft (spanNerve (n + 1) S) kanReplacementUnit)))))

/-- **The objects of the iterated spans have duals**: every object is its own dual. -/
theorem admitsAdjoints_deloopingSpace_spans (hA : IsSymmetricMonoidal (spans (n + 1) S)) :
    AdmitsAdjoints 1 (deloopingSpace (spans (n + 1) S)) := by
  have kP (m : SegalGamma) K : SSet.KanComplex (((spans (n + 1) S).obj m).obj K) :=
    kanComplex_kanReplacement_obj _
  intro f
  obtain ⟨c, hc⟩ := (isWeakEquivalence_kanReplacementUnit_app ((spanCells S n _⦋1⦌) _⦋0⦌)
    ).bijective_mapπ₀.2 (SSet.π₀.mk f)
  obtain ⟨F, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨X, hX, hS, h⟩ := Strands.exists_hom_strand (n := n) (F.obj 0)
  have key (p : Fin 5) {i j : Fin 5} (e : edgeOf (spanCells S n) (Strands.middle.vertex X hX hS n)
      i j = (Strands.strand p).vertex X hX hS n) :
      SSet.π₀.mk (edgeOf ((deloopingSpace (spans (n + 1) S)).cells 1)
        ((((spanCellsUnit n S).app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
          (Strands.middle.vertex X hX hS n)) i j) = SSet.π₀.mk f := by
    obtain ⟨g⟩ := h p
    rw [edgeOf_map, e]
    refine (SSet.mapπ₀_mk (((spanCellsUnit n S).app (op ⦋1⦌)).app (op ⦋0⦌)) _).symm.trans
      ((congrArg (SSet.mapπ₀ _) ?_).trans hc)
    exact (SSet.π₀.sound (nerve.edgeMk g)).symm.trans
      (congrArg SSet.π₀.mk (ComposableArrows.ext₀ (G := F) rfl))
  have hf := HigherCat.Bridge.isAdjointPair_of_π₀_eq (fun _ => kP _ _)
    (key 2 (i := 1) (j := 2)
      ((Strands.map_vertex X _ _).trans (Strands.vertex_congr X (by decide) (by decide))))
    (key 3 (i := 2) (j := 3)
      ((Strands.map_vertex X _ _).trans (Strands.vertex_congr X (by decide) (by decide))))
    ⟨_, Strands.isAdjunctionCell_middle X hX hS (hA.isPinned_cells kP) (spanCellsUnit n S),
      ⟨HoArrow.id _, HoArrow.isIso_id _, rfl, rfl⟩, ⟨HoArrow.id _, HoArrow.isIso_id _, rfl, rfl⟩⟩
  exact ⟨⟨f, hf⟩, f, hf⟩

end HigherCat
