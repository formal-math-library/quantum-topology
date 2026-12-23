/-
Values of functors into the ∞-category of spaces.
-/
import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.LocalSystem
import Canon.Lemmas.Quasicategory.EvalAtRestriction
import Canon.Lemmas.SSet.ConeSpaceInitial
import Canon.Lemmas.SSet.FunctorComplexVertex

/-!
# Values of functors into the ∞-category of spaces

A vertex `F` of the simplicial set of maps from `K` to `S = SSet.kanComplexNerve`, the simplicial
nerve of the simplicial category of Kan complexes, is a functor `K ⟶ S`. This file reads its
values off: the Kan complex `F(k)` at a vertex `k` of `K` (`SSet.kanValueAt`), and the map of Kan
complexes `F(k) ⟶ F(k')` at an edge `k ⟶ k'` of `K`, up to the choice of the map
(`SSet.nonempty_hom_kanValueAt_of_edge`); for a functor on an opposite simplicial set `Cᵒᵖ` the
edge `c ⟶ c'` of `C` gives a map `F(c') ⟶ F(c)`
(`SSet.nonempty_hom_kanValueAt_op_of_edge`).

It also holds the facts about maps out of a terminal simplicial set and about initial
simplicial sets that the tests of `SSet.presheaves` use.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits MonoidalClosed

noncomputable section

namespace SSet

/-- The vertices of the simplicial set of maps from `K` to `X` are the maps `K ⟶ X`. -/
theorem homOfVertex_bijective (K X : SSet.{u}) :
    Function.Bijective (homOfVertex : ((ihom K).obj X) _⦋0⦌ → (K ⟶ X)) :=
  ⟨fun F G h => by
    rw [← diagramVertex_homOfVertex_eq F, ← diagramVertex_homOfVertex_eq G, h],
    fun p => ⟨diagramVertex p, homOfVertex_diagramVertex_eq p⟩⟩

/-- The reversal `Δ[n] ≅ Δ[n]ᵒᵖ` sends the vertex `i` to the vertex `i.rev`. -/
theorem stdSimplexOpIso_inv_vertex (n : ℕ) (i : Fin (n + 1)) :
    (stdSimplexOpIso.{u} n).inv.app _ (stdSimplex.obj₀Equiv.symm i) =
      opObjEquiv.symm (stdSimplex.obj₀Equiv.symm i.rev) := by
  have h := stdSimplexOpIso_hom_vertex.{u} n i.rev
  rw [Fin.rev_rev] at h
  rw [← h]
  simp

/-- The edge of `Δ¹` from the vertex `0` to the vertex `1`. -/
def stdSimplexOneEdge :
    Edge (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) :=
  Edge.mk (stdSimplex.edge 1 0 1 (Fin.zero_le _))
    (stdSimplex.ext _ _ fun i => by fin_cases i; rfl)
    (stdSimplex.ext _ _ fun i => by fin_cases i; rfl)

/-- The Kan complex `F(k)`: the value at a vertex `k` of `K` of a functor from `K` to the
∞-category `S` of spaces, the functor being given as a vertex `F` of the simplicial set of maps
from `K` to the simplicial nerve of the simplicial category of Kan complexes. -/
def kanValueAt {K : SSet.{u + 1}} (F : ((ihom K).obj kanComplexNerve.{u}) _⦋0⦌) (k : K _⦋0⦌) :
    SSet.{u} :=
  (((evalAt kanComplexNerve.{u} k).app _ F).obj ⟨⟨0⟩⟩).obj

/-- The value of a functor at a vertex, read off the map that the functor is. -/
theorem kanValueAt_eq {K : SSet.{u + 1}} (F : ((ihom K).obj kanComplexNerve.{u}) _⦋0⦌)
    (k : K _⦋0⦌) : kanValueAt F k = (((homOfVertex F).app _ k).obj ⟨⟨0⟩⟩).obj := by
  rw [kanValueAt, evalAt_app_eq_homOfVertex_app]

/-- The values of the functor of a diagram `p : K ⟶ S` are the Kan complexes of the vertices
`p(k)`. -/
theorem kanValueAt_diagramVertex {K : SSet.{u + 1}} (p : K ⟶ kanComplexNerve.{u}) (k : K _⦋0⦌) :
    kanValueAt (diagramVertex p) k = ((p.app _ k).obj ⟨⟨0⟩⟩).obj := by
  rw [kanValueAt_eq, homOfVertex_diagramVertex_eq]

/-- The values of the restriction of a functor `F : B ⟶ S` along a map `g : A ⟶ B` are the
values of `F` at the images of the vertices. -/
theorem kanValueAt_pre_app {A B : SSet.{u + 1}} (g : A ⟶ B)
    (F : ((ihom B).obj kanComplexNerve.{u}) _⦋0⦌) (a : A _⦋0⦌) :
    kanValueAt (((pre g).app kanComplexNerve.{u}).app _ F) a = kanValueAt F (g.app _ a) := by
  rw [kanValueAt, kanValueAt, ← pre_app_comp_evalAt]
  rfl

/-- The Kan complexes at the two ends of an arrow of `S` are joined by a map, from the source
to the target. -/
theorem nonempty_hom_of_arrow (p : Δ[1] ⟶ kanComplexNerve.{u}) :
    Nonempty (((p.app _ (stdSimplex.obj₀Equiv.symm 0)).obj ⟨⟨0⟩⟩).obj ⟶
      ((p.app _ (stdSimplex.obj₀Equiv.symm 1)).obj ⟨⟨0⟩⟩).obj) := by
  obtain ⟨E, rfl⟩ := yonedaEquiv.symm.surjective p
  exact ⟨kanComplexNerve.edgeMap E⟩

/-- A functor `F : K ⟶ S` takes an edge `k ⟶ k'` of `K` to a map of Kan complexes
`F(k) ⟶ F(k')`. -/
theorem nonempty_hom_kanValueAt_of_edge {K : SSet.{u + 1}}
    (F : ((ihom K).obj kanComplexNerve.{u}) _⦋0⦌) {k k' : K _⦋0⦌} (e : Edge k k') :
    Nonempty (kanValueAt F k ⟶ kanValueAt F k') := by
  have h := nonempty_hom_of_arrow (yonedaEquiv.symm e.edge ≫ homOfVertex F)
  have h0 : (homOfVertex F).app _ ((yonedaEquiv.symm e.edge).app _
      (stdSimplex.obj₀Equiv.symm 0)) = (homOfVertex F).app _ k :=
    congrArg _ ((yonedaEquiv_symm_app_vertex_zero e.edge).trans e.src_eq)
  have h1 : (homOfVertex F).app _ ((yonedaEquiv.symm e.edge).app _
      (stdSimplex.obj₀Equiv.symm 1)) = (homOfVertex F).app _ k' :=
    congrArg _ ((yonedaEquiv_symm_app_vertex_one e.edge).trans e.tgt_eq)
  rw [kanValueAt_eq, kanValueAt_eq, ← h0, ← h1]
  exact h

/-- Restriction: a functor `F : Cᵒᵖ ⟶ S` takes an edge `c ⟶ c'` of `C` to a map of Kan
complexes `F(c') ⟶ F(c)`. -/
theorem nonempty_hom_kanValueAt_op_of_edge {C : SSet.{u + 1}}
    (F : ((ihom C.op).obj kanComplexNerve.{u}) _⦋0⦌) {c c' : C _⦋0⦌} (e : Edge c c') :
    Nonempty (kanValueAt F (opObjEquiv.symm c') ⟶ kanValueAt F (opObjEquiv.symm c)) := by
  have h := nonempty_hom_of_arrow
    ((stdSimplexOpIso.{u + 1} 1).inv ≫ opFunctor.map (yonedaEquiv.symm e.edge) ≫ homOfVertex F)
  have h0 : (opFunctor.map (yonedaEquiv.symm e.edge)).app _
      ((stdSimplexOpIso.{u + 1} 1).inv.app _ (stdSimplex.obj₀Equiv.symm 0)) =
        opObjEquiv.symm c' := by
    rw [stdSimplexOpIso_inv_vertex, opFunctor_map, Equiv.apply_symm_apply]
    exact congrArg opObjEquiv.symm ((yonedaEquiv_symm_app_vertex_one e.edge).trans e.tgt_eq)
  have h1 : (opFunctor.map (yonedaEquiv.symm e.edge)).app _
      ((stdSimplexOpIso.{u + 1} 1).inv.app _ (stdSimplex.obj₀Equiv.symm 1)) =
        opObjEquiv.symm c := by
    rw [stdSimplexOpIso_inv_vertex, opFunctor_map, Equiv.apply_symm_apply]
    exact congrArg opObjEquiv.symm ((yonedaEquiv_symm_app_vertex_zero e.edge).trans e.src_eq)
  rw [kanValueAt_eq, kanValueAt_eq, ← h0, ← h1]
  exact h

/-- Evaluation at the vertex of a terminal simplicial set is an isomorphism: a functor out of
the point is its value. -/
theorem isIso_evalAt_of_isTerminal {K : SSet.{u}} (hK : IsTerminal K) (C : SSet.{u})
    (k : K _⦋0⦌) : IsIso (evalAt C k) := by
  have h1 : snd K ((ihom K).obj C) ≫ lift (const k) (𝟙 _) = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · exact hK.hom_ext _ _
    · rw [Category.assoc, lift_snd, Category.comp_id, Category.id_comp]
  refine ⟨curry (snd K C), ?_, ?_⟩
  · apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, whiskerLeft_snd, evalAt, ← Category.assoc, h1,
      Category.id_comp, uncurry_id_eq_ev]
  · rw [evalAt, ← Category.assoc, comp_lift, Category.comp_id]
    have h2 : lift (const k) (curry (snd K C)) =
        lift (const k) (𝟙 C) ≫ K ◁ curry (snd K C) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, lift_fst, whiskerLeft_fst]
      · simp only [Category.assoc, lift_snd, whiskerLeft_snd, lift_snd_assoc, Category.id_comp]
    rw [comp_const, h2, Category.assoc, ← uncurry_eq, uncurry_curry, lift_snd]

/-- The opposite of the point is terminal. -/
def isTerminalStdSimplexZeroOp : IsTerminal (Δ[0] : SSet.{u}).op :=
  stdSimplex.isTerminalObj₀.isTerminalObj opEquivalence.{u}.functor _

/-- The opposite of an initial simplicial set is initial. -/
def isInitialOp {E : SSet.{u}} (hE : IsInitial E) : IsInitial E.op :=
  hE.isInitialObj opEquivalence.{u}.functor _

/-- An initial simplicial set has no vertex. -/
theorem isEmpty_obj_zero_of_isInitial {E : SSet.{u}} (hE : IsInitial E) : IsEmpty (E _⦋0⦌) :=
  ⟨fun v => ((hE.to ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})).app _ v).2⟩

end SSet
