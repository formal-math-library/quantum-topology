/-
The empty Jacobi diagram, its topological realisations and their surgery brackets.
-/
import Canon.FiniteTypeFoundations.JacobiCategory.Strutless
import Canon.Lemmas.FurtherTheory.SurgeryBracket.FirstStep
import Canon.Lemmas.FiniteTypeFoundations.JacobiCategory.Eval
import Canon.Lemmas.FiniteTypeFoundations.JacobiCategory.StrutlessSpan
import Canon.Lemmas.FiniteTypeFoundations.Realisation.Exists
import Canon.FurtherTheorems.LMOFunctor.ClasperBracket

/-!
# Degree zero

A diagram without trivalent vertices and struts is empty. Its topological realisations are empty,
and their surgery bracket is the cobordism. So the surgery map of degree zero sends the empty
diagram to the class of any member.

## Main results

* `FurtherTheorems.LMOFunctor.isClasperBracket_iff_of_isTopologicalRealisation`
* `FurtherTheorems.LMOFunctor.exists_linearEquiv_yGraded_zero`
-/

noncomputable section

namespace FurtherTheorems.LMOFunctor

open Set Clasper Jacobi FiniteTypeFoundations FiniteTypeFoundations.JacobiSeries
open FiniteTypeFoundations.DiagramSpace FurtherTheory.SurgeryBracket

variable {g f : ℕ} {M₀ : LagrangianClass g f}

/-- Surgery along no solid torus gives back the cobordism. -/
theorem mk_eq_of_isSurgeryAlong_of_isEmpty {M R : Cobordism g f} {P : M.InteriorPiece} {ι : Type}
    [IsEmpty ι] {κ : ι → ℝ × ℂ → P.space.carrier} (h : M.IsSurgeryAlong P κ R) :
    (Quot.mk _ R : CobordismClass g f) = Quot.mk _ M :=
  Quot.sound (h.equivalent_of_isFramedTubes ⟨inferInstance, isEmptyElim, isEmptyElim, isEmptyElim⟩
    (isSurgeryRelBoundary_self_of_isEmpty _ _))

/-- The bracket of a topological realisation of a diagram without vertices and legs is the
cobordism. -/
theorem isClasperBracket_iff_of_isTopologicalRealisation {M : Cobordism g f} {P : M.InteriorPiece}
    {G : GraphClasper P.space.orientation (∅ : Set P.space.carrier)} {x : yGraphClass M₀ →₀ ℚ}
    {D : Diagram (Fin 0) (Fin 0)} {col : Fin 0 → Fin g ⊕ Fin f}
    (h : IsTopologicalRealisation D col P G) (c : yGraphClass M₀) (hM : Quot.mk _ M = c.1.1) :
    IsClasperBracket M₀ P G x ↔ x = Finsupp.single c 1 := by
  obtain ⟨node, ends, χ, -, h0, hat, leaf, -⟩ := h
  have hn : IsEmpty (Fin G.numNodes) := node.symm.isEmpty
  have hl : IsEmpty (Fin G.numLeaves) := leaf.symm.isEmpty
  have hd : IsEmpty (Fin G.numDiskLeaves) := h0 ▸ Fin.isEmpty
  have he : IsEmpty (Fin G.numEdges × Bool) := ends.symm.isEmpty
  have he' : IsEmpty (Fin G.numEdges) := ⟨fun e => he.elim (e, true)⟩
  have hG : G.carrier = ∅ := by simp [GraphClasper.carrier]
  constructor
  · rintro ⟨-, C, U, κ, W, hC, -, hW, rfl⟩
    obtain rfl : C = ∅ := Finset.eq_empty_of_forall_notMem fun K hK => by
      obtain ⟨y, hy, -⟩ := (hC K).1 hK
      exact (hG ▸ hy : y ∈ (∅ : Set _))
    obtain ⟨R, hR, h⟩ := hW ∅ subset_rfl
    have e : W ∅ = c := Subtype.ext (Subtype.ext
      (hR.symm.trans ((mk_eq_of_isSurgeryAlong_of_isEmpty h).trans hM)))
    simp [e]
  · rintro rfl
    refine ⟨⟨h0, fun y hy => ?_⟩, ∅, ∅, fun e => he.elim e, fun _ => c, fun K => ?_,
      ⟨ends, _, χ, hat, ?_, fun x => he.elim (ends x)⟩, fun p _ => ⟨M, hM, ?_⟩, by simp⟩
    · rw [hG] at hy
      exact hy.elim
    · simp [hG]
    · exact (iUnion_of_empty _).symm
    · exact isSurgeryRelBoundary_self_of_isEmpty _ _

/-- A diagram without vertices and struts is empty. -/
theorem exists_eq_nil {l : ℕ} {D : Diagram (Fin 0) (Fin l)} {col : Fin l → Fin g ⊕ Fin f}
    (h : IsSubstantial Set.univ D col) : ∃ e : l = 0, e ▸ D = Diagram.nil (Fin 0) (Fin 0) := by
  have hl : l = 0 := Nat.eq_zero_of_not_pos fun hl => by
    rcases e : D.pair (Sum.inr ⟨0, hl⟩) with v | l'
    · exact v.1.elim0
    · exact h _ _ e ⟨trivial, trivial⟩
  subst hl
  exact ⟨rfl, Diagram.ext fun x => by
    rcases x with v | l
    exacts [v.1.elim0, l.elim0]⟩

/-- The empty diagram is the unit. -/
theorem ofDiagram_nil (col : Fin 0 → Fin g ⊕ Fin f) :
    ofDiagram ℚ (Diagram.nil (Fin 0) (Fin 0)) col = 1 := by
  refine GradedCompletion.ext fun e => (GradedCompletion.component_ofHomogeneous _ _ _).trans ?_
  rw [GradedCompletion.component_one, DiagramSpace.one_def, Subsingleton.elim col Fin.elim0]
  simp

/-- The diagrams of degree zero are the multiples of the empty one. -/
theorem strutlessPart_zero_eq_span :
    strutlessPart ℚ (Fin g ⊕ Fin f) 0 = ℚ ∙ (1 : JacobiSeries ℚ (Fin g ⊕ Fin f)) := by
  rw [strutlessPart_eq_span]
  congr 1
  ext x
  constructor
  · rintro ⟨l, D, col, hD, rfl⟩
    obtain ⟨rfl, rfl⟩ := exists_eq_nil hD
    exact ofDiagram_nil col
  · rintro rfl
    exact ⟨0, Diagram.nil _ _, Fin.elim0, fun l => l.elim0, (ofDiagram_nil _).symm⟩

/-- There is a linear isomorphism which sends the empty diagram to the class of every member. -/
theorem exists_linearEquiv_yGraded_zero (M₀ : LagrangianClass g f) :
    ∃ 𝔖 : strutlessPart ℚ (Fin g ⊕ Fin f) 0 ≃ₗ[ℚ] YGraded M₀ 0, ∀ a, a.1 = 1 →
      ∀ c, 𝔖 a = Submodule.Quotient.mk ⟨Finsupp.single c 1, Submodule.mem_top⟩ := by
  let L : yFiltration M₀ 0 →ₗ[ℚ] ℚ :=
    (Finsupp.linearCombination ℚ fun _ => (1 : ℚ)).domRestrict (yFiltration M₀ 0)
  have hL : LinearMap.ker L = (yFiltration M₀ 1).submoduleOf (yFiltration M₀ 0) :=
    Submodule.ext fun x => mem_yFiltration_one_iff.symm
  let e : YGraded M₀ 0 ≃ₗ[ℚ] ℚ := (Submodule.quotEquivOfEq _ _ hL.symm).trans
    (L.quotKerEquivOfSurjective fun r =>
      ⟨⟨Finsupp.single ⟨M₀, .refl _⟩ r, Submodule.mem_top⟩, by simp [L]⟩)
  have h1 : (1 : JacobiSeries ℚ (Fin g ⊕ Fin f)) ≠ 0 := fun h => by
    have := congrArg (fun z => crossEval ℚ 0 (GradedCompletion.component _ 0 z)) h
    simp [crossEval_one] at this
  refine ⟨((LinearEquiv.ofEq _ _ strutlessPart_zero_eq_span).trans
    (LinearEquiv.toSpanNonzeroSingleton ℚ _ _ h1).symm).trans e.symm, fun a ha c => ?_⟩
  rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_eq]
  have he : e (Submodule.Quotient.mk ⟨Finsupp.single c 1, Submodule.mem_top⟩) = 1 := by
    show Finsupp.linearCombination ℚ (fun _ => (1 : ℚ)) (Finsupp.single c 1) = 1
    simp
  rw [he, LinearEquiv.toSpanNonzeroSingleton_one]
  exact Subtype.ext ha

end FurtherTheorems.LMOFunctor

end
