import Canon.AlgebraicTopology.KTheory.Global.Connective.RankFiltration
import Canon.Lemmas.GlobalKTheory.Examples

/-!
# The points of `ku[1]`

A point of `ku[1]` at `ℝⁿ` other than the basepoint is one line of the symmetric algebra of `ℂⁿ`
with one finite label, and both are determined by the point: as a based set the level is the
smash product of the projective space of the symmetric algebra, with an added basepoint, and the
sphere.  Products multiply lines and concatenate labels, orthogonal matrices move both.
-/

open scoped OnePoint InnerProductSpace Matrix

noncomputable section

namespace FoundationalLemmas.GlobalKTheory

open _root_.GlobalKTheory

variable {n p k : ℕ}

/-- The configuration of the one line through `f`, labelled `v`. -/
def linePoint (f : Fock n) (v : Fin n → ℝ) : Level n :=
  labelledLines (r := 1) (fun _ => f) (fun a b h => absurd (Subsingleton.elim a b) h) fun _ => v

open scoped Classical in
/-- The members of a one-line configuration. -/
theorem space_linePoint (f : Fock n) (v w : Fin n → ℝ) :
    (linePoint f v).space (w : OnePoint (Fin n → ℝ)) = if w = v then ℂ ∙ f else ⊥ := by
  rw [linePoint, space_labelledLines]
  by_cases hw : w = v
  · simp [hw]
  · simp [hw, Ne.symm hw]

/-- A one-line configuration has total dimension at most one. -/
theorem linePoint_mem_level_one (f : Fock n) (v : Fin n → ℝ) :
    linePoint f v ∈ kuRankFiltration.level 1 n := by
  show Module.finrank ℂ ↥(⨆ a, (labelledLines _ _ _).space a) ≤ 1
  rw [iSup_labelledLines]
  refine (finrank_range_le_card _).trans ?_
  simp

/-- A nonzero line with a finite label is not the basepoint. -/
theorem linePoint_ne_levelBase {f : Fock n} (hf : f ≠ 0) (v : Fin n → ℝ) :
    linePoint f v ≠ levelBase n := fun h => by
  have h' := congrArg (fun E : Level n => E.space (v : OnePoint (Fin n → ℝ))) h
  change (linePoint f v).space (v : OnePoint (Fin n → ℝ)) = ⊥ at h'
  rw [space_linePoint, if_pos rfl, Submodule.span_singleton_eq_bot] at h'
  exact hf h'

/-- The label and the line are determined by the point. -/
theorem linePoint_eq_iff {f g : Fock n} (hf : f ≠ 0) (v w : Fin n → ℝ) :
    linePoint f v = linePoint g w ↔ v = w ∧ (ℂ ∙ f) = ℂ ∙ g := by
  constructor
  · intro h
    have h' := congrArg (fun E : Level n => E.space (v : OnePoint (Fin n → ℝ))) h
    simp only [space_linePoint, if_true] at h'
    by_cases hvw : v = w
    · exact ⟨hvw, by rwa [if_pos hvw] at h'⟩
    · rw [if_neg hvw, Submodule.span_singleton_eq_bot] at h'
      exact absurd h' hf
  · rintro ⟨rfl, h⟩
    exact level_ext fun u => by rw [space_linePoint, space_linePoint, h]

/-- The points of `ku[1]` are the basepoint and the lines with a finite label. -/
theorem mem_level_one_iff (E : Level n) :
    E ∈ kuRankFiltration.level 1 n ↔
      E = levelBase n ∨ ∃ (f : Fock n) (v : Fin n → ℝ), f ≠ 0 ∧ E = linePoint f v := by
  constructor
  · intro hE
    have := E.finiteDimensional_iSup
    by_cases h0 : ∀ w : Fin n → ℝ, E.space (w : OnePoint (Fin n → ℝ)) = ⊥
    · exact Or.inl (level_ext fun w => h0 w)
    obtain ⟨v, hv⟩ := not_forall.1 h0
    obtain ⟨f, hfE, hf⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hv
    have hspan : (ℂ ∙ f) = ⨆ a, E.space a := by
      refine Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).2
        (Submodule.mem_iSup_of_mem _ hfE)) ?_
      rw [finrank_span_singleton hf]
      exact hE
    have hle : (ℂ ∙ f) ≤ E.space (v : OnePoint (Fin n → ℝ)) :=
      (Submodule.span_singleton_le_iff_mem _ _).2 hfE
    refine Or.inr ⟨f, v, hf, level_ext fun w => ?_⟩
    rw [space_linePoint]
    by_cases hw : w = v
    · subst hw
      rw [if_pos rfl]
      exact le_antisymm ((le_iSup E.space _).trans hspan.ge) hle
    · rw [if_neg hw]
      have hd := (E.pairwise_isOrtho
        (i := (w : OnePoint (Fin n → ℝ))) (j := (v : OnePoint (Fin n → ℝ)))
        (fun e => hw (OnePoint.coe_injective e))).disjoint
      exact disjoint_self.1 (hd.mono_right (((le_iSup E.space _).trans hspan.ge).trans hle))
  · rintro (rfl | ⟨f, v, -, rfl⟩)
    · exact kuRankFiltration.base_mem 1 n
    · exact linePoint_mem_level_one f v

/-- The product of two lines is the line of the product, with the concatenated label. -/
theorem μ_linePoint (h : n + p = k) (f : Fock n) (g : Fock p) (v : Fin n → ℝ) (w : Fin p → ℝ) :
    ku.obj.μ n p k h (linePoint f v) (linePoint g w) =
      linePoint (Fock.mulMap h f g) (Fin.append v w ∘ Fin.cast h.symm) := by
  subst h
  refine level_ext fun u => ?_
  show (levelMul rfl _ _).space _ = _
  rw [space_levelMul, space_linePoint, space_linePoint, space_linePoint]
  have hu : u = Fin.append v w ∘ Fin.cast rfl ↔
      u ∘ Fock.inlIdx (p := p) rfl = v ∧ u ∘ Fock.inrIdx (n := n) rfl = w := by
    constructor
    · rintro rfl
      exact ⟨funext fun i => Fin.append_left v w i, funext fun i => Fin.append_right v w i⟩
    · rintro ⟨h1, h2⟩
      refine funext fun i => ?_
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · exact (congrFun h1 j).trans (Fin.append_left v w j).symm
      · exact (congrFun h2 j).trans (Fin.append_right v w j).symm
  by_cases hcase : u ∘ Fock.inlIdx (p := p) rfl = v ∧ u ∘ Fock.inrIdx (n := n) rfl = w
  · rw [if_pos (hu.2 hcase), if_pos hcase.1, if_pos hcase.2, subspaceProduct, Submodule.map_span,
      Submodule.map_span, Submodule.span_mul_span, Set.image_singleton, Set.image_singleton,
      Set.singleton_mul_singleton]
    rfl
  · rw [if_neg fun e => hcase (hu.1 e)]
    rcases not_and_or.1 hcase with h1 | h2
    · rw [if_neg h1, subspaceProduct, Submodule.map_bot, Submodule.bot_mul]
    · rw [if_neg h2, subspaceProduct, Submodule.map_bot, Submodule.mul_bot]

/-- An orthogonal matrix moves the line and its label. -/
theorem act_linePoint (A : Matrix.orthogonalGroup (Fin n) ℝ) (f : Fock n) (v : Fin n → ℝ) :
    ku.obj.act n A (linePoint f v) = linePoint (Fock.act A.1 f) (A.1 *ᵥ v) := by
  refine level_ext fun u => ?_
  show (levelAct A _).space _ = _
  rw [space_levelAct, space_linePoint, space_linePoint]
  have h1 : A.1ᵀ * A.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 A.2
  have h2 : A.1 * A.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 A.2
  by_cases hu : u = A.1 *ᵥ v
  · rw [if_pos hu, if_pos (by rw [hu, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]),
      Submodule.map_span, Set.image_singleton]
    rfl
  · rw [if_neg hu, if_neg (fun e => hu (by rw [← e, Matrix.mulVec_mulVec, h2, Matrix.one_mulVec])),
      Submodule.map_bot]

end FoundationalLemmas.GlobalKTheory
