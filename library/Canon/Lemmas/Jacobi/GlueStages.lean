import Canon.Lemmas.Jacobi.GlueReach
import Canon.Lemmas.Jacobi.JoinEmb
import Canon.Lemmas.Jacobi.Sum
import Canon.Lemmas.Jacobi.TangleIso

/-!
# Gluing two graphs into a third, one after the other

Gluing a graph `G₂` into a graph `G₃` and then a graph `G₁` into the result gives the same graph
as gluing the disjoint union of `G₁` and `G₂` into `G₃` at once, and a closed circle arises in
the gluing at once exactly when it arises at one of the two stages.
-/

namespace Jacobi

namespace Diagram

section stage

variable {V₁ V₂ V₃ L₁ L₂ L₃ : Type*} [Fintype L₂] [DecidableEq L₃]

/-- The matching of the legs of three graphs that glues the legs of the second graph to legs of
the third along `φ₂` and leaves the legs of the first graph alone. -/
def stageMatching (L₁ : Type*) (φ₂ : L₂ ↪ L₃) (x : (L₁ ⊕ L₂) ⊕ L₃) : (L₁ ⊕ L₂) ⊕ L₃ :=
  (Equiv.sumAssoc L₁ L₂ L₃).symm (Sum.map id (matching φ₂) (Equiv.sumAssoc L₁ L₂ L₃ x))

/-- The matching of the first stage is an involution. -/
theorem stageMatching_stageMatching (φ₂ : L₂ ↪ L₃) (x : (L₁ ⊕ L₂) ⊕ L₃) :
    stageMatching L₁ φ₂ (stageMatching L₁ φ₂ x) = x := by
  unfold stageMatching
  rw [Equiv.apply_symm_apply, Equiv.symm_apply_eq]
  rcases Equiv.sumAssoc L₁ L₂ L₃ x with a | b
  · rfl
  · exact congrArg Sum.inr (matching_matching φ₂ b)

/-- The matching of the first stage glues some of the pairs of legs glued at once and moves no
other leg. -/
theorem stageMatching_eq_or [Fintype L₁] (φ₂ : L₂ ↪ L₃)
    (φ₁ : L₁ ↪ {x : L₂ ⊕ L₃ // matching φ₂ x = x}) (x : (L₁ ⊕ L₂) ⊕ L₃) :
    stageMatching L₁ φ₂ x = x ∨ stageMatching L₁ φ₂ x = matching (joinEmb φ₂ φ₁) x := by
  rcases x with (l | l) | y
  · exact Or.inl rfl
  · exact Or.inr rfl
  · by_cases hy : ∃ l, φ₂ l = y
    · obtain ⟨l, rfl⟩ := hy
      refine Or.inr ?_
      rw [← joinEmb_inr φ₂ φ₁ l, matching_inr_apply]
      change (Equiv.sumAssoc L₁ L₂ L₃).symm (Sum.inr (matching φ₂ (Sum.inr (φ₂ l)))) = _
      rw [matching_inr_apply]
      rfl
    · refine Or.inl ?_
      change (Equiv.sumAssoc L₁ L₂ L₃).symm (Sum.inr (matching φ₂ (Sum.inr y))) = _
      rw [matching_inr_of_not_exists φ₂ hy]
      rfl

/-- The half-edges of the graph of the second stage, the disjoint union of the first graph and
of the second graph glued into the third, as half-edges of the disjoint union of the three
graphs: the vertices are reassociated, and a leg left free by the first stage is a leg of the
third graph. -/
def stageIncl (V₁ V₂ V₃ L₁ : Type*) (φ₂ : L₂ ↪ L₃)
    (a : HalfEdge (V₁ ⊕ (V₂ ⊕ V₃)) (L₁ ⊕ {x : L₂ ⊕ L₃ // matching φ₂ x = x})) :
    HalfEdge ((V₁ ⊕ V₂) ⊕ V₃) ((L₁ ⊕ L₂) ⊕ L₃) :=
  (sumAssocEquiv V₁ V₂ V₃ L₁ L₂ L₃).symm (Sum.map id (Sum.map id Subtype.val) a)

/-- Distinct half-edges of the graph of the second stage are distinct half-edges of the
disjoint union of the three graphs. -/
theorem stageIncl_injective (φ₂ : L₂ ↪ L₃) :
    Function.Injective (stageIncl V₁ V₂ V₃ L₁ φ₂) :=
  (sumAssocEquiv V₁ V₂ V₃ L₁ L₂ L₃).symm.injective.comp
    (Sum.map_injective.mpr ⟨Function.injective_id,
      Sum.map_injective.mpr ⟨Function.injective_id, Subtype.val_injective⟩⟩)

/-- A half-edge of the first graph, seen in the graph of the second stage and then in the
disjoint union of the three graphs. -/
theorem stageIncl_sumEquiv_inl (φ₂ : L₂ ↪ L₃) (x : HalfEdge V₁ L₁) :
    stageIncl V₁ V₂ V₃ L₁ φ₂ (sumEquiv V₁ (V₂ ⊕ V₃) L₁ _ (Sum.inl x)) =
      (sumAssocEquiv V₁ V₂ V₃ L₁ L₂ L₃).symm
        (sumEquiv V₁ (V₂ ⊕ V₃) L₁ (L₂ ⊕ L₃) (Sum.inl x)) := by
  rcases x with ⟨v, i⟩ | l <;> rfl

/-- A half-edge of the second graph glued into the third, seen in the graph of the second stage
and then in the disjoint union of the three graphs. -/
theorem stageIncl_sumEquiv_inr (φ₂ : L₂ ↪ L₃)
    (y : HalfEdge (V₂ ⊕ V₃) {x : L₂ ⊕ L₃ // matching φ₂ x = x}) :
    stageIncl V₁ V₂ V₃ L₁ φ₂ (sumEquiv V₁ (V₂ ⊕ V₃) L₁ _ (Sum.inr y)) =
      (sumAssocEquiv V₁ V₂ V₃ L₁ L₂ L₃).symm
        (sumEquiv V₁ (V₂ ⊕ V₃) L₁ (L₂ ⊕ L₃) (Sum.inr (glueIncl (matching φ₂) y))) := by
  rcases y with ⟨v, i⟩ | l <;> rfl

/-- A leg left free by the first stage is a leg of the third graph. -/
theorem stageIncl_inr_inr (φ₂ : L₂ ↪ L₃) (x : {x : L₂ ⊕ L₃ // matching φ₂ x = x}) :
    stageIncl V₁ V₂ V₃ L₁ φ₂ (Sum.inr (Sum.inr x)) = Sum.inr (Sum.inr (freeLeg φ₂ x)) := by
  change Sum.inr ((Equiv.sumAssoc L₁ L₂ L₃).symm (Sum.inr x.1)) = _
  rw [← inr_freeLeg φ₂ x]
  rfl

/-- The matching of the first stage moves no half-edge of the graph of the second stage. -/
theorem legMap_stageMatching_stageIncl (φ₂ : L₂ ↪ L₃)
    (a : HalfEdge (V₁ ⊕ (V₂ ⊕ V₃)) (L₁ ⊕ {x : L₂ ⊕ L₃ // matching φ₂ x = x})) :
    legMap (stageMatching L₁ φ₂) (stageIncl V₁ V₂ V₃ L₁ φ₂ a) = stageIncl V₁ V₂ V₃ L₁ φ₂ a := by
  rcases a with ⟨v, i⟩ | l | x
  · rfl
  · rfl
  · have hx := x.2
    rw [← inr_freeLeg φ₂ x] at hx
    rw [stageIncl_inr_inr, legMap_inr]
    change Sum.inr ((Equiv.sumAssoc L₁ L₂ L₃).symm
      (Sum.inr (matching φ₂ (Sum.inr (freeLeg φ₂ x))))) = _
    rw [hx]
    rfl

/-- Every half-edge of the disjoint union of the three graphs that the matching of the first
stage does not move is a half-edge of the graph of the second stage. -/
theorem exists_stageIncl_eq (φ₂ : L₂ ↪ L₃) (z : HalfEdge ((V₁ ⊕ V₂) ⊕ V₃) ((L₁ ⊕ L₂) ⊕ L₃))
    (hz : legMap (stageMatching L₁ φ₂) z = z) : ∃ a, stageIncl V₁ V₂ V₃ L₁ φ₂ a = z := by
  rcases z with ⟨v, i⟩ | (l | l) | y
  · exact ⟨Sum.inl (Equiv.sumAssoc V₁ V₂ V₃ v, i), by simp [stageIncl, sumAssocEquiv]⟩
  · exact ⟨Sum.inr (Sum.inl l), rfl⟩
  · exact absurd (Sum.inr_injective hz)
      (show (Sum.inr (φ₂ l) : (L₁ ⊕ L₂) ⊕ L₃) ≠ Sum.inl (Sum.inr l) from Sum.inr_ne_inl)
  · have hy : matching φ₂ (Sum.inr y) = Sum.inr y := by
      have h := congrArg (Equiv.sumAssoc L₁ L₂ L₃) (Sum.inr_injective hz)
      rw [stageMatching, Equiv.apply_symm_apply] at h
      exact Sum.inr_injective h
    exact ⟨Sum.inr (Sum.inr ⟨Sum.inr y, hy⟩), rfl⟩

/-- The matching of the second stage is the matching at once, on the half-edges of the graph of
the second stage. -/
theorem stageIncl_legMap [Fintype L₁] [DecidableEq L₂] (φ₂ : L₂ ↪ L₃)
    (φ₁ : L₁ ↪ {x : L₂ ⊕ L₃ // matching φ₂ x = x})
    (a : HalfEdge (V₁ ⊕ (V₂ ⊕ V₃)) (L₁ ⊕ {x : L₂ ⊕ L₃ // matching φ₂ x = x})) :
    stageIncl V₁ V₂ V₃ L₁ φ₂ (legMap (matching φ₁) a) =
      legMap (matching (joinEmb φ₂ φ₁)) (stageIncl V₁ V₂ V₃ L₁ φ₂ a) := by
  rcases a with ⟨v, i⟩ | l | x
  · rfl
  · change Sum.inr ((Equiv.sumAssoc L₁ L₂ L₃).symm (Sum.inr (φ₁ l).1)) =
      Sum.inr (Sum.inr (joinEmb φ₂ φ₁ (Sum.inl l)))
    rw [← inr_freeLeg φ₂ (φ₁ l), joinEmb_inl]
    rfl
  · have hx := stageIncl_inr_inr (V₁ := V₁) (V₂ := V₂) (V₃ := V₃) (L₁ := L₁) φ₂ x
    by_cases h : ∃ l, φ₁ l = x
    · obtain ⟨l, rfl⟩ := h
      rw [hx, legMap_inr, legMap_inr, matching_inr_apply, ← joinEmb_inl φ₂ φ₁ l,
        matching_inr_apply]
      rfl
    · rw [legMap_inr, matching_inr_of_not_exists φ₁ h, hx, legMap_inr,
        matching_inr_of_not_exists]
      rintro ⟨l | l, hl⟩
      · exact h ⟨l, freeLeg_injective φ₂ hl⟩
      · exact freeLeg_ne φ₂ x l hl

/-- The half-edges of the graph glued at once, seen in the disjoint union of the three graphs,
are the half-edges of the graph glued in two stages, seen there through the graph of the second
stage. -/
theorem glueIncl_halfEdgeEquiv_stageLegEquiv [Fintype L₁] [DecidableEq L₂] (φ₂ : L₂ ↪ L₃)
    (φ₁ : L₁ ↪ {x : L₂ ⊕ L₃ // matching φ₂ x = x})
    (y : HalfEdge (V₁ ⊕ (V₂ ⊕ V₃))
      {y : L₁ ⊕ {x : L₂ ⊕ L₃ // matching φ₂ x = x} // matching φ₁ y = y}) :
    glueIncl (matching (joinEmb φ₂ φ₁))
        (TangleDiagram.halfEdgeEquiv (Equiv.sumAssoc V₁ V₂ V₃).symm (stageLegEquiv φ₂ φ₁) y) =
      stageIncl V₁ V₂ V₃ L₁ φ₂ (glueIncl (matching φ₁) y) := by
  rcases y with ⟨v, i⟩ | y
  · rfl
  · obtain ⟨x, hx, -⟩ := (matching_eq_self_iff φ₁ y.1).mp y.2
    have h1 : freeLeg φ₁ y = x := by rw [freeLeg, hx]; rfl
    have h2 : glueIncl (matching φ₁) (Sum.inr y : HalfEdge (V₁ ⊕ (V₂ ⊕ V₃)) _) =
        Sum.inr (Sum.inr x) := congrArg Sum.inr hx
    rw [h2, stageIncl_inr_inr, ← h1]
    rfl

end stage

section embed

variable {V₁ V₂ V₃ L₁ L₂ L₃ : Type*}

/-- The pairing of the disjoint union of three graphs, read after reassociation. -/
theorem sum_sum_pair_symm (G₁ : Diagram V₁ L₁) (G₂ : Diagram V₂ L₂) (G₃ : Diagram V₃ L₃)
    (z : HalfEdge (V₁ ⊕ (V₂ ⊕ V₃)) (L₁ ⊕ (L₂ ⊕ L₃))) :
    ((G₁.sum G₂).sum G₃).pair ((sumAssocEquiv V₁ V₂ V₃ L₁ L₂ L₃).symm z) =
      (sumAssocEquiv V₁ V₂ V₃ L₁ L₂ L₃).symm ((G₁.sum (G₂.sum G₃)).pair z) := by
  rw [sum_assoc, map_pair]
  exact (Equiv.symm_apply_apply _ _).symm

/-- The matching of the first stage acts on the half-edges of the second and third graphs as
the matching along `φ₂`. -/
theorem legMap_stageMatching_inr [Fintype L₂] [DecidableEq L₃] (φ₂ : L₂ ↪ L₃)
    (x : HalfEdge (V₂ ⊕ V₃) (L₂ ⊕ L₃)) :
    legMap (stageMatching L₁ φ₂)
        ((sumAssocEquiv V₁ V₂ V₃ L₁ L₂ L₃).symm
          (sumEquiv V₁ (V₂ ⊕ V₃) L₁ (L₂ ⊕ L₃) (Sum.inr x))) =
      (sumAssocEquiv V₁ V₂ V₃ L₁ L₂ L₃).symm
        (sumEquiv V₁ (V₂ ⊕ V₃) L₁ (L₂ ⊕ L₃) (Sum.inr (legMap (matching φ₂) x))) := by
  rcases x with ⟨v, i⟩ | l | l <;> rfl

end embed

variable {V₁ V₂ V₃ L₁ L₂ L₃ : Type*} [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₃]
  [Fintype V₁] [Fintype V₂] [Fintype V₃] [DecidableEq L₁] [DecidableEq L₂] [DecidableEq L₃]
  [Fintype L₁] [Fintype L₂] [Fintype L₃]
  (G₁ : Diagram V₁ L₁) (G₂ : Diagram V₂ L₂) (G₃ : Diagram V₃ L₃)
  (φ₂ : L₂ ↪ L₃) (φ₁ : L₁ ↪ {x : L₂ ⊕ L₃ // matching φ₂ x = x})
  (h₂ : (G₂.sum G₃).GlueValid (matching φ₂))

/-- The pairing of the graph of the second stage is the far end, in the disjoint union of the
three graphs, of the chains of the first stage. -/
theorem stageIncl_pair
    (a : HalfEdge (V₁ ⊕ (V₂ ⊕ V₃)) (L₁ ⊕ {x : L₂ ⊕ L₃ // matching φ₂ x = x})) :
    stageIncl V₁ V₂ V₃ L₁ φ₂ ((G₁.sum ((G₂.sum G₃).glue (matching φ₂) h₂)).pair a) =
      ((G₁.sum G₂).sum G₃).glueEnd (stageMatching L₁ φ₂) (stageIncl V₁ V₂ V₃ L₁ φ₂ a) := by
  obtain ⟨a, rfl⟩ := (sumEquiv V₁ (V₂ ⊕ V₃) L₁ _).surjective a
  rcases a with x | y
  · rw [sum_pair_inl, glueEnd, stageIncl_sumEquiv_inl, stageIncl_sumEquiv_inl, sum_sum_pair_symm,
      sum_pair_inl, chase_of_fixed]
    rw [← stageIncl_sumEquiv_inl φ₂]
    exact legMap_stageMatching_stageIncl φ₂ _
  · rw [sum_pair_inr, stageIncl_sumEquiv_inr, stageIncl_sumEquiv_inr, glueIncl_glue_pair]
    refine (glueEnd_embed (G₂.sum G₃) ((G₁.sum G₂).sum G₃)
      (fun x => (sumAssocEquiv V₁ V₂ V₃ L₁ L₂ L₃).symm
        (sumEquiv V₁ (V₂ ⊕ V₃) L₁ (L₂ ⊕ L₃) (Sum.inr x)))
      ((sumAssocEquiv V₁ V₂ V₃ L₁ L₂ L₃).symm.injective.comp
        ((sumEquiv V₁ (V₂ ⊕ V₃) L₁ (L₂ ⊕ L₃)).injective.comp Sum.inr_injective))
      (fun x => ?_) (legMap_stageMatching_inr φ₂) h₂
      (glueValid_of_involutive _ (stageMatching_stageMatching φ₂))
      (legMap_glueIncl (matching φ₂) y)).symm
    rw [sum_sum_pair_symm, sum_pair_inr]

/-- Gluing `G₂` into `G₃` along `φ₂` and then `G₁` into the result along `φ₁` gives the same
graph as gluing the disjoint union of `G₁` and `G₂` into `G₃` at once, up to the evident
renaming of the vertices and of the legs. -/
theorem glue_sum_sum (h : ((G₁.sum G₂).sum G₃).GlueValid (matching (joinEmb φ₂ φ₁)))
    (h₁ : (G₁.sum ((G₂.sum G₃).glue (matching φ₂) h₂)).GlueValid (matching φ₁)) :
    ((G₁.sum G₂).sum G₃).glue (matching (joinEmb φ₂ φ₁)) h
      = ((G₁.sum ((G₂.sum G₃).glue (matching φ₂) h₂)).glue (matching φ₁) h₁).map
          (TangleDiagram.halfEdgeEquiv (Equiv.sumAssoc V₁ V₂ V₃).symm (stageLegEquiv φ₂ φ₁)) := by
  ext x
  obtain ⟨y, rfl⟩ :=
    (TangleDiagram.halfEdgeEquiv (Equiv.sumAssoc V₁ V₂ V₃).symm (stageLegEquiv φ₂ φ₁)).surjective x
  apply glueIncl_injective (matching (joinEmb φ₂ φ₁))
  rw [map_pair_apply, glueIncl_glue_pair, glueIncl_halfEdgeEquiv_stageLegEquiv,
    glueIncl_halfEdgeEquiv_stageLegEquiv, glueIncl_glue_pair]
  exact glueEnd_two_stage ((G₁.sum G₂).sum G₃) (G₁.sum ((G₂.sum G₃).glue (matching φ₂) h₂))
    (matching_matching (joinEmb φ₂ φ₁)) (matching_matching φ₁) (stageMatching_eq_or φ₂ φ₁)
    (stageIncl V₁ V₂ V₃ L₁ φ₂) (stageIncl_injective φ₂) (stageIncl_pair G₁ G₂ G₃ φ₂ h₂)
    (stageIncl_legMap φ₂ φ₁) (legMap_glueIncl (matching φ₁) y)

/-- Gluing at once closes no circle exactly when neither of the two stages does. -/
theorem glueProper_sum_sum_iff :
    ((G₁.sum G₂).sum G₃).GlueProper (matching (joinEmb φ₂ φ₁)) ↔
      (G₂.sum G₃).GlueProper (matching φ₂) ∧
        (G₁.sum ((G₂.sum G₃).glue (matching φ₂) h₂)).GlueProper (matching φ₁) := by
  have hstage : ((G₁.sum G₂).sum G₃).GlueProper (stageMatching L₁ φ₂) ↔
      (G₂.sum G₃).GlueProper (matching φ₂) := by
    refine glueProper_embed_iff (G₂.sum G₃) ((G₁.sum G₂).sum G₃)
      (fun x => (sumAssocEquiv V₁ V₂ V₃ L₁ L₂ L₃).symm
        (sumEquiv V₁ (V₂ ⊕ V₃) L₁ (L₂ ⊕ L₃) (Sum.inr x)))
      ((sumAssocEquiv V₁ V₂ V₃ L₁ L₂ L₃).symm.injective.comp
        ((sumEquiv V₁ (V₂ ⊕ V₃) L₁ (L₂ ⊕ L₃)).injective.comp Sum.inr_injective))
      (fun x => ?_) (legMap_stageMatching_inr φ₂) (matching_injective φ₂)
      (Function.LeftInverse.injective (stageMatching_stageMatching φ₂)) (fun l => ?_)
    · rw [sum_sum_pair_symm, sum_pair_inr]
    · rcases l with (l | l) | l
      · exact Or.inr rfl
      · exact Or.inl ⟨Sum.inr (Sum.inl l), rfl⟩
      · exact Or.inl ⟨Sum.inr (Sum.inr l), rfl⟩
  rw [← hstage]
  exact glueProper_two_stage ((G₁.sum G₂).sum G₃) (G₁.sum ((G₂.sum G₃).glue (matching φ₂) h₂))
    (matching_matching (joinEmb φ₂ φ₁)) (stageMatching_stageMatching φ₂) (matching_matching φ₁)
    (stageMatching_eq_or φ₂ φ₁) (stageIncl V₁ V₂ V₃ L₁ φ₂) (stageIncl_injective φ₂)
    (legMap_stageMatching_stageIncl φ₂) (exists_stageIncl_eq φ₂) (stageIncl_pair G₁ G₂ G₃ φ₂ h₂)
    (stageIncl_legMap φ₂ φ₁)

end Diagram

end Jacobi
