import Canon.Lemmas.Jacobi.Forest.Phi
import Canon.Lemmas.Jacobi.Forest.StackForest

/-!
# The star functional on stacks and on the chords to the extra strand

The star functional of `Canon.Lemmas.Jacobi.Forest.Phi` is computed on a stack of two diagrams:
the product of the polynomials of the legs on `*` is the product of the products of the two
factors, and a factor all of whose components have a leg on `*` does not change the class of
the components without a leg on `*`. Hence the diagram of the chords from the strands
`i₁, …, iₙ` of a word to `*` is sent to the word `A_{i₁} ⋯ A_{iₙ}`, tensor the class of the
empty diagram.

## Main results

* `Jacobi.TangleDiagram.starProduct_stack`: the product of the polynomials of a stack.
* `Jacobi.TangleDiagram.freeClass_stack_of_touches_left`: stacking a diagram all of whose
  components have a leg on `*` on top of a diagram.
* `Jacobi.Forest.Phi_of_topDiagram`: the star functional on the chords of a word.
-/

noncomputable section

open TensorProduct

namespace Jacobi

open TangleSpace TangleDiagram Diagram

namespace TangleDiagram

variable (k : Type*) [CommRing k] {m : ℕ} (X Y : TangleDiagram (Fin m ⊕ Unit))

/-- In a stack without cycles, the polynomial of a leg of the first factor is its polynomial in
that factor. -/
theorem starFactor_stack_inl (h : ¬ (X.stack Y).graph.HasCycle) (l : X.L) :
    (X.stack Y).starFactor k (Sum.inl l) = X.starFactor k l :=
  congrArg (fun u => FreeLieAlgebra.toFreeAlgebra k (Fin m) (Forest.starLie k m u))
    (word_stack_inl h k l)

/-- In a stack without cycles, the polynomial of a leg of the second factor is its polynomial in
that factor. -/
theorem starFactor_stack_inr (h : ¬ (X.stack Y).graph.HasCycle) (l : Y.L) :
    (X.stack Y).starFactor k (Sum.inr l) = Y.starFactor k l :=
  congrArg (fun u => FreeLieAlgebra.toFreeAlgebra k (Fin m) (Forest.starLie k m u))
    (word_stack_inr h k l)

/-- The product of the polynomials of the legs on `*` of a stack without cycles is the product
of the products of the two factors. -/
theorem starProduct_stack (h : ¬ (X.stack Y).graph.HasCycle) :
    (X.stack Y).starProduct k = X.starProduct k * Y.starProduct k := by
  have key : ∀ f : X.L ⊕ Y.L → FreeAlgebra k (Fin m),
      (((X.legs (Sum.inr ())).map Sum.inl ++ (Y.legs (Sum.inr ())).map Sum.inr).map f).prod =
        ((X.legs (Sum.inr ())).map fun l => f (Sum.inl l)).prod *
          ((Y.legs (Sum.inr ())).map fun l => f (Sum.inr l)).prod := fun f => by
    rw [List.map_append, List.prod_append, List.map_map, List.map_map]
    rfl
  exact (key ((X.stack Y).starFactor k)).trans (congrArg₂ (· * ·)
    (congrArg List.prod (List.map_congr_left fun l _ => starFactor_stack_inl k X Y h l))
    (congrArg List.prod (List.map_congr_left fun l _ => starFactor_stack_inr k X Y h l)))

/-- A leg of the first factor of a stack lies on `*` exactly if it does in that factor. -/
theorem onStar_stack_inl (l : X.L) : (X.stack Y).OnStar (Sum.inl l) ↔ X.OnStar l := by
  have key : ∀ (L₁ : List X.L) (L₂ : List Y.L),
      (Sum.inl l : X.L ⊕ Y.L) ∈ L₁.map Sum.inl ++ L₂.map Sum.inr ↔ l ∈ L₁ := fun L₁ L₂ => by
    simp
  exact key _ _

/-- A leg of the second factor of a stack lies on `*` exactly if it does in that factor. -/
theorem onStar_stack_inr (l : Y.L) : (X.stack Y).OnStar (Sum.inr l) ↔ Y.OnStar l := by
  have key : ∀ (L₁ : List X.L) (L₂ : List Y.L),
      (Sum.inr l : X.L ⊕ Y.L) ∈ L₁.map Sum.inl ++ L₂.map Sum.inr ↔ l ∈ L₂ := fun L₁ L₂ => by
    simp
  exact key _ _

variable {X} in
/-- Stacking a diagram all of whose components have a leg on `*` on top of a diagram does not
change the class of the components without a leg on `*`. -/
theorem freeClass_stack_of_touches_left (h : ∀ a, X.Touches X.OnStar a) :
    (X.stack Y).freeClass k = Y.freeClass k := by
  have hκ : ∀ t, Forest.starMixedKinds m t ≠ SiteKind.circle := by
    rintro (i | u) <;> exact fun e => nomatch e
  have h1 : Iso (Forest.starMixedKinds m) ((X.stack Y).away (X.stack Y).OnStar)
      (Y.away Y.OnStar) := by
    have key := iso_away_stack_of_touches_left hκ (X.stack Y).OnStar fun a => by
      rw [X.touches_congr (onStar_stack_inl X Y)]
      exact h a
    rwa [Y.away_congr (onStar_stack_inr X Y)] at key
  have h2 : of k (fun _ : Fin m => SiteKind.asterisk) Y.freePart =
      of k (fun _ : Fin m => SiteKind.asterisk) (X.stack Y).freePart :=
    of_iso (iso_dropStar (Forest.starMixedKinds m) h1 (away_onStar_legs _) (away_onStar_legs _))
  exact (congrArg (Submodule.mkQ (cyclePart k fun _ : Fin m => SiteKind.asterisk)) h2).symm

end TangleDiagram

namespace Forest

variable (k : Type*) [CommRing k] {m : ℕ}

/-- The chord from a strand to `*` has no cycle. -/
theorem strut_not_hasCycle (j : Fin m) : ¬ (strut j).graph.HasCycle :=
  not_hasCycle_of_isEmpty (V := Empty) _

/-- The polynomial of the leg on `*` of the chord from the strand `j` is the variable `A_j`. -/
theorem strut_starFactor (j : Fin m) :
    (strut j).starFactor k (1 : Fin 2) = FreeAlgebra.ι k j := by
  have h1 : (strut j).graph.pair (Sum.inr (1 : Fin 2)) = Sum.inr (0 : Fin 2) := rfl
  have h2 : (strut j).site (0 : Fin 2) = Sum.inl j :=
    SmallDiagram.strandChord_site_zero (Sum.inl j) (Sum.inr ())
  unfold starFactor
  rw [word_of_pair_eq_inr _ _ h1, h2, starLie_of_inl, FreeLieAlgebra.toFreeAlgebra_of]

/-- The product of the polynomials of the legs on `*` of the chord from the strand `j` is the
variable `A_j`. -/
theorem strut_starProduct (j : Fin m) : (strut j).starProduct k = FreeAlgebra.ι k j := by
  have key : ∀ f : Fin 2 → FreeAlgebra k (Fin m), (([(1 : Fin 2)]).map f).prod = f 1 :=
    fun f => by rw [List.map_singleton, List.prod_singleton]
  exact (congrArg (fun L : List (Fin 2) => (L.map ((strut j).starFactor k)).prod)
    (strut_legs_inr j ())).trans ((key _).trans (strut_starFactor k j))

/-- Both legs of the chord from a strand to `*` are joined to its leg on `*`. -/
theorem strut_touches (j : Fin m) (a : (strut j).V ⊕ (strut j).L) :
    (strut j).Touches (strut j).OnStar a := by
  have h1 : (strut j).OnStar (1 : Fin 2) := by
    change (1 : Fin 2) ∈ (strut j).legs (Sum.inr ())
    rw [strut_legs_inr]
    exact List.mem_singleton.mpr rfl
  rcases a with v | l
  · exact v.elim
  · have h : ∀ l : Fin 2, l = 0 ∨ l = 1 := by decide
    rcases h l with rfl | rfl
    · exact ⟨(1 : Fin 2), h1, Relation.ReflTransGen.single ⟨Sum.inr (0 : Fin 2), rfl, rfl⟩⟩
    · exact ⟨(1 : Fin 2), h1, Linked.refl _ _⟩

/-- The diagram of the chords of a word has no cycle. -/
theorem topDiagram_not_hasCycle (w : List (Fin m)) : ¬ (topDiagram w).graph.HasCycle := by
  induction w with
  | nil => exact not_hasCycle_of_isEmpty (V := Empty) _
  | cons i w ih => exact not_hasCycle_stack (strut_not_hasCycle i) ih

/-- The product of the polynomials of the legs on `*` of the diagram of the chords of a word is
the word. -/
theorem starProduct_topDiagram (w : List (Fin m)) :
    (topDiagram w).starProduct k = (w.map (FreeAlgebra.ι k)).prod := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change ((strut i).stack (topDiagram w)).starProduct k = _
    rw [starProduct_stack k _ _ (topDiagram_not_hasCycle (i :: w)), strut_starProduct, ih,
      List.map_cons, List.prod_cons]

/-- Every component of the diagram of the chords of a word has a leg on `*`: the class of the
components without a leg on `*` is the class of the empty diagram. -/
theorem freeClass_topDiagram (w : List (Fin m)) :
    (topDiagram w).freeClass k = Submodule.mkQ _
      (of k (fun _ : Fin m => SiteKind.asterisk) (TangleDiagram.empty (Fin m))) := by
  induction w with
  | nil =>
    have hV : IsEmpty (topDiagram ([] : List (Fin m))).freePart.V := ⟨fun v => Empty.elim v.1⟩
    have hL : IsEmpty (topDiagram ([] : List (Fin m))).freePart.L := ⟨fun l => Empty.elim l.1⟩
    exact congrArg (Submodule.mkQ _) (of_iso (iso_empty_of_isEmpty _))
  | cons i w ih =>
    change ((strut i).stack (topDiagram w)).freeClass k = _
    rw [freeClass_stack_of_touches_left k _ (strut_touches i), ih]

/-- **The star functional on the chords of a word.** The diagram of the chords from the strands
`i₁, …, iₙ` of a word to the extra strand `*` is sent to the word `A_{i₁} ⋯ A_{iₙ}`, tensor the
class of the empty diagram. -/
theorem Phi_of_topDiagram (w : List (Fin m)) :
    Phi k m (of k (starMixedKinds m) (topDiagram w)) =
      (w.map (FreeAlgebra.ι k)).prod ⊗ₜ[k] Submodule.mkQ _
        (of k (fun _ : Fin m => SiteKind.asterisk) (TangleDiagram.empty (Fin m))) := by
  rw [Phi_of_not_hasCycle k (topDiagram_not_hasCycle w), starProduct_topDiagram,
    freeClass_topDiagram]

end Forest

end Jacobi

end
