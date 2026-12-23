/-
Regular levels of submanifolds, in the proofs and officially.
-/
import Canon.Lemmas.Links2.Proofs.ManifoldSpace.Structure
import Canon.Published2.ManifoldSpace.Cuts

/-!
# Regular levels of submanifolds

A level of a linear height is regular on a submanifold for the proofs when at each point of this
height some tangent vector changes the height.  Officially the height is submersive there.  For the
members of a continuous family the two notions agree.

## Main results

* `Published2.Links.ManifoldSpace.mem_regularAt_iff`: regular levels of a linear height.
* `Published2.Links.ManifoldSpace.isRegularAt_iff`: regular levels of the first coordinate.
-/

open CobordismProgram CobordismProgram.Submanifolds HigherBord Set

namespace Published2.Links.ManifoldSpace

open Published2.ManifoldSpace (regularAt)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {D : FieldKind E} {d : ℕ} {U : Set E} {P : Type} [TopologicalSpace P] {v : P → Member D}

/-- The levels in `B` of a linear height `h` are officially regular on a member of a family when at
each point of such a height `h` does not vanish on the tangent space. -/
theorem mem_regularAt_iff (hv : Submanifolds.IsFamily D d U v) (s : P) (h : E →ₗ[ℝ] ℝ) (B : Set ℝ) :
    graph d (v s) ∈ regularAt d U planeOf h B ↔
      ∀ e ∈ carrier (v s), h e ∈ B → ∃ w ∈ tangentSpan (carrier (v s)) e, h w ≠ 0 := by
  have hsub : IsSubmanifold d (carrier (v s)) := (isFamily_iff.1 hv).1.isSubmanifold s
  have hT {e : E} (he : e ∈ carrier (v s)) : IsSubmersiveOnAt d (carrier (v s)) h ⊤ e ↔
      ∃ w ∈ tangentSpan (carrier (v s)) e, h w ≠ 0 := by
    rw [isSubmersiveOnAt_iff_map_tangentSpace he, and_iff_right (hsub e he),
      tangentSpan_eq_tangentSpace hsub he]
    constructor
    · intro h1
      obtain ⟨w, hw, h2⟩ := h1.ge (Submodule.mem_top (x := (1 : ℝ)))
      exact ⟨w, hw, h2.trans_ne one_ne_zero⟩
    · rintro ⟨w, hw, h0⟩
      exact eq_top_iff.2 fun a _ => ⟨(a / h w) • w, Submodule.smul_mem _ _ hw, by simp [h0]⟩
  refine (and_iff_right ((isStructuredFamily_graph hv).const ⊤ s)).trans ?_
  constructor
  · intro h1 e he hb
    obtain ⟨z, hz, rfl⟩ := (fst_image_graph hv s).superset he
    exact (hT he).1 (fst_image_graph hv s ▸ h1 z hz hb)
  · intro h1 z hz hb
    have he := (fst_image_graph hv s).subset ⟨z, hz, rfl⟩
    rw [fst_image_graph hv s]
    exact (hT he).2 (h1 _ he hb)

/-- **Regular levels.**  On a member of a family the first coordinate of `ℝ^(r+1)` is regular, for
the proofs, at the levels in `B` exactly when these are officially regular levels. -/
theorem isRegularAt_iff {r : ℕ} {D : FieldKind (EuclideanSpace ℝ (Fin (r + 1)))}
    {U : Set (EuclideanSpace ℝ (Fin (r + 1)))} {v : P → Member D}
    (hv : Submanifolds.IsFamily D d U v) (s : P) (B : Set ℝ) : Smoothing.IsRegularAt B (v s) ↔
      graph d (v s) ∈ regularAt d U planeOf (EuclideanSpace.proj 0).toLinearMap B :=
  (mem_regularAt_iff hv s (EuclideanSpace.proj 0).toLinearMap B).symm

end Published2.Links.ManifoldSpace
