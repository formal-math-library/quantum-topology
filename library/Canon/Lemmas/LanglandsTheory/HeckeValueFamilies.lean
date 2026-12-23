import Canon.LanglandsStatement.HeckeActionOperad.HeckeMap
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Cospan

/-!
# Small families over Hecke actions

A family with two unrelated edges over every operation into a module alone, and the span of the
Hecke map and the projection.

## Main results

* `LanglandsTheory.HeckeValueExamples.exists_edge_to`: both ends are reached.
* `LanglandsTheory.HeckeValueExamples.exists_edge_action`: every action has edges.
* `LanglandsTheory.HeckeValueExamples.nerveEquiv_δ_zero_of_spanArrows`: where the edges of the span end.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat LanglandsStatement

noncomputable section

namespace LanglandsTheory.HeckeValueExamples

/-! ### Two unrelated ends -/

/-- A source and two unrelated ends above it. -/
abbrev Ends : Type (u + 1) := ULift.{u + 1} {p : Fin 2 × Fin 2 // p ≠ (1, 1)}

/-- The source. -/
abbrev start : Ends.{u} := ⟨⟨(0, 0), by decide⟩⟩

/-- The first end. -/
abbrev fstEnd : Ends.{u} := ⟨⟨(1, 0), by decide⟩⟩

/-- The second end. -/
abbrev sndEnd : Ends.{u} := ⟨⟨(0, 1), by decide⟩⟩

/-- The objects with a colour or a scalar over the source, modules over the ends. -/
def endsVertices : Set ((nerve HeckeActionOperad.{u + 1} ⊗ nerve Ends.{u}) _⦋0⦌) :=
  {v | (∀ j, v.1 ≠ ComposableArrows.mk₀ (HeckeActionOperad.moduleObject j)) ↔ v.2.obj 0 = start}

/-- The family with two unrelated edges over every operation into a module alone. -/
abbrev twoEnds : (nerve HeckeActionOperad.{u + 1} ⊗ nerve Ends.{u}).Subcomplex :=
  InfinityCat.fullSubcomplex _ endsVertices

/-- It lies over the operad. -/
abbrev twoEnds.proj : (twoEnds.{u} : SSet.{u + 1}) ⟶ nerve HeckeActionOperad.{u + 1} :=
  twoEnds.ι ≫ fst _ _

/-- The end of a simplex. -/
abbrev twoEnds.endMap : (twoEnds.{u} : SSet.{u + 1}) ⟶ nerve Ends.{u} :=
  twoEnds.ι ≫ snd (nerve HeckeActionOperad.{u + 1}) (nerve Ends.{u})

/-- A pair of edges with ends among the vertices is an edge of the family. -/
theorem mem_twoEnds {z : (nerve HeckeActionOperad.{u + 1} ⊗ nerve Ends.{u}) _⦋1⦌}
    (h₀ : (nerve HeckeActionOperad.{u + 1} ⊗ nerve Ends.{u}).δ 1 z ∈ endsVertices)
    (h₁ : (nerve HeckeActionOperad.{u + 1} ⊗ nerve Ends.{u}).δ 0 z ∈ endsVertices) :
    z ∈ twoEnds.{u}.obj (op ⦋1⦌) := by
  intro v
  obtain rfl | rfl : v = SimplexCategory.δ 1 ∨ v = SimplexCategory.δ 0 := by
    obtain ⟨i, hi⟩ : ∃ i, v.toOrderHom 0 = i := ⟨_, rfl⟩
    fin_cases i
    · exact Or.inl (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => by
        fin_cases j; exact hi)))
    · exact Or.inr (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => by
        fin_cases j; exact hi)))
  · exact h₀
  · exact h₁

/-- An edge over an operation into a module alone, from a given object to a given end. -/
theorem exists_edge_to (x : (twoEnds.{u} : SSet.{u + 1}) _⦋0⦌)
    (f : (nerve HeckeActionOperad.{u + 1}) _⦋1⦌) (m : ℕ)
    (hx : ∀ j, twoEnds.proj.app _ x ≠ ComposableArrows.mk₀ (HeckeActionOperad.moduleObject j))
    (h₁ : (nerve HeckeActionOperad.{u + 1}).δ 1 f = twoEnds.proj.app _ x)
    (h₀ : (nerve HeckeActionOperad.{u + 1}).δ 0 f =
      ComposableArrows.mk₀ (HeckeActionOperad.moduleObject m))
    (c : Ends.{u}) (hc : c ≠ start) :
    ∃ e : (twoEnds.{u} : SSet.{u + 1}) _⦋1⦌, (twoEnds.{u} : SSet.{u + 1}).δ 1 e = x ∧
      twoEnds.proj.app _ e = f ∧
      (twoEnds.endMap.app _ ((twoEnds.{u} : SSet.{u + 1}).δ 0 e)).obj 0 = c := by
  have hs : x.1.2.obj 0 = start := ((vertex_mem_fullSubcomplex_iff _).1 x.2).1 hx
  have hle : x.1.2.obj 0 ≤ c := hs ▸ ⟨Fin.zero_le _, Fin.zero_le _⟩
  let z : (nerve HeckeActionOperad.{u + 1} ⊗ nerve Ends.{u}) _⦋1⦌ :=
    (f, ComposableArrows.mk₁ (homOfLE hle))
  have z₁ : (nerve HeckeActionOperad.{u + 1} ⊗ nerve Ends.{u}).δ 1 z = x.1 :=
    Prod.ext h₁ (ComposableArrows.ext₀ rfl)
  have z₀ : (nerve HeckeActionOperad.{u + 1} ⊗ nerve Ends.{u}).δ 0 z ∈ endsVertices :=
    iff_of_false (fun h => h m h₀) hc
  exact ⟨⟨z, mem_twoEnds (z₁ ▸ (vertex_mem_fullSubcomplex_iff _).1 x.2) z₀⟩, Subtype.ext z₁,
    rfl, rfl⟩

/-- **Every action has edges in this family.** -/
theorem exists_edge_action (x : (twoEnds.{u} : SSet.{u + 1}) _⦋0⦌)
    (f : (nerve HeckeActionOperad.{u + 1}) _⦋1⦌) (m : ℕ)
    (hx : ∀ j, twoEnds.proj.app _ x ≠ ComposableArrows.mk₀ (HeckeActionOperad.moduleObject j))
    (h₁ : (nerve HeckeActionOperad.{u + 1}).δ 1 f = twoEnds.proj.app _ x)
    (h₀ : (nerve HeckeActionOperad.{u + 1}).δ 0 f =
      ComposableArrows.mk₀ (HeckeActionOperad.moduleObject m)) :
    ∃ e : (twoEnds.{u} : SSet.{u + 1}) _⦋1⦌, (twoEnds.{u} : SSet.{u + 1}).δ 1 e = x ∧
      twoEnds.proj.app _ e = f := by
  obtain ⟨e, h, h', -⟩ := exists_edge_to x f m hx h₁ h₀ fstEnd (by decide)
  exact ⟨e, h, h'⟩

/-! ### A unit with two values -/

section Unit

attribute [local instance] uliftCategory

/-- A lift of the span to the larger universe. -/
abbrev Span : Type (u + 1) := ULift.{u + 1} WalkingSpan

/-- The span of the Hecke map and the projection. -/
def spanArrows : nerve Span.{u} ⟶ nerve HeckeActionOperad.{u + 1} :=
  nerveMap ((CategoryTheory.ULift.downFunctor : Span.{u} ⥤ WalkingSpan) ⋙
    span (HeckeActionOperad.heckeMap 0) (HeckeActionOperad.projectionMap 0))

/-- The colours carry no information. -/
abbrev spanColours : nerve Span.{u} ⟶ (Δ[0] : SSet.{u + 1}) :=
  SSet.stdSimplex.isTerminalObj₀.from _

/-- The Hecke map is not the projection. -/
theorem heckeMap_ne_projectionMap :
    HeckeActionOperad.heckeMap.{u + 1} 0 ≠ HeckeActionOperad.projectionMap 0 := fun h => by
  have := congrArg (fun f : HeckeActionOperad.heckeObject.{u + 1} 0 ⟶
    HeckeActionOperad.moduleObject 1 => (f.act (0 : Fin 1)).isSome) h
  exact Bool.noConfusion this

/-- An edge out of the source over the Hecke map ends on the left, one over the projection on
the right. -/
theorem nerveEquiv_δ_zero_of_spanArrows
    {M : HeckeActionOperad.heckeObject.{u + 1} 0 ⟶ HeckeActionOperad.moduleObject 1}
    (e : (nerve Span.{u}) _⦋1⦌) (he : spanArrows.app _ e = ComposableArrows.mk₁ M)
    (h₁ : (nerve Span.{u}).δ 1 e = nerveEquiv.symm (ULift.up WalkingSpan.zero)) :
    (M = HeckeActionOperad.heckeMap 0 →
        nerveEquiv ((nerve Span.{u}).δ 0 e) = ULift.up WalkingSpan.left) ∧
      (M = HeckeActionOperad.projectionMap 0 →
        nerveEquiv ((nerve Span.{u}).δ 0 e) = ULift.up WalkingSpan.right) := by
  obtain ⟨⟨a⟩, ⟨b⟩, φ, rfl⟩ := ComposableArrows.mk₁_surjective e
  have ha : a = WalkingSpan.zero := congrArg (fun c : ComposableArrows Span.{u} 0 =>
    (c.obj 0).down) h₁
  subst ha
  change WidePushoutShape.Hom none b at φ
  cases φ with
  | id => exact absurd (congrArg (fun c : ComposableArrows HeckeActionOperad.{u + 1} 1 =>
      (c.obj 1).size) he) Nat.zero_ne_one
  | init j =>
    cases j with
    | left => exact ⟨fun _ => rfl, fun hp => absurd (by
        have := Functor.congr_hom he (homOfLE (by decide : (0 : Fin 2) ≤ 1))
        exact (this.trans ((Category.id_comp _).trans (Category.comp_id _))).trans hp)
        heckeMap_ne_projectionMap⟩
    | right => exact ⟨fun hp => absurd (by
        have := Functor.congr_hom he (homOfLE (by decide : (0 : Fin 2) ≤ 1))
        exact (this.trans ((Category.id_comp _).trans (Category.comp_id _))).trans hp)
        heckeMap_ne_projectionMap.symm, fun _ => rfl⟩

end Unit

end LanglandsTheory.HeckeValueExamples

end
