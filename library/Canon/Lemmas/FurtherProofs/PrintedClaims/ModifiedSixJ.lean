/-
The tetrahedral symmetry of modified 6j-symbols, as printed.
-/
import Canon.Lemmas.FurtherProofs.PrintedClaims.TetrahedralDrawing

/-!
# Tetrahedral symmetry of modified 6j-symbols

Geer, Patureau-Mirand and Turaev ask of a trivalent-ambidextrous pair that all cuts of a connected
trivalent graph at the distinguished colours give one number.  The graph of a labelled tetrahedron
is such a graph, so its number, the modified 6j-symbol, has the symmetries of the oriented
tetrahedron.

## Main results

* `FurtherProofs.modifiedSixJ_symmetric`: the printed claim.
-/

open CategoryTheory MonoidalCategory PivotalCategoryB FurtherTheory TetrahedralLabelling

universe w v u

namespace FurtherProofs

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]

/-- If the cuts of each connected trivalent graph with colours in `A` at the colours in `I₀` give
one number, then so do those of the graph of a labelled tetrahedron with colours in `A`, at least
one of them in `I₀`. -/
theorem cutValue_eq_of_sameGraph {L : TetrahedralLabelling C}
    {x : ∀ τ, L.multiplicitySpace τ} {A I₀ : ObjectProperty C} {d : C → k}
    (hd : ∀ P P' : MarkedDrawing C, P.SameGraph P' → IsTrivalent (P.lower ≫ P.upper) →
      (∀ Q : MarkedDrawing C, Q.lower ≫ Q.upper = P.lower ≫ P.upper →
        Relation.EqvGen IsNextPoint P Q) →
      P.IsColouredBy A → I₀ P.edge.1 → I₀ P'.edge.1 → P.cutValue k d = P'.cutValue k d)
    (hL : ∀ (a b : Fin 4) (hab : a ≠ b), A (L.edgeEnd a b hab).1)
    (hL₀ : ∃ (a b : Fin 4) (hab : a ≠ b), I₀ (L.edgeEnd a b hab).1) (hx : L.IsSymmetrized x)
    (P P' : MarkedDrawing C) (hP : (L.tetrahedralGraph x).SameGraph P)
    (hP' : (L.tetrahedralGraph x).SameGraph P') (hP₀ : I₀ P.edge.1) (hP₀' : I₀ P'.edge.1) :
    P.cutValue k d = P'.cutValue k d := by
  have hσ := hx.sameGraph_relabel (L.cutRotation I₀)
  obtain ⟨h₁, h₂, h₃⟩ := isTrivalent_and_joined_tetraDrawingOf _ _ _ _ _ _ _ _ _ _
    (tetrahedralGraph_eq (L.relabel (L.cutRotation I₀)) fun τ => x (L.cutRotation I₀ * τ))
  have key : ∀ P : MarkedDrawing C, (L.tetrahedralGraph x).SameGraph P → I₀ P.edge.1 →
      ((L.relabel (L.cutRotation I₀)).tetrahedralGraph fun τ =>
        x (L.cutRotation I₀ * τ)).cutValue k d = P.cutValue k d := fun P hP hP₀ =>
    hd _ P (hσ.symm.trans hP) h₁ h₂ (h₃ A (hL _ _ _) (hL _ _ _) (hL _ _ _) (hL _ _ _) (hL _ _ _)
      (hL _ _ _)) (edgeEnd_cutRotation hL₀) hP₀
  exact (key P hP hP₀).symm.trans (key P' hP' hP₀')

/-- **Tetrahedral symmetry of modified 6j-symbols** (Geer, Patureau-Mirand and Turaev). Let `A` be
a class of simple objects closed under duals, and let `(I₀, d)` be a trivalent-ambidextrous pair in
it: the number `d(V)⟨T⟩` of a connected trivalent graph `T` on the sphere with colours in `A`, cut
open at an edge whose colour `V` is in `I₀`, is the same for all such cuts of `T`. For a tetrahedron
with colours in `A` on its oriented edges, at least one of them in `I₀`, the modified 6j-symbol may
be computed from any drawing of the tetrahedral graph cut open at such a colour. It does not change
when an edge is reversed and its colour replaced by the dual, nor under the rotations of the
tetrahedron. -/
theorem modifiedSixJ_symmetric {A I₀ : ObjectProperty C} {d : C → k}
    (hA : ∀ V : C, A V → ModifiedTrace.IsSimple k V ∧ A (Vᘁ : C))
    (hI₀ : ∀ V : C, I₀ V → A V ∧ I₀ (Vᘁ : C) ∧ d (Vᘁ : C) = d V)
    (hd : ∀ P P' : MarkedDrawing C, P.SameGraph P' → IsTrivalent (P.lower ≫ P.upper) →
      (∀ Q : MarkedDrawing C, Q.lower ≫ Q.upper = P.lower ≫ P.upper →
        Relation.EqvGen IsNextPoint P Q) →
      P.IsColouredBy A → I₀ P.edge.1 → I₀ P'.edge.1 → P.cutValue k d = P'.cutValue k d)
    (L : TetrahedralLabelling C) (hL : ∀ (a b : Fin 4) (hab : a ≠ b), A (L.edgeEnd a b hab).1)
    (hL₀ : ∃ (a b : Fin 4) (hab : a ≠ b), I₀ (L.edgeEnd a b hab).1)
    (x : ∀ τ, L.multiplicitySpace τ) (hx : L.IsSymmetrized x) :
    (∀ P : MarkedDrawing C, (L.tetrahedralGraph x).SameGraph P → I₀ P.edge.1 →
      P.cutValue k d = L.modifiedSixJ k I₀ d x) ∧
    (∀ s : Sym2 (Fin 4), (L.reverse s).IsSymmetrized (L.reverseVectors s x) ∧
      (L.reverse s).modifiedSixJ k I₀ d (L.reverseVectors s x) = L.modifiedSixJ k I₀ d x) ∧
    ∀ σ : alternatingGroup (Fin 4), (L.relabel σ).IsSymmetrized (fun τ => x (σ * τ)) ∧
      (L.relabel σ).modifiedSixJ k I₀ d (fun τ => x (σ * τ)) = L.modifiedSixJ k I₀ d x := by
  have hd' := cutValue_eq_of_sameGraph hd hL hL₀ hx
  refine ⟨fun P hP hP₀ => hx.cutValue_eq_modifiedSixJ hd' hL₀ hP hP₀, fun s => ?_,
    fun σ => ⟨fun τ => hx (σ * τ), hx.modifiedSixJ_relabel hd' hL₀ σ⟩⟩
  have hρ := edgeEnd_cutRotation hL₀
  have hr : ∀ (B : ObjectProperty C) (_ : ∀ V, B V → B (Vᘁ : C)) (r : Bool) (e : C × Bool),
      B e.1 → B (reverseIf r e).1 := by
    rintro B hB (_ | _) e he
    · exact he
    · exact hB _ he
  have hs := IsSymmetrized.reverseVectors L hx s
  obtain ⟨a, b, hab, h₀⟩ := hL₀
  refine ⟨hs, ((hs.cutValue_relabel (cutValue_eq_of_sameGraph hd
    (fun a b hab => hr A (fun V hV => (hA V hV).2) _ _ (hL a b hab))
    ⟨a, b, hab, hr I₀ (fun V hV => (hI₀ V hV).2.1) _ _ h₀⟩ hs) (L.cutRotation I₀)
    (hr I₀ (fun V hV => (hI₀ V hV).2.1) _ _ hρ)).symm.trans
      (cutValue_relabel_reverse s x (L.cutRotation I₀) (hI₀ _ hρ).2.2))⟩

end FurtherProofs
