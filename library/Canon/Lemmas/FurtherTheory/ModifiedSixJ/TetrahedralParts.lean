/-
The tetrahedral graph as a part of a graph on the sphere.
-/
import Canon.Lemmas.FurtherTheory.ModifiedSixJ.GraphStrands
import Canon.Lemmas.FurtherTheory.ModifiedSixJ.VertexMates
import Canon.Lemmas.Pivotal.TetrahedralRows
import Canon.Lemmas.TensorCat.Ambidexterity.TetrahedralComposite
import Canon.Lemmas.ModifiedTrace.Pairwise.SixJInvariance

/-!
# The tetrahedral graph as a part of a graph

In the category of parts of graphs on the sphere the ends of an edge are dual to each other, the
vertices of a symmetrised family are carried round by the turns
(`TetrahedralLabelling.IsSymmetrized.rotateFirst_vertexPart`), and the tetrahedral graph is the
closure of a composite of the four vertices, one leg of each bent
(`TetrahedralLabelling.mk_tetrahedralGraph`).
-/

open CategoryTheory MonoidalCategory StringDiagram

universe w t v u

/-- Closing the second end of a cup round the first and then the first on the right. -/
theorem Pivotal.rightTrace_bend {C : Type u} [Category.{v} C] [MonoidalCategory C] {P N : C}
    [ExactPairing P N] [ExactPairing N P] (r : 𝟙_ C ⟶ P ⊗ N) :
    rightTrace P N ((λ_ P).inv ≫ r ▷ P ≫ (α_ P N P).hom ≫ P ◁ ε_ P N ≫ (ρ_ P).hom) =
      r ≫ ε_ N P := by
  dsimp only [rightTrace]
  calc
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ η_ P N ≫ r ▷ (P ⊗ N)) ⊗≫ P ◁ (ε_ P N ▷ N) ⊗≫ ε_ N P := by monoidal
    _ = r ⊗≫ P ◁ (N ◁ η_ P N ⊗≫ ε_ P N ▷ N) ⊗≫ ε_ N P := by rw [whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal

namespace CategoryTheory.PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

open GraphParts

/-- A highest point of a strand is the evaluation of its ends. -/
theorem GraphParts.evaluation_eq {L : Type t} {obj : L → C} {X : Type w} (K : X → SignedCoupon obj)
    {e e' : L × Bool} (h : e' = (e.1, !e.2)) (h' : e = (e'.1, !e'.2)) :
    @ExactPairing.evaluation _ _ _ (strand K e') (strand K e) (strandPairing K h') =
      (part K).map (drawingLayer K [] (.inr (.inl (e.1, e.2, true))) [] [e, e'] []
        (by rw [h]; rfl) rfl) := by
  obtain ⟨x, b⟩ := e
  subst h
  cases b
  · rfl
  · rfl

namespace TetrahedralLabelling

variable (L : TetrahedralLabelling C) (x : ∀ τ, L.multiplicitySpace τ)

/-- The end in the vertex `a` of the edge between `a` and `b`, as a row. -/
abbrev endStrand (a b : Fin 4) (h : a ≠ b) : GraphParts (graphCoupons C) :=
  strand _ (L.edgeEnd a b h)

/-- The two ends of an edge as duals. -/
@[instance_reducible]
def endStrandPairing (a b : Fin 4) (h : a ≠ b) :
    ExactPairing (L.endStrand a b h) (L.endStrand b a h.symm) :=
  strandPairing _ (L.edgeEnd_symm a b h)

attribute [local instance] endStrandPairing

/-- The vertex `τ 0` with its edges, the one to `τ 1` first. -/
def vertexPart (τ : alternatingGroup (Fin 4)) : 𝟙_ (GraphParts (graphCoupons C)) ⟶
    L.endStrand (τ.1 0) (τ.1 1) (τ.1.injective.ne (vertex_ne rfl)) ⊗
      (L.endStrand (τ.1 0) (τ.1 3) (τ.1.injective.ne (vertex_ne rfl)) ⊗
        L.endStrand (τ.1 0) (τ.1 2) (τ.1.injective.ne (vertex_ne rfl))) :=
  (part _).map (vertexLayer _ (L.ends τ) (x τ))

variable {L x} in
/-- The vertices of a symmetrised family are rotated by the turns. -/
theorem IsSymmetrized.rotateFirst_vertexPart (hx : L.IsSymmetrized x)
    (τ : alternatingGroup (Fin 4)) :
    Pivotal.rotateFirst (L.endStrand (τ.1 1) (τ.1 0) (τ.1.injective.ne (vertex_ne rfl)))
      (L.vertexPart x τ) = L.vertexPart x (τ * turn) := by
  refine (rotateFirst_vertex (graphCoupons C) (L.edgeEnd_symm _ _ _) (L.edgeEnd_symm _ _ _)
    (x τ)).trans ?_
  exact congrArg (fun φ => (part (graphCoupons C)).map (vertexLayer _ (L.ends (τ * turn)) φ))
    (hx τ).symm

/-- The part of the tetrahedral graph with the vertices `φ₂`, `φ₁`, `φ₀`, `φ₃` from the edge
between `2` and `0` to itself. -/
def tetraPart
    (φ₂ : 𝟙_ (GraphParts (graphCoupons C)) ⟶ L.endStrand 2 0 (vertex_ne rfl) ⊗
      (L.endStrand 2 3 (vertex_ne rfl) ⊗ L.endStrand 2 1 (vertex_ne rfl)))
    (φ₁ : 𝟙_ (GraphParts (graphCoupons C)) ⟶ L.endStrand 1 2 (vertex_ne rfl) ⊗
      (L.endStrand 1 3 (vertex_ne rfl) ⊗ L.endStrand 1 0 (vertex_ne rfl)))
    (φ₀ : 𝟙_ (GraphParts (graphCoupons C)) ⟶ L.endStrand 0 1 (vertex_ne rfl) ⊗
      (L.endStrand 0 3 (vertex_ne rfl) ⊗ L.endStrand 0 2 (vertex_ne rfl)))
    (φ₃ : 𝟙_ (GraphParts (graphCoupons C)) ⟶ L.endStrand 3 0 (vertex_ne rfl) ⊗
      (L.endStrand 3 1 (vertex_ne rfl) ⊗ L.endStrand 3 2 (vertex_ne rfl))) :
    L.endStrand 2 0 (vertex_ne rfl) ⟶ L.endStrand 2 0 (vertex_ne rfl) :=
  tetraComp (Pivotal.splitLast (L.endStrand 2 0 (vertex_ne rfl)) φ₀)
    (Pivotal.splitLast (L.endStrand 0 1 (vertex_ne rfl)) φ₁)
    ((tensorLeftHomEquiv (L.endStrand 0 3 (vertex_ne rfl)) (L.endStrand 3 1 (vertex_ne rfl))
        (L.endStrand 1 3 (vertex_ne rfl)) (L.endStrand 3 2 (vertex_ne rfl))).symm
      (Pivotal.splitFirst (L.endStrand 0 3 (vertex_ne rfl)) φ₃))
    ((tensorRightHomEquiv (L.endStrand 1 2 (vertex_ne rfl)) (L.endStrand 3 2 (vertex_ne rfl))
        (L.endStrand 2 3 (vertex_ne rfl)) (L.endStrand 2 0 (vertex_ne rfl))).symm
      (Pivotal.splitLast (L.endStrand 1 2 (vertex_ne rfl)) φ₂))

/-- The tetrahedral graph is the part `tetraPart` closed on the right. -/
theorem mk_tetrahedralGraph : Quot.mk (SphereMove (graphCoupons C))
    ((L.tetrahedralGraph x).lower ≫ (L.tetrahedralGraph x).upper) =
      graph (Pivotal.rightTrace (L.endStrand 2 0 (vertex_ne rfl)) (L.endStrand 0 2 (vertex_ne rfl))
        (L.tetraPart (L.vertexPart x (frame 2)) (L.vertexPart x (frame 1))
          (L.vertexPart x (frame 0)) (L.vertexPart x (frame 3)))) := by
  have h := Pivotal.tetrahedralRows_eq (P := L.endStrand 2 0 (vertex_ne rfl))
    (Q := L.endStrand 2 3 (vertex_ne rfl)) (R := L.endStrand 2 1 (vertex_ne rfl))
    (I := L.endStrand 1 2 (vertex_ne rfl)) (J := L.endStrand 1 3 (vertex_ne rfl))
    (K := L.endStrand 1 0 (vertex_ne rfl)) (E := L.endStrand 0 1 (vertex_ne rfl))
    (L := L.endStrand 0 3 (vertex_ne rfl)) (N := L.endStrand 0 2 (vertex_ne rfl))
    (U := L.endStrand 3 0 (vertex_ne rfl)) (V := L.endStrand 3 1 (vertex_ne rfl))
    (W := L.endStrand 3 2 (vertex_ne rfl)) (L.vertexPart x (frame 2)) (L.vertexPart x (frame 1))
    (L.vertexPart x (frame 0)) (L.vertexPart x (frame 3))
  refine Eq.trans ?_ (congrArg (fun t => graph (Pivotal.rightTrace (L.endStrand 2 0 (vertex_ne rfl))
    (L.endStrand 0 2 (vertex_ne rfl)) t)) h)
  rw [Pivotal.rightTrace_bend]
  have c : ∀ (a b : Fin 4) (hab : a ≠ b),
      ε_ (L.endStrand b a hab.symm) (L.endStrand a b hab) =
        (part (graphCoupons C)).map (L.capAmong [] a b hab []) := fun a b hab =>
    evaluation_eq (graphCoupons C) (L.edgeEnd_symm a b hab) (L.edgeEnd_symm b a hab.symm)
  rw [c 2 1, c 1 0, c 0 3, c 1 3, c 2 3, c 2 0]
  exact congrArg graph (show (part (graphCoupons C)).map _ = _ from rfl)

end TetrahedralLabelling

end CategoryTheory.PivotalCategoryB
