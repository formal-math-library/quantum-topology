/-
Opening a graph on the sphere at another edge.
-/
import Canon.Lemmas.FurtherTheory.ModifiedSixJ.GraphStrands
import Canon.Lemmas.TensorCat.Ambidexterity.TetrahedralComposite

/-!
# Opening a graph on the sphere at another edge

A graph on the sphere, opened at an edge `m`, is a part from `m` to itself; closing it gives the
graph back. The same graph opened at another edge is described by bending the legs of its vertices
and closing the strands beside that edge. For the tetrahedral graph, a composite of four bent
vertices, two such changes of the edge are computed, one of order three
(`GraphParts.graph_tetraComp_rotate`) and one of order two (`GraphParts.graph_tetraComp_flip`).
-/

open CategoryTheory MonoidalCategory StringDiagram

universe w t v u

namespace CategoryTheory.PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

namespace GraphParts

variable {L : Type t} {obj : L → C} {X : Type w} {K : X → SignedCoupon obj}

/-- A strand passes over the removed point: the parts closed on the right are closed on the left. -/
def PassesOver (S S' : GraphParts K) [ExactPairing S S'] [ExactPairing S' S] : Prop :=
  ∀ f : S ⟶ S, graph (Pivotal.rightTrace S S' f) = graph (Pivotal.leftTrace S S' f)

variable {S S' V V' W W' : GraphParts K} [ExactPairing S S'] [ExactPairing S' S]
  [ExactPairing V V'] [ExactPairing V' V] [ExactPairing W W'] [ExactPairing W' W]

/-- Cutting at `V` instead of `S`, with `W` closed on the left. -/
theorem graph_leftPartialTrace (hS : PassesOver S S') (hV : PassesOver V V') (a : W ⊗ V ⟶ S)
    (b : S ⟶ W ⊗ V) (hb : Pivotal.MatesAgree S S' (W ⊗ V) (V' ⊗ W') b) :
    graph (Pivotal.rightTrace V V' (Pivotal.leftPartialTrace W W' (a ≫ b))) =
      graph (Pivotal.rightTrace S S' (b ≫ a)) := by
  rw [hV, ← Pivotal.leftTrace_tensor, ← Pivotal.leftTrace_cyclic _ _ _ _ b hb, ← hS]

/-- Cutting at `V` instead of `S`, with `W` closed on the right. -/
theorem graph_rightPartialTrace (a : V ⊗ W ⟶ S)
    (b : S ⟶ V ⊗ W) (hb : Pivotal.MatesAgree S S' (V ⊗ W) (W' ⊗ V') b) :
    graph (Pivotal.rightTrace V V' (Pivotal.rightPartialTrace W W' (a ≫ b))) =
      graph (Pivotal.rightTrace S S' (b ≫ a)) := by
  rw [← Pivotal.rightTrace_tensor, ← Pivotal.rightTrace_cyclic _ _ _ _ b hb]

variable {i i' j j' e e' l l' m m' n : GraphParts K} [ExactPairing i i'] [ExactPairing i' i]
  [ExactPairing j j'] [ExactPairing j' j] [ExactPairing e e'] [ExactPairing e' e]
  [ExactPairing l l'] [ExactPairing l' l] [ExactPairing m m'] [ExactPairing m' m]

omit [ExactPairing j j'] in
/-- The move of order three: the tetrahedral graph opened at `l` instead of `m`. -/
theorem graph_tetraComp_rotate (hm : PassesOver m m') (hl : PassesOver l l') (f₁ : m ⟶ e ⊗ l)
    (f₂ : e ⟶ i ⊗ j) (f₃ : j ⊗ l ⟶ n) (f₄ : i ⊗ n ⟶ m)
    (hf : Pivotal.MatesAgree m m' (e ⊗ l) (l' ⊗ e') f₁) :
    graph (Pivotal.rightTrace m m' (tetraComp f₁ f₂ f₃ f₄)) =
      graph (Pivotal.rightTrace l l' (tetraComp (tensorLeftHomEquiv l j' j n f₃)
        (tensorLeftHomEquiv j' e' e i ((tensorRightHomEquiv e j' j i).symm f₂)) f₄
        ((tensorLeftHomEquiv m e e' l).symm f₁))) := by
  obtain ⟨G, hG⟩ : ∃ G, G = (f₂ ▷ l ≫ (α_ i j l).hom ≫ i ◁ f₃) ≫ f₄ := ⟨_, rfl⟩
  have h₀ : tetraComp f₁ f₂ f₃ f₄ = f₁ ≫ G := by simp [hG, tetraComp]
  rw [h₀, ← graph_leftPartialTrace hm hl G f₁ hf, Pivotal.leftPartialTrace_comp_eq, hG,
    tensorLeftHomEquiv_naturality, Pivotal.raiseLeft_zigzag e' j']
  simp [tetraComp]

/-- The move of order two: the tetrahedral graph opened at `j` instead of `m`. -/
theorem graph_tetraComp_flip (he : PassesOver e e') (hj : PassesOver j j') (f₁ : m ⟶ e ⊗ l)
    (f₂ : e ⟶ i ⊗ j) (f₃ : j ⊗ l ⟶ n) (f₄ : i ⊗ n ⟶ m)
    (hf₁ : Pivotal.MatesAgree m m' (e ⊗ l) (l' ⊗ e') f₁)
    (hf₂ : Pivotal.MatesAgree e e' (i ⊗ j) (j' ⊗ i') f₂) :
    graph (Pivotal.rightTrace m m' (tetraComp f₁ f₂ f₃ f₄)) =
      graph (Pivotal.rightTrace j j' (tetraComp (tensorRightHomEquiv j l l' n f₃)
        (tensorLeftHomEquiv n i' i m f₄) ((tensorRightHomEquiv m l' l e).symm f₁)
        ((tensorLeftHomEquiv e i i' j).symm f₂))) := by
  obtain ⟨G, hG⟩ : ∃ G, G = (f₂ ▷ l ≫ (α_ i j l).hom ≫ i ◁ f₃) ≫ f₄ := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = i ◁ tensorRightHomEquiv j l l' n f₃ ≫ (α_ i n l').inv ≫
      f₄ ▷ l' ≫ (tensorRightHomEquiv m l' l e).symm f₁ := ⟨_, rfl⟩
  have h₀ : tetraComp f₁ f₂ f₃ f₄ = f₁ ≫ G := by simp [hG, tetraComp]
  have h₁ : graph (Pivotal.rightTrace e e' (f₂ ≫ H)) =
      graph (Pivotal.rightTrace m m' (f₁ ≫ G)) := by
    rw [← graph_rightPartialTrace G f₁ hf₁, Pivotal.rightPartialTrace_comp_eq, hG,
      tensorRightHomEquiv_naturality, Pivotal.raiseRight_zigzag]
    simp [hH]
  rw [h₀, ← h₁, ← graph_leftPartialTrace he hj H f₂ hf₂, Pivotal.leftPartialTrace_comp_eq, hH,
    Pivotal.raiseLeft_slide i']
  simp [tetraComp]

end GraphParts

end CategoryTheory.PivotalCategoryB
