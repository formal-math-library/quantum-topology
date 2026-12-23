/-
Steps between fields with nodes, which keep track of how the handles lie in the manifold.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Stability.Transport
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Birth.Defs
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.Guard
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.ModelField

/-!
# The chain of fields behind the moves of nodes

A node forgets how the 2-handles lie above its level.  Arguments inside the manifold use fields
with nodes and three steps between them: being carried by flows, a family of fields with common
cuts whose points running to index two stay in moving tubes or in the region of one slide, and
the birth of a pair in a placed chart off a guard of the tubes, where a pair of indices two and
three of a field is one of indices one and two of the opposite field.

## Main definitions

* `HandleCalculus.Cerf.IsGenericField X`: a pseudo-gradient of a Morse function with a node;
* `HandleCalculus.Cerf.twoSet X φ h`: the points of the level running to index two;
* `HandleCalculus.Cerf.IsFieldFamily W`: a family which makes at most one slide;
* `HandleCalculus.Cerf.IsFieldBirth X Y`: a birth in a chart off a guard;
* `HandleCalculus.Cerf.IsFieldStep X Y`: one step.
-/

noncomputable section

open Set Filter Metric Function Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

/-- The field is a pseudo-gradient of a Morse function and cuts out a node. -/
def IsGenericField (X : M → EuclideanSpace ℝ (Fin 4)) : Prop :=
  (∃ f, IsMorseFunction (𝓡 4) f ∧ IsPseudoGradient f X) ∧ ∃ φ N, IsFieldNode X φ N

/-- The points of the zero level of `h` whose orbit ends at a zero of index two. -/
def twoSet (X : M → EuclideanSpace ℝ (Fin 4)) (φ : ℝ → M → M) (h : M → ℝ) : Set M :=
  {x | h x = 0 ∧ ∃ q, IsLinearZero X q 2 ∧ Tendsto (fun t => φ t x) atTop (𝓝 q)}

/-- The fields `W u`, `0 ≤ u ≤ 1`, have common linear zeros and common cuts above the indices one
and two, and the points of the level running to zeros of index two stay inside moving tubes
between nodes of the ends, or inside a compact part of the tubes and the region of one slide. -/
def IsFieldFamily (W : ℝ → M → EuclideanSpace ℝ (Fin 4)) : Prop :=
  ∃ (φ : ℝ → ℝ → M → M) (h k : M → ℝ),
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4).tangent ∞
      (fun q : ℝ × M => (⟨q.2, W q.1 q.2⟩ : TangentBundle (𝓡 4) M)) ∧
    (∀ u, IsFlowOf (φ u) (W u)) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, (∃ f, IsMorseFunction (𝓡 4) f ∧ IsPseudoGradient f (W u)) ∧
      IsFlowCut (W u) h ∧ IsFlowCut (W u) k ∧
      (∀ p, W u p = 0 → ∃ i, IsLinearZero (W u) p i) ∧
      ∀ p i, (IsLinearZero (W u) p i ↔ IsLinearZero (W 0) p i) ∧
        (IsLinearZero (W u) p i → (h p < 0 ↔ i ≤ 1) ∧ (k p < 0 ↔ i ≤ 2))) ∧
    ∃ (N N' : Node M) (e : Fin N.count ≃ Fin N'.count),
      IsFieldNode (W 0) (φ 0) N ∧ IsFieldNode (W 1) (φ 1) N' ∧ N.cut = h ∧ N'.cut = h ∧
      ((∃ H : ℝ → Fin N.count → ℝ × ℂ → M,
          (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 4) ∞
            fun q : ℝ × ℝ × ℂ => H q.1 i q.2) ∧
          (∀ u, IsTubeSystem N.level (H u)) ∧ H 0 = N.tube ∧ (∀ i, H 1 i = N'.tube (e i)) ∧
          ∀ u ∈ Icc (0 : ℝ) 1,
            twoSet (W u) (φ u) h ⊆ ⋃ i, H u i '' (univ ×ˢ ball (0 : ℂ) 1)) ∨
        ∃ (i j : Fin N.count) (Φ : ℂ × ℝ → M) (C : Set (ℂ × ℝ)) (r : ℝ),
          N.IsSlideAlong N' e i j Φ ∧ IsCompact C ∧ C ⊆ slideDomain ∧ r < 1 ∧
          ∀ u ∈ Icc (0 : ℝ) 1,
            twoSet (W u) (φ u) h ⊆ (⋃ l, N.tube l '' (univ ×ˢ closedBall (0 : ℂ) r)) ∪ Φ '' C)

/-- A pair of indices `j`, `j + 1`, `j` not two, is born in a chart off a guard of a node of the
field: below the cut for `j = 0`, centred on it for `j = 1` and above a cut over the index two for
`j = 3`; the cut changes only for `j = 1`.  The new field is the old one off the ball of radius
`120` and is read as the model field in that of radius `110`. -/
def IsFieldBirth (X Y : M → EuclideanSpace ℝ (Fin 4)) : Prop :=
  ∃ (f g : M → ℝ) (j : ℕ) (a b : ℝ)
    (ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))) (φ : ℝ → M → M) (N : Node M)
    (c : Fin N.count → ℂ × ℂ → M) (T r : ℝ) (h : M → ℝ),
    IsMorseFunction (𝓡 4) f ∧ IsMorseFunction (𝓡 4) g ∧ IsPseudoGradient f X ∧
    IsPseudoGradient g Y ∧ IsBirth (n := 3) f g j a b ψ ∧ j ≠ 2 ∧ IsFieldNode X φ N ∧
    IsGuard X φ N c T r ∧ (∀ x ∈ ψ.source, x ∉ guardSet φ c T r) ∧
    (∀ x ∉ ψ.symm '' closedBall 0 120, Y x = X x) ∧
    (∀ x ∈ ψ.source, ‖ψ x‖ ≤ 110 →
      differential (𝓡 4) (𝓡 4) ψ x (Y x) = BirthModel.flowField (morseSign j) (ψ x)) ∧
    (j = 0 → closure ψ.source ⊆ N.low) ∧
    (j = 1 → ∀ x ∈ ψ.source, N.cut x = a * BirthModel.flat (morseSign 1) (ψ x)) ∧
    (j = 3 → ∃ k, IsFlowCut X k ∧ (∀ p i, IsLinearZero X p i → (k p < 0 ↔ i ≤ 2)) ∧
      closure ψ.source ⊆ {x | 0 < N.cut x ∧ 0 < k x}) ∧
    IsFlowCut Y h ∧ (∀ p i, IsLinearZero Y p i → (h p < 0 ↔ i ≤ 1)) ∧
    (∀ x, (j ≠ 1 ∨ x ∉ ψ.source) → h x = N.cut x) ∧
    (j = 1 → ∀ x ∈ ψ.source, h x = a * BirthModel.height (morseSign 1) 0 (ψ x))

/-- One step between generic fields; a birth may be one of the opposite fields. -/
def IsFieldStep (X Y : M → EuclideanSpace ℝ (Fin 4)) : Prop :=
  IsGenericField X ∧ IsGenericField Y ∧
  ((∃ ψ : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M, IsFlowMap ψ ∧ Y = fieldImage ψ X) ∨
    (∃ W, IsFieldFamily W ∧ W 0 = X ∧ W 1 = Y) ∨
    IsFieldBirth X Y ∨ IsFieldBirth (fun x => -X x) fun x => -Y x)

end HandleCalculus.Cerf

end
