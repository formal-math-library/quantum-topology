/-
The trisection diagrams of the printed definition, with one parameter for the three pairs.
-/
import Canon.Lemmas.Trisection.DiagramCurves

/-!
# Trisection diagrams with one parameter

A diagram in the printed sense consists of three sets of `g` embedded curves on an oriented
surface, none of which separates, disjoint within a set, such that any two of the sets, in either
order, form a Heegaard diagram of the connected sum of `k` copies of `S¹ × S²` with one `k`. They
are exactly the oriented trisection diagrams with constant parameters.

## Main definitions

* `FurtherTheory.TrisectionDiagram.IsPrinted`: the printed definition.
* `FurtherTheory.TrisectionDiagram.IsPrinted.orientedDiagram`: its diagrams are ours.

## Main results

* `FurtherTheory.TrisectionDiagram.isPrinted`: ours with constant parameters are its diagrams.
* `FurtherTheory.TrisectionDiagram.exists_equiv_isPrinted`: the bijection between both.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.TrisectionDiagram

open Trisection

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- The printed definition of a trisection diagram on the surface `S`, the orientation of `S`
apart: three sets of `g` embedded curves, none of which separates, disjoint within a set, any two
of the sets being a Heegaard diagram of the sum of `k` copies of `S¹ × S²`, `k` independent of
the pair. -/
structure IsPrinted (g k : ℕ) (γ : Fin 3 → Fin g → Circle → S) : Prop where
  /-- Every curve is smoothly embedded. -/
  isSmoothEmbedding : ∀ c i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (γ c i)
  /-- No curve separates the surface. -/
  nonseparating : ∀ c i, IsConnected (range (γ c i))ᶜ
  /-- The curves of one set are disjoint. -/
  disjoint : ∀ c, Pairwise fun i i' => Disjoint (range (γ c i)) (range (γ c i'))
  /-- Any two of the sets, in either order, form a Heegaard diagram of the sum of `k` copies. -/
  pair : ∀ c c', c ≠ c' → IsDiagramOfSums g k (γ c) (γ c')

/-- Two different colours are consecutive in one of the two orders. -/
theorem eq_add_one_or (c c' : Fin 3) (h : c ≠ c') : c' = c + 1 ∨ c = c' + 1 := by
  revert c c'
  decide

/-- The oriented trisection diagrams with one parameter are diagrams of the printed definition. -/
theorem isPrinted (T : OrientedDiagram) {k : ℕ} (hk : ∀ c, T.k c = k) :
    IsPrinted T.genus k T.curve := by
  have hp : ∀ c, IsDiagramOfSums T.genus k (T.curve c) (T.curve (c + 1)) := fun c =>
    hk c ▸ T.isTrisectionDiagram c
  refine ⟨T.isSmoothEmbedding, T.nonseparating, T.disjoint, fun c c' hcc' => ?_⟩
  rcases eq_add_one_or c c' hcc' with rfl | rfl
  · exact hp c
  · exact (hp c').symm

/-- A diagram of the printed definition is an oriented trisection diagram with one parameter. -/
def IsPrinted.orientedDiagram (S : Manifold.OrientedManifold.{0} (𝓡 2)) {g k : ℕ}
    {γ : Fin 3 → Fin g → Circle → S.carrier} (h : IsPrinted g k γ) : OrientedDiagram :=
  .ofCurves S (k := fun _ => k) h.isSmoothEmbedding fun c => h.pair c (c + 1) (by simp)

/-- **The oriented trisection diagrams with one parameter are the diagrams of the printed
definition**, which consist of an oriented surface, the number `g` of curves of a set, the parameter
`k` and three sets of curves. -/
theorem exists_equiv_isPrinted :
    ∃ e : {T : OrientedDiagram // ∀ c, T.k c = T.k 0} ≃
        {x : (S : Manifold.OrientedManifold.{0} (𝓡 2)) × (g : ℕ) × ℕ ×
          (Fin 3 → Fin g → Circle → S.carrier) // IsPrinted x.2.1 x.2.2.1 x.2.2.2},
      ∀ T, (e T).1 = ⟨T.1.surface, T.1.genus, T.1.k 0, T.1.curve⟩ :=
  ⟨{ toFun T := ⟨⟨T.1.surface, T.1.genus, T.1.k 0, T.1.curve⟩, isPrinted T.1 T.2⟩
     invFun x := ⟨x.2.orientedDiagram x.1.1, fun _ => rfl⟩
     left_inv T := by
      obtain ⟨⟨S, g, hg, k, γ, h₁, h₂, h₃, h₄⟩, hk⟩ := T
      obtain ⟨m, rfl⟩ : ∃ m, k = fun _ => m := ⟨k 0, funext hk⟩
      rfl
     right_inv _ := rfl }, fun _ => rfl⟩

end FurtherTheory.TrisectionDiagram

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
