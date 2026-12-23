import Canon.ClassicalLanglands.GrassmannianOrbit
import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.Points
import Canon.Lemmas.LanglandsTheory.ChainMoves.Loops

/-!
# Two consecutive steps of a chain

For two moves with product a loop `γ`, the loop of the first is a point of the fibre of convolution
over the class of `γ`.

## Main results

* `LanglandsTheory.ChainMoves.steps_mem_fibre`: two steps give a point of the fibre of convolution.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
open LanglandsStatement
open scoped MonObj PowerSeries LaurentSeries

namespace LanglandsTheory.ChainMoves

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [IsAlgClosed k]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (P : HopfAlgebra.BorelTorus k H Λ) {C : ChainPoint.{u, u + 1} X (hopfGroup k H)}

variable {n m l N : ChainNode C.operation} {hn : n ≤ N} {hm : m ≤ N} {hl : l ≤ N}
  {s : Disc C n ⟶ (C.torsor n).tot} {hs : s ≫ (C.torsor n).proj = 𝟙 _}
  {t : Disc C m ⟶ (C.torsor m).tot} {ht : t ≫ (C.torsor m).proj = 𝟙 _}
  {r : Disc C l ⟶ (C.torsor l).tot} {hr : r ≫ (C.torsor l).proj = 𝟙 _}
  {b₁ b₂ b : Disc C N ⟶ hopfGroup k H}
  (ψ : (PuncturedDiscData.functionsFunctor.obj (N.disc C.points) : Type u) →ₐ[k] k⸨X⸩)

/-- **Two steps of positions `a`, `c` with product in the class of `g₀`**: the loop of the first
lies in `Gr^a` and takes `g₀` back into `Gr^c`. -/
theorem steps_mem_fibre (h₁ : IsMove hn hm hs ht b₁) (h₂ : IsMove hm hl ht hr b₂)
    (h : IsMove hn hl hs hr b) {g₀ : LoopGroup k H k}
    (hg₀ : loopQuotientPoint k H (CommAlgCat.of k k) (pointMap ψ b) =
      loopQuotientPoint k H (CommAlgCat.of k k) g₀) {a c : Λ →+ ℤ}
    (ha : loopQuotientPoint k H (CommAlgCat.of k k) (pointMap ψ b₁) ∈ P.arcOrbit a)
    (hc : loopQuotientPoint k H (CommAlgCat.of k k) (pointMap ψ b₂) ∈ P.arcOrbit c) :
    pointMap ψ b₁ ∈ {g | loopQuotientPoint k H (CommAlgCat.of k k) g ∈ P.arcOrbit a ∧
      loopQuotientPoint k H (CommAlgCat.of k k) (g⁻¹ * g₀) ∈ P.arcOrbit c} := by
  refine ⟨ha, ?_⟩
  obtain rfl := h.unique (h₁.trans h₂)
  obtain ⟨d, hd⟩ := loopQuotientPoint_ground_eq_iff.1 hg₀
  suffices loopQuotientPoint k H (CommAlgCat.of k k) (pointMap ψ b₂) =
      loopQuotientPoint k H (CommAlgCat.of k k) ((pointMap ψ b₁)⁻¹ * g₀) from this ▸ hc
  refine loopQuotientPoint_ground_eq_iff.2 ⟨d, hd.trans ?_⟩
  rw [map_mul]
  group

end LanglandsTheory.ChainMoves

end
