/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.Opposite

/-!
# Reversing all orientations twice

The opposite of the opposite of a homotopy quantum field theory is the theory itself.

## Main results

* `HQFT.opposite_opposite`: the opposite of the opposite theory.
-/

universe u v w

open scoped Manifold

namespace HQFT

theorem ManifoldOrientation.reverse_reverse {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] (o : ManifoldOrientation I M) :
    o.reverse.reverse = o := by
  cases o
  simp only [reverse, neg_neg]

variable {X : Type v} [TopologicalSpace X] {x : X} {n : ℕ}

theorem XManifold.opposite_opposite (M : XManifold.{u} X x n) : M.opposite.opposite = M := by
  have h (o : ManifoldOrientation (𝓡 n) M.M) (ho : o = M.orientation) :
      ({ M with orientation := o } : XManifold X x n) = M := ho ▸ rfl
  exact h _ M.orientation.reverse_reverse

theorem XManifold.XHomeomorph.opposite_opposite_heq {M N : XManifold.{u} X x n}
    (f : M.XHomeomorph N) : f.opposite.opposite ≍ f := by
  have h (M' N' : XManifold.{u} X x n) (hM : M' = M) (hN : N' = N) (f' : M'.XHomeomorph N')
      (hf : f'.toDiffeomorph ≍ f.toDiffeomorph) : f' ≍ f := by
    subst hM hN
    cases f'
    cases f
    cases hf
    rfl
  exact h _ _ M.opposite_opposite N.opposite_opposite _ HEq.rfl

theorem XManifold.DisjointUnion.opposite_opposite_heq {M N L : XManifold.{u} X x n}
    (D : M.DisjointUnion N L) : D.opposite.opposite ≍ D := by
  have h (M' N' L' : XManifold.{u} X x n) (hM : M' = M) (hN : N' = N) (hL : L' = L)
      (D' : M'.DisjointUnion N' L') (hi : D'.i ≍ D.i) (hj : D'.j ≍ D.j) : D' ≍ D := by
    subst hM hN hL
    cases D'
    cases D
    cases hi
    cases hj
    rfl
  exact h _ _ _ M.opposite_opposite N.opposite_opposite L.opposite_opposite _ HEq.rfl HEq.rfl

theorem XCobordism.opposite_opposite (W : XCobordism.{u} X x n) :
    Supplements.StateSumTheory.opposite (Supplements.StateSumTheory.opposite W) = W := by
  have h (o : ManifoldOrientation (𝓡∂ (n + 1)) W.W) (ho : o = W.orientation)
      (o₀ : ManifoldOrientation (𝓡 n) W.base₀.M) (h₀ : o₀ = W.base₀.orientation)
      (o₁ : ManifoldOrientation (𝓡 n) W.base₁.M) (h₁ : o₁ = W.base₁.orientation) (p₀) (p₁) :
      ({ W with
        orientation := o
        base₀ := { W.base₀ with orientation := o₀ }
        base₁ := { W.base₁ with orientation := o₁ }
        incl₀ := W.incl₀
        incl₁ := W.incl₁
        isClosedEmbedding₀ := W.isClosedEmbedding₀
        isClosedEmbedding₁ := W.isClosedEmbedding₁
        contMDiff₀ := W.contMDiff₀
        contMDiff₁ := W.contMDiff₁
        orientation₀ := p₀
        orientation₁ := p₁
        charMap_basepoint₀ := W.charMap_basepoint₀
        charMap_basepoint₁ := W.charMap_basepoint₁ } : XCobordism X x n) = W := by
    subst ho h₀ h₁
    rfl
  exact h _ W.orientation.reverse_reverse _ W.base₀.orientation.reverse_reverse _
    W.base₁.orientation.reverse_reverse _ _

end HQFT

open HQFT

variable {X : Type v} [TopologicalSpace X] {x : X} {n : ℕ} {K : Type w} [CommRing K]

theorem HQFT.ext_heq {H H' : HQFT.{u} X x n K} (hs : ∀ M, H.space M = H'.space M)
    (ha : ∀ {M N : XManifold.{u} X x n} (f : M.XHomeomorph N), H.act f ≍ H'.act f)
    (hτ : ∀ W, H.τ W ≍ H'.τ W)
    (ht : ∀ {M N L : XManifold.{u} X x n} (D : M.DisjointUnion N L), H.tensorIso D ≍ H'.tensorIso D)
    (hu : ∀ M h, H.unitIso M h ≍ H'.unitIso M h) : H = H' := by
  cases H
  cases H'
  obtain rfl := funext hs
  congr
  · funext M N f
    exact eq_of_heq (ha f)
  · exact funext fun W => eq_of_heq (hτ W)
  · funext M N L D
    exact eq_of_heq (ht D)
  · exact funext fun M => funext fun h => eq_of_heq (hu M h)

/-- **Reversing all orientations twice** does not change a theory. -/
theorem HQFT.opposite_opposite (H : HQFT.{u} X x n K) : H.opposite.opposite = H := by
  refine ext_heq (fun M => congrArg H.space M.opposite_opposite) (fun {M N} f => ?_) (fun W => ?_)
    (fun {M N L} D => ?_) fun M hM => ?_
  · have h (M' N' : XManifold.{u} X x n) (hM : M' = M) (hN : N' = N) (f' : M'.XHomeomorph N')
        (hf : f' ≍ f) : H.act f' ≍ H.act f := by
      subst hM hN hf
      rfl
    exact h _ _ M.opposite_opposite N.opposite_opposite _ f.opposite_opposite_heq
  · have h (W' : XCobordism.{u} X x n) (hW : W' = W) : H.τ W' ≍ H.τ W := hW ▸ HEq.rfl
    exact h _ W.opposite_opposite
  · have h (M' N' L' : XManifold.{u} X x n) (hM : M' = M) (hN : N' = N) (hL : L' = L)
        (D' : M'.DisjointUnion N' L') (hD : D' ≍ D) : H.tensorIso D' ≍ H.tensorIso D := by
      subst hM hN hL hD
      rfl
    exact h _ _ _ M.opposite_opposite N.opposite_opposite L.opposite_opposite _
      D.opposite_opposite_heq
  · have h (M' : XManifold.{u} X x n) (hM' : M' = M) (h' : IsEmpty M'.M) :
        H.unitIso M' h' ≍ H.unitIso M hM := by
      subst hM'
      rfl
    exact h _ M.opposite_opposite hM
