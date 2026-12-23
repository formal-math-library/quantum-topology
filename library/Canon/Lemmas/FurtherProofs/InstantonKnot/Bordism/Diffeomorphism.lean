/-
Diffeomorphic three-manifolds have isomorphic instanton homology.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Reversed
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Data

/-!
# Instanton homology of diffeomorphic manifolds

The instanton homology of a closed oriented three-manifold with a closed curve depends only on the
manifold and on the class of the curve modulo two.  This is the last one of the basic laws.

## Main results

* `FurtherProofs.InstantonKnot.Values.exists_equiv_of_diffeomorph`: the homologies of
  diffeomorphic manifolds.
* `FurtherProofs.InstantonKnot.Values.basicLaws`: the basic laws.
-/

open scoped Manifold ContDiff
open Set Manifold InstantonFloer.Admissible
open FurtherProofs.PropertyP (IsCircleMap)

namespace FurtherProofs.InstantonKnot

section Parity

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {w : Set Y} {a : FloerData o w}
  {d : OrientationData a} {ε ε' : a.CriticalClass → ZMod 2}

/-- Two gradings modulo two differ by a constant. -/
theorem exists_eq_add_of_isParity (h : ∀ x y, ∃ p, d.HasParityDifference x y p)
    (hε : d.IsParity ε) (hε' : d.IsParity ε') : ∃ s, ∀ x, ε' x = ε x + s := by
  rcases isEmpty_or_nonempty a.CriticalClass with h0 | ⟨⟨x₀⟩⟩
  · exact ⟨0, fun x => h0.elim x⟩
  · refine ⟨ε' x₀ - ε x₀, fun x => ?_⟩
    obtain ⟨p, hp⟩ := h x₀ x
    linear_combination hε' _ _ _ hp - hε _ _ _ hp

/-- The parts of both gradings. -/
theorem parityPart_eq {s : ZMod 2} (h : ∀ x, ε' x = ε x + s) (q : ZMod 2) :
    d.degreePart ε q = d.degreePart ε' (q + s) := by
  simp [OrientationData.degreePart, h]

end Parity

/-- **The homology depends only on the manifold and the class of the curve**: diffeomorphic slices
have isomorphic homologies. -/
theorem Values.exists_equiv_of_diffeomorph (V : Values) {N N' : FloerSlice}
    (f : N.Space ≃ₘ⟮𝓡 3, 𝓡 3⟯ N'.Space)
    (hf : N.marked.orientation.Preserves N'.marked.orientation f)
    (h : BoundsModTwo (symmDiff (f '' N.marked.curve) N'.marked.curve)) :
    ∃ L : N.homology ≃ₗ[ℂ] N'.homology,
      (∀ θ, IsCircleMap θ → ∀ x, L (N.orientation.muOfMap (θ ∘ f) x) =
          N'.orientation.muOfMap θ (L x)) ∧
      (∀ x, L (N.orientation.muPoint x) = N'.orientation.muPoint (L x)) ∧
        ∃ s, ∀ q, ∀ x ∈ N.part q, L x ∈ N'.part (q + s) := by
  obtain ⟨k, ⟨c⟩⟩ := N.marked.reversed.exists_orientationData
    (Marked.nonempty_orientedFrame_reversed N.nonempty_orientedFrame)
  obtain ⟨η, hη⟩ := c.exists_isParity N.marked.reversed.isTransverseCurve
  obtain ⟨e, rfl⟩ := exists_sliceIso f h
  obtain ⟨r, hr⟩ := exists_hasSign_false N c hη
  obtain ⟨L, h1, h2, hL⟩ := V.exists_equiv e (e.hasSign_true hf) r hr
  obtain ⟨s, hs⟩ := V.exists_pairing_degree r hr
  obtain ⟨s', hs'⟩ := V.exists_pairing_degree (r.trans e) (hr.trans (e.hasSign_true hf))
  exact ⟨L, h1, h2, _, hL s s' hs hs'⟩

/-- **The basic laws**, if all manifolds have frames. -/
theorem Values.basicLaws (V : Values) (B : OperatorLaws)
    (hF : ∀ A : Marked, Nonempty (InstantonFloer.Closed.OrientedFrame A.orientation)) :
    BasicLaws where
  __ := B
  exists_equiv_of_diffeomorph {A B'} f hf hb a d b d' := by
    obtain ⟨ε, hε⟩ := B.exists_isParity d
    obtain ⟨ε', hε'⟩ := B.exists_isParity d'
    obtain ⟨L, h1, h2, s, hs⟩ := V.exists_equiv_of_diffeomorph (N := .ofData d hε (hF A))
      (N' := .ofData d' hε' (hF B')) f hf hb
    refine ⟨L, h1, h2, fun ρ ρ' hρ hρ' => ?_⟩
    obtain ⟨u, hu⟩ := exists_eq_add_of_isParity
      (d.exists_hasParityDifference A.isTransverseCurve) hρ hε
    obtain ⟨u', hu'⟩ := exists_eq_add_of_isParity
      (d'.exists_hasParityDifference B'.isTransverseCurve) hρ' hε'
    refine ⟨u + s - u', fun q x hx => ?_⟩
    rw [parityPart_eq hu] at hx
    rw [parityPart_eq hu', show q + (u + s - u') + u' = q + u + s by ring]
    exact hs _ x hx

end FurtherProofs.InstantonKnot
