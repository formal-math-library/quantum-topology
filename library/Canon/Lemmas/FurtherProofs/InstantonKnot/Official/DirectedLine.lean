/-
Dual lines of directed closed curves.
-/
import Canon.Lemmas.Knot.OrientedLongitude
import Canon.Lemmas.Knot.TubeExistenceCompact
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.TubeLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Circles

/-!
# Directed lines

A closed curve in an oriented closed three-manifold has dual lines.  If it consists of directed
circles, the lines can be chosen so that they turn about the curve in the direction which the
orientation gives.

## Main results

* `FurtherProofs.InstantonKnot.IsCircles.exists_isLineOf`: such lines exist.
-/

open scoped Manifold ContDiff
open Set Module Manifold

namespace FurtherProofs.InstantonKnot

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- **Directed lines.**  At each point of the curve a map `A`, which preserves the orientation,
gives the direction of the curve and a section of the derivative of the line. -/
theorem IsCircles.exists_isLineOf {w : Set M} {n : ℕ} {c : Fin n → C^∞⟮𝓡 1, Circle; 𝓡 3, M⟯}
    (hc : IsCircles w c) (o : Manifold.Orientation (𝓡 3) M) :
    ∃ P : M → Matrix (Fin 2) (Fin 2) ℂ, IsLineOf (𝓡 3) w P ∧ ∀ k (t : ℝ),
      ∃ A : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3),
        CarriesOrientation (E' := EuclideanSpace ℝ (Fin 3)) Manifold3.stdOrientationRealComplex
          (o.toFun (c k (Circle.exp t))) A ∧
        A (1, 0) = mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => c k (Circle.exp s)) t (1 : ℝ) ∧
        ∀ p, mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (fun y => P y 0 1) (c k (Circle.exp t)) (A p) = p.2 := by
  let L : Knot.Link (𝓡 3) M n :=
    { toFun := fun k t => c k (Circle.exp t)
      contMDiff' := fun k => (c k).contMDiff.comp contMDiff_circleExp
      periodic' := fun k t => congrArg (c k) (Circle.exp_add_two_pi t)
      mfderiv_ne_zero' := fun k t h => hc.mfderiv_ne_zero k t (by rw [h]; rfl)
      injective' := fun k l s t h => by
        obtain rfl : k = l := by
          by_contra hkl
          exact disjoint_left.1 (hc.pairwise_disjoint hkl) (mem_range_self (Circle.exp s))
            ⟨_, h.symm⟩
        obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((hc.isEmbedding k).injective h)
        exact ⟨rfl, m, by rw [hm]; ring⟩ }
  have hL : L.carrier = w := (iUnion_congr fun k =>
    (show range (c k ∘ Circle.exp) = _ from Circle.exp_surjective.range_comp _)).trans
      hc.eq_iUnion.symm
  obtain ⟨T⟩ := L.nonempty_tube_of_compactSpace o
  obtain ⟨b, hb⟩ := T.exists_conjOn_preserves o
  refine ⟨_, hL ▸ Official.isLineOf_carrier (T.conjOn b), fun k t => ?_⟩
  have h0 : T.conjOn b k (t, 0) = c k (Circle.exp t) := (T.conjOn b).core k t
  refine ⟨mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T.conjOn b k) (t, 0), ?_, ?_, fun p => ?_⟩
  · rw [← h0]
    exact hb k (t, 0)
  · have h1 : HasFDerivAt (fun s : ℝ => (s, (0 : ℂ))) (.inl ℝ ℝ ℂ) t :=
      (ContinuousLinearMap.inl ℝ ℝ ℂ).hasFDerivAt
    have h2 := ((T.conjOn b).contMDiff_self k).mdifferentiableAt (x := (t, 0)) (by simp)
      |>.hasMFDerivAt.comp t h1.hasMFDerivAt
    have h3 : (T.conjOn b k ∘ fun s : ℝ => (s, (0 : ℂ))) = fun s => c k (Circle.exp s) :=
      funext fun s => (T.conjOn b).core k s
    rw [h3] at h2
    exact (congrArg (fun D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => D 1) h2.mfderiv).symm
  · rw [← h0]
    exact Official.mfderiv_unitPair_discCoordinate (T.conjOn b) k t p

end FurtherProofs.InstantonKnot
