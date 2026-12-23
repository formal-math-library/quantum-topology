/-
Systems with the same lower body are joined by moves.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.CappedIsotopy
import Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.Proofs.Circles
import Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.Proofs.Joined
import Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.TurnStep
import Canon.Lemmas.Sutured.Slides.CappingExists

/-!
# Systems with the same lower body

Moves of circles make the circles of two systems with the same lower body agree; the arcs are then
isotopic in the capped surface after a turn near the puncture, and passing the centres joins the
systems.  Diagrams whose systems have the same lower body and whose β-circles kill each other are
joined.

## Main results

* `FloerTheory.BorderedUniqueness.alphaJoined_of_haveSameLower`: the systems are joined.
* `FloerTheory.BorderedUniqueness.isJoined_of_systems`: the diagrams are joined.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric BorderedFloer FloerAnalysis FloerTheory.BorderedMoves Sutured.Slides
  HeegaardFloer

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {k : ℕ} {Z : PointedMatchedCircle k} {H H' : AnalyticBorderedDiagram Z}

/-- The crossing theorem for a system with the capped circles. -/
theorem alphaJoined_of_cappedIsotopy_of_eq {n : Fin H.alphaCount → Circle → H.Surface}
    (C : Capping n) {A A' : AlphaSystem H} (hA : A.2.alpha = n)
    (hc : ∃ σ : Fin H.alphaCount ≃ Fin H.alphaCount,
      ∀ i, range (A.2.alpha i) = range (A'.2.alpha (σ i)))
    {N : Set C.Surface} (hN : N ∈ 𝓝 (C.incl H.puncture))
    (Ψ : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) N)
    (hΨ : ∀ i, Ψ.map 1 '' (C.incl '' range (A.2.arc i)) = C.incl '' range (A'.2.arc i)) :
    AlphaJoined A A' := by
  subst hA
  exact alphaJoined_of_cappedIsotopy A A' hc C hN Ψ hΨ

/-- **Systems with the same lower body** are joined by moves. -/
theorem alphaJoined_of_haveSameLower (hB : HasCappedIsotopies H) (A A' : AlphaSystem H)
    (h : HaveSameLower A A') : AlphaJoined A A' := by
  obtain ⟨A₁, hA₁, hlow, σ, hσ⟩ := exists_alphaJoined_circles A A' h
  refine hA₁.trans ?_
  have : SecondCountableTopology H.Surface :=
    ChartedSpace.secondCountable_of_sigmaCompact ℂ H.Surface
  obtain ⟨C⟩ := nonempty_capping (γ := A₁.2.alpha) (fun i => (A₁.2.circle_spec.1 i).1)
    A₁.2.circle_spec.2
  set R : ℝ := min (A₁.1 : ℝ) (1 / 2)
  have hR : R ∈ Ioc (0 : ℝ) 1 :=
    ⟨lt_min A₁.1.2.1 one_half_pos, (min_le_left _ _).trans A₁.1.2.2⟩
  obtain ⟨τ, hτ, N, hN, Ψ, hΨ⟩ := hB A₁ A' ⟨σ, hσ⟩ hlow C _ (endDisc_mem_nhds hR)
  obtain ⟨B, hBa, hBc, hstep⟩ := exists_isTurnIsotopic_of_turn A₁
    ((min_le_right _ _).trans_lt (by norm_num)) hτ
  have hBα : B.2.alpha = A₁.2.alpha := funext fun i => funext fun s => by
    rw [hBa]
    exact hτ.2.2 _ fun hd => disjoint_left.1 (A₁.2.circle_spec.1 i).2 (mem_range_self s)
      (endDisc_mono (min_le_left _ _) hd)
  refine Relation.ReflTransGen.head (Or.inl (Or.inl hstep))
    (alphaJoined_of_cappedIsotopy_of_eq C hBα ⟨σ, fun i => by rw [hBα]; exact hσ i⟩ hN Ψ fun i => ?_)
  rw [hBc, range_comp]
  exact hΨ i

/-- **Diagrams with the same bodies** are joined on one surface: a match carries the α-curves of the one to a
system with the lower body of the other, and the β-circles kill each other. -/
theorem isJoined_of_systems (hB : HasCappedIsotopies H') (hH' : H'.IsProvinciallyAdmissible)
    (e : SurfaceMatch H H') (A : AlphaSystem H')
    (ha : ∃ σ : Fin H.alphaCount ≃ Fin H'.alphaCount,
      ∀ i, e.map '' range (H.alpha i) = range (A.2.alpha (σ i)))
    (hc : ∀ i, e.map '' range (H.arc i) = range (A.2.arc i))
    (hlow : HaveSameLower A (AlphaSystem.mk' ⟨one_pos, le_rfl⟩ (AlphaCurves.self H')))
    (hk : ∀ j, Sutured.Slides.IsKilledBy
      (fun i => (Subtype.val ⁻¹' range (H'.beta i) : Set (punctured H')))
      (Subtype.val ⁻¹' (e.map '' range (H.beta j))))
    (hk' : ∀ i, Sutured.Slides.IsKilledBy
      (fun j => (Subtype.val ⁻¹' (e.map '' range (H.beta j)) : Set (punctured H')))
      (Subtype.val ⁻¹' range (H'.beta i))) :
    IsJoinedOnSurface H H' :=
  isJoined_of_alphaJoined hH' e A ha hc (alphaJoined_of_haveSameLower hB _ _ hlow) hk hk'

end FloerTheory.BorderedUniqueness

end
