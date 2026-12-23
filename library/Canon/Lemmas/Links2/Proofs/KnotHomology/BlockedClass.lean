import Canon.Lemmas.FloerApplications.Signs.Chain.Proofs.BlockedClass
import Canon.Published2.KnotHomology

/-!
# Knot homology of a marked diagram

The homology of a level of a marked diagram, in the theory of signs, is the published knot homology
group of this level, for the set of all basepoints and further points. So a marked diagram has the
integers at its greatest level exactly when its knot homology is monic.

## Main results

* `Published2.Links.KnotHomology.lineGroup_eq_hat`: the homology of a level.
* `Published2.Links.KnotHomology.hasTopLine_iff`: the integers at the greatest level.
-/

open FarFloer.Signs FloerAnalysis HeegaardFloer Set
open scoped ContDiff Manifold

namespace Published2.Links.KnotHomology

/-- In a pointed diagram a class of Whitney discs has index one and meets neither the basepoints nor
the points of `z` exactly when one is its only Maslov index and zero its only multiplicity at each
of these points. -/
theorem isBlockedClass_iff {D : PointedDiagram} {z : Finset D.Surface} {x y : D.Generator}
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y) :
    IsBlockedClass D z x y φ ↔
      (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) φ μ ↔
        μ = 1) ∧
      ∀ p ∈ range D.w ∪ (z : Set D.Surface), ∀ n, HasClassMultiplicity SymmetricProductSpace.mk
        (range ∘ D.lower) (range ∘ D.upper) p φ n ↔ n = 0 := by
  obtain ⟨-, μ, -, hμ⟩ := BP.exists_hasClass φ
  refine and_congr ⟨fun h ν => ⟨h ν, ?_⟩, fun h ν => (h ν).1⟩
    ⟨?_, fun h => ⟨fun i => h _ (.inl ⟨i, rfl⟩), fun p hp => h p (.inr hp)⟩⟩
  · rintro rfl
    exact h μ hμ ▸ hμ
  · rintro ⟨hw, hz⟩ p (⟨i, rfl⟩ | hp)
    exacts [hw i, hz p hp]

/-- The homology of the level `b` of a marked diagram is the knot homology group of the grading `b`,
for the set of all basepoints and further points. -/
theorem lineGroup_eq_hat (D : PointedDiagram) (z : Finset D.Surface)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    (o : CoherentOrientation 𝒥 (torus (range ∘ D.lower)) (torus (range ∘ D.upper)))
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (L : D.Generator → ℤ) (b : ℤ) :
    lineGroup D z o J L b = Published2.KnotHomology.hat SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) (range D.w ∪ z) o J L b :=
  congrArg (fun P => o.signedHomology J P {x | L x = b})
    (funext fun _ => funext fun _ => funext fun φ => propext (isBlockedClass_iff φ))

/-- A marked diagram has the integers at its greatest level exactly when, for all analytic data and
a generic path, its knot homology, graded by a level function, is monic for some coherent system of
orientations. -/
theorem hasTopLine_iff (P : BP.MarkedDiagram) : HasTopLine P ↔ ∀ A : AnalyticData P.1,
    A.HoldsForGenericPath fun J => ∃ (o : CoherentOrientation {J | A.IsPath J}
      (torus (range ∘ P.1.lower)) (torus (range ∘ P.1.upper))) (L : P.1.Generator → ℤ),
      P.1.IsLevel P.2 L ∧ Published2.KnotHomology.IsMonic fun b => Published2.KnotHomology.hat
        SymmetricProductSpace.mk (range ∘ P.1.lower) (range ∘ P.1.upper) (range P.1.w ∪ P.2) o J L
        b := by
  refine forall_congr' fun A => iff_of_eq
    (congrArg A.HoldsForGenericPath (funext fun J => propext ?_))
  simp only [exists_and_left]
  have key : ∀ G H : ℤ → ModuleCat ℤ, G = H → ((∃ a, (∀ b, a < b → Subsingleton (G b)) ∧
      Nonempty (G a ≃+ ℤ)) ↔ Published2.KnotHomology.IsMonic fun b => H b) := by
    rintro G _ rfl
    rfl
  exact exists_congr fun o => exists_congr fun L => and_congr_right fun _ =>
    key _ _ (funext (lineGroup_eq_hat P.1 P.2 o J L))

end Published2.Links.KnotHomology
