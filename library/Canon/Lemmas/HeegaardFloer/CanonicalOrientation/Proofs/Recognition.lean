/-
Lemmas only: canonical systems of orientations are recognised by the homology.
-/
import Canon.Lemmas.HeegaardFloer.CanonicalOrientation.FromTwisted
import Canon.Lemmas.HeegaardFloer.CanonicalOrientation.Proofs.Untwist
import Canon.Lemmas.HeegaardFloer.CanonicalOrientation.Recognition

/-!
# Canonical orientations are recognised by the homology

For a canonical system of orientations the complexes `CF^∞` of all systems are signed quotients of
the twisted complex.  So the polynomials in `U` that kill `HF^∞`, and with them those that kill
`HF⁻` and `HF⁺`, tell the canonical systems from the others.

## Main results

* `HeegaardFloer.AnalyticDiagram.IsCanonicalOrientation.recognises`
-/

open scoped Manifold ContDiff Polynomial
open FloerAnalysis

noncomputable section

namespace HeegaardFloer

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- The homology tells a canonical system from the others. -/
theorem AnalyticDiagram.IsCanonicalOrientation.recognises {D : AnalyticDiagram o}
    (hg : 0 < D.genus) {or : D.Orientations} {s : Manifold.VectorFieldClass (𝓡 3) M}
    (h : D.IsCanonicalOrientation or s) : D.HoldsForGenericPath fun J => D.Recognises or s J := by
  obtain ⟨b, κ, h⟩ := h.exists_untwisting hg
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  refine AnalyticDiagram.holdsForGenericPath_mono h fun J hJ => ?_
  have hneg (or' : D.Orientations) (x y : D.spinGenerators s) (n : ℤ) (hn : n < 0) :
      integralCoefficients or' J (D.spinGenerators s) x y n = 0 := if_pos hn
  have key (or' : D.Orientations) (hne : ¬ D.AreEquivalent or or' (D.spinGenerators s)) :
      ∃ (g : Fin b → ℤ) (N : ℕ), ∀ v : levelHomology
        (integralCoefficients or' J (D.spinGenerators s)) Flavour.infinity.levels,
          ((1 + Polynomial.X ^ (κ g).natAbs) ^ N : ℤ[X]) • v = 0 := by
    obtain ⟨hf, V, χ, δ, U, ⟨hu⟩, he⟩ := hJ or'
    have hχ : χ ≠ 1 := fun h => hne (he.1 h)
    obtain ⟨g, hg⟩ : ∃ g, χ (.ofAdd g) = -1 := by
      by_contra! h1
      exact hχ (MonoidHom.ext fun g => (Int.units_eq_one_or _).resolve_right (h1 g.toAdd))
    obtain ⟨N, hN⟩ := hu.exists_kills_of_ne hg
    exact ⟨g, N, (kills_iff hf (hneg or') _).1 hN⟩
  refine ⟨fun or' hne => ?_, fun hk => ?_, ?_⟩
  · obtain ⟨hf, V, χ, δ, U, ⟨hu⟩, he⟩ := hJ or'
    obtain ⟨g, N, hN⟩ := key or' hne
    exact (isKilledNearOne_iff hf (hneg or') hu.comp_self).2 ⟨_, N, by norm_num, hN⟩
  · obtain ⟨hf, V, χ, δ, U, ⟨hu⟩, he⟩ := hJ or
    obtain rfl := he.2 fun _ _ _ _ _ _ _ _ _ _ => rfl
    obtain ⟨a, N, ha, h1⟩ := (isKilledNearOne_iff hf (hneg or) hu.comp_self).1 hk
    exact pow_ne_zero N two_ne_zero (ha.symm.trans
      (hu.eval_one_eq_zero ((kills_iff hf (hneg or) a).2 h1)))
  · by_cases hκ : κ = 0
    · subst hκ
      refine .inl ⟨fun hk => ?_, fun or' hne => ?_⟩
      · obtain ⟨hf, V, χ, δ, U, ⟨hu⟩, he⟩ := hJ or
        obtain rfl := he.2 fun _ _ _ _ _ _ _ _ _ _ => rfl
        obtain ⟨N, r, hr, h1⟩ := HasNoTowers.exists_infinity hf (hneg or) hu.comp_self hk
        have h2 := hu.eq_zero (a := 2 ^ N * r) ((kills_iff hf (hneg or) _).2 h1)
        rcases mul_eq_zero.1 h2 with h3 | h3
        · exact pow_ne_zero N two_ne_zero h3
        · rw [h3, Polynomial.coeff_zero] at hr
          exact zero_ne_one hr
      · obtain ⟨hf, V, χ, δ, U, ⟨hu⟩, he⟩ := hJ or'
        obtain ⟨g, N, hN⟩ := key or' hne
        have h1 := hasNoTowers_of_infinity (N := N) hf (hneg or') hu.comp_self fun v => by
          have := hN v
          rwa [AddMonoidHom.zero_apply, Int.natAbs_zero, pow_zero, one_add_one_eq_two] at this
        exact h1
    · refine .inr fun or' => ?_
      obtain ⟨hf, V, χ, δ, U, ⟨hu⟩, he⟩ := hJ or'
      obtain ⟨r, hr, h1⟩ := hu.exists_kills_of_pos hκ
      have h2 := hasNoTowers_and_nonempty_equiv hf (hneg or') hu.comp_self hr
        ((kills_iff hf (hneg or') r).1 h1)
      exact h2

end HeegaardFloer

end
