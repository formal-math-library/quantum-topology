import Canon.Knot.Cobordism

/-!
# Isotopy of link cobordisms is reflexive and transitive

The two facts that definitions over link cobordisms need, proved from the definition of isotopy
relative to the boundary.

## Main results

* `FurtherTheory.isotopicB_self`, `FurtherTheory.isotopicB_compose`.
-/

open scoped Manifold ContDiff

namespace FurtherTheory

variable {n₀ n₁ : ℕ}
  {L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}

/-- A link cobordism is isotopic to itself, by the constant isotopy. -/
theorem isotopicB_self (S : Knot.LinkCobordism L₀ L₁) : S.IsotopicB S :=
  ⟨fun _ => Diffeomorph.refl _ _ _, contDiff_snd, fun _ => rfl, fun _ _ _ => rfl,
    Set.image_id _, fun _ _ hφ => hφ⟩

/-- Two isotopies of link cobordisms compose to one, time by time. -/
theorem isotopicB_compose {S S' S'' : Knot.LinkCobordism L₀ L₁} (h : S.IsotopicB S')
    (h' : S'.IsotopicB S'') : S.IsotopicB S'' := by
  obtain ⟨ψ, hψ, hψ0, hψfix, hψim, hψch⟩ := h
  obtain ⟨χ, hχ, hχ0, hχfix, hχim, hχch⟩ := h'
  refine ⟨fun u => (ψ u).trans (χ u), hχ.comp (contDiff_fst.prodMk hψ), fun p => ?_,
    fun u p hp => ?_, ?_, fun V φ hφ => hχch V _ (hψch V φ hφ)⟩
  · show χ 0 (ψ 0 p) = p
    rw [hψ0, hχ0]
  · show χ u (ψ u p) = p
    rw [hψfix u p hp, hχfix u p hp]
  · show (fun p => χ 1 (ψ 1 p)) '' S.carrier = S''.carrier
    rw [← hχim, ← hψim, Set.image_image]

end FurtherTheory
