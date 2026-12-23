import Canon.Lemmas.FurtherProofs.SeidelSmith.Pairs.Exists

/-!
# Data for Floer cohomology and regular pairs

The pair of submanifolds of data for Floer cohomology is connected by the steps to every regular
pair of the two given submanifolds.

## Main results

* `SeidelSmith.IsPairOf.isSame_floerData`
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov Module Set
open scoped ContDiff Manifold

noncomputable section

namespace SeidelSmith

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] {S : Set T} {P : MarkedPair T}
  {E W : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] {d n : ℕ}
  {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {G : E → W} {Y A B : Set E} {a b : E → ℝ}

/-- **Data for Floer cohomology are the same as every regular pair.** -/
theorem IsPairOf.isSame_floerData (hY : IsRegularFibre G Y) (D : FloerData Y η A a B b) {v : E → T}
    (hv : ContDiff ℝ ∞ v) (hS : MapsTo v Y S) (hP : IsPairOf n η Y A a B b v P) : ∃ deg : D.M → ℤ,
      (∀ (x : D.Generator) (i : ℤ), D.HasDegree x i ↔ deg x.1 = i) ∧
        MarkedPair.IsSame S ⟨d, D.M, D.J, D.firstSet, D.secondSet, deg, v ∘ D.ι⟩ P 0 := by
  obtain @⟨M, _, _, _, _, ι, _, _, _, _, hr, hj', h⟩ := hP
  obtain ⟨e, J, b₁, deg, he, hJ, hj, hp, hdeg⟩ := exists_isSpherePair hY h.dim_eq
    h.isKahlerEmbedding hr D h.isSpherePower_fst
      (isSpherePower_of_areJoined hj'.symm h.isSpherePower_snd)
  refine ⟨deg, hdeg, ?_⟩
  have h1 := MarkedPair.IsSame.transport (S := S) hp e hJ (fun _ _ => rfl) (v := v ∘ D.ι)
    (hv.contMDiff.comp D.isKahlerEmbedding.1.contMDiff) fun p =>
      hS (D.range_eq.le (mem_range_self p))
  have him : ∀ L : Set E, e '' (ι ⁻¹' L) = D.ι ⁻¹' L := image_preimage_of_comp_eq e.surjective he
  have hve : (v ∘ D.ι) ∘ e = v ∘ ι := funext fun p => congrArg v (he p)
  rw [him, him, hve] at h1
  subst hr
  exact h1.symm.trans (.isotopy hY hp h (hj.symm.trans hj' (fun _ _ => rfl) fun _ _ => rfl)
    (v := fun p => v (ι p.2))
    (hv.contMDiff.comp (h.isKahlerEmbedding.1.contMDiff.comp contMDiff_snd))
    fun p => hS (mem_range_self p.2))

end SeidelSmith
