/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Lie.TwistedRMatrix.CoxeterTriple

/-!
# The isomorphism of a triple, given by chosen vectors

Belavin and Drinfeld choose a nonzero vector in the space of every simple weight of a Coxeter
automorphism, and send those of the first set of a triple to those of their images.  The maps that
arise in this way are those of `FurtherNotions.IsTripleExtension`, which names no vectors.

## Main results

* `FurtherNotions.isTripleExtension_iff_exists_chosen`: the comparison.
-/

open Module LieAlgebra

noncomputable section

/-- Values can be chosen along the orbits of a triple, against its arrows. -/
theorem LieAlgebra.BelavinDrinfeldTriple.exists_backwards {V ι : Type*} [AddCommGroup V]
    [Module ℂ V] {B : LinearMap.BilinForm ℂ V} {α : ι → V} (T : BelavinDrinfeldTriple B α)
    {X : ι → Type*} (x : ∀ i, X i) (f : ∀ γ : T.source, X (T.map γ) → X γ) :
    ∃ e : ∀ i, X i, ∀ γ : T.source, e γ = f γ (e (T.map γ)) := by
  classical
  let r : ι → ι → Prop := fun δ γ => ∃ hγ : γ ∈ T.source, (T.map ⟨γ, hγ⟩ : ι) = δ
  have hout : ∀ γ ∉ T.source, Acc r γ := fun γ hγ => ⟨γ, fun _ h => absurd h.1 hγ⟩
  have hacc : ∀ γ, Acc r γ := fun γ => by
    by_cases hγ : γ ∈ T.source
    · obtain ⟨k, c, hc₀, hc, hl⟩ := T.nilpotent ⟨γ, hγ⟩
      have key : ∀ j, Acc r (c j) := Fin.reverseInduction
        ⟨_, by rintro δ ⟨_, rfl⟩; exact hout _ hl⟩
        fun j hj => ⟨_, by rintro δ ⟨_, rfl⟩; exact (hc j).symm ▸ hj⟩
      simpa only [hc₀] using key 0
    · exact hout γ hγ
  refine ⟨(WellFounded.intro hacc).fix fun i ih =>
    if hi : i ∈ T.source then f ⟨i, hi⟩ (ih _ ⟨hi, rfl⟩) else x i, fun γ => ?_⟩
  rw [WellFounded.fix_eq, dif_pos γ.2]

namespace FurtherNotions

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]
  {C : g ≃ₗ⁅ℂ⁆ g} {h : ℕ} {H : LieSubalgebra ℂ g} {B : LinearMap.BilinForm ℂ g}
  {hC : IsCoxeterAutomorphism C h H}

/-- The vectors of degree one and a simple weight are the multiples of any nonzero one. -/
theorem span_singleton_eq {γ : simpleWeights hC} {e : g} (he : e ∈ coxeterWeightSpace C h H 1 γ)
    (he₀ : e ≠ 0) : Submodule.span ℂ {e} = coxeterWeightSpace C h H 1 γ := by
  refine le_antisymm ((Submodule.span_singleton_le_iff_mem _ _).2 he) fun x hx => ?_
  obtain ⟨t, ht, hlab⟩ := hC.exists_labelling
  rw [coxeterWeightSpace_eq (ht γ)] at he hx
  obtain ⟨c, rfl⟩ := hC.isPrincipalGrading.exists_eq_smul (hlab.isLoopWeight γ).1
    (hC.isPrincipalGrading.ne_zero_of_isLoopWeight_one (hlab.isLoopWeight γ)) he he₀ hx
  exact Submodule.mem_span_singleton.2 ⟨c, rfl⟩

/-- **The source's isomorphism of a triple**: a linear map is the isomorphism of a triple, extended
by zero, if and only if it arises from chosen nonzero vectors `e γ` of degree one and weight `γ`: it
sends `e γ` to `e (T γ)`, respects the brackets of the subalgebra that the `e γ` with `γ` in the
first set generate, and is zero on every space of a degree and a weight that is not in it. -/
theorem isTripleExtension_iff_exists_chosen
    {T : BelavinDrinfeldTriple (H.dualForm B) ((↑) : simpleWeights hC → Dual ℂ H)}
    {θ : Module.End ℂ g} : IsTripleExtension T θ ↔
      ∃ e : simpleWeights hC → g,
        (∀ γ : simpleWeights hC, e γ ∈ coxeterWeightSpace C h H 1 γ ∧ e γ ≠ 0) ∧
        (∀ γ : T.source, θ (e γ) = e (T.map γ)) ∧
        (∀ x ∈ LieSubalgebra.lieSpan ℂ g (e '' T.source),
          ∀ y ∈ LieSubalgebra.lieSpan ℂ g (e '' T.source), θ ⁅x, y⁆ = ⁅θ x, θ y⁆) ∧
        ∀ (j : ℤ) (γ : Dual ℂ H), ∀ x ∈ coxeterWeightSpace C h H j γ,
          x ∉ LieSubalgebra.lieSpan ℂ g (e '' T.source) → θ x = 0 := by
  have key : ∀ e : simpleWeights hC → g,
      (∀ γ : simpleWeights hC, e γ ∈ coxeterWeightSpace C h H 1 γ ∧ e γ ≠ 0) →
        LieSubalgebra.lieSpan ℂ g (e '' T.source) = simpleSubalgebra T.source := fun e he => by
    refine le_antisymm (LieSubalgebra.lieSpan_le.2 ?_) (LieSubalgebra.lieSpan_le.2 ?_)
    · rintro _ ⟨γ, hγ, rfl⟩
      exact LieSubalgebra.subset_lieSpan (Set.mem_biUnion hγ (he γ).1)
    · refine Set.iUnion₂_subset fun γ hγ x hx => ?_
      rw [← span_singleton_eq (he γ).1 (he γ).2] at hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
      exact (LieSubalgebra.lieSpan ℂ g _).smul_mem c
        (LieSubalgebra.subset_lieSpan (Set.mem_image_of_mem e hγ))
  constructor
  · intro hθ
    choose v hv using fun γ : simpleWeights hC => Submodule.exists_mem_ne_zero_of_ne_bot γ.2
    have hpre : ∀ (γ : T.source) (y : {y // y ∈ coxeterWeightSpace C h H 1 (T.map γ) ∧ y ≠ 0}),
        ∃ x : {x // x ∈ coxeterWeightSpace C h H 1 γ ∧ x ≠ 0}, θ x = y := fun γ y => by
      obtain ⟨x, hx, hxy⟩ := (hθ.map_simple γ).ge y.2.1
      exact ⟨⟨x, hx, fun h₀ => y.2.2 (by rw [← hxy, h₀, map_zero])⟩, hxy⟩
    choose f hf using hpre
    obtain ⟨e, he⟩ := T.exists_backwards
      (X := fun γ => {x : g // x ∈ coxeterWeightSpace C h H 1 γ ∧ x ≠ 0}) (fun γ => ⟨v γ, hv γ⟩) f
    have hG := key (fun γ => (e γ).1) fun γ => (e γ).2
    refine ⟨fun γ => (e γ).1, fun γ => (e γ).2, fun γ => ?_, hG ▸ hθ.map_lie,
      fun j γ x hx hxG => ?_⟩
    · exact (congrArg (fun x => θ x.1) (he γ)).trans (hf γ _)
    · rw [hG] at hxG
      obtain ⟨t, ht, hlab⟩ := hC.exists_labelling
      have := hC.finite_simpleWeights
      have := hC.nonempty_simpleWeights
      obtain ⟨s, hs, hsγ⟩ := hC.isPrincipalGrading.exists_killingForm_eq γ
      refine ((isTripleExtension_iff ht hC.isPrincipalGrading hlab).1 hθ).map_eq_zero s hs j x
        (by rwa [← coxeterWeightSpace_eq hsγ]) fun hxG' => hxG ?_
      rw [simpleSubalgebra_eq ht]
      convert hxG'
      ext δ
      simp
  · rintro ⟨e, he, hT, hl, hz⟩
    rw [key e he] at hl hz
    refine ⟨fun γ => ?_, hl, fun j γ hd x hx => ?_⟩
    · rw [← span_singleton_eq (he γ).1 (he γ).2, ← span_singleton_eq (he (T.map γ)).1 (he _).2,
        Submodule.map_span, Set.image_singleton, hT]
    · by_cases hxG : x ∈ simpleSubalgebra T.source
      · have h₀ : x ∈ coxeterWeightSpace C h H j γ ⊓ (simpleSubalgebra T.source).toSubmodule :=
          ⟨hx, hxG⟩
        rw [hd, Submodule.mem_bot] at h₀
        rw [h₀, map_zero]
      · exact hz j γ x hx hxG

end FurtherNotions

end
