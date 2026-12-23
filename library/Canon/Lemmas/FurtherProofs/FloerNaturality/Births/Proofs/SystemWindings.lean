/-
The windings of a handlebody along the circles of a complete system.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.Bounds
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.Labels
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.SewnReadings
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.MarkedExchange

/-!
# The windings of a complete system

The windings along the loops that die in a handlebody are the integral combinations of those along
the circles of a complete system, and the system determines the handlebody.

## Main results

* `FurtherProofs.FloerNaturality.Body.IsOfSystem.windings_eq`: the windings of a body;
* `FurtherProofs.FloerNaturality.Body.IsReadBy.comp_pullback_mem`: the windings, read on another
  surface;
* `FurtherProofs.FloerNaturality.Body.IsReadBy.unique`: one body for each complete system.
-/

noncomputable section

open Set Function Topology Canon FloerAnalysis Bruschlinsky FloerAnalysis.BDC
open scoped Manifold ContDiff Real

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F : BasedSurface} {n : ℕ}

/-- A simple closed curve is an embedding of the circle. -/
theorem isEmbedding_curveMap (γ : SimpleClosedCurve (𝓡 2) F) : IsEmbedding (curveMap γ) := by
  refine ((curveMap γ).continuous.isClosedEmbedding fun z w h => ?_).isEmbedding
  obtain ⟨s, rfl⟩ := Circle.exp_surjective z
  obtain ⟨t, rfl⟩ := Circle.exp_surjective w
  rw [curveMap_exp, curveMap_exp] at h
  obtain ⟨k, hk⟩ := γ.injective_mod _ _ h
  have : t = s + k * (2 * π) := by field_simp at hk; linarith
  rw [this]
  exact (Circle.periodic_exp.int_mul k s).symm

/-- The points of a simple closed curve. -/
theorem range_curveMap (γ : SimpleClosedCurve (𝓡 2) F) : range (curveMap γ) = γ.range := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    exact ⟨_, (curveMap_exp γ s).symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨Circle.exp (2 * π * t), by rw [curveMap_exp, mul_div_cancel_left₀ _ Real.two_pi_pos.ne']⟩

/-- **The windings of a complete system** are those of its body. -/
theorem Body.IsOfSystem.windings_eq {V : Body F} {a : Fin n → SimpleClosedCurve (𝓡 2) F}
    (h : V.IsOfSystem a) : V.windings = windingSpan (range fun i => (a i).range) := by
  refine le_antisymm (fun L hL => ?_) (Submodule.span_le.2 ?_)
  · obtain ⟨x, hx, rfl⟩ := Body.mem_windings.1 hL
    have h1 : V ≤ Subgroup.normalClosure {g | ∃ i, LoopRepresents (a i).toFun g} :=
      h.2.2.2.2.2 _ Subgroup.normalClosure_normal fun i =>
        let ⟨g, hg⟩ := Body.exists_loopRepresents (a i)
        Body.bounds_iff.2 ⟨g, Subgroup.subset_normalClosure ⟨i, hg⟩, hg⟩
    have h2 := Body.mem_windings_normalClosure.1 (Body.mem_windings.2 ⟨x, h1 hx, rfl⟩)
    refine Submodule.span_le.2 ?_ h2
    rintro _ ⟨_, ⟨i, p, u, hp, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, winding_conj u p (γ := curveMap (a i)) fun t => by
      rw [curveMap_exp, hp, mul_div_cancel_left₀ _ Real.two_pi_pos.ne']]
    exact degree_mem_windingSpan (isEmbedding_curveMap _) ⟨i, (range_curveMap _).symm⟩
  · rintro _ ⟨γ, hγ, ⟨i, hi⟩, rfl⟩
    obtain ⟨ε, hε⟩ := exists_degree_eq_smul hγ (isEmbedding_curveMap (a i))
      (hi.symm.trans (range_curveMap _).symm)
    rw [hε]
    exact Submodule.smul_mem _ _ (h.2.2.2.2.1 i).degree_mem

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {V V' : Body F}
  {d : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {γ : Fin n → Circle → S}

/-- The windings of a body, read on the surface of a complete system. -/
theorem Body.IsReadBy.comp_pullback_mem (h : V.IsReadBy d γ) {L : H1 F →ₗ[ℤ] ℤ}
    (hL : L ∈ V.windings) : L.comp (pullback (d.symm.toHomeomorph : C(F, S))) ∈
      windingSpan (range (range ∘ γ)) := by
  obtain ⟨a, ha, hr⟩ := h
  have e : (range fun i => (a i).range) = range (range ∘ fun i => d ∘ γ i) :=
    congrArg range (funext fun i => (hr i).trans (range_comp d (γ i)).symm)
  rw [ha.isOfSystem.windings_eq, e] at hL
  have h1 := comp_pullback_mem_windingSpan d.symm.toHomeomorph _ hL
  have e' : (fun i => d.symm.toHomeomorph ∘ (d ∘ γ i)) = γ :=
    funext fun i => funext fun t => d.symm_apply_apply _
  rwa [e'] at h1

/-- A body is determined by a complete system. -/
theorem Body.IsReadBy.unique (h : V.IsReadBy d γ) (h' : V'.IsReadBy d γ) : V = V' := by
  obtain ⟨a, ha, hr⟩ := h
  obtain ⟨a', ha', hr'⟩ := h'
  have key : ∀ {V V' : Body F} {a a' : Fin n → SimpleClosedCurve (𝓡 2) F}, V.IsOfSystem a →
      V'.IsOfSystem a' → (∀ i, (a i).range = (a' i).range) → V ≤ V' := fun h h' hr =>
    h.2.2.2.2.2 _ h'.2.2.2.1 fun i => (h'.2.2.2.2.1 i).of_range_eq (hr i).symm
  have e := fun i => (hr i).trans (hr' i).symm
  exact le_antisymm (key ha.isOfSystem ha'.isOfSystem e)
    (key ha'.isOfSystem ha.isOfSystem fun i => (e i).symm)

end FurtherProofs.FloerNaturality

end
