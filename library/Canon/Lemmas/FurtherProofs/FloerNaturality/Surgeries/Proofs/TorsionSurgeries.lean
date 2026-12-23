/-
Surgeries of handlebodies on admissible multi-diagrams.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.ExchangeClasses
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.ReadExchanges
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.BodySurgeries
import Canon.Lemmas.FurtherProofs.FloerNaturality.TorsionPairs.Proofs.RationalWindings
import Canon.Lemmas.FurtherProofs.FloerNaturality.TorsionPairs.Proofs.TorsionExchanges

/-!
# Surgeries on admissible multi-diagrams

Let a surgery change the second of two handlebodies.  On an admissible multi-diagram the families of
circles of the three handlebodies make exchanges between torsion generators.

## Main results

* `FurtherProofs.FloerNaturality.IsSurgery.hasPairRelations`: the relations of rational classes.
* `FurtherProofs.FloerNaturality.IsSurgery.isTorsionExchange`: the exchanges.
-/

open Set Function Canon HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality Bruschlinsky
open FloerTheory.AbsoluteGrading FurtherProofs.InvolutiveCobordism
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

open BasedSurface

section Spans

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {n : ℕ} {z : S}
  {a b c : Fin n → Circle → S} (ha : IsAttachingFamily a z)
  {hb : IsAttachingFamily b z} {hc : IsAttachingFamily c z}

/-- Integral relations up to multiples give rational ones. -/
theorem hasPairRelations_systemSpan
    (h : ∀ L ∈ windingSpan (range (range ∘ b)), ∀ L' ∈ windingSpan (range (range ∘ c)),
      L + L' ∈ windingSpan (range (range ∘ a)) → ∃ k : ℤ, k ≠ 0 ∧
        ∃ M ∈ windingSpan (range (range ∘ b)) ⊓ windingSpan (range (range ∘ c)),
          k • L + M ∈ windingSpan (range (range ∘ a))) :
    HasPairRelations (systemSpan ℚ ha) (systemSpan ℚ hb) (systemSpan ℚ hc) := by
  intro x hx y hy hxy
  obtain ⟨k₁, h₁, L₁, hL₁, e₁⟩ := exists_rationalClass_eq_smul ha hx
  obtain ⟨k₂, h₂, L₂, hL₂, e₂⟩ := exists_rationalClass_eq_smul hb hy
  obtain ⟨k₃, h₃, L₃, hL₃, e₃⟩ := exists_rationalClass_eq_smul hc hxy
  have e₄ : (k₂ * k₃) • L₁ + (k₁ * k₃) • L₂ = (k₁ * k₂) • L₃ := rationalClass_injective <| by
    simp only [map_add, map_zsmul, e₁, e₂, e₃]
    module
  obtain ⟨k, hk, M, hM, hkM⟩ := h _ (Submodule.smul_mem _ (k₁ * k₃) hL₂) _
    (Submodule.smul_mem _ (-(k₁ * k₂)) hL₃) (by
      have e₅ : (k₁ * k₃) • L₂ + -(k₁ * k₂) • L₃ = -(k₂ * k₃) • L₁ := by
        rw [neg_smul, ← e₄]
        module
      exact e₅ ▸ Submodule.smul_mem _ _ hL₁)
  have hn : ((k₁ * k₂ * k₃ * k : ℤ) : ℚ) ≠ 0 := by
    exact_mod_cast mul_ne_zero (mul_ne_zero (mul_ne_zero h₁ h₂) h₃) hk
  have hB := add_mem (Submodule.smul_mem _ k (Submodule.smul_mem _ (k₁ * k₃) hL₂)) hM.1
  refine ⟨((k₁ * k₂ * k₃ * k : ℤ) : ℚ)⁻¹ • rationalClass (k • (k₁ * k₃) • L₂ + M),
    ⟨Submodule.smul_mem _ _ (rationalClass_mem_systemSpan ha hkM),
      Submodule.smul_mem _ _ (rationalClass_mem_systemSpan hb hB)⟩, ?_⟩
  have e₆ : x + ((k₁ * k₂ * k₃ * k : ℤ) : ℚ)⁻¹ • rationalClass (k • (k₁ * k₃) • L₂ + M) =
      ((k₁ * k₂ * k₃ * k : ℤ) : ℚ)⁻¹ • rationalClass (k • (k₁ * k₂) • L₃ + M) := by
    have e₇ : ((k₁ * k₂ * k₃ * k : ℤ) : ℚ) • x = rationalClass (k • (k₂ * k₃) • L₁) := by
      rw [map_zsmul, map_zsmul, e₁, Int.cast_smul_eq_zsmul]
      module
    rw [← inv_smul_smul₀ hn x, e₇, ← smul_add, ← map_add, ← e₄]
    congr 2
    module
  exact e₆ ▸ Submodule.smul_mem _ _ (rationalClass_mem_systemSpan hc (add_mem
    (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hL₃)) hM.2))

variable {F : BasedSurface} {V X X' : Body F} {d : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}

omit [RiemannSurface S] in
/-- The windings along circles of a handlebody are those that die in it. -/
theorem Body.IsReadBy.mem_windingSpan_iff (h : V.IsReadBy d a) {L : H1 S →ₗ[ℤ] ℤ} :
    L ∈ windingSpan (range (range ∘ a)) ↔
      L.comp (pullback (d.toHomeomorph : C(S, F))) ∈ V.windings := by
  constructor
  · intro hL
    obtain ⟨x, hx, hr⟩ := h
    have e : (range fun i => (x i).range) = range (range ∘ fun i => d ∘ a i) :=
      congrArg range (funext fun i => (hr i).trans (range_comp d (a i)).symm)
    rw [hx.isOfSystem.windings_eq, e]
    exact comp_pullback_mem_windingSpan d.toHomeomorph _ hL
  · intro hL
    have e : (L.comp (pullback (d.toHomeomorph : C(S, F)))).comp
        (pullback (d.symm.toHomeomorph : C(F, S))) = L :=
      LinearMap.ext fun u => congrArg L ((pullbackEquiv d.toHomeomorph).apply_symm_apply u)
    exact e ▸ h.comp_pullback_mem hL

/-- **Surgeries have relations between two handlebodies** only, read on a Riemann surface. -/
theorem IsSurgery.hasPairRelations (h : IsSurgery V X X') (hV : V.IsReadBy d a)
    (hX : X.IsReadBy d b) (hX' : X'.IsReadBy d c) :
    HasPairRelations (systemSpan ℚ ha) (systemSpan ℚ hb) (systemSpan ℚ hc) := by
  refine hasPairRelations_systemSpan ha fun L hL L' hL' hLL => ?_
  obtain ⟨k, hk, M, hM, hkM⟩ := h.exists_relation _ (hX.mem_windingSpan_iff.1 hL) _
    (hX'.mem_windingSpan_iff.1 hL') (hV.mem_windingSpan_iff.1 hLL)
  obtain ⟨M, rfl⟩ : ∃ M₀ : H1 S →ₗ[ℤ] ℤ, M₀.comp (pullback (d.toHomeomorph : C(S, F))) = M :=
    ⟨M.comp (pullback (d.symm.toHomeomorph : C(F, S))), LinearMap.ext fun u =>
      congrArg M ((pullbackEquiv d.toHomeomorph).symm_apply_apply u)⟩
  exact ⟨k, hk, M, ⟨hX.mem_windingSpan_iff.2 hM.1, hX'.mem_windingSpan_iff.2 hM.2⟩,
    hV.mem_windingSpan_iff.2 hkM⟩

end Spans

variable {F : BasedSurface} {N : ℕ} {D : MultiDiagram N} {m : Fin D.k}
  {d : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {σ : Fin N → Fin 3}

/-- The circles of one of three handlebodies. -/
theorem isReadBy_of_mem {W : Fin 3 → Body F} (hσ : ∀ a, (W (σ a)).IsReadBy d (D.curve a))
    (i : Fin 3) : ∀ a ∈ σ ⁻¹' {i}, (W i).IsReadBy d (D.curve a) :=
  fun a ha => mem_singleton_iff.1 (mem_preimage.1 ha) ▸ hσ a

variable {V X X' : Body F} (h : IsSurgery V X X')
include h

/-- **Surgeries make exchanges** between the torsion generators of an admissible multi-diagram. -/
theorem IsSurgery.isTorsionExchange (hk : D.k = 1) (hadm : D.IsAdmissible)
    (hd : F.IsReadOn (D.w m) d)
    (hσ : ∀ a, ((![V, X, X'] : Fin 3 → Body F) (σ a)).IsReadBy d (D.curve a)) :
    IsTorsionExchange D m (σ ⁻¹' {0}) (σ ⁻¹' {1}) (σ ⁻¹' {2}) := by
  have key := isReadBy_of_mem hσ
  have hne : ∀ {i j : Fin 3}, i ≠ j → ∀ a ∈ σ ⁻¹' {i}, ∀ b ∈ σ ⁻¹' {j}, a ≠ b := by
    rintro i j hij a ha _ hb rfl
    exact hij (ha.symm.trans hb)
  have hrel : ∀ i, ∀ a ∈ σ ⁻¹' {i}, ∀ b ∈ σ ⁻¹' {i},
      AreEquivalentFamilies (D.w m) (D.curve a) (D.curve b) := fun i a ha b hb =>
    (key i a ha).areEquivalentFamilies (key i b hb) hd (D.curve_isSmoothEmbedding a)
      (D.curve_isSmoothEmbedding b)
  exact ⟨hk, hadm, hne (by decide), hne (by decide), hne (by decide), hrel 0, hrel 1, hrel 2,
    fun a ha b hb b' hb' => h.hasPairRelations _ (key 0 a ha) (key 1 b hb) (key 2 b' hb')⟩

end FurtherProofs.FloerNaturality
