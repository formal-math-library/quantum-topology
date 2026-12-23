import Canon.Lemmas.KhovanovRozansky.EquivalenceUnique

/-!
# Composites of induced maps of link homology

A composite of morphisms of marked complexes induces the composite of the maps that they induce on
link homology, and the identity induces the identity.

## Main results

* `FurtherTheorems.TangleCobordism.induces_comp`, `FurtherTheorems.TangleCobordism.induces_id`.
-/

noncomputable section

open KhovanovRozansky KhovanovRozansky.DiscMatching
open scoped DirectSum

namespace FurtherTheorems.TangleCobordism

variable {X Y Z : Σ P : Diagram.PD, P.Orientation} {n : ℕ} {p p' : ZMod 2} {m : LinkMarking X}
  {m' : LinkMarking Y} {m'' : LinkMarking Z}
  {P : m.Position ≃. m'.Position} {M : m.MarkVar ≃. m'.MarkVar}
  {P' : m'.Position ≃. m''.Position} {M' : m'.MarkVar ≃. m''.MarkVar}
  {P'' : m.Position ≃. m''.Position} {M'' : m.MarkVar ≃. m''.MarkVar}

/-- A composite of morphisms induces the composite of the induced maps. -/
theorem induces_comp {g : m.Chain n →ₗ[ℚ] m'.Chain n} {g' : m'.Chain n →ₗ[ℚ] m''.Chain n}
    {φ : (⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n X.1 X.2 a.1 a.2)) →ₗ[ℚ]
      ⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n Y.1 Y.2 a.1 a.2)}
    {ψ : (⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n Y.1 Y.2 a.1 a.2)) →ₗ[ℚ]
      ⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n Z.1 Z.2 a.1 a.2)}
    (hφ : Induces (X := X) (Y := Y) ⟨m, m', P, M⟩ n p 0 0 g φ)
    (hψ : Induces (X := Y) (Y := Z) ⟨m', m'', P', M'⟩ n p' 0 0 g' ψ)
    (hg : m.IsChainMap n m'' (p + p') 0 0 (g' ∘ₗ g)) :
    Induces (X := X) (Y := Z) ⟨m, m'', P'', M''⟩ n (p + p') 0 0 (g' ∘ₗ g) (ψ ∘ₗ φ) := by
  refine induces_zero_iff.2 ⟨hg, fun ε i j v z hv => ?_⟩
  rw [add_zero j]
  have h := (induces_zero_iff.1 hφ).2 ε i j v z hv
  rw [add_zero j] at h
  obtain ⟨z', e, r⟩ := h
  have hc := isCycle_map hφ.1 ⟨hv.1, hv.2.1, hv.2.2.1⟩
  rw [add_zero j] at hc
  have h' := (induces_zero_iff.1 hψ).2 (ε + p) i j (g v) z' ⟨hc.1, hc.2.1, hc.2.2, r⟩
  rw [add_zero j] at h'
  obtain ⟨z'', e', r'⟩ := h'
  exact ⟨z'', by rw [LinearMap.comp_apply, e, e'], by rwa [add_assoc] at r'⟩

/-- The identity is a morphism. -/
theorem isChainMap_id : m.IsChainMap n m 0 0 0 LinearMap.id :=
  ⟨0, fun ε i j v hv => by rwa [add_zero, add_zero, add_zero],
    fun ε i j v _ γ a ha => by simp at ha, fun v => by simp [MatrixFactorization.paritySign],
    fun v => by simp⟩

/-- The identity induces the identity. -/
theorem induces_id {Q : m.Position ≃. m.Position} {N : m.MarkVar ≃. m.MarkVar} :
    Induces (X := X) (Y := X) ⟨m, m, Q, N⟩ n 0 0 0 LinearMap.id LinearMap.id := by
  refine induces_zero_iff.2 ⟨isChainMap_id, fun ε i j v z hv => ?_⟩
  rw [add_zero j, add_zero ε]
  exact ⟨z, rfl, hv.2.2.2⟩

end FurtherTheorems.TangleCobordism
