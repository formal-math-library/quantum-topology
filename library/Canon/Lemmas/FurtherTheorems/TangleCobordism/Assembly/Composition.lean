import Canon.Lemmas.KhovanovRozansky.EquivalenceUnique

/-!
# Composites of morphisms of marked complexes

Morphisms of the complexes of marked link diagrams, of any parity and internal degree, compose, and
a composite induces the composite of the induced maps of link homology.

## Main results

* `FurtherTheorems.TangleCobordism.isChainMap_comp`: composites of morphisms.
* `FurtherTheorems.TangleCobordism.induces_comp_shift`: the maps that they induce.
-/

open KhovanovRozansky KhovanovRozansky.DiscMatching MatrixFactorization
open scoped DirectSum

namespace FurtherTheorems.TangleCobordism

variable {X Y Z : Σ P : Diagram.PD, P.Orientation} {n : ℕ} {p p' : ZMod 2} {q q' : ℤ}
  {m : LinkMarking X} {m' : LinkMarking Y} {m'' : LinkMarking Z}

/-- A composite of morphisms of marked complexes is one. -/
theorem isChainMap_comp {f : m.Chain n →ₗ[ℚ] m'.Chain n} {g : m'.Chain n →ₗ[ℚ] m''.Chain n}
    (hf : m.IsChainMap n m' p 0 q f) (hg : m'.IsChainMap n m'' p' 0 q' g) :
    m.IsChainMap n m'' (p + p') 0 (q + q') (g ∘ₗ f) := by
  obtain ⟨K, f₁, K₁, f₂, f₃⟩ := hf
  obtain ⟨J, g₁, J₁, g₂, g₃⟩ := hg
  simp only [Int.negOnePow_zero, Units.val_one, one_smul] at f₃ g₃
  refine ⟨paritySign p' • (g ∘ₗ K) + J ∘ₗ f, ?_, ?_, fun v => ?_, fun v => ?_⟩
  · have := isHomogeneous_comp (P := ⊥) (M := ⊥) (P' := ⊥) (M' := ⊥) (P'' := ⊥) (M'' := ⊥) f₁ g₁
    rwa [add_zero] at this
  · refine isHomogeneous_add (P := ⊥) (M := ⊥) (isHomogeneous_zsmul _ ?_) ?_
    · have := isHomogeneous_comp (P := ⊥) (M := ⊥) (P' := ⊥) (M' := ⊥) (P'' := ⊥) (M'' := ⊥) K₁ g₁
      rwa [show p + 1 + p' = p + p' + 1 by ring, add_zero,
        show q - (n + 1) + q' = q + q' - (n + 1) by ring] at this
    · have := isHomogeneous_comp (P := ⊥) (M := ⊥) (P' := ⊥) (M' := ⊥) (P'' := ⊥) (M'' := ⊥) f₁ J₁
      rwa [← add_assoc, zero_add, ← add_sub_assoc] at this
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, g₂, f₂, map_zsmul, smul_smul,
      MatrixFactorization.paritySign_add, mul_comm]
  · have hd : g (m'.factorDifferential n (K v)) =
        paritySign p' • m''.factorDifferential n (g (K v)) := by
      rw [g₂, smul_smul]
      rcases paritySign_eq_one_or p' with hs | hs <;> simp [hs]
    have hK := congrArg g (f₃ v)
    have hJ := g₃ (f v)
    rw [map_sub, map_add, hd, map_zsmul] at hK
    rw [f₂, map_zsmul] at hJ
    have e := congrArg₂ (· + ·) hJ hK
    simp only [Int.negOnePow_zero, Units.val_one, one_smul, LinearMap.comp_apply,
      LinearMap.add_apply, LinearMap.smul_apply, map_add, map_zsmul,
      MatrixFactorization.paritySign_add]
    rw [sub_add_sub_cancel] at e
    rw [e]
    generalize m''.factorDifferential n (J (f v)) = a₁
    generalize J (f (m.factorDifferential n v)) = a₂
    generalize m''.factorDifferential n (g (K v)) = a₃
    generalize g (K (m.factorDifferential n v)) = a₄
    rcases paritySign_eq_one_or p with hs | hs <;> rcases paritySign_eq_one_or p' with hs' | hs' <;>
      simp only [hs, hs', one_smul, neg_smul, smul_add, smul_neg, mul_one, mul_neg, neg_neg] <;>
      abel

/-- A composite of morphisms induces the composite of the induced maps. -/
theorem induces_comp_shift {P : m.Position ≃. m'.Position} {M : m.MarkVar ≃. m'.MarkVar}
    {P' : m'.Position ≃. m''.Position} {M' : m'.MarkVar ≃. m''.MarkVar}
    {P'' : m.Position ≃. m''.Position} {M'' : m.MarkVar ≃. m''.MarkVar}
    {f : m.Chain n →ₗ[ℚ] m'.Chain n} {g : m'.Chain n →ₗ[ℚ] m''.Chain n}
    {φ : (⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n X.1 X.2 a.1 a.2)) →ₗ[ℚ]
      ⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n Y.1 Y.2 a.1 a.2)}
    {ψ : (⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n Y.1 Y.2 a.1 a.2)) →ₗ[ℚ]
      ⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n Z.1 Z.2 a.1 a.2)}
    (hφ : Induces (X := X) (Y := Y) ⟨m, m', P, M⟩ n p 0 q f φ)
    (hψ : Induces (X := Y) (Y := Z) ⟨m', m'', P', M'⟩ n p' 0 q' g ψ) :
    Induces (X := X) (Y := Z) ⟨m, m'', P'', M''⟩ n (p + p') 0 (q + q') (g ∘ₗ f) (ψ ∘ₗ φ) := by
  refine induces_zero_iff.2 ⟨isChainMap_comp hφ.1 hψ.1, fun ε i j v z hv => ?_⟩
  obtain ⟨z', e, r⟩ := (induces_zero_iff.1 hφ).2 ε i j v z hv
  have hc := isCycle_map hφ.1 ⟨hv.1, hv.2.1, hv.2.2.1⟩
  obtain ⟨z'', e', r'⟩ := (induces_zero_iff.1 hψ).2 (ε + p) i (j + q) (f v) z'
    ⟨hc.1, hc.2.1, hc.2.2, r⟩
  rw [← add_assoc, ← add_assoc]
  exact ⟨z'', by rw [LinearMap.comp_apply, e, e'], r'⟩

end FurtherTheorems.TangleCobordism
