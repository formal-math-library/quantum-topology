import Canon.Lemmas.FurtherTheorems.TangleCobordism.Assembly.Proofs.Proportional
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Classes
import Canon.Lemmas.FurtherTheorems.TangleCobordism.ClosedMorphism
import Canon.Lemmas.FurtherTheorems.TangleCobordism.MorphismSums
import Canon.Lemmas.FurtherTheorems.TangleCobordism.NullMorphism

/-!
# Morphisms of tangle diagrams with one class on closed diagrams

A morphism between the complexes of two marked tangle diagrams is determined, up to nonzero rational
factors, by the class of its extension to the diagrams closed by the mirror image of the first one.

## Main results

* `FurtherTheorems.TangleCobordism.exists_smul_eq_smul_of_hasClass`.
-/

open CategoryTheory KhovanovRozansky FurtherTheorems.TangleMovie

noncomputable section

namespace FurtherTheorems.TangleCobordism

variable {a b n : ℕ} {ε : Fin a ⊕ Fin b → Bool} {X Y : Σ P : Diagram.PD, P.Orientation}
  {D₀ D₁ : MarkedCode ε} {m : LinkMarking X} {m' : LinkMarking Y} {c : ClosureDatum D₀ D₀ m}
  {c' : ClosureDatum D₀ D₁ m'} {s : ZMod 2 × ℤ} {f f' : D₀.Chain n →ₗ[ℚ] D₁.Chain n}
  {F F' : m.Chain n →ₗ[ℚ] m'.Chain n}

/-- **Uniqueness**: two morphisms of the complexes of marked tangle diagrams whose extensions to the
closed diagrams have one class are equal in `K_w` up to nonzero factors. -/
theorem exists_smul_eq_smul_of_hasClass (hm : ∀ l, 0 < m.loopMarks l)
    (hm' : ∀ l, 0 < m'.loopMarks l) (hf : IsMorphism (chainParity D₀ D₁ s) (-s.2) f)
    (hf' : IsMorphism (chainParity D₀ D₁ s) (-s.2) f') (hF : c.Extends c' f F)
    (hF' : c.Extends c' f' F') {Φ : homologyObject n X ⟶ homologyObject n Y} (h : HasClass F Φ)
    (h' : HasClass F' Φ) {φ φ' : ShiftedHom (D₀.complex n) (D₁.complex n) s} (hφ : IsClass φ f)
    (hφ' : IsClass φ' f') : ∃ k l : ℤ, k ≠ 0 ∧ l ≠ 0 ∧ k • φ = l • φ' := by
  obtain ⟨u, hu, H⟩ := h.exists_represents_sub h' (hF.isChainMap hf) (hF'.isChainMap hf')
  have hg : IsMorphism (chainParity D₀ D₁ s) (-s.2) (f' + (-u) • f) := hf'.add (hf.smul _)
  have hG : c.Extends c' (f' + (-u) • f) (F' + (-u) • F) := hF'.add (hF.smul _)
  have hn : IsNullMorphism (chainParity D₀ D₁ s) (-s.2) (f' + (-u) • f) :=
    hg.isNullMorphism hm' hG (hG.isChainMap hg) fun e i j v hv => by
      obtain ⟨z, hz⟩ := exists_represents (hv.forget hm)
      have e' : (F' + (-u) • F) v = (F' - u • F) v := by
        rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
          neg_smul, sub_eq_add_neg]
      exact e' ▸ H e i j v z ⟨hv.1, hv.2.1, hv.2.2, hz⟩
  refine ⟨u.num, u.den, Rat.num_ne_zero.2 hu, mod_cast u.den_nz,
    smul_eq_smul_of_isClass hφ hφ' ?_⟩
  have e : (u.num • f - (u.den : ℤ) • f' : D₀.Chain n →ₗ[ℚ] D₁.Chain n) =
      (-(u.den : ℚ)) • (f' + (-u) • f) := LinearMap.ext fun v => by
    show u.num • f v - (u.den : ℤ) • f' v = (-(u.den : ℚ)) • (f' v + (-u) • f v)
    rw [smul_add, smul_smul, neg_mul_neg, Rat.den_mul_eq_num, neg_smul, ← Int.cast_smul_eq_zsmul ℚ,
      ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast, sub_eq_neg_add]
  exact e ▸ hn.smul _

end FurtherTheorems.TangleCobordism
