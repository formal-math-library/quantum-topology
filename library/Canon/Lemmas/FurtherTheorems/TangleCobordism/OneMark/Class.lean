import Canon.Lemmas.KhovanovRozansky.InsideEquivalence
import Canon.Lemmas.KhovanovRozansky.MorseUnique
import Canon.Lemmas.FurtherTheorems.TangleCobordism.OneMark.ArcEndomorphism
import Canon.Lemmas.FurtherTheorems.TangleCobordism.OneMark.Composition

/-!
# Morphisms inside a disc with one arc on one side

Two markings of one link diagram agree outside a disc, where the first has one arc inside and
nothing else.  If some morphism inside the disc induces a nonzero multiple of the identity on link
homology, then every morphism inside the disc in the other direction induces a multiple of the
identity.

## Main results

* `FurtherTheorems.TangleCobordism.exists_eq_smul_id_of_isInsideMap_symm`.
-/

noncomputable section

open KhovanovRozansky KhovanovRozansky.DiscMatching
open scoped DirectSum

namespace FurtherTheorems.TangleCobordism

variable {X : Σ P : Diagram.PD, P.Orientation} {n : ℕ} {m m' : LinkMarking X}
  {P : m.Position ≃. m'.Position} {M : m.MarkVar ≃. m'.MarkVar} {a : Fin m.linkArcs.length}

/-- **Morphisms onto the side with one arc** induce multiples of the identity, if some morphism from
that side inside the disc induces a nonzero one. -/
theorem exists_eq_smul_id_of_isInsideMap_symm (hm : ∀ l, 0 < m.loopMarks l)
    (hk : ∀ r r', r' ∈ P r → m.kind r = m'.kind r') (hM : ∀ x, M x ≠ none)
    (hP : ∀ r, r ≠ .inr (.inl a) → P r ≠ none) {g₀ : m.Chain n →ₗ[ℚ] m'.Chain n}
    (hg₀ : IsInsideMap (X := X) (Y := X) ⟨m, m', P, M⟩ n 0 0 0 g₀) {ε : ℚ} (hε : ε ≠ 0)
    (hi : Induces (X := X) (Y := X) ⟨m, m', P, M⟩ n 0 0 0 g₀ (ε • LinearMap.id))
    {h : m'.Chain n →ₗ[ℚ] m.Chain n}
    (hh : IsInsideMap (X := X) (Y := X) ⟨m', m, P.symm, M.symm⟩ n 0 0 0 h)
    {φ : (⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n X.1 X.2 a.1 a.2)) →ₗ[ℚ]
      ⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n X.1 X.2 a.1 a.2)}
    (hφ : Induces (X := X) (Y := X) ⟨m', m, P.symm, M.symm⟩ n 0 0 0 h φ) :
    ∃ c : ℚ, φ = c • LinearMap.id := by
  have hT := isInsideMap_comp (passesThrough_symm hk) hg₀ hh
  have e₁ := induces_comp (P'' := P.trans P.symm) (M'' := M.trans M.symm) hi hφ hT.isChainMap
  rw [add_zero (0 : ZMod 2)] at hT e₁
  obtain ⟨c, hc⟩ := exists_eq_smul_id (a := a)
    (fun x => by
      obtain ⟨x', hx'⟩ := Option.ne_none_iff_exists'.1 (hM x)
      exact (PEquiv.mem_trans _ _ _ _).2 ⟨x', hx', M.mem_iff_mem.2 hx'⟩)
    (fun r hr => mem_trans_symm (hP r hr)) hT
  rw [hc] at e₁
  refine ⟨ε⁻¹ * c, ?_⟩
  rw [mul_smul, ← Induces.eq hm e₁ (induces_id.smul c e₁.1), LinearMap.comp_smul, LinearMap.comp_id,
    smul_smul, inv_mul_cancel₀ hε, one_smul]

end FurtherTheorems.TangleCobordism
