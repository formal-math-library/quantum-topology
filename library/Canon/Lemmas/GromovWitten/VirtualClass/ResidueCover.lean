/-
The space of stable maps to the sphere is everywhere the zeros of residues.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.ActionContinuous
import Canon.Lemmas.GromovWitten.VirtualClass.ResidueChart

/-!
# Residues near every stable map

Every stable map of genus `g` and positive degree `d` to the sphere is unramified over `∞` after a
Möbius transformation.  So the space of stable maps is near every point the set of zeros of the
residues, up to the numbering of the poles, if `2 < 2 g + d`.

## Main results

* `GromovWitten.exists_isQuotientMap_residueChart_of_mem`
-/

open OnePoint Set Topology

noncomputable section

namespace GromovWitten

open FixedMaps

variable {g d r N : ℕ} {z : ∀ C : StableNodalCurve g d, Fin d → C.carrier → ℂ}

/-- **Near every stable map** the space of stable maps is the set of zeros of the residues, up to the
numbering of the poles. -/
theorem exists_isQuotientMap_residueChart_of_mem (hg : 2 < 2 * g + d)
    (hz : IsMarkCoordinates (N + 1) z) (hN : 1 ≤ N) (hr : r + 2 = 2 * g + 2 * d) (hd : 0 < d)
    (m : StableMap.Moduli g 0 d) :
    ∃ (U : Set (StableMap.Moduli g 0 d)) (G : (residueChart hg hz hN hr).zeros → U),
      IsOpen U ∧ m ∈ U ∧ IsQuotientMap G ∧
        ∀ {C} (v : (residueChart hg hz hN hr).bundle.fibre C) hv y, G ⟨.mk v, hv⟩ = G y ↔
          ∃ σ, y.1 = .mk (C := relabelMarks σ C)
            (relabelPolar (σ := σ) (fun _ => rfl) v.1, v.2) := by
  obtain ⟨A, hA⟩ := StableMap.Moduli.exists_infty_notMem_branchPoints hd m
  obtain ⟨G, hG, -, h⟩ := exists_isQuotientMap_residueChart hg hz hN hr hd
  have := StableMap.continuousSMul_gl (g := g) (n := 0) hd
  let e : {m : StableMap.Moduli g 0 d // ∞ ∉ (A • m).branchPoints} ≃ₜ
      {m : StableMap.Moduli g 0 d // ∞ ∉ m.branchPoints} :=
    (Homeomorph.smul A).subtype fun _ => Iff.rfl
  exact ⟨{m | ∞ ∉ (A • m).branchPoints}, e.symm ∘ G,
    (StableMap.Moduli.isOpen_setOf_notMem_branchPoints hd ∞).preimage (continuous_const_smul A), hA,
    e.symm.isQuotientMap.comp hG, fun v hv y => e.symm.injective.eq_iff.trans (h v hv y)⟩

end GromovWitten
