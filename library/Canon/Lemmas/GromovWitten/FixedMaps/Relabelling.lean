/-
Moduli spaces of stable curves whose marked points are numbered anew.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.BoundaryPoints
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.RelabelIntegral

/-!
# Relabelling

The spaces of stable curves with as many marked points are homeomorphic: a bijection of the numbers
of the marked points relabels every curve.

## Main definitions

* `GromovWitten.FixedMaps.relabelModuli`

## Main results

* `GromovWitten.FixedMaps.relabelModuli_mk_eq_iff`
-/

open Function Set StableMappingClass.Moduli StableMappingClass.Recon
open scoped Manifold

noncomputable section

namespace GromovWitten.FixedMaps

open StableNodalCurve (Moduli)

variable {g g' n n' : ℕ}

/-- The homeomorphism of moduli spaces that gives the marked point number `x` the number `σ x`. -/
def relabelModuli (hg : g = g') (σ : Fin n ≃ Fin n') : Moduli g n ≃ₜ Moduli g' n' := by
  subst hg
  obtain rfl := Fin.equiv_iff_eq.1 ⟨σ⟩
  exact relabelHomeomorph g σ

/-- **What relabelling does**: two curves correspond if there is an isomorphism of them that takes
the marked point number `x` to the one of number `σ x`. -/
theorem relabelModuli_mk_eq_iff (hg : g = g') (σ : Fin n ≃ Fin n') {C : StableNodalCurve g n}
    {D : StableNodalCurve g' n'} : relabelModuli hg σ (.mk C) = .mk D ↔
      ∃ φ : RiemannSurface.Biholomorph C.carrier D.carrier,
        Sym2.map φ.toEquiv '' C.nodePairs = D.nodePairs ∧
          ∀ x, D.mark (σ x) = φ.toEquiv (C.mark x) := by
  subst hg
  obtain rfl := Fin.equiv_iff_eq.1 ⟨σ⟩
  have key {D' : StableNodalCurve g n} (φ : RiemannSurface.Biholomorph C.carrier D'.carrier)
      (h : Sym2.map φ.toEquiv '' C.nodePairs = D'.nodePairs)
      (hm : ∀ x, D'.mark (σ x) = φ.toEquiv (C.mark x)) :
      relabelModuli rfl σ (.mk C) = .mk D' := by
    refine relabelMap_eq ⟨fun p => .inl ⟨σ p.2, ?_⟩, fun _ => φ.toEquiv, fun _ =>
      ⟨φ.mdifferentiable_toFun, (biholHomeomorph φ).isOpenEmbedding⟩, ?_, ?_, fun x => ?_⟩
    · exact Sigma.ext rfl (heq_of_eq (σ.symm_apply_apply _))
    · exact ⟨fun p q hpq => Sigma.ext rfl (heq_of_eq (φ.toEquiv.injective hpq)),
        fun y => ⟨⟨(), φ.toEquiv.symm y⟩, φ.toEquiv.apply_symm_apply y⟩⟩
    · rw [image_empty, union_empty, iUnion_const, h]
    · exact (congrArg D'.mark (σ.apply_symm_apply x)).symm.trans (hm _)
  refine ⟨fun h => ?_, fun ⟨φ, h, hm⟩ => key φ h hm⟩
  obtain ⟨D', φ, h', hm, -⟩ := exists_relabelled C σ.symm
  obtain ⟨ψ, hψ⟩ := mk_eq_mk_iff.1 ((key φ h' fun x => by
    rw [hm, Equiv.symm_apply_apply]).symm.trans h)
  refine ⟨biholTrans φ ψ, ?_, fun x => ?_⟩
  · rw [← hψ.1, ← h', ← image_comp]
    exact congrArg (· '' _) (funext fun z => by rw [comp_apply, Sym2.map_map]; rfl)
  · rw [hψ.2, hm, Equiv.symm_apply_apply]
    rfl

end GromovWitten.FixedMaps
