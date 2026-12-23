import Canon.Lemmas.BandInsulator.LowValues
import Canon.Lemmas.KTheory.GradedPoint

/-!
# The group of graded bundles at a point

For the group of a real class acting on a point the group of classes of graded bundles is twisted
K-theory: `ℤ` for `s = 0, 4`, `ℤ/2` for `s = 1, 2` and zero otherwise.

## Main results

* `Supplements.moduleClasses_point_real`: the values for the real classes.
-/

noncomputable section

open AltlandZirnbauer KTheory FreeFermion

namespace Supplements

/-- **The phases of a real class at a point that graded bundles see** are all phases. -/
theorem moduleClasses_point_real {L : CartanLabel} {σ : LatticeSymmetry 0} {s : ZMod 8}
    (h : σ.IsProductWithClass L) (hs : L.degree = Sum.inl s) :
    ((s = 0 ∨ s = 4) → Nonempty (ModuleClasses σ.twist ≃+ ℤ)) ∧
      ((s = 1 ∨ s = 2) → Nonempty (ModuleClasses σ.twist ≃+ ZMod 2)) ∧
      ((s = 3 ∨ s = 5 ∨ s = 6 ∨ s = 7) → Subsingleton (ModuleClasses σ.twist)) := by
  have : Subsingleton σ.twist.space := ⟨fun (χ ψ : σ.translations →* Circle) =>
    MonoidHom.ext fun n => by
      rw [← σ.basis.apply_symm_apply n, Subsingleton.elim (σ.basis.symm n) 1, map_one, map_one,
        map_one]⟩
  obtain ⟨a, -⟩ := ModuleClasses.exists_addEquiv_point (τ := σ.twist)
  obtain ⟨b, -⟩ := TopologicalPhases.exists_addEquiv_karoubiK (σ := σ)
  obtain ⟨c⟩ := LatticeSymmetry.topologicalPhases_point_real σ h hs
  have e := a.trans (b.symm.trans c)
  refine ⟨fun hk => ((pointPhases_realClass s).1 hk).map e.trans,
    fun hk => ((pointPhases_realClass s).2.1 hk).map e.trans, fun hk => ?_⟩
  have := (pointPhases_realClass s).2.2 hk
  exact e.toEquiv.subsingleton

end Supplements

end
