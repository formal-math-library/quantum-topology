/-
The trivial module of a quantum group is integrable.
-/
import Canon.StandardForms.CanonicalBasis
import Canon.Lemmas.QuantumGroup.SmallModules

/-!
# The trivial module

* `Published3.CrystalBase.isIntegrable_trivial`: the trivial module of a quantum group over `ℚ(q)`
  is integrable.
-/

namespace Published3.CrystalBase

open QuantumGroup StandardForms.CanonicalBasis

/-- The trivial module of a quantum group over `ℚ(q)` is integrable. -/
theorem isIntegrable_trivial {I Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
    (R : LatticeDatum C Λ) :
    IsIntegrable R
      (RepModule (Uq.scalarRep (RatFunc ℚ) (Uq.trivialHom (genericParameter ℚ) R))) where
  typeOne := eq_top_iff.mpr fun v _ => Submodule.subset_span ⟨0, fun i => by simp, fun μ => by
    obtain ⟨x, rfl⟩ := (RepModule.of _).surjective v
    simp⟩
  nilpotent_E i v := ⟨1, by
    obtain ⟨x, rfl⟩ := (RepModule.of _).surjective v
    simp⟩
  nilpotent_F i v := ⟨1, by
    obtain ⟨x, rfl⟩ := (RepModule.of _).surjective v
    simp⟩

end Published3.CrystalBase
