/-
The mapping classes act on the moduli space by symplectomorphisms.
-/
import Canon.FurtherTheory.Symplectomorphism
import Canon.Lemmas.FurtherTheory.Faithful.ComplexStructure.Quantum
import Canon.Lemmas.Supplements.QuantumRep.AtiyahBottForm

/-!
# The mapping classes act by symplectomorphisms

An automorphism of the extended surface group that fixes its centre acts on the moduli space of flat
connections by a homeomorphism, which restricts to a symplectomorphism of the irreducible locus.

## Main result

* `FurtherTheory.Faithful.exists_isSymplectomorphism`
-/

open FlatConnection QuantumRep.SUn
open scoped Manifold ContDiff

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n}

/-- **The mapping classes act on the moduli space by symplectomorphisms.** -/
theorem exists_isSymplectomorphism [hg : Fact (2 ≤ g)] (α : SurfaceGroupExtension.centreAut g) :
    IsHomeomorph (fun x : SpecialUnitaryModuli g n d => α • x) ∧
      ∃ f : irreducibleModuli g n d → irreducibleModuli g n d, (∀ m, (f m).1 = α • m.1) ∧
        IsSymplectomorphism (I := 𝓡 (moduliDim g n)) (I' := 𝓡 (moduliDim g n))
          (atiyahBottForm n d) (atiyahBottForm n d) f := by
  have hA : IsModuliAtlas g n d := (moduliAtlas hg.out n d).2.2
  have hg0 : 0 < g := two_pos.trans_le hg.out
  have hΩ : IsAtiyahBottForm 1 (moduliForm hg.out n d).1 := fun γ γ' hγ hγ' h =>
    ((moduliForm hg.out n d).2.2 γ γ' hγ hγ' h).trans (one_mul _).symm
  rw [show atiyahBottForm n d = (moduliForm hg.out n d).1 from
    funext Supplements.atiyahBottForm_eq]
  refine ⟨isHomeomorph_smul α, precompModuli α⁻¹, fun m => ?_, (moduliForm hg.out n d).2.1,
    hA.exists_diffeomorph hg0 _, hΩ.apply_mfderiv_precompModuli hA hg0 _⟩
  show (α⁻¹)⁻¹ • m.1 = α • m.1
  rw [inv_inv]

end FurtherTheory.Faithful
