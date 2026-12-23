/-
The rigidity of the moduli space of flat SU(n)-connections.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Assembly.Interface
import Canon.Lemmas.FurtherTheory.Faithful.Rigidity.InvariantField

/-!
# The rigidity of the moduli space

A first order operator on the sections of a power of the prequantum line bundle that keeps sections
holomorphic and commutes with the lifts of the twists is a scalar on the holomorphic sections, when
all classes are irreducible, the moduli space is connected and has holomorphic coordinates, and no
holomorphic vector field but zero is invariant under the twists.

## Main results

* `FurtherTheory.Faithful.HasNoInvariantField.exists_scalar`: the operators are scalars;
* `FurtherTheory.Faithful.isRigid`: the moduli space is rigid.
-/

open FlatConnection QuantumRep.SUn
open scoped Manifold ContDiff MatrixGroups Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d}

/-- **First order operators are scalars** on the holomorphic sections when they commute with the
lifts of the twists. -/
theorem HasNoInvariantField.exists_scalar [CompactSpace (irreducibleModuli g n d)]
    [PreconnectedSpace (irreducibleModuli g n d)] {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    {hh : IsTeichmullerPoint h} (hQ : HasNoInvariantField Q hh)
    (hJ : letI := Q.charted
      ∀ m, HasHolomorphicFunctionsAt (𝓡 (moduliDim g n)) (Q.complexStructure h hh) m)
    (hlift : ∀ χ : Fin g × Fin 2 → ZMod n, Nonempty (Q.BundleLift (QuantumModuli.IsTwist χ)))
    {k : ℕ+} {D : (IrrTotal Q → ℂ) → IrrTotal Q → ℂ}
    (hD : letI := Q.charted; (moduliLine Q h hh k).IsFirstOrder D)
    (hDΨ : ∀ (χ : Fin g × Fin 2 → ZMod n) (Ψ : Q.BundleLift (QuantumModuli.IsTwist χ)),
      ∀ s ∈ Q.smoothSections k, D (s ∘ Ψ.restrict) = D s ∘ Ψ.restrict) :
    ∃ a : ℂ, ∀ s ∈ Q.verlindeFibre k h hh, D s = a • s := by
  let := Q.charted
  have := Q.isManifold
  have : T2Space (SpecialUnitaryModuli g n d) := t2Space_moduli
  obtain ⟨a, ha⟩ := hD.exists_scalar hJ (hQ.isFieldOf_zero hJ hlift hD hDΨ)
  exact ⟨a, fun s hs => funext fun p =>
    ha (Q.projIrr p) s hs.1 (.of_forall fun _ q _ => hs.2.1 q) p rfl⟩

/-- **The moduli space is rigid.** -/
theorem isRigid [CompactSpace (irreducibleModuli g n d)]
    [PreconnectedSpace (irreducibleModuli g n d)]
    (hQ : ∀ (h : SurfaceGroupExtension g →* SL(2, ℝ)) (hh : IsTeichmullerPoint h),
      HasNoInvariantField Q hh)
    (hJ : letI := Q.charted
      ∀ (h : SurfaceGroupExtension g →* SL(2, ℝ)) (hh : IsTeichmullerPoint h) (m),
        HasHolomorphicFunctionsAt (𝓡 (moduliDim g n)) (Q.complexStructure h hh) m)
    (hlift : ∀ χ : Fin g × Fin 2 → ZMod n, Nonempty (Q.BundleLift (QuantumModuli.IsTwist χ)))
    (k : ℕ+) : IsRigid Q k := fun h hh _ _ hol hDΨ hD =>
  (hQ h hh).exists_scalar (hJ h hh) hlift (isFirstOrder_moduliLine hh hol hD) hDΨ

end FurtherTheory.Faithful

end
