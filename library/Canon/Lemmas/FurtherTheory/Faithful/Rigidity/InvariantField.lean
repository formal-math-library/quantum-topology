/-
Holomorphic vector fields on the irreducible locus that the twists preserve.
-/
import Canon.Lemmas.FurtherTheory.Faithful.ComplexStructure.Twist
import Canon.Lemmas.FurtherTheory.Faithful.Rigidity.Operator

/-!
# Holomorphic vector fields that are invariant under the twists

The twists by characters are holomorphic maps of the irreducible locus with lifts to the line
bundle.  A first order operator that commutes with the lifts has an invariant vector field, so it
has vector field zero when there are no such fields but zero.

## Main definition

* `FurtherTheory.Faithful.HasNoInvariantField`

## Main results

* `FurtherTheory.Faithful.isHolomorphicSelfMap_twistModuli`: the twists are holomorphic;
* `FurtherTheory.Faithful.HasNoInvariantField.isFieldOf_zero`: the operators.
-/

open Filter FlatConnection Function QuantumRep.SUn Set
open scoped Manifold ContDiff MatrixGroups Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n} (Q : QuantumModuli g n d)
  {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h)

/-- For the complex structure of the point `h` of Teichmüller space the only holomorphic vector
field on the irreducible locus that is invariant under the twists is zero. -/
def HasNoInvariantField : Prop :=
  letI := Q.charted
  ∀ X : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)),
    IsHolomorphicField (𝓡 (moduliDim g n)) (Q.complexStructure h hh) X →
      (∀ χ m, dSelf (𝓡 (moduliDim g n)) (twistModuli χ) m (X m) = X (twistModuli χ m)) → X = 0

/-- The twists are holomorphic. -/
theorem isHolomorphicSelfMap_twistModuli (χ : Fin g × Fin 2 → ZMod n) :
    letI := Q.charted
    IsHolomorphicSelfMap (𝓡 (moduliDim g n)) (Q.complexStructure h hh) (twistModuli χ) := by
  let := Q.charted
  have := Q.isManifold
  have hg := two_pos.trans_le Q.two_le_genus
  have hχ : ContMDiff (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)) ∞
      (twistModuli χ : irreducibleModuli g n d → irreducibleModuli g n d) :=
    IsModuliAtlas.contMDiff_twistModuli χ Q.smooth_iff hg
  exact ⟨hχ, fun m v => isRotationBy_twist χ hh (hχ.mdifferentiable (by simp) m) (fun γ hγ =>
    (IsModuliAtlas.contMDiffAt_toModuli Q.smooth_iff hg
      (isSmoothRepCurve_iff.1 hγ 0)).mdifferentiableAt (by simp))
    (Q.complexStructureData h hh _).2 (Q.complexStructureData h hh _).2 v⟩

variable {Q hh} {k : ℕ+} {D : (IrrTotal Q → ℂ) → IrrTotal Q → ℂ}

/-- A first order operator that commutes with the lifts of the twists has vector field zero. -/
theorem HasNoInvariantField.isFieldOf_zero (hQ : HasNoInvariantField Q hh)
    (hJ : letI := Q.charted
      ∀ m, HasHolomorphicFunctionsAt (𝓡 (moduliDim g n)) (Q.complexStructure h hh) m)
    (hlift : ∀ χ : Fin g × Fin 2 → ZMod n, Nonempty (Q.BundleLift (QuantumModuli.IsTwist χ)))
    (hD : letI := Q.charted; (moduliLine Q h hh k).IsFirstOrder D)
    (hDΨ : ∀ (χ : Fin g × Fin 2 → ZMod n) (Ψ : Q.BundleLift (QuantumModuli.IsTwist χ)),
      ∀ s ∈ Q.smoothSections k, D (s ∘ Ψ.restrict) = D s ∘ Ψ.restrict) :
    letI := Q.charted
    (moduliLine Q h hh k).IsFieldOf D 0 := by
  let := Q.charted
  have := Q.isManifold
  have : T2Space (SpecialUnitaryModuli g n d) := t2Space_moduli
  obtain ⟨X, hX⟩ := hD.exists_isFieldOf hJ
  have h1 : X = 0 := hQ X (hD.isHolomorphicField hX) fun χ m => by
    obtain ⟨Ψ⟩ := hlift χ
    refine hX.dSelf_eq hJ (isHolomorphicSelfMap_twistModuli Q hh χ) (Ψ := Ψ.restrict)
      (projIrr_twist Ψ) (fun s hs => comp_restrict_mem_smoothSections Ψ hs) (fun s hs m hm => ?_)
      (hDΨ χ Ψ) m
    have hc : Continuous (twistModuli χ : irreducibleModuli g n d → irreducibleModuli g n d) :=
      (isHolomorphicSelfMap_twistModuli Q hh χ).1.continuous
    filter_upwards [hc.continuousAt.eventually hm] with x hx p hp
    exact isHolomorphicAt_comp_twist Ψ hs (hx _ (by rw [projIrr_twist, hp]))
  exact h1 ▸ hX

end FurtherTheory.Faithful

end
