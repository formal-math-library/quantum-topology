/-
Integral labelled states over a ring of coefficients.
-/
import Canon.Bridge.Proofs.LevineZemke.PointOperator

/-!
# Integral labelled states with other coefficients

Labelled states with integral coefficients are labelled states over every ring.  The differential,
dots and formal maps have integral coefficients, so they commute with this change.

## Main definitions

* `Canon.LinkHomology.castStates`: integral chains over a ring.

## Main results

* `Canon.LinkHomology.khovanovDifferential_castStates`,
  `Canon.LinkHomology.formalChains_castStates`, `Canon.LinkHomology.pointDot_castStates`.
-/

noncomputable section

namespace Canon.LinkHomology

variable {k : Type*} [CommRing k] {D D' : LinkDiagram}

variable (k D) in
/-- Integral chains as chains over the ring `k`. -/
def castStates : Chains ℤ D →ₗ[ℤ] Chains k D where
  toFun v g := (v g : k)
  map_add' _ _ := funext fun _ => Int.cast_add _ _
  map_smul' n v := funext fun g => (Int.cast_mul n (v g)).trans (zsmul_eq_mul _ n).symm

@[simp]
theorem castStates_apply (v : Chains ℤ D) (g) : castStates k D v g = v g :=
  rfl

/-- The differential has integral coefficients. -/
theorem khovanovDifferential_castStates (v : Chains ℤ D) :
    khovanovDifferential k D (castStates k D v) =
      castStates k D (khovanovDifferential ℤ D v) := funext fun g' => by
  have hcast : ∀ g, ((KhovanovGenerator.differentialCoeff (0 : ℤ) 0 g g' : ℤ) : k) =
      KhovanovGenerator.differentialCoeff (0 : k) 0 g g' := fun g =>
    (Int.cast_sum _ _).trans (Finset.sum_congr rfl fun a _ => by split <;> simp [cast_edgeCoeff])
  simp only [khovanovDifferential, bracketDifferential, Matrix.mulVecLin_apply, Matrix.mulVec,
    dotProduct, Matrix.of_apply, castStates_apply]
  rw [Int.cast_sum]
  exact Finset.sum_congr rfl fun g _ => by rw [Int.cast_mul, hcast]

/-- Formal maps have integral coefficients. -/
theorem formalChains_castStates {hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar}
    {hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar}
    (ψ : (VirtualTangleDiagram.ofLinkDiagram D).bracket ℤ hD ⟶
      (VirtualTangleDiagram.ofLinkDiagram D').bracket ℤ hD') (v : Chains ℤ D) :
    formalChains k ψ (castStates k D v) = castStates k D' (formalChains ℤ ψ v) :=
  funext fun g' => by
    show ∑ g, (familyCoeff (chainFamily ψ) g g' : k) * (v g : k) =
      ((∑ g, (familyCoeff (chainFamily ψ) g g' : ℤ) * v g : ℤ) : k)
    rw [Int.cast_sum]
    exact Finset.sum_congr rfl fun g _ => (Int.cast_mul _ _).symm

/-- So have dots. -/
theorem pointDot_castStates (p : MarkedPoint D.toUnorientedDiagram) (v : Chains ℤ D) :
    pointDot k D p (castStates k D v) = castStates k D (pointDot ℤ D p v) :=
  funext fun ⟨B, y⟩ => by
    classical
    rw [castStates_apply, pointDot_apply, pointDot_apply]
    split_ifs
    exacts [rfl, Int.cast_zero.symm]

end Canon.LinkHomology

end
