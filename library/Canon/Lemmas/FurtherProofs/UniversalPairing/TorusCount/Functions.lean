/-
The numbers of tori between pieces as functions of closed manifolds.
-/
import Canon.Bordism.DiffeoClass
import Canon.Lemmas.FurtherProofs.UniversalPairing.NaturalPoints
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusCount.Sets

/-!
# Two functions of closed manifolds

The number of bare tori of the fundamental group, and the number of pairs of fibre classes with the
opposite sign, are functions of closed manifolds.  They do not depend on the orientation.

## Main definitions

* `UniversalPairing.torusFunction`: the two functions; they are zero on manifolds that are not
  connected.

## Main results

* `UniversalPairing.torusFunction_mk`: their values on a connected manifold.
* `UniversalPairing.torusFunction_reverse`: the orientation does not matter.
-/

open BordismB
open scoped Manifold ContDiff

noncomputable section

namespace UniversalPairing

/-- The number of bare tori of a group, or minus the number of its pairs of fibre classes. -/
def torusValue (i : Bool) (Γ : Type*) [Group Γ] : ℝ :=
  if i then -fibrePairNumber Γ else bareTorusNumber Γ

theorem torusValue_congr (i : Bool) {Γ Γ' : Type*} [Group Γ] [Group Γ'] (e : Γ ≃* Γ') :
    torusValue i Γ = torusValue i Γ' := by
  rw [torusValue, torusValue, fibrePairNumber_congr e, bareTorusNumber_congr e]

open Classical in
/-- **The two functions of tori.** -/
def torusFunction {n : ℕ} (i : Bool) (z : DiffeoClass n) : ℝ :=
  if h : ConnectedSpace (Quotient.out z).carrier then
    torusValue i (FundamentalGroup _ h.toNonempty.some) else 0

/-- The value on a connected manifold. -/
theorem torusFunction_mk {n : ℕ} (i : Bool) (X : ClosedOrientedManifold n)
    [ConnectedSpace X.carrier] (x : X.carrier) :
    torusFunction i (.mk X) = torusValue i (FundamentalGroup X.carrier x) := by
  obtain ⟨φ, -⟩ := DiffeoClass.mk_eq_mk.1
    (Quotient.out_eq (DiffeoClass.mk X) : DiffeoClass.mk _ = DiffeoClass.mk X)
  have h : ConnectedSpace (Quotient.out (DiffeoClass.mk X)).carrier :=
    φ.toHomeomorph.symm.surjective.connectedSpace φ.toHomeomorph.symm.continuous
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡 n) X.carrier
  have : PathConnectedSpace X.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  rw [torusFunction, dif_pos h]
  exact torusValue_congr i ((homeomorphEquiv φ.toHomeomorph _).trans
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected _ _))

/-- **The orientation does not matter.** -/
theorem torusFunction_reverse {n : ℕ} (i : Bool) (z : DiffeoClass n) :
    torusFunction i z.reverse = torusFunction i z := by
  induction z using Quotient.inductionOn with
  | _ X =>
    by_cases h : ConnectedSpace X.carrier
    · obtain ⟨x⟩ := h.toNonempty
      have : ConnectedSpace X.reverse.carrier := h
      exact (torusFunction_mk i X.reverse x).trans (torusFunction_mk i X x).symm
    · have key : ∀ Y : ClosedOrientedManifold n, ¬ ConnectedSpace Y.carrier →
          torusFunction i (.mk Y) = 0 := fun Y hY => by
        obtain ⟨φ, -⟩ := DiffeoClass.mk_eq_mk.1
          (Quotient.out_eq (DiffeoClass.mk Y) : DiffeoClass.mk _ = DiffeoClass.mk Y)
        exact dif_neg fun h => hY (by
          have := h
          exact φ.toHomeomorph.surjective.connectedSpace φ.toHomeomorph.continuous)
      exact (key X.reverse h).trans (key X h).symm

end UniversalPairing
