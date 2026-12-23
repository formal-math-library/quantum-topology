import Canon.Lemmas.DefectTQFT.TrivialRT.DatumLabels
import Canon.Lemmas.FurtherTheory.DefectTQFT.DatumStates
import Canon.Lemmas.FurtherTheory.TrivialRT.EulerTheory.Unique

/-!
# The states of the orbifold datum for all square roots

The square roots of the dimensions enter the states of the two points of the orbifold datum of a
spherical category only through the weights of the ball around the point.

## Main results

* `FurtherNotions.OrbifoldDatum.exists_forall_stateValue_eq`: the states for all square roots come from
  one map for each sign.
-/

open CategoryTheory MonoidalCategory StateSum DefectTQFT Ribbonisation
open FurtherTheory FurtherTheory.StateValues
open scoped TensorProduct

universe u u₁ v₁

noncomputable section

namespace FurtherNotions.OrbifoldDatum

variable {k : Type u} [Field k]

theorem dualDistrib_map {V : Type*} [AddCommGroup V] [Module k V] (f g : Module.End k V)
    (w w' : Module.Dual k V) (t : V ⊗[k] V) :
    TensorProduct.dualDistrib k V V (w ⊗ₜ w') (TensorProduct.map f g t) =
      TensorProduct.dualDistrib k V V ((w ∘ₗ f) ⊗ₜ (w' ∘ₗ g)) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul v v' => rfl
  | add u u' hu hu' => rw [map_add, map_add, hu, hu', map_add]

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C] [Linear k C] {N : ℕ}
  {S : Fin N → C} {ψ : Fin N → kˣ} {φ : kˣ}

/-- The sheets act on a vector by the values of the functions at the colours of its edges. -/
theorem sheetAct_apply (g : Fin 3 → Fin N → k) (v : TriangleColour k S → k) (t) :
    sheetAct S ψ φ g v t = (∏ j, g j (t.edge S j)) * v t := by
  rw [Fin.prod_univ_three, mul_assoc, mul_assoc]
  rfl

theorem apply_sheetAct_single (g : Fin 3 → Fin N → k) (w : Module.Dual k (TriangleColour k S → k))
    (t) : w (sheetAct S ψ φ g (Pi.single t 1)) = (∏ j, g j (t.edge S j)) * w (Pi.single t 1) := by
  classical
  rw [← smul_eq_mul, ← map_smul]
  refine congrArg w (funext fun t' => ?_)
  rw [sheetAct_apply]
  by_cases h : t' = t <;> simp [h]

variable [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] (S) (hS : ∀ i, IsSimpleObject k (S i))

/-- **The states for all square roots.**  There are two maps such that, for all weights `ψ` and `φ`,
the states of the two points are these maps with the weights of the ball: `φ` for each of its four
regions and `ψ` for each of its six surfaces. -/
theorem exists_forall_stateValue_eq : ∃ α : ℤˣ → Module.End k ((TriangleColour k S → k) ⊗[k]
    (TriangleColour k S → k)), ∀ (ψ : Fin N → kˣ) (φ : kˣ),
      let w : Fin N → k := fun i => ψ i
      let U := TensorProduct.map (sheetAct S ψ φ ![w, 1, w]) LinearMap.id
      let V := TensorProduct.map (sheetAct S ψ φ ![w, 1, 1]) (sheetAct S ψ φ ![w, w, w])
      (∀ (μ : EndFraming (signedSphere S ψ φ 1)) v v' w w',
        stateValue S ψ φ μ (sphericalPointState S hS ψ φ 1 μ) 1 v v' w w' =
          TensorProduct.dualDistrib k _ _ (w ⊗ₜ w')
            (((φ : k) ^ 4 • U ∘ₗ α 1 ∘ₗ V) (v ⊗ₜ v'))) ∧
      ∀ (μ : EndFraming (signedSphere S ψ φ (-1))) v v' w w',
        stateValue S ψ φ μ (sphericalPointState S hS ψ φ (-1) μ) 1 v v' w w' =
          TensorProduct.dualDistrib k _ _ (w ⊗ₜ w')
            (((φ : k) ^ 4 • V ∘ₗ α (-1) ∘ₗ U) (v ⊗ₜ v')) := by
  have hμ (ε : ℤˣ) : Nonempty (EndFraming (signedSphere S (1 : Fin N → kˣ) 1 ε)) := by
    have h := DatumSphere.isDefectSphere_datumSphere (k := k) S 1 1
    obtain rfl | rfl := Int.units_eq_one_or ε
    exacts [EulerRT.nonempty_endFraming ⟨_, h.1⟩, EulerRT.nonempty_endFraming ⟨_, h.reverse.1⟩]
  choose α hα using exists_stateValue_eq S hS (1 : Fin N → kˣ) 1
  have key (ε : ℤˣ) (v v' w w') := (hα ε (hμ ε).some v v' w w').symm.trans
    (stateValue_state rfl _ 1 v v' w w')
  refine ⟨α, fun ψ φ => ⟨fun μ v v' w w' => ?_, fun μ v v' w w' => ?_⟩⟩
  all_goals
    refine (stateValue_state rfl μ 1 v v' w w').trans ?_
    simp [dualDistrib_map, key, Fin.prod_univ_four, Fin.prod_univ_three, sheetAct_apply,
      apply_sheetAct_single]
    exact Finset.sum_congr rfl fun s _ => by ring

end FurtherNotions.OrbifoldDatum
