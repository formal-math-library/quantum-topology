/-
The three-holed sphere of `SL₂` as a correspondence.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Holonomic.Nondegenerate
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlTwo.Pants
import Canon.Lemmas.Hamiltonian.WeightComodule
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.Weights
import Canon.FurtherTheorems.MooreTachikawa.Action

/-!
# The trinion of `SL₂` as a correspondence

The space `ℂ² ⊗ ℂ² ⊗ ℂ²`, on which three copies of `SL₂` act, is a correspondence from `SL₂` to
`SL₂ × SL₂`.  The third leg is the source and the coordinates have weight one.

## Main definitions

* `FurtherTheorems.MooreTachikawa.trinionVariety`: the space with the three copies and the scaling.
* `FurtherTheorems.MooreTachikawa.slTwoTrinion`: the correspondence.
-/

noncomputable section

open TensorProduct HopfAlgebra ComplexAlgebraicGroup
open GarsideBaxter.MooreTachikawa
open HamiltonianWitness (weightCoact weightCoact_X)
open LaurentPolynomial (T)

namespace FurtherTheorems.MooreTachikawa

namespace SlTwoTrinion

/-- The first two legs commute. -/
theorem commutingActions : CommutingActions (pants.action 0) (pants.action 1) :=
  ⟨pants.act_comm 0 1 (by decide), pants.act_comoment 0 1 (by decide),
    pants.act_comoment 1 0 (by decide)⟩

/-- The weight one on each coordinate of `ℂ² ⊗ ℂ² ⊗ ℂ²`. -/
abbrev trinionWeight : (Fin 3 → Fin 2) → ℤ := fun _ ↦ 1

/-- The polynomials of a given degree. -/
abbrev weightSpace (n : ℤ) : Submodule ℂ (MvPolynomial (Fin 3 → Fin 2) ℂ) :=
  Scaling.weightSpace (weightCoact trinionWeight) n

/-- The coordinates have weight one. -/
theorem var_mem (u : Fin 3 → Fin 2) : .X u ∈ weightSpace 1 :=
  weightCoact_X trinionWeight u

/-- The scaling of the coordinates. -/
def scaling : Scaling pantsPoisson :=
  .ofWeights (w := trinionWeight) MvPolynomial.adjoin_range_X var_mem fun u v ↦ by
    rw [Scaling.mem_weightSpace, pantsPoisson_X, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    rfl

/-- A point acts on a polynomial of degree `n` by the value of the monomial of degree `n`. -/
theorem scaling_act (t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ) {x : MvPolynomial (Fin 3 → Fin 2) ℂ} {n : ℤ}
    (hx : x ∈ weightSpace n) : scaling.act t x = t (T n) • x :=
  Scaling.ofWeights_act _ _ _ t hx

/-- The matrices on a leg respect linear forms. -/
theorem legMap_mem (r : Fin 3) (M : Matrix (Fin 2) (Fin 2) ℂ) (u : Fin 3 → Fin 2) :
    legMap r M (MvPolynomial.X (R := ℂ)) u ∈ weightSpace 1 :=
  sum_mem fun _ _ ↦ Submodule.smul_mem _ _ (var_mem _)

/-- The moment maps have weight two. -/
theorem comoment_mem (r : Fin 3) (ξ : (specialLinear 2).LieAlg) :
    (legAction r).comoment ξ ∈ weightSpace 2 :=
  Submodule.smul_mem _ _ (sum_mem fun _ _ ↦ sum_mem fun _ _ ↦ Submodule.smul_mem _ _
    (Scaling.mul_mem_weightSpace (var_mem _) (legMap_mem r _ _) rfl))

/-- The scaling commutes with the legs. -/
theorem scaling_act_act (r : Fin 3) (t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ) (g : (specialLinear 2).Point)
    (x : MvPolynomial (Fin 3 → Fin 2) ℂ) :
    scaling.act t ((legAction r).act g x) = (legAction r).act g (scaling.act t x) := by
  refine DFunLike.congr_fun (MvPolynomial.algHom_ext
    (f := (scaling.act t).comp ((legAction r).act g))
    (g := ((legAction r).act g).comp (scaling.act t)) fun u ↦ ?_) x
  have h : (legAction r).act g (.X u) ∈ weightSpace 1 := pants_act_X r g u ▸ legMap_mem r _ u
  rw [AlgHom.comp_apply, AlgHom.comp_apply, scaling_act t (var_mem u), map_smul, scaling_act t h]

end SlTwoTrinion

open SlTwoTrinion in
/-- The space `ℂ² ⊗ ℂ² ⊗ ℂ²` with the action of `SL₂³` and the scaling of all coordinates: the value
of the three-holed sphere for `SL₂`. -/
def trinionVariety : HamiltonianAlgebra (fun _ : Fin 3 ↦ specialLinear 2) True :=
  { pants with
    isSymplectic := fun _ ↦
      have := finiteType_pants
      have := isReduced_pants
      isHolonomic_pants.isHolomorphicSymplecticVariety
    scaling := fun _ ↦ scaling
    scale_act := fun _ r t g x ↦ scaling_act_act r t g x
    scale_comoment := fun _ r t ξ ↦ scaling_act t (comoment_mem r ξ) }

open SlTwoTrinion in
/-- The space `ℂ² ⊗ ℂ² ⊗ ℂ²` as a correspondence from the third copy of `SL₂` to the first two. -/
def slTwoTrinion :
    Correspondence (specialLinear 2) (prodGroup (specialLinear 2) (specialLinear 2)) where
  carrier := pants.carrier
  poisson := pants.poisson
  isSymplectic :=
    have := finiteType_pants
    have := isReduced_pants
    isHolonomic_pants.isHolomorphicSymplecticVariety
  isHolonomic := isHolonomic_pants
  source := pants.action 2
  target := prodAction (pants.action 0) (pants.action 1) commutingActions
  act_comm g h x := by
    rw [prodAction_act, prodAction_act, pants.act_comm 2 0 (by decide),
      pants.act_comm 2 1 (by decide)]
  source_comoment g η := by
    rw [prodAction_comoment, map_add, pants.act_comoment 2 0 (by decide),
      pants.act_comoment 2 1 (by decide)]
  target_comoment h ξ := by
    rw [prodAction_act, pants.act_comoment 1 2 (by decide), pants.act_comoment 0 2 (by decide)]
  scaling := scaling
  scale_source t g x := scaling_act_act 2 t g x
  scale_target t h x := by
    rw [prodAction_act, prodAction_act]
    exact (scaling_act_act 0 t _ _).trans (congrArg _ (scaling_act_act 1 t _ _))
  scale_source_comoment t ξ := scaling_act t (comoment_mem 2 ξ)
  scale_target_comoment t η := scaling_act t (add_mem (comoment_mem 0 _) (comoment_mem 1 _))

end FurtherTheorems.MooreTachikawa
