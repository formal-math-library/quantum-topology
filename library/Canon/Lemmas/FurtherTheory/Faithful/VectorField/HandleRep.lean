/-
Representations of a surface group that are central on all handles but one.
-/
import Canon.Lemmas.FurtherTheory.Faithful.ComplexStructure.Twist
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.HeisenbergPair

/-!
# Representations that are central on all handles but one

When a representation of the surface group in `SU(n)` is central on all handles but one, its values
on this handle are a Heisenberg pair.  The tangent space of the moduli space at its class consists
of the cocycles that vanish on this handle; their values on the other handles are arbitrary.

## Main definition

* `FurtherTheory.Faithful.IsHandleRep`

## Main results

* `FurtherTheory.Faithful.IsHandleRep.isHeisenbergPair`;
* `FurtherTheory.Faithful.IsHandleRep.exists_cocycle`, `IsHandleRep.exists_eq`: the tangent space.
-/

open Complex FlatConnection Matrix QuantumRep.SUn
open scoped Manifold commutatorElement

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n} {i : Fin g} {ρ : IrreducibleRep g n d}

/-- The values of the representation `ρ` are central on all handles but `i`. -/
def IsHandleRep (i : Fin g) (ρ : IrreducibleRep g n d) : Prop :=
  ∀ x : Fin g × Fin 2, x.1 ≠ i → ∃ j : ZMod n, tuple ρ x = (specialUnitaryCentre n j).1

namespace IsHandleRep

variable (hρ : IsHandleRep i ρ)

include hρ

/-- The commutator of the values on the handle. -/
theorem commutator_eq : ⁅tuple ρ (i, 0), tuple ρ (i, 1)⁆ = (specialUnitaryCentre n d).1 := by
  rw [← lift_tuple ρ, mk_surfaceWord, Goldman.commutatorPrefix_self, map_list_prod, List.map_ofFn,
    List.ofFn_eq_map, List.prod_map_eq_pow_single i, List.count_finRange, pow_one]
  · simp [map_commutatorElement]
  · intro j hj _
    obtain ⟨k, hk⟩ := hρ (j, 0) hj
    simp only [Function.comp_apply, map_commutatorElement, FreeGroup.lift_apply_of, hk]
    exact commutatorElement_eq_one_iff_mul_comm.2
      (Subgroup.mem_center_iff.1 (specialUnitaryCentre n k).2 _).symm

/-- What is invariant under the values on the handle is invariant. -/
theorem isIrreducible : IsIrreducible ![tuple ρ (i, 0), tuple ρ (i, 1)] := by
  refine ⟨ρ.2.1, fun W hW => (isIrreducible_tuple ρ).2 W fun x v hv => ?_⟩
  obtain ⟨j, k⟩ := x
  by_cases hj : j = i
  · subst hj
    fin_cases k
    · exact hW 0 v hv
    · exact hW 1 v hv
  · obtain ⟨k, hk⟩ := hρ (j, k) hj
    rw [hk]
    show (exp _ • 1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ v ∈ W
    rw [smul_mulVec, one_mulVec]
    exact W.smul_mem _ hv

/-- **The values on the handle are a Heisenberg pair.** -/
theorem isHeisenbergPair (hd : d.val.Coprime n) :
    IsHeisenbergPair (exp ((2 * Real.pi * d.val / n : ℝ) * I)) (tuple ρ (i, 0))
      (tuple ρ (i, 1)) := by
  refine ⟨?_, ?_, hρ.isIrreducible⟩
  · convert isPrimitiveRoot_exp_of_coprime d.val n ρ.2.1.ne' hd using 2
    push_cast
    ring
  · have h := hρ.commutator_eq
    rw [commutatorElement_def, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, mul_assoc] at h
    refine (congrArg Subtype.val h).trans ?_
    show exp _ • 1 * _ = _
    rw [smul_mul_assoc, one_mul]
    rfl

/-- The adjoint action of the generators of the other handles is trivial. -/
theorem adjointAction_eq_one {x : Fin g × Fin 2} (hx : x.1 ≠ i) :
    adjointAction ρ (FreeGroup.of x) = 1 := by
  obtain ⟨k, hk⟩ := hρ x hx
  obtain ⟨e, he, hχ⟩ := exists_centre_eq_smul k
  refine LinearMap.ext fun X => Subtype.ext ?_
  show ρ.holonomy (FreeGroup.of x) * X.1 * star (ρ.holonomy (FreeGroup.of x)) = X.1
  rw [← values_tuple, values, hk, hχ, star_smul, star_one, smul_mul_assoc, one_mul, mul_smul_comm,
    mul_one, smul_smul, mul_comm, he, one_smul]

/-- **The tangent vectors at a Heisenberg point**: the velocities on the other handles are
arbitrary. -/
theorem exists_cocycle {V : Fin g × Fin 2 → skewTraceFree n} (hV : ∀ k, V (i, k) = 0) :
    ∃ c : ρ.tangentCocycles, ∀ x, cocycleValue c (FreeGroup.of x) = V x := by
  obtain ⟨c, hc⟩ := exists_tangentCocycle ρ (fun j => V (j, 0), fun j => V (j, 1)) (by
    simp only [Goldman.relatorDifferential, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j = i
    · subst hj
      simp [hV]
    · have h0 : adjointAction ρ (handleA j) = 1 := hρ.adjointAction_eq_one (x := (j, 0)) hj
      have h1 : adjointAction ρ (handleB j) = 1 := hρ.adjointAction_eq_one (x := (j, 1)) hj
      have hinv : ∀ w, adjointAction ρ w = 1 → adjointAction ρ w⁻¹ = 1 := fun w hw => by
        have h := (adjointAction ρ).map_mul w w⁻¹
        rwa [mul_inv_cancel, map_one, hw, one_mul, eq_comm] at h
      simp [commutatorElement_def, map_mul, h0, h1, hinv _ h0, hinv _ h1])
  refine ⟨c, fun x => ?_⟩
  obtain ⟨j, k⟩ := x
  fin_cases k
  · exact (hc j).1
  · exact (hc j).2

/-- Only the zero matrix of the Lie algebra is fixed by the values on the handle. -/
theorem eq_zero_of_fixed {X : skewTraceFree n}
    (hX : ∀ k : Fin 2, adjointAction ρ (FreeGroup.of (i, k)) X = X) : X = 0 := by
  refine (isIrreducible_iff ρ.2.1 _).1 (isIrreducible_tuple ρ) X fun x => ?_
  have h : adjointAction ρ (FreeGroup.of x) X = X := by
    by_cases hx : x.1 = i
    · obtain ⟨j, k⟩ := x
      obtain rfl : j = i := hx
      exact hX k
    · rw [hρ.adjointAction_eq_one hx, Module.End.one_apply]
  refine Subtype.ext ((congrArg Subtype.val h).symm.trans ?_).symm
  show ρ.holonomy (FreeGroup.of x) * X.1 * star (ρ.holonomy (FreeGroup.of x)) = _
  rw [← values_tuple]
  rfl

end IsHandleRep

/-- The cocycles that vanish on the handle `i`. -/
def sideCocycles (i : Fin g) (ρ : IrreducibleRep g n d) : Submodule ℝ ρ.tangentCocycles where
  carrier := {c | ∀ k : Fin 2, c.1 (FreeGroup.of (i, k)) = 0}
  add_mem' hc hc' k := by simp [hc k, hc' k]
  zero_mem' k := rfl
  smul_mem' r c hc k := by simp [hc k]

/-- The velocities on the other handles. -/
def sideValues (i : Fin g) (ρ : IrreducibleRep g n d) :
    sideCocycles i ρ →ₗ[ℝ] {x : Fin g × Fin 2 // x.1 ≠ i} → skewTraceFree n where
  toFun c x := cocycleValue c.1 (FreeGroup.of x.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem injective_sideValues : Function.Injective (sideValues i ρ) := fun c c' h =>
  Subtype.ext (tangentCocycles_ext fun x => by
    by_cases hx : x.1 = i
    · obtain ⟨j, k⟩ := x
      obtain rfl : j = i := hx
      exact (c.2 k).trans (c'.2 k).symm
    · exact congrArg Subtype.val (congrFun h ⟨x, hx⟩))

namespace IsHandleRep

variable (hρ : IsHandleRep i ρ)

include hρ

theorem surjective_sideValues : Function.Surjective (sideValues i ρ) := fun V => by
  obtain ⟨c, hc⟩ := hρ.exists_cocycle (V := fun x => if hx : x.1 ≠ i then V ⟨x, hx⟩ else 0)
    fun k => by simp
  refine ⟨⟨c, fun k => (congrArg Subtype.val (hc (i, k))).trans (by simp)⟩, funext fun x => ?_⟩
  exact (hc x.1).trans (by simp [x.2])

theorem finrank_sideCocycles : Module.finrank ℝ (sideCocycles i ρ) = moduliDim g n := by
  rw [(LinearEquiv.ofBijective _ ⟨injective_sideValues, hρ.surjective_sideValues⟩).finrank_eq,
    Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ]
  have h1 : Module.finrank ℝ (skewTraceFree n) = n ^ 2 - 1 := finrank_suAlgebra n
  have h2 : Fintype.card {x : Fin g × Fin 2 // x.1 ≠ i} = (g - 1) * 2 := by
    rw [Fintype.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun j => j ≠ i)),
      Fintype.card_prod, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq,
      Fintype.card_fin]
  rw [h1, h2, smul_eq_mul]
  ring

variable [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]
  {L : ρ.tangentCocycles →ₗ[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n))} (hL : IsTangentMap ρ L)

include hL

theorem injective_domRestrict : Function.Injective (L.domRestrict (sideCocycles i ρ)) := by
  refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
  obtain ⟨X, hX, hX0, h⟩ := (hL.eq_zero_iff c.1).1 hc
  have h0 : (⟨X, hX, hX0⟩ : skewTraceFree n) = 0 := hρ.eq_zero_of_fixed fun k =>
    Subtype.ext (sub_eq_zero.1 ((h (FreeGroup.of (i, k))).symm.trans (c.2 k))).symm
  have h1 : X = 0 := congrArg Subtype.val h0
  refine Subtype.ext (Subtype.ext (funext fun w => ?_))
  rw [h, h1]
  simp

/-- **Every tangent vector at a Heisenberg point** is that of a cocycle that vanishes on the
handle. -/
theorem exists_eq (w : EuclideanSpace ℝ (Fin (moduliDim g n))) :
    ∃ c ∈ sideCocycles i ρ, L c = w := by
  have : FiniteDimensional ℝ (sideCocycles i ρ) :=
    Module.Finite.of_injective _ (injective_sideValues (i := i) (ρ := ρ))
  have h := (LinearMap.finrank_range_of_inj (hρ.injective_domRestrict hL)).trans
    hρ.finrank_sideCocycles
  obtain ⟨c, hc⟩ := LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq
    (h.trans (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)) w
  exact ⟨c.1, c.2, hc⟩

end IsHandleRep

end FurtherTheory.Faithful
