/-
The chains of a diagram at zero as families over the resolutions.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.StateSpaceAtZero
import Mathlib.LinearAlgebra.Quotient.Pi
import Mathlib.LinearAlgebra.TensorProduct.Submodule

/-!
# Chains at `x₁ = … = x_N = 0`

At `x₁ = … = x_N = 0` the chains of a diagram are the families of elements of the state spaces at
zero of the resolutions, a chain has degree `j` exactly when every member of its family has degree
`j` less the shift of the resolution, and the differential is the matrix of the maps between the
resolutions.

* `GlFoam.DrawnDiagram.familyAtZero`: chains at zero as families.
* `GlFoam.DrawnDiagram.mem_specialPart_iff`: their degrees.
* `GlFoam.DrawnDiagram.familyAtZero_specialDifferential`: the differential.
-/

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

open TensorProduct

namespace GlFoam

variable (N : ℕ) {k : Type} [CommRing k]

open StateSpace

section PiQuotient

variable {R ι : Type} [CommRing R] [Fintype ι] (M : ι → Type) [∀ i, AddCommGroup (M i)]
  [∀ i, Module R (M i)] (I : Ideal R)

/-- The multiples of an ideal in a finite product are the families of multiples. -/
theorem smul_top_pi :
    I • (⊤ : Submodule R (∀ i, M i)) =
      Submodule.pi Set.univ fun i => I • (⊤ : Submodule R (M i)) := by
  classical
  refine le_antisymm (fun z hz r _ => ?_) fun z hz => ?_
  · refine Submodule.smul_induction_on hz (fun a ha x _ => ?_) fun x y hx hy => ?_
    · exact Submodule.smul_mem_smul ha trivial
    · exact add_mem hx hy
  · rw [← Finset.univ_sum_single z]
    refine Submodule.sum_mem _ fun r _ => ?_
    have h := (Submodule.map_smul'' I (⊤ : Submodule R (M r))
      (LinearMap.single R M r)).trans_le (Submodule.smul_mono le_rfl le_top)
    exact h ⟨z r, hz r (Set.mem_univ r), rfl⟩

/-- A finite product modulo an ideal is the product modulo the ideal. -/
noncomputable def piQuotientSMulTop :
    ((∀ i, M i) ⧸ I • (⊤ : Submodule R (∀ i, M i))) ≃ₗ[R]
      ∀ i, M i ⧸ I • (⊤ : Submodule R (M i)) :=
  haveI := Classical.decEq ι
  (Submodule.quotEquivOfEq _ _ (smul_top_pi M I)).trans
    (Submodule.quotientPi fun i => I • (⊤ : Submodule R (M i)))

end PiQuotient

namespace DrawnDiagram

variable (D : DrawnDiagram)

variable (k) in
/-- Chains at zero as families over the resolutions. -/
noncomputable def familyAtZero (i : ℤ) : D.SpecialChain N k k i ≃ₗ[k]
    ∀ r : {r : D.State // D.stateDegree r = i}, AtZero N k (D.resolution r.1) :=
  (TensorProduct.lid k (D.ReducedChain N k i)).trans
    ((piQuotientSMulTop (fun r : {r : D.State // D.stateDegree r = i} =>
      StateSpace N k (D.resolution r.1)) (augmentationIdeal N k)).restrictScalars k)

/-- The family of an elementary tensor. -/
theorem familyAtZero_tmul (i : ℤ) (c : k) (x : D.Chain N k i)
    (r : {r : D.State // D.stateDegree r = i}) :
    D.familyAtZero N k i (c ⊗ₜ Submodule.Quotient.mk x) r =
      c • Submodule.Quotient.mk (x r) := by
  simp only [familyAtZero, LinearEquiv.trans_apply, TensorProduct.lid_tmul, map_smul]
  rfl

set_option maxHeartbeats 1000000 in
/-- A chain at zero has degree `j` exactly when the members of its family have degree `j` less the
shifts of their resolutions. -/
theorem mem_specialPart_iff (i j : ℤ) (z : D.SpecialChain N k k i) :
    z ∈ D.specialPart N k k i j ↔ ∀ r : {r : D.State // D.stateDegree r = i},
      D.familyAtZero N k i z r ∈ partAtZero N k (D.resolution r.1) (j - D.stateShift N r.1) := by
  constructor
  · intro hz r
    rw [specialPart, Submodule.baseChange_eq_span] at hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hz
      refine ⟨x r, hx r (Set.mem_univ _), ?_⟩
      exact ((D.familyAtZero_tmul N i 1 x r).trans (one_smul k _)).symm
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul a b _ hb => rw [map_smul]; exact Submodule.smul_mem _ a hb
  · intro hz
    choose x hx hxr using hz
    have : z = 1 ⊗ₜ Submodule.Quotient.mk x := (D.familyAtZero N k i).injective (funext fun r =>
      (hxr r).symm.trans ((D.familyAtZero_tmul N i 1 x r).trans (one_smul k _)).symm)
    rw [this]
    exact Submodule.tmul_mem_baseChange_of_mem _ ⟨x, fun r _ => hx r, rfl⟩

/-- The differential of chains at zero with coefficients on an elementary tensor. -/
theorem specialDifferential_tmul (L : Type) [CommRing L] [Algebra k L] (a b : ℤ) (c : L)
    (x : D.Chain N k a) :
    D.specialDifferential N k L a b (c ⊗ₜ Submodule.Quotient.mk x) =
      c ⊗ₜ Submodule.Quotient.mk (D.differential N k a b x) :=
  rfl

set_option maxHeartbeats 1000000 in
/-- The differential at zero on families. -/
theorem familyAtZero_specialDifferential (a b : ℤ) (z : D.SpecialChain N k k a)
    (v : {r : D.State // D.stateDegree r = b}) :
    D.familyAtZero N k b (D.specialDifferential N k k a b z) v =
      ∑ u : {r : D.State // D.stateDegree r = a},
        mapAtZero N (D.transition N k u.1 v.1) (D.familyAtZero N k a z u) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy, Finset.sum_add_distrib]
  | tmul c x =>
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [specialDifferential_tmul, familyAtZero_tmul]
    simp only [familyAtZero_tmul, map_smul, mapAtZero_mk, ← Finset.smul_sum]
    congr 1
    simp [differential, ← Submodule.mkQ_apply, map_sum]

end DrawnDiagram

end GlFoam
