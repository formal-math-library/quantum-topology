/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.RelativeClass
import Mathlib.Analysis.Normed.Algebra.UnitizationL1
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Matrices near each other and homotopy invariance

Matrices over a Banach algebra with a unit adjoined form a Banach algebra, for the sum of the
norms of the scalar and the other part and the norm of the largest row sum.  The intertwiners
form a closed set, the inverse of an intertwiner is one, and close invariant idempotents are
conjugate by an invertible intertwiner.  Hence the classes of a continuous path of idempotents
agree, and homotopic equivariant maps induce one homomorphism.

## Main results

* `KTheory.AlgAction.toL1`: the algebra isomorphism with the normed matrix algebra.
* `KTheory.AlgAction.isClosed_setOf_intertwines`: the intertwiners are closed.
* `KTheory.AlgAction.exists_conj_of_norm_lt`: close idempotents are conjugate.
* `KTheory.AlgAction.relClass_eq_of_continuous`: the classes along a path agree.
* `KTheory.AlgAction.k0Map_eq_of_homotopy`: homotopy invariance.
* `KTheory.idemClass_eq_of_continuous`: paths of idempotents over a Banach algebra with unit.
-/

open Matrix
open scoped Topology

namespace KTheory

variable {G : Type*} [Group G]

section Inverse

variable {R : Type*} [Semiring R] [Algebra ℂ R] {σ : G →* (R →ₐ[ℂ] R)}
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The inverse of an intertwiner is an intertwiner. -/
theorem Intertwines.of_inverse {π : G → Matrix κ κ ℂ} {ρ : G → Matrix ι ι ℂ} {u : Matrix κ ι R}
    {v : Matrix ι κ R} (hu : Intertwines σ π ρ u) (h₁ : v * u = 1) (h₂ : u * v = 1) :
    Intertwines σ ρ π v := fun g => by
  have h : u.map (σ g) * v.map (σ g) = 1 := by
    rw [← Matrix.map_mul, h₂, Matrix.map_one _ (map_zero _) (map_one _)]
  have k : (π g).map (algebraMap ℂ R) = u * (ρ g).map (algebraMap ℂ R) * v.map (σ g) := by
    rw [← hu g, Matrix.mul_assoc, h, Matrix.mul_one]
  rw [k, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h₁, Matrix.one_mul]

end Inverse

section Conjugate

variable {R : Type*} [Ring R] [Algebra ℂ R] {σ : G →* (R →ₐ[ℂ] R)} {ι : Type*} [Fintype ι]
  [DecidableEq ι] {T : Type*} [NormedRing T] [Algebra ℂ T] [CompleteSpace T]
  (Φ : Matrix ι ι R ≃ₐ[ℂ] T)

/-- Two fixed idempotent matrices that are close in a Banach algebra isomorphic to the matrix
algebra are conjugate by an invertible intertwiner. -/
theorem exists_conj_of_norm_map_lt {ρ : G → Matrix ι ι ℂ} {e d : Matrix ι ι R}
    (he : IsIdempotentElem e) (hd : IsIdempotentElem d) (heq : Intertwines σ ρ ρ e)
    (hdq : Intertwines σ ρ ρ d) (h : ‖Φ d - Φ e‖ * ‖2 * Φ e - 1‖ < 1) :
    ∃ w w' : Matrix ι ι R, Intertwines σ ρ ρ w ∧ Intertwines σ ρ ρ w' ∧
      w' * w = 1 ∧ w * w' = 1 ∧ w * e = d * w := by
  let w := d * e + (1 - d) * (1 - e)
  have hid : Φ w = 1 - -((Φ d - Φ e) * (2 * Φ e - 1)) := by
    have hee : Φ e * Φ e = Φ e := by rw [← map_mul, he.eq]
    simp only [w, map_add, map_mul, map_sub, map_one, two_mul, mul_sub, sub_mul, mul_add, hee,
      mul_one, one_mul]
    abel
  have hlt : ‖-((Φ d - Φ e) * (2 * Φ e - 1))‖ < 1 := by
    rw [norm_neg]
    exact (norm_mul_le _ _).trans_lt h
  obtain ⟨U, hU⟩ : IsUnit (Φ w) := by
    rw [hid]
    exact (Units.oneSub _ hlt).isUnit
  let w' := Φ.symm (↑U⁻¹ : T)
  have hwq : Intertwines σ ρ ρ w := (hdq.mul heq).add (hdq.one_sub.mul heq.one_sub)
  have h₁ : w' * w = 1 := Φ.injective (by simp [w', ← hU])
  have h₂ : w * w' = 1 := Φ.injective (by simp [w', ← hU])
  refine ⟨w, w', hwq, hwq.of_inverse h₁ h₂, h₁, h₂, ?_⟩
  simp only [w, add_mul, mul_add, Matrix.mul_assoc, he.eq, sub_mul, mul_sub, one_mul, mul_one]
  rw [← Matrix.mul_assoc d d e, hd.eq]
  abel

end Conjugate

section Path

open scoped Matrix.Norms.Operator

variable [TopologicalSpace G] {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
  {σ : G →* (R →ₐ[ℂ] R)} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The classes of a continuous path of fixed idempotent matrices over a Banach algebra with
unit agree. -/
theorem idemClass_eq_of_continuous {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {ρ : G →* Matrix ι ι ℂ} (hρ : Continuous ρ) {E : X → Matrix ι ι R} (hcont : Continuous E)
    (he : ∀ x, IsIdempotentElem (E x)) (heq : ∀ x, Intertwines σ ρ ρ (E x)) (x y : X) :
    idemClass σ ρ hρ (E x) (he x) (heq x) = idemClass σ ρ hρ (E y) (he y) (heq y) := by
  have : CompleteSpace (Matrix ι ι R) := inferInstanceAs (CompleteSpace (ι → ι → R))
  refine IsLocallyConstant.apply_eq_of_preconnectedSpace
    (f := fun z => idemClass σ ρ hρ (E z) (he z) (heq z))
    ((IsLocallyConstant.iff_eventually_eq _).2 fun z => ?_) x y
  have hlim : Filter.Tendsto (fun x => ‖E x - E z‖ * ‖2 * E z - 1‖) (𝓝 z) (𝓝 0) :=
    ((hcont.sub continuous_const).norm.mul continuous_const).tendsto' _ _ (by simp)
  filter_upwards [hlim.eventually (gt_mem_nhds one_pos)] with x hx
  obtain ⟨w, w', hw, hw', h₁, h₂, hc⟩ := exists_conj_of_norm_map_lt
    (AlgEquiv.refl (R := ℂ) (A₁ := Matrix ι ι R)) (he z) (he x) (heq z) (heq x) hx
  exact (idemClass_congr hρ hρ (he z) (he x) (heq z) (heq x)
    (IdemEquiv.of_conj hw hw' h₁ h₂ (he z) (heq z) hc)).symm

end Path

namespace AlgAction

open scoped Matrix.Norms.Operator

variable [TopologicalSpace G] {A B : Type*}
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
  {α : AlgAction G A} {β : AlgAction G B}
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The matrices over the algebra with a unit adjoined, as a normed algebra. -/
noncomputable def toL1 :
    Matrix ι ι (Unitization ℂ A) ≃ₐ[ℂ] Matrix ι ι (WithLp 1 (Unitization ℂ A)) :=
  (WithLp.unitizationAlgEquiv (𝕜 := ℂ) (A := A) ℂ).symm.mapMatrix

/-- A map to the matrices is continuous when the two parts of all its entries are. -/
theorem continuous_toL1 {X : Type*} [TopologicalSpace X] {F : X → Matrix ι ι (Unitization ℂ A)}
    (hfst : ∀ i j, Continuous fun x => (F x i j).fst)
    (hsnd : ∀ i j, Continuous fun x => (F x i j).snd) : Continuous fun x => toL1 (F x) := by
  refine continuous_matrix fun i j => ?_
  have h : Continuous ((WithLp.uniformEquiv_unitization_addEquiv_prod ℂ A).symm ∘
      fun x => WithLp.toLp 1 ((F x i j).fst, (F x i j).snd)) :=
    (WithLp.uniformEquiv_unitization_addEquiv_prod ℂ A).symm.continuous.comp
      ((WithLp.prod_continuous_toLp 1 ℂ A).comp ((hfst i j).prodMk (hsnd i j)))
  convert h using 1
  funext x
  rfl

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- The parts of the entries depend continuously on a matrix. -/
theorem continuous_fst_symm_toL1 (i : κ) (j : ι) :
    Continuous fun M : Matrix κ ι (WithLp 1 (Unitization ℂ A)) => (M i j).ofLp.fst :=
  continuous_fst.comp ((WithLp.prod_continuous_ofLp 1 ℂ A).comp
    ((WithLp.uniformEquiv_unitization_addEquiv_prod ℂ A).continuous.comp
      (continuous_id.matrix_elem i j)))

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- The other parts of the entries depend continuously on a matrix. -/
theorem continuous_snd_symm_toL1 (i : κ) (j : ι) :
    Continuous fun M : Matrix κ ι (WithLp 1 (Unitization ℂ A)) => (M i j).ofLp.snd :=
  continuous_snd.comp ((WithLp.prod_continuous_ofLp 1 ℂ A).comp
    ((WithLp.uniformEquiv_unitization_addEquiv_prod ℂ A).continuous.comp
      (continuous_id.matrix_elem i j)))

/-- The intertwiners between two representations form a closed set. -/
theorem isClosed_setOf_intertwines (π ρ : G → Matrix ι ι ℂ) :
    IsClosed {M : Matrix ι ι (WithLp 1 (Unitization ℂ A)) |
      Intertwines α.unitAction π ρ (toL1.symm M)} := by
  have hsymm : ∀ M : Matrix ι ι (WithLp 1 (Unitization ℂ A)),
      toL1.symm M = M.map WithLp.ofLp := fun M => rfl
  simp only [Intertwines, hsymm, Set.ofPred_forall]
  refine isClosed_iInter fun g => ?_
  have hg : Continuous (α.toFun g) :=
    α.continuous.comp (continuous_const.prodMk continuous_id)
  have key : Continuous fun M : Matrix ι ι (WithLp 1 (Unitization ℂ A)) =>
      toL1 ((M.map WithLp.ofLp).map (α.unitAction g)) := by
    refine continuous_toL1 (fun i j => ?_) fun i j => ?_
    · simpa [unitAction_apply] using continuous_fst_symm_toL1 (A := A) i j
    · simpa [unitAction_apply, Function.comp_def] using hg.comp (continuous_snd_symm_toL1 (A := A) i j)
  have hid : ∀ M : Matrix ι ι (WithLp 1 (Unitization ℂ A)),
      toL1 (M.map WithLp.ofLp) = M := fun M => rfl
  have hset : {M : Matrix ι ι (WithLp 1 (Unitization ℂ A)) |
      (π g).map (algebraMap ℂ (Unitization ℂ A)) * (M.map WithLp.ofLp).map (α.unitAction g) =
        M.map WithLp.ofLp * (ρ g).map (algebraMap ℂ (Unitization ℂ A))} =
      {M | toL1 ((π g).map (algebraMap ℂ (Unitization ℂ A))) *
        toL1 ((M.map WithLp.ofLp).map (α.unitAction g)) =
        M * toL1 ((ρ g).map (algebraMap ℂ (Unitization ℂ A)))} := by
    ext M
    simp only [Set.mem_ofPred_eq]
    rw [← toL1.injective.eq_iff, map_mul, map_mul, hid]
  rw [hset]
  exact isClosed_eq (continuous_const.mul key) (continuous_id.mul continuous_const)

variable [CompleteSpace A]

/-- An idempotent intertwiner close to another one is conjugate to it by an invertible
intertwiner. -/
theorem exists_conj_of_norm_lt {ρ : G → Matrix ι ι ℂ} {e d : Matrix ι ι (Unitization ℂ A)}
    (he : IsIdempotentElem e) (hd : IsIdempotentElem d)
    (heq : Intertwines α.unitAction ρ ρ e) (hdq : Intertwines α.unitAction ρ ρ d)
    (h : ‖toL1 d - toL1 e‖ * ‖2 * toL1 e - 1‖ < 1) :
    ∃ w w' : Matrix ι ι (Unitization ℂ A), Intertwines α.unitAction ρ ρ w ∧
      Intertwines α.unitAction ρ ρ w' ∧ w' * w = 1 ∧ w * w' = 1 ∧ w * e = d * w := by
  have : CompleteSpace (Matrix ι ι (WithLp 1 (Unitization ℂ A))) :=
    inferInstanceAs (CompleteSpace (ι → ι → WithLp 1 (Unitization ℂ A)))
  exact exists_conj_of_norm_map_lt (σ := α.unitAction)
    (T := Matrix ι ι (WithLp 1 (Unitization ℂ A))) (toL1 (ι := ι) (A := A)) he hd heq hdq h

/-- The classes of rank zero of a continuous path of idempotents agree. -/
theorem relClass_eq_of_continuous {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {ρ : G →* Matrix ι ι ℂ} (hρ : Continuous ρ) {E : X → Matrix ι ι (Unitization ℂ A)}
    (hcont : Continuous fun x => toL1 (E x)) (he : ∀ x, IsIdempotentElem (E x))
    (heq : ∀ x, Intertwines α.unitAction ρ ρ (E x)) (x y : X) :
    relClass hρ (he x) (heq x) = relClass hρ (he y) (heq y) := by
  refine IsLocallyConstant.apply_eq_of_preconnectedSpace
    (f := fun z => relClass hρ (he z) (heq z))
    ((IsLocallyConstant.iff_eventually_eq _).2 fun z => ?_) x y
  have hlim : Filter.Tendsto (fun x => ‖toL1 (E x) - toL1 (E z)‖ * ‖2 * toL1 (E z) - 1‖)
      (𝓝 z) (𝓝 0) :=
    ((hcont.sub continuous_const).norm.mul continuous_const).tendsto' _ _ (by simp)
  filter_upwards [hlim.eventually (gt_mem_nhds one_pos)] with x hx
  obtain ⟨w, w', hw, hw', h₁, h₂, hc⟩ := exists_conj_of_norm_lt (he z) (he x) (heq z) (heq x) hx
  exact (relClass_congr hρ hρ (he z) (he x) (heq z) (heq x)
    (IdemEquiv.of_conj hw hw' h₁ h₂ (he z) (heq z) hc)).symm

omit [CompleteSpace A] in
/-- Homotopic equivariant maps induce the same homomorphism. -/
theorem k0Map_eq_of_homotopy [CompleteSpace B] {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] (F : X → A →ₙₐ[ℂ] B) (hF : ∀ a, Continuous fun t => F t a)
    (hFq : ∀ t, α.IsEquivariant β (F t)) (s t : X) :
    k0Map (F s) (hFq s) = k0Map (F t) (hFq t) := by
  refine AddMonoidHom.ext fun x => ?_
  obtain ⟨n, ρ, hρ, e, he, heq, rfl⟩ := exists_eq_relClass x
  rw [k0Map_relClass, k0Map_relClass]
  exact relClass_eq_of_continuous hρ (E := fun t => e.map (unitMap (F t)))
    (continuous_toL1 (fun i j => by simpa using continuous_const)
      fun i j => by simpa using hF (e i j).snd)
    (fun t => isIdempotentElem_map_algHom he _)
    (fun t => heq.map_algHom (unitMap (F t)) (hFq t).unitMap) s t

end AlgAction

end KTheory
