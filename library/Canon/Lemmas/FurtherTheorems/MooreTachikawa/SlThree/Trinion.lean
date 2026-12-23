/-
The scaling of the trinion of SL₃.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.Pants
import Canon.Lemmas.Supplements.MooreTachikawa.Scaling
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.Weights

/-!
# The trinion of `SL₃` with its scaling

The closure of the smallest nilpotent orbit of `E₆` is a cone.  Its linear coordinates have weight
two, which gives the symplectic form and the three moment maps the weight two.

## Main definitions

* `FurtherTheorems.MooreTachikawa.SlThreeTrinion.scaling`: the scaling.

## Main results

* `FurtherTheorems.MooreTachikawa.SlThreeTrinion.isScaling`: it is compatible with the groups.
-/

noncomputable section

open TensorProduct HopfAlgebra MvPolynomial RightComodule ComplexAlgebraicGroup
open GarsideBaxter.MooreTachikawa.SlThree
open GarsideBaxter.MooreTachikawa (pointMatrix)
open LaurentPolynomial (T)
open SlThree (mat)

namespace FurtherTheorems.MooreTachikawa.SlThreeTrinion

/-- A multiple of a translate of a point of the plane is a translate of its multiple. -/
theorem orbitPoint_smul (g : Fin 3 → Matrix.SpecialLinearGroup (Fin 3) ℂ) (c : ℂ) (s : Fin 3 → ℂ)
    (x : Var) : orbitPoint g (c • s) x = c * orbitPoint g s x := by
  rcases x with ⟨l, i, j⟩ | u | u <;>
    simp only [orbitPoint, Pi.smul_apply, smul_eq_mul, Finset.mul_sum] <;>
    exact Finset.sum_congr rfl fun m _ ↦ by ring

/-- The ideal of the trinion is homogeneous. -/
theorem aeval_coord_tmul_eq_zero {p : VarPolynomial} (hp : p ∈ pantsIdeal) :
    aeval (fun x ↦ coord x ⊗ₜ[ℂ] (T 2 : LaurentPolynomial ℂ)) p = 0 := by
  have := smooth_of_finiteType_of_charZero ℂ (LaurentPolynomial ℂ)
  refine tensor_ext_of_forall_point fun t ↦ ?_
  let ev : PantsFunctions ⊗[ℂ] LaurentPolynomial ℂ →ₐ[ℂ] PantsFunctions :=
    (Algebra.TensorProduct.rid ℂ ℂ _).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id ℂ _) t)
  have hev : ∀ u, TensorProduct.rid ℂ _ (t.toLinearMap.lTensor _ u) = ev u := fun u ↦ by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul a f => simp [ev]
  rw [hev, hev, map_zero]
  refine eq_zero_of_orbitEval fun g s hs ↦ ?_
  have key : ((orbitEval g s hs).comp ev).comp
      (aeval fun x ↦ coord x ⊗ₜ[ℂ] (T 2 : LaurentPolynomial ℂ)) =
        aeval (orbitPoint g (t (T 2) • s)) := algHom_ext fun x ↦ by
    simp [ev, orbitPoint_smul]
  exact (DFunLike.congr_fun key p).trans (mem_pantsIdeal.1 hp g _ (by
    simp only [Pi.smul_apply, ← Finset.smul_sum, hs, smul_zero]))

/-- The coaction of the functions on `ℂ^×`. -/
def coact : PantsFunctions →ₐ[ℂ] PantsFunctions ⊗[ℂ] LaurentPolynomial ℂ :=
  Ideal.Quotient.liftₐ pantsIdeal (aeval fun x ↦ coord x ⊗ₜ[ℂ] (T 2 : LaurentPolynomial ℂ))
    fun _ hp ↦ aeval_coord_tmul_eq_zero hp

/-- The coordinates have weight two. -/
theorem coord_mem (x : Var) : coord x ∈ Scaling.weightSpace coact 2 :=
  aeval_X _ x

/-- The brackets of the coordinates have weight two. -/
theorem mk_bracketTable_mem (x y : Var) :
    Ideal.Quotient.mk pantsIdeal (bracketTable x y) ∈ Scaling.weightSpace coact 2 := by
  let W := (Scaling.weightSpace coact 2).comap (Ideal.Quotient.mkₐ ℂ pantsIdeal).toLinearMap
  have hX : ∀ x, (X x : VarPolynomial) ∈ W := coord_mem
  have hS : ∀ (c : ℂ) x, c • (X x : VarPolynomial) ∈ W := fun c x ↦ W.smul_mem c (hX x)
  have hm : ∀ l i j, momentEntry l i j ∈ W := fun l i j ↦
    sub_mem (hX _) (W.smul_mem _ (sum_mem fun k _ ↦ hX _))
  have hI : ∀ (P : Prop) [Decidable P] {a b : VarPolynomial}, a ∈ W → b ∈ W →
      (if P then a else b) ∈ W := fun P _ a b ha hb ↦ by split_ifs <;> assumption
  have h0 := W.zero_mem
  suffices bracketTable x y ∈ W from this
  rcases x with ⟨l, i, j⟩ | u | u <;> rcases y with ⟨l', i', j'⟩ | v | v
  · exact hI _ (sub_mem (hI _ (hX _) h0) (hI _ (hX _) h0)) h0
  · exact sub_mem (hI _ (hS _ _) h0) (hI _ (hX _) h0)
  · exact sub_mem (hI _ (hX _) h0) (hI _ (hS _ _) h0)
  · exact sub_mem (hI _ (hX _) h0) (hI _ (hS _ _) h0)
  · exact neg_mem (sum_mem fun _ _ ↦ hS _ _)
  · exact neg_mem (sum_mem fun _ _ ↦ hI _ (hm _ _ _) h0)
  · exact sub_mem (hI _ (hS _ _) h0) (hI _ (hX _) h0)
  · exact sum_mem fun _ _ ↦ hI _ (hm _ _ _) h0
  · exact sum_mem fun _ _ ↦ hS _ _

/-- The scaling of the coordinates. -/
def scaling : Scaling pantsPoisson :=
  .ofWeights (w := fun _ ↦ 2) adjoin_range_coord coord_mem fun x y ↦ by
    rw [pantsPoisson_coord]
    exact mk_bracketTable_mem x y

/-- A point acts on a function of weight `n` by the value of the monomial of degree `n`. -/
theorem scaling_act (t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ) {x : PantsFunctions} {n : ℤ}
    (hx : x ∈ Scaling.weightSpace coact n) : scaling.act t x = t (T n) • x :=
  Scaling.ofWeights_act _ _ _ t hx

/-- The points of a leg respect linear forms. -/
theorem act_coord_mem (r : Fin 3) (g : (specialLinear 3).Point) (x : Var) :
    (pants.action r).act g (coord x) ∈ Scaling.weightSpace coact 2 := by
  let W := Scaling.weightSpace coact 2
  have hadj : ((pointMatrix g).1.map (algebraMap ℂ PantsFunctions)).adjugate =
      (pointMatrix g).1.adjugate.map (algebraMap ℂ PantsFunctions) :=
    ((algebraMap ℂ PantsFunctions).map_adjugate _).symm
  have hl : ∀ (c : ℂ) {w}, w ∈ W → algebraMap ℂ PantsFunctions c * w ∈ W := fun c w hw ↦
    Algebra.smul_def c w ▸ W.smul_mem c hw
  have hr : ∀ (c : ℂ) {w}, w ∈ W → w * algebraMap ℂ PantsFunctions c ∈ W := fun c w hw ↦
    mul_comm w _ ▸ hl c hw
  rw [pants_act_coord]
  rcases x with ⟨l, i, j⟩ | u | u
  · simp only [legVar, hadj, Matrix.mul_apply, Matrix.map_apply, momentMatrix, Matrix.of_apply]
    split_ifs
    · exact sum_mem fun _ _ ↦ hr _ (sum_mem fun _ _ ↦ hl _ (coord_mem _))
    · exact coord_mem _
  · simp only [legVar, hadj, Matrix.map_apply]
    exact sum_mem fun _ _ ↦ hl _ (coord_mem _)
  · exact sum_mem fun _ _ ↦ hr _ (coord_mem _)

/-- **The scaling of the trinion of `SL₃` is compatible with the groups.** -/
theorem isScaling : Supplements.MooreTachikawa.IsScaling pants scaling := by
  refine ⟨fun r t g x ↦ ?_, fun r t ξ ↦ scaling_act t ?_⟩
  · refine DFunLike.congr_fun (AlgHom.ext_of_adjoin_eq_top
      (φ₁ := (scaling.act t).comp ((pants.action r).act g))
      (φ₂ := ((pants.action r).act g).comp (scaling.act t)) adjoin_range_coord ?_) x
    rintro _ ⟨x, rfl⟩
    refine (scaling_act t (act_coord_mem r g x)).trans ?_
    exact (map_smul ((pants.action r).act g) _ _).symm.trans
      (congrArg ((pants.action r).act g) (scaling_act t (coord_mem x)).symm)
  · rw [pants_comoment]
    exact sum_mem fun i _ ↦ sum_mem fun j _ ↦ Submodule.smul_mem _ _ (coord_mem _)

end FurtherTheorems.MooreTachikawa.SlThreeTrinion
