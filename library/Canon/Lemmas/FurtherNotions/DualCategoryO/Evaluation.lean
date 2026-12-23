/-
The two-dimensional evaluation modules over the Borel algebra of quantum affine sl(2).
-/
import Canon.Lemmas.FurtherTheory.QuantumAffine.NodeZeroSlTwo
import Canon.Lemmas.GarsideBaxter.Baxter.Restrict

/-!
# Evaluation modules over the Borel algebra for `sl(2)`

The module `V(a)` has coordinates `(w_0, w_1)` with `k (w_0, w_1) = (q w_0, q⁻¹ w_1)`,
`e_1 (w_0, w_1) = (w_1, 0)` and `e_0 (w_0, w_1) = (0, a q⁻¹ w_0)`.

## Main definitions

* `FurtherNotions.Evaluation.evalBorelModule`: the module `V(a)`.
* `FurtherNotions.Evaluation.coord`: its coordinates.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine GarsideBaxter.Baxter
open QuantumGroup.CartanDatum (slTwo)
open scoped ModuleCat

namespace FurtherNotions.Evaluation

variable {q : ℂˣ} (hq : ¬ IsOfFinOrder q) (a : ℂˣ)

/-- The evaluation module `V(a)`. -/
noncomputable def evalBorelModule : ModuleCat.{0} (borel slTwo q) :=
  Borel.restrict slTwo q (evalModule slTwo hq a)

/-- The coordinates of `V(a)`. -/
noncomputable def coord : (Fin 2 → ℂ) ≃ₗ[ℂ] evalBorelModule hq a :=
  (evalCoord slTwo hq a).trans (toRestrict _)

/-- The elements of the Borel algebra act by their matrices. -/
theorem smul_coord (u : QuantumAffine slTwo q) (h : toLoop slTwo q u ∈ borel slTwo q)
    (w : Fin 2 → ℂ) : (⟨_, h⟩ : borel slTwo q) • coord hq a w =
      coord hq a ((evalRep slTwo q a (sub_inv_ne_zero hq) u).mulVec w) :=
  smul_toRestrict _ u h _

/-- The action of `k^{±1}`. -/
theorem k_smul_coord (s : ℤˣ) (w : Fin 2 → ℂ) : Borel.k slTwo q s 0 • coord hq a w =
    coord hq a ![((q ^ (s : ℤ) : ℂˣ) : ℂ) * w 0, ((q ^ (-s : ℤ) : ℂˣ) : ℂ) * w 1] := by
  refine (smul_coord hq a _ (Borel.k slTwo q s 0).2 w).trans (congrArg _ (funext fun j => ?_))
  fin_cases j <;>
    simp [evalRep, QuantumAffine.k, freeK, evalGen, FurtherTheory.SlTwoNode.qPow_eq,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The action of `e_1`. -/
theorem e_smul_coord (w : Fin 2 → ℂ) :
    Borel.e slTwo q 0 • coord hq a w = coord hq a ![w 1, 0] := by
  refine (smul_coord hq a _ (Borel.e slTwo q 0).2 w).trans (congrArg _ (funext fun j => ?_))
  fin_cases j <;>
    simp [evalRep, x, freeX, evalGen, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The action of `e_0`. -/
theorem eZero_smul_coord {l : List (Fin 1)} {j : Fin 1} (hp : IsHighestRootPath slTwo l j)
    (h : toLoop slTwo q (eZero slTwo q l j) ∈ borel slTwo q) (w : Fin 2 → ℂ) :
    (⟨_, h⟩ : borel slTwo q) • coord hq a w = coord hq a ![0, a * (q : ℂ)⁻¹ * w 0] := by
  obtain ⟨rfl, rfl⟩ := isHighestRootPath_slTwo hp
  refine (smul_coord hq a _ h w).trans (congrArg _ (funext fun j => ?_))
  rw [eZero_slTwo]
  fin_cases j <;>
    simp [evalRep, x, freeX, QuantumAffine.k, freeK, evalGen, FurtherTheory.SlTwoNode.qPow_eq,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The element `k_0⁻¹` is `k`. -/
theorem kZero_neg_one : Borel.kZero slTwo q (-1) = Borel.k slTwo q 1 0 :=
  Subtype.ext FurtherTheory.SlTwoNode.kZero_neg_one

/-- `k^{±1}` on the first basis vector. -/
theorem k_smul_upper (s : ℤˣ) : Borel.k slTwo q s 0 • coord hq a ![1, 0] =
    ((q ^ (s : ℤ) : ℂˣ) : ℂ) • coord hq a ![1, 0] := by
  rw [k_smul_coord, ← map_smul]
  exact congrArg _ (funext fun j => by fin_cases j <;> simp)

/-- `k^{±1}` on the second basis vector. -/
theorem k_smul_lower (s : ℤˣ) : Borel.k slTwo q s 0 • coord hq a ![0, 1] =
    ((q ^ (-s : ℤ) : ℂˣ) : ℂ) • coord hq a ![0, 1] := by
  rw [k_smul_coord, ← map_smul]
  exact congrArg _ (funext fun j => by fin_cases j <;> simp)

/-- `e_1` takes the second basis vector to the first. -/
theorem e_smul_lower : Borel.e slTwo q 0 • coord hq a ![0, 1] = coord hq a ![1, 0] :=
  e_smul_coord hq a _

/-- `e_0` takes the first basis vector to a multiple of the second. -/
theorem eZero_smul_upper (h : toLoop slTwo q (eZero slTwo q [] 0) ∈ borel slTwo q) :
    (⟨_, h⟩ : borel slTwo q) • coord hq a ![1, 0] =
      ((a : ℂ) * (q : ℂ)⁻¹) • coord hq a ![0, 1] := by
  rw [eZero_smul_coord hq a isHighestRootPath_nil, ← map_smul]
  exact congrArg _ (funext fun j => by fin_cases j <;> simp)

/-- A perfect pairing of evaluation modules for which `k` and `e_1` are adjoint to their images
under the inverse of the antipode. -/
theorem exists_pairing (b : ℂˣ) :
    ∃ φ : evalBorelModule hq b →ₗ[ℂ] Dual ℂ (evalBorelModule hq a), Function.Injective φ ∧
      Function.Surjective φ ∧ ∀ w x, φ (coord hq b w) (coord hq a x) =
        w 1 * x 0 - (q : ℂ) * w 0 * x 1 := by
  let t := coord hq a
  let t' := coord hq b
  let φ : evalBorelModule hq b →ₗ[ℂ] Dual ℂ (evalBorelModule hq a) :=
    LinearMap.mk₂ ℂ (fun u v => t'.symm u 1 * t.symm v 0 - (q : ℂ) * t'.symm u 0 * t.symm v 1)
      (fun u u' v => by simp; ring) (fun c u v => by simp; ring) (fun u v v' => by simp; ring)
      (fun c u v => by simp; ring)
  have hφ : ∀ w x, φ (t' w) (t x) = w 1 * x 0 - (q : ℂ) * w 0 * x 1 := fun w x => by
    simp [φ]
  have hinj : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun u hu => by
    obtain ⟨w, rfl⟩ := t'.surjective u
    have h0 := LinearMap.congr_fun hu (t ![1, 0])
    have h1 := LinearMap.congr_fun hu (t ![0, 1])
    rw [hφ] at h0 h1
    rw [show w = 0 from funext fun j => by fin_cases j <;> simp_all, map_zero]
  have : Module.Finite ℂ (evalBorelModule hq a) := Module.Finite.equiv t
  have : Module.Finite ℂ (evalBorelModule hq b) := Module.Finite.equiv t'
  exact ⟨φ, hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    ((t'.finrank_eq.symm.trans t.finrank_eq).trans Subspace.dual_finrank_eq.symm)).1 hinj, hφ⟩

/-- The weights of `V(a)` are finite in number. -/
theorem finite_weights (l : Dual ℂ (evalBorelModule hq a)) : {ω : Fin 1 → ℂˣ |
    ∃ v ∈ Borel.weightSpace slTwo q (evalBorelModule hq a) ω, l v ≠ 0}.Finite := by
  have : Module.Finite ℂ (evalBorelModule hq a) := Module.Finite.equiv (coord hq a)
  exact (WellFoundedGT.finite_ne_bot_of_iSupIndep
    (GarsideBaxter.Borel.iSupIndep_weightSpace slTwo q (evalBorelModule hq a))).subset
      fun ω ⟨v, hv, hne⟩ h => hne (by rw [(Submodule.eq_bot_iff _).1 h v hv, map_zero])

variable {a} in
/-- The parameters of two evaluation modules with a pairing for which `e_1` and `e_0` are adjoint up
to factors. -/
theorem eq_of_pairing {b : ℂˣ} {φ : evalBorelModule hq b →ₗ[ℂ] Dual ℂ (evalBorelModule hq a)}
    (hφ : Function.Injective φ) {c d : ℂ}
    (hk : ∀ u v, φ (Borel.k slTwo q 1 0 • u) v = φ u (Borel.k slTwo q (-1) 0 • v))
    (he : ∀ u, φ (Borel.e slTwo q 0 • u) (coord hq a ![0, 1]) = c * φ u (coord hq a ![1, 0]))
    (h : toLoop slTwo q (eZero slTwo q [] 0) ∈ borel slTwo q)
    (h0 : ∀ u, φ ((⟨_, h⟩ : borel slTwo q) • u) (coord hq a ![1, 0]) =
      d * φ u (coord hq a ![0, 1])) : b * (q : ℂ)⁻¹ = d * c := by
  have h1 : φ (coord hq b ![0, 1]) (coord hq a ![0, 1]) = 0 := by
    have h := hk (coord hq b ![0, 1]) (coord hq a ![0, 1])
    rw [k_smul_lower, k_smul_lower, map_smul, map_smul, LinearMap.smul_apply, ← sub_eq_zero,
      ← sub_smul] at h
    refine (smul_eq_zero.1 h).resolve_left fun h' => FurtherTheory.SlTwoNode.sub_inv_ne_zero hq ?_
    simpa [sub_eq_zero, eq_comm] using h'
  have h2 := he (coord hq b ![0, 1])
  have h3 : φ (coord hq b ![0, 1]) (coord hq a ![1, 0]) ≠ 0 := fun h => by
    have h4 : coord hq b ![0, 1] = 0 := hφ (LinearMap.ext fun v => by
      obtain ⟨w, rfl⟩ := (coord hq a).surjective v
      rw [show w = w 0 • ![1, 0] + w 1 • ![0, 1] by funext j; fin_cases j <;> simp, map_add,
        map_smul, map_smul, map_add, map_smul, map_smul, h, h1, smul_zero, smul_zero, add_zero,
        map_zero, LinearMap.zero_apply])
    exact one_ne_zero (congrFun ((LinearEquiv.map_eq_zero_iff _).1 h4) 1)
  have h5 := h0 (coord hq b ![1, 0])
  rw [eZero_smul_upper, map_smul, LinearMap.smul_apply, smul_eq_mul] at h5
  rw [e_smul_lower] at h2
  refine mul_right_cancel₀ h3 (h5.trans ?_)
  rw [mul_assoc, ← h2]

end FurtherNotions.Evaluation
