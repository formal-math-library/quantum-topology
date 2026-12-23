/-
The three groups acting on the coordinates of the trinion of SL₃.
-/
import Canon.RingTheory.HopfAlgebra.SpecialLinearGroup
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.Model
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SpecialLinearPoints
import Canon.Lemmas.InvariantTheory.Comodule.Points

/-!
# The actions on the coordinates of the trinion of `SL₃`

A matrix `M` of determinant one, with inverse its adjugate, acts on one leg of a family of values
of the coordinates.  This one formula gives the coaction, the actions of the points and their
effect on the translates of the plane.

## Main definitions

* `GarsideBaxter.MooreTachikawa.SlThree.legVar r M f`: the values `f` moved by `M` on the leg `r`.
* `GarsideBaxter.MooreTachikawa.SlThree.legAct r h`: the action of a matrix on the polynomials.
* `GarsideBaxter.MooreTachikawa.SlThree.varComodule r`: the coaction of the leg `r`.

## Main results

* `GarsideBaxter.MooreTachikawa.SlThree.legVar_legVar`: moves compose.
* `GarsideBaxter.MooreTachikawa.SlThree.legAct_mem_pantsIdeal`: the ideal is stable.
* `GarsideBaxter.MooreTachikawa.SlThree.reynolds_varComodule`: the points act by `legAct`.
-/

noncomputable section

open MvPolynomial Function Matrix TensorProduct Coalgebra HopfAlgebra

namespace GarsideBaxter.MooreTachikawa.SlThree

section

variable {T T' : Type*} [CommRing T] [CommRing T']

/-- The matrix of the values of the moment of the leg `l`. -/
def momentMatrix (f : Var → T) (l : Fin 3) : Matrix (Fin 3) (Fin 3) T :=
  Matrix.of fun i j ↦ f (.moment l i j)

/-- The values `f` of the coordinates moved by `M` on the leg `r`: the moment is conjugated by
`M`, the adjugate taken as inverse, and the tensor and cotensor are moved on that leg. -/
def legVar (r : Fin 3) (M : Matrix (Fin 3) (Fin 3) T) (f : Var → T) : Var → T
  | .moment l i j => if l = r then (M.adjugate * momentMatrix f l * M) i j else f (.moment l i j)
  | .tensor u => ∑ k, M.adjugate (u r) k * f (.tensor (update u r k))
  | .cotensor u => ∑ k, f (.cotensor (update u r k)) * M k (u r)

/-- Ring maps pass through a move. -/
theorem map_legVar {F : Type*} [FunLike F T T'] [RingHomClass F T T'] (φ : F) (r : Fin 3)
    (M : Matrix (Fin 3) (Fin 3) T) (f : Var → T) (x : Var) :
    φ (legVar r M f x) = legVar r (M.map φ) (φ ∘ f) x := by
  have hadj : (M.map φ).adjugate = M.adjugate.map φ :=
    ((φ : T →+* T').map_adjugate M).symm
  cases x <;>
    simp [legVar, momentMatrix, Matrix.mul_apply, apply_ite φ, map_sum, hadj, Finset.sum_mul]

/-- Moves on one leg compose. -/
theorem legVar_legVar (r : Fin 3) (M M' : Matrix (Fin 3) (Fin 3) T) (f : Var → T) :
    legVar r M (legVar r M' f) = legVar r (M' * M) f := by
  funext x
  rw [legVar.eq_def r (M' * M), adjugate_mul_distrib]
  rcases x with ⟨l, i, j⟩ | u | u <;> simp only [legVar]
  · split_ifs with h
    · subst h
      rw [show momentMatrix (legVar l M' f) l = M'.adjugate * momentMatrix f l * M' from
        Matrix.ext fun a b ↦ by simp [momentMatrix, legVar]]
      simp only [Matrix.mul_assoc]
    · rfl
  · simp only [update_self, update_idem, Finset.mul_sum, Matrix.mul_apply, Finset.sum_mul,
      mul_assoc]
    exact Finset.sum_comm
  · simp only [update_self, update_idem, Finset.mul_sum, Matrix.mul_apply, Finset.sum_mul,
      mul_assoc]
    exact Finset.sum_comm

/-- The identity moves nothing. -/
theorem legVar_one (r : Fin 3) (f : Var → T) : legVar r 1 f = f := by
  funext x
  rcases x with ⟨l, i, j⟩ | u | u <;> simp [legVar, momentMatrix, one_apply]

/-- Moves on different legs commute. -/
theorem legVar_comm {r s : Fin 3} (hrs : r ≠ s) (M M' : Matrix (Fin 3) (Fin 3) T) (f : Var → T) :
    legVar r M (legVar s M' f) = legVar s M' (legVar r M f) := by
  funext x
  rcases x with ⟨l, i, j⟩ | u | u
  · rcases eq_or_ne l r with rfl | h
    · simp [legVar, momentMatrix, hrs]
    · rcases eq_or_ne l s with rfl | h' <;> simp [legVar, momentMatrix, *]
  all_goals
    simp only [legVar, Finset.mul_sum, Finset.sum_mul, update_of_ne hrs, update_of_ne hrs.symm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    rw [update_comm hrs.symm]
    ring

end

/-- The moment of a translate of a point of the plane. -/
theorem momentMatrix_orbitPoint (g : Fin 3 → SpecialLinearGroup (Fin 3) ℂ) (s : Fin 3 → ℂ)
    (l : Fin 3) :
    momentMatrix (orbitPoint g s) l = (g l).1 * diagonal s * (g l)⁻¹.1 :=
  Matrix.ext fun i j ↦ by rw [SpecialLinearGroup.coe_inv]; exact orbitPoint_moment g s l i j

/-- A move of a translate of a point of the plane is a translate. -/
theorem legVar_orbitPoint (r : Fin 3) (h : SpecialLinearGroup (Fin 3) ℂ)
    (g : Fin 3 → SpecialLinearGroup (Fin 3) ℂ) (s : Fin 3 → ℂ) :
    legVar r h.1 (orbitPoint g s) = orbitPoint (update g r (h⁻¹ * g r)) s := by
  funext x
  rcases x with ⟨l, i, j⟩ | u | u
  · rw [show orbitPoint (update g r (h⁻¹ * g r)) s (.moment l i j) =
      momentMatrix (orbitPoint (update g r (h⁻¹ * g r)) s) l i j from rfl, momentMatrix_orbitPoint]
    simp only [legVar]
    split_ifs with hl
    · subst hl
      rw [momentMatrix_orbitPoint, update_self, _root_.mul_inv_rev, inv_inv,
        SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, ← SpecialLinearGroup.coe_inv]
      simp only [Matrix.mul_assoc]
    · rw [update_of_ne hl, ← momentMatrix_orbitPoint]
      rfl
  all_goals
    have hp : ∀ (a : Fin 3 → Fin 3 → ℂ) k, ∏ l, a l (update u r k l) =
        a r k * ∏ l ∈ Finset.univ.erase r, a l (u l) := fun a k ↦ by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r), update_self]
      exact congrArg _ (Finset.prod_congr rfl fun l hl ↦ by
        rw [update_of_ne (Finset.ne_of_mem_erase hl)])
    simp only [legVar, orbitPoint, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
  · simp only [hp fun l i ↦ (g l).1 i m]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r), update_self, SpecialLinearGroup.coe_mul,
      SpecialLinearGroup.coe_inv, Matrix.mul_apply, Finset.prod_congr
        (s₁ := Finset.univ.erase r) (f := fun l ↦ (update g r (h⁻¹ * g r) l).1 (u l) m) rfl
        fun l hl ↦ by rw [update_of_ne (Finset.ne_of_mem_erase hl)]]
    simp only [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  · simp only [hp fun l i ↦ (g l)⁻¹.1 m i]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r), update_self, _root_.mul_inv_rev, inv_inv,
      SpecialLinearGroup.coe_mul, Matrix.mul_apply, Finset.prod_congr
        (s₁ := Finset.univ.erase r) (f := fun l ↦ (update g r (h⁻¹ * g r) l)⁻¹.1 m (u l)) rfl
        fun l hl ↦ by rw [update_of_ne (Finset.ne_of_mem_erase hl)]]
    simp only [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- The action of a matrix on the polynomials on the leg `r`. -/
def legAct (r : Fin 3) (h : SpecialLinearGroup (Fin 3) ℂ) : VarPolynomial →ₐ[ℂ] VarPolynomial :=
  aeval (legVar r (h.1.map (algebraMap ℂ VarPolynomial)) X)

/-- A matrix at a coordinate. -/
theorem legAct_X (r : Fin 3) (h : SpecialLinearGroup (Fin 3) ℂ) (x : Var) :
    legAct r h (X x) = legVar r (h.1.map (algebraMap ℂ VarPolynomial)) X x :=
  aeval_X _ x

/-- An algebra map after a matrix at a coordinate. -/
theorem algHom_legAct_X {T : Type*} [CommRing T] [Algebra ℂ T] (φ : VarPolynomial →ₐ[ℂ] T)
    (r : Fin 3) (h : SpecialLinearGroup (Fin 3) ℂ) (x : Var) :
    φ (legAct r h (X x)) = legVar r (h.1.map (algebraMap ℂ T)) (φ ∘ X) x := by
  rw [legAct_X, map_legVar, Matrix.map_map]
  congr 2
  funext a
  exact φ.commutes a

/-- Matrices on one leg compose. -/
theorem legAct_mul (r : Fin 3) (h h' : SpecialLinearGroup (Fin 3) ℂ) (p : VarPolynomial) :
    legAct r (h * h') p = legAct r h (legAct r h' p) := by
  refine DFunLike.congr_fun (f := legAct r (h * h')) (g := (legAct r h).comp (legAct r h'))
    (MvPolynomial.algHom_ext fun x ↦ ?_) p
  rw [AlgHom.comp_apply, algHom_legAct_X, show legAct r h ∘ X = legVar r
      (h.1.map (algebraMap ℂ VarPolynomial)) X from funext (legAct_X r h), legVar_legVar, legAct_X,
    SpecialLinearGroup.coe_mul, Matrix.map_mul]

/-- Matrices on different legs commute. -/
theorem legAct_comm {r s : Fin 3} (hrs : r ≠ s) (h h' : SpecialLinearGroup (Fin 3) ℂ)
    (p : VarPolynomial) : legAct r h (legAct s h' p) = legAct s h' (legAct r h p) := by
  refine DFunLike.congr_fun (f := (legAct r h).comp (legAct s h'))
    (g := (legAct s h').comp (legAct r h)) (MvPolynomial.algHom_ext fun x ↦ ?_) p
  rw [AlgHom.comp_apply, AlgHom.comp_apply, algHom_legAct_X, algHom_legAct_X,
    show legAct r h ∘ X = legVar r (h.1.map (algebraMap ℂ VarPolynomial)) X from
      funext (legAct_X r h),
    show legAct s h' ∘ X = legVar s (h'.1.map (algebraMap ℂ VarPolynomial)) X from
      funext (legAct_X s h'), legVar_comm hrs.symm]

/-- The value of a moved polynomial at a translate of a point of the plane. -/
theorem aeval_orbitPoint_legAct (r : Fin 3) (h : SpecialLinearGroup (Fin 3) ℂ)
    (g : Fin 3 → SpecialLinearGroup (Fin 3) ℂ) (s : Fin 3 → ℂ) (p : VarPolynomial) :
    aeval (orbitPoint g s) (legAct r h p) =
      aeval (orbitPoint (update g r (h⁻¹ * g r)) s) p := by
  refine DFunLike.congr_fun (f := (aeval (orbitPoint g s)).comp (legAct r h))
    (MvPolynomial.algHom_ext fun x ↦ ?_) p
  rw [AlgHom.comp_apply, algHom_legAct_X, aeval_X,
    show aeval (orbitPoint g s) ∘ X = orbitPoint g s from funext (aeval_X _),
    Algebra.algebraMap_self, RingHom.coe_id, Matrix.map_id, legVar_orbitPoint]

/-- The ideal of the trinion is stable under the three groups. -/
theorem legAct_mem_pantsIdeal (r : Fin 3) (h : SpecialLinearGroup (Fin 3) ℂ) {p : VarPolynomial}
    (hp : p ∈ pantsIdeal) : legAct r h p ∈ pantsIdeal :=
  mem_pantsIdeal.2 fun g s hs ↦ by
    rw [aeval_orbitPoint_legAct]
    exact mem_pantsIdeal.1 hp _ s hs

/-- The coaction of the inverse on the leg `r`. -/
def legCoact (r : Fin 3) :
    VarPolynomial →ₐ[ℂ] VarPolynomial ⊗[ℂ] SpecialLinearFunctions ℂ 3 :=
  aeval (legVar r ((SpecialLinearFunctions.generic ℂ 3).map Algebra.TensorProduct.includeRight)
    fun x ↦ X x ⊗ₜ 1)

/-- An algebra map after the coaction at a coordinate. -/
theorem algHom_legCoact_X {T : Type*} [CommRing T] [Algebra ℂ T]
    (φ : VarPolynomial ⊗[ℂ] SpecialLinearFunctions ℂ 3 →ₐ[ℂ] T) (r : Fin 3) (x : Var) :
    φ (legCoact r (X x)) = legVar r
      ((SpecialLinearFunctions.generic ℂ 3).map (φ ∘ Algebra.TensorProduct.includeRight))
      (fun y ↦ φ (X y ⊗ₜ 1)) x := by
  rw [legCoact, aeval_X, map_legVar, Matrix.map_map]
  rfl

/-- The comodule of the polynomials on the leg `r`. -/
def varComodule (r : Fin 3) : RightComodule ℂ (SpecialLinearFunctions ℂ 3) VarPolynomial :=
  RightComodule.ofAlgHom (legCoact r)
    (by
      have h : ((Algebra.TensorProduct.assoc ℂ ℂ ℂ _ _ _).toAlgHom.comp
          (Algebra.TensorProduct.map (legCoact r) (AlgHom.id ℂ _))).comp (legCoact r) =
          (Algebra.TensorProduct.map (AlgHom.id ℂ _)
            (Bialgebra.comulAlgHom ℂ _)).comp (legCoact r) := by
        refine MvPolynomial.algHom_ext fun x ↦ ?_
        let ι : VarPolynomial ⊗[ℂ] SpecialLinearFunctions ℂ 3 →ₐ[ℂ]
            VarPolynomial ⊗[ℂ] (SpecialLinearFunctions ℂ 3 ⊗[ℂ] SpecialLinearFunctions ℂ 3) :=
          (Algebra.TensorProduct.assoc ℂ ℂ ℂ _ _ _).toAlgHom.comp Algebra.TensorProduct.includeLeft
        simp only [AlgHom.comp_apply]
        rw [← AlgHom.comp_apply, algHom_legCoact_X, algHom_legCoact_X,
          show (fun y ↦ ((Algebra.TensorProduct.assoc ℂ ℂ ℂ _ _ _).toAlgHom.comp
            (Algebra.TensorProduct.map (legCoact r) (AlgHom.id ℂ _))) (X y ⊗ₜ 1)) =
              fun y ↦ ι (legCoact r (X y)) from rfl]
        simp only [algHom_legCoact_X ι, legVar_legVar]
        congr 1
        · ext i j
          have hc : comul (R := ℂ) (SpecialLinearFunctions.entry ℂ 3 i j) =
              ∑ c, SpecialLinearFunctions.entry ℂ 3 i c ⊗ₜ[ℂ]
                SpecialLinearFunctions.entry ℂ 3 c j :=
            SpecialLinearFunctions.comulAlg_entry ℂ 3 i j
          simp [ι, Matrix.mul_apply, SpecialLinearFunctions.generic, hc, tmul_sum,
            Algebra.TensorProduct.one_def]
        · funext y
          simp [ι, Algebra.TensorProduct.one_def]
      exact LinearMap.ext fun a ↦ DFunLike.congr_fun h a)
    (by
      have h : ((Algebra.TensorProduct.rid ℂ ℂ _).toAlgHom.comp
          (Algebra.TensorProduct.map (AlgHom.id ℂ _) (Bialgebra.counitAlgHom ℂ _))).comp
            (legCoact r) = AlgHom.id ℂ _ := by
        refine MvPolynomial.algHom_ext fun x ↦ ?_
        rw [AlgHom.comp_apply, algHom_legCoact_X, AlgHom.id_apply]
        refine (congrFun (congrArg₂ (legVar r) ?_ ?_) x).trans (congrFun (legVar_one r X) x)
        · ext i j : 2
          have hc : counit (R := ℂ) (SpecialLinearFunctions.entry ℂ 3 i j) =
              (1 : Matrix (Fin 3) (Fin 3) ℂ) i j := SpecialLinearFunctions.counitAlg_entry ℂ 3 i j
          rcases eq_or_ne i j with rfl | hij <;>
            simp [SpecialLinearFunctions.generic, *]
        · funext y
          simp
      exact LinearMap.ext fun a ↦ DFunLike.congr_fun h a)

/-- The comodule of a leg is a comodule algebra. -/
theorem isAlgebraCoaction_varComodule (r : Fin 3) : (varComodule r).IsAlgebraCoaction :=
  RightComodule.isAlgebraCoaction_ofAlgHom _ _

/-- The points act by their matrices. -/
theorem reynolds_varComodule (r : Fin 3) (g : SpecialLinearFunctions ℂ 3 →ₐ[ℂ] ℂ)
    (p : VarPolynomial) :
    (varComodule r).reynolds g.toLinearMap p = legAct r (pointMatrix g) p := by
  rw [← (isAlgebraCoaction_varComodule r).point_apply]
  refine DFunLike.congr_fun (MvPolynomial.algHom_ext fun x ↦ ?_) p
  rw [legAct_X]
  refine Eq.trans (algHom_legCoact_X ((Algebra.TensorProduct.rid ℂ ℂ _).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id ℂ _) g)) r x) ?_
  congr 1
  · ext i j : 2
    simp [pointMatrix, MvPolynomial.smul_eq_C_mul]
  · funext y
    simp

end GarsideBaxter.MooreTachikawa.SlThree
