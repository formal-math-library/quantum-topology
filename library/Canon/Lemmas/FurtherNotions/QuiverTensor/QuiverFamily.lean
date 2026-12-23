/-
The algebras of quantum differential operators on a quiver in Rep_q(GL_d).
-/
import Canon.Lemmas.FurtherNotions.QuantumQuiver.LocalizedWeights
import Canon.Lemmas.FurtherNotions.QuiverTensor.GaugedFamily

/-!
# `D_q(Mat(Q, d))` and `D_q(Mat(Q, d))°` in `Rep_q(∏ GL_(d v))`

The matrix of an arrow from `r` to `c` transforms as the tensor product of the vector representation
at `r` and the dual of that at `c`.

* `FurtherNotions.QuiverTensor.quiverFamily q Q d`: the algebra `D_q(Mat(Q, d))`.
* `FurtherNotions.QuiverTensor.localizedFamily q Q d`: the algebra `D_q(Mat(Q, d))°`.
-/

noncomputable section

open QuantumGroup QuantumGroup.QuiverFrobenius FurtherNotions.QuantumQuiver
open FurtherProofs.QuiverAzumaya

namespace FurtherNotions.QuiverTensor

/-- The products of entries of different weights are independent. -/
theorem iSupIndep_of_isWeighted {Q : SourceTargetQuiver.{0, 0}} [Fintype Q.I₀] [DecidableEq Q.I₀]
    {d : Q.I₀ → ℕ} {q : ℂˣ} {A : Type} [Ring A] [Algebra ℂ A] {ι : Type} {r c : ι → Q.I₀}
    {M : ∀ n, Matrix (Fin (d (r n))) (Fin (d (c n))) A} {ρ : QuantumGlModuleAlgebra q d A}
    (h : IsWeighted ρ M ⊥) : iSupIndep (weightPiece (matrixEntry M) matrixWeight) := by
  have hi := iSupIndep_map_weightPiece h (id : (Σ v, Fin (d v)) → _)
  refine fun x => Submodule.disjoint_def.2 fun a ha ha' => (Submodule.mem_bot _).1
    ((quotientMk_eq_zero _).1 (Submodule.disjoint_def.1 (hi x) (quotientMk ⊥ a) ⟨a, ha, rfl⟩ ?_))
  simp_rw [← Submodule.map_iSup]
  exact ⟨a, ha', rfl⟩

section Gauge

variable {q : ℂˣ} {Q : SourceTargetQuiver.{0, 0}} [Fintype Q.I₀] [DecidableEq Q.I₀]
  [LinearOrder Q.I₁] {d : Q.I₀ → ℕ} {A : Type} [Ring A] [Algebra ℂ A] {G : Q.MatrixFamily d A}

/-- The coefficients of the representations gauge a family of constants. -/
theorem gauge_rowRep (h : IsQuiverFamily q G) :
    IsQuiverFamily q (gaugeFamily (fun v => rowCoeff A (rowRep d q v))
      (fun v => colCoeff A (colRep d q v))
      fun x => (G x).map (constHom (k := ℂ) (H := ProductUq d q))) :=
  (h.map (constHom (k := ℂ) (H := ProductUq d q) (A := A))).gauge (isExchangeFamily_rowRep d q A)
    fun x v i j a b => by
      rw [Matrix.map_apply]
      exact commute_constHom_rowCoeff _ _ a b

/-- The same with the inverse matrices. -/
theorem gauge_rowRep_localized {Gs : ∀ e, Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) A}
    {Gt : ∀ e, Matrix (Fin (d (Q.t e))) (Fin (d (Q.t e))) A} (h : IsLocalizedFamily q G Gs Gt) :
    IsLocalizedFamily q (gaugeFamily (fun v => rowCoeff A (rowRep d q v))
        (fun v => colCoeff A (colRep d q v))
        fun x => (G x).map (constHom (k := ℂ) (H := ProductUq d q)))
      (fun e => rowCoeff A (rowRep d q _) * (Gs e).map constHom * colCoeff A (colRep d q _))
      fun e => rowCoeff A (rowRep d q _) * (Gt e).map constHom * colCoeff A (colRep d q _) :=
  (h.map (constHom (k := ℂ) (H := ProductUq d q) (A := A))).gauge (isExchangeFamily_rowRep d q A)
    fun x v i j a b => by
      rw [Matrix.map_apply]
      exact commute_constHom_rowCoeff _ _ a b

end Gauge

variable (q : ℂˣ) (Q : SourceTargetQuiver.{0, 0}) [Fintype Q.I₀] [DecidableEq Q.I₀]
  [LinearOrder Q.I₁] (d : Q.I₀ → ℕ)

/-- `D_q(Mat(Q, d))` in `Rep_q(∏ GL_(d v))`. -/
def quiverFamily : GaugedFamily q (QuantumQuiverAlgebra.gen q Q d) where
  hom := quiverLift _ (gauge_rowRep isQuiverFamily_gen)
  gauged x := Matrix.ext fun i j => quiverLift_gen _ (gauge_rowRep isQuiverFamily_gen) x i j
  adjoin_eq_top := adjoin_range_entry_gen
  iSupIndep_weightPiece :=
    let ⟨_, hρ⟩ := exists_standardAction Q d q
    iSupIndep_of_isWeighted (isWeighted_gen hρ)

/-- `D_q(Mat(Q, d))°` in `Rep_q(∏ GL_(d v))`. -/
def localizedFamily : GaugedFamily q (quiverMatrix Q d q) where
  hom := (localizedLift _ _ _ (gauge_rowRep_localized
    DetLocalizedQuantumQuiverAlgebra.isLocalizedFamily_gen)).comp
      (DetLocalizedQuantumQuiverAlgebra.localizationEquiv q Q d).symm.toAlgHom
  gauged n := by
    refine quiverMatrix_gauge (isExchangeFamily_rowRep d q _) (fun x => Matrix.ext fun i j => ?_) n
    have e := (AlgEquiv.symm_apply_eq _).2
      (DetLocalizedQuantumQuiverAlgebra.localizationEquiv_gen q Q d x i j).symm
    exact (congrArg (localizedLift _ _ _ _) e).trans (localizedLift_gen _ _ x i j)
  adjoin_eq_top := adjoin_letter_quiverMatrix
  iSupIndep_weightPiece := iSupIndep_of_isWeighted
    (isWeighted_quiverMatrix (DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q))

end FurtherNotions.QuiverTensor

end
