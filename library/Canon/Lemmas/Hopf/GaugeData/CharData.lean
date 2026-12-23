/-
Local data of a lattice gauge theory with one Hopf algebra at every vertex and characters as
labels.
-/
import Canon.Lemmas.Hopf.GaugeData.Basic
import Canon.Lemmas.Hopf.LatticeAlgebra.Characters

/-!
# Characters as local data

`Hopf.LatticeAlgebra.charData`: a Hopf algebra `A` with universal R-matrix at every vertex and
characters `χ I` with `χ (I + J) = χ I · χ J` as labels.
-/

open TensorProduct Coalgebra
open scoped Kronecker

noncomputable section

namespace Hopf.LatticeAlgebra

variable {A : Type*} [Ring A] [HopfAlgebra ℂ A] {S L ι : Type*} [AddCommMonoid ι]

/-- A character as a representation on the index set `Unit`. -/
def unitRep (ψ : A →ₐ[ℂ] ℂ) : A →ₐ[ℂ] Matrix Unit Unit ℂ :=
  (Algebra.ofId ℂ (Matrix Unit Unit ℂ)).comp ψ

/-- The entry of `unitRep ψ a` is `ψ a`. -/
theorem unitRep_apply (ψ : A →ₐ[ℂ] ℂ) (a : A) (p q : Unit) : unitRep ψ a p q = ψ a := by
  rw [Subsingleton.elim p q]
  simp [unitRep, Algebra.ofId_apply, Matrix.algebraMap_matrix_apply]

/-- On `unitRep` the tensor product of two representations is the product of characters. -/
theorem tensorMatrix_unitRep_apply (ψ ψ' : A →ₐ[ℂ] ℂ) (u : A ⊗[ℂ] A) (p q : Unit × Unit) :
    tensorMatrix (unitRep ψ) (unitRep ψ') u p q = charPair ψ ψ' u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | tmul a b => simp [tensorMatrix_tmul, charPair_tmul, unitRep_apply]

/-- The value of two characters on a flipped two-tensor. -/
theorem charPair_comm (ψ ψ' : A →ₐ[ℂ] ℂ) (u : A ⊗[ℂ] A) :
    charPair ψ ψ' (TensorProduct.comm ℂ A A u) = charPair ψ' ψ u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | tmul a b => simp [charPair_tmul, mul_comm]

/-- The local data of a family of characters that is multiplicative in the label, with `A` at
every vertex: the label `I + J` occurs once in the product of `I` and `J`, with the
Clebsch–Gordan map `1`, whose phase is the value of the two characters on the flipped
R-matrix. -/
def charData (S : Type*) (R : {R : A ⊗[ℂ] A // IsUniversalRMatrix ℂ R}) (χ : ι → A →ₐ[ℂ] ℂ)
    (hχ : ∀ I J, χ (I + J) = charMul (χ I) (χ J))
    (hR : ∀ I J, ‖charPair (χ I) (χ J) R.1‖ = 1) :
    GaugeData (fun _ : S => A) (fun _ : ι => Unit) where
  rMatrix _ := R.1
  isUniversal _ := R.2
  rep _ I := unitRep (χ I)
  mult I J := Finsupp.single (I + J) 1
  cg _ _ _ _ _ := Matrix.of fun _ _ => 1
  cg_intertwine _ I J K a ξ := by
    obtain rfl := eq_add_of_fin_single a
    ext p q
    simp [Matrix.mul_apply, tensorMatrix_unitRep_apply, unitRep_apply, hχ, charMul]
  cg_adjoint _ I J K a ξ := by
    obtain rfl := eq_add_of_fin_single a
    ext p q
    simp only [Matrix.mul_apply, tensorMatrix_unitRep_apply, unitRep_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply, star_one, one_mul, mul_one, charPair_comm]
    rw [add_comm I J, hχ]
    simp [charMul]
  cg_decompose _ I J := by
    classical
    refine ⟨fun v w h => funext fun q => ?_, fun w =>
      ⟨fun _ => w ⟨I + J, ⟨0, by simp⟩, ()⟩, funext fun q => ?_⟩⟩
    · have h' := congrFun h ⟨I + J, ⟨0, by simp⟩, ()⟩
      simpa [Matrix.mulVec, dotProduct, Fintype.sum_subsingleton _ ((), ()),
        Subsingleton.elim q ((), ())] using h'
    · obtain ⟨K, a, u⟩ := q
      obtain rfl := eq_add_of_fin_single a
      have ha : a = ⟨0, by simp⟩ := Fin.ext (by
        have h1 : (Finsupp.single (I + J) 1 : ι →₀ ℕ) (I + J) = 1 := Finsupp.single_eq_same
        have := a.isLt
        show a.val = 0
        omega)
      simp [Matrix.mulVec, dotProduct, ha]
  phase I J _ := ⟨charPair (χ J) (χ I) R.1, mem_sphere_zero_iff_norm.2 (hR J I)⟩
  cg_normalised _ I J q r := by
    have hq : ∀ q : Σ K, Fin (Finsupp.single (I + J) 1 K) × Unit,
        q = ⟨I + J, ⟨0, by simp⟩, ()⟩ := by
      rintro ⟨K, a, u⟩
      obtain rfl := eq_add_of_fin_single a
      have ha : a = ⟨0, by simp⟩ := Fin.ext (by
        have h1 : (Finsupp.single (I + J) 1 : ι →₀ ℕ) (I + J) = 1 := Finsupp.single_eq_same
        have := a.isLt
        show a.val = 0
        omega)
      rw [ha]
    obtain rfl : q = r := (hq q).trans (hq r).symm
    refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    simp [Matrix.mul_apply, tensorMatrix_unitRep_apply, charPair_comm]
  twist _ _ := ⟨AlgEquiv.refl, 1, isTwist_refl _, fun I => by ext a p q; rfl,
    fun I J K a => by simp⟩

end Hopf.LatticeAlgebra
