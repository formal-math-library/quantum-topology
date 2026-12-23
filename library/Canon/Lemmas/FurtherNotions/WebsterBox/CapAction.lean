/-
The diagrams above and below a cap act on families of vectors.
-/
import Canon.FoamCategories.Webster.Coevaluation
import Canon.Lemmas.FurtherNotions.WebsterBox.CutRep

/-!
# The diagrams above and below a cap act on families of vectors

If the diagrams of black strands above and below a cap act on vectors, and commute, then those of
black and red strands act on the families of vectors indexed by the cuts by the red strands.

## Main definitions

* `FurtherNotions.Webster.matAct`: matrices act on families of vectors.
* `FurtherNotions.Webster.capAct`: the action of the diagrams above and below a cap.

## Main results

* `FurtherNotions.Webster.capAct_tmul`: its value.
-/

namespace FurtherNotions.Webster

open KLR FoamCat.Webster
open KLRAlgebra (Seq psi)
open scoped TensorProduct

section Matrix

variable {k A N n : Type*} [CommRing k] [Ring A] [Algebra k A] [AddCommGroup N] [Module k N]
  [Fintype n] [DecidableEq n]

/-- Matrices over an algebra that acts on vectors act on families of vectors. -/
noncomputable def matAct (θ : A →ₐ[k] Module.End k N) : Matrix n n A →ₐ[k] Module.End k (n → N) :=
  ((endVecAlgEquivMatrixEnd n k k N).symm : _ →ₐ[k] _).comp θ.mapMatrix

/-- The value. -/
theorem matAct_apply (θ : A →ₐ[k] Module.End k N) (X : Matrix n n A) (v : n → N) (i : n) :
    matAct θ X v i = ∑ j, θ (X i j) (v j) :=
  rfl

/-- The value of a multiple of the unit. -/
theorem matAct_scalar (θ : A →ₐ[k] Module.End k N) (a : A) (v : n → N) (i : n) :
    (matAct θ).comp (Matrix.scalarAlgHom n k) a v i = θ a (v i) := by
  rw [AlgHom.comp_apply, matAct_apply, Finset.sum_eq_single i (fun b _ hb => ?_) fun h =>
    absurd (Finset.mem_univ _) h, Matrix.scalarAlgHom_apply, Matrix.scalar_apply,
    Matrix.diagonal_apply_eq]
  rw [Matrix.scalarAlgHom_apply, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hb.symm, map_zero,
    LinearMap.zero_apply]

end Matrix

section Cap

variable {I k N : Type*} [Field k] [AddCommGroup N] [Module k N] (C : QuantumGroup.CartanDatum I)
  {Q : I → I → MvPolynomial (Fin 2) k} [hQ : Fact (IsParameterPolynomials C Q)] {l : ℕ}
  (lamPlus : Fin (l + 2) → I → ℕ) (j : Fin (l + 1)) {ν g : Multiset I}

attribute [local instance] cutsFintype

/-- The diagrams above a cap on families of vectors. -/
noncomputable def aboveAct (σ : KLRAlgebra Q ν →ₐ[k] Module.End k N) :
    StendhalAlgebra Q (lamPlus ∘ gapSkip j) ν →ₐ[k]
      Module.End k (Cuts l ν → Cuts (l + 2) (ν + g) → N) :=
  (matAct ((matAct σ).comp (Matrix.scalarAlgHom (Cuts (l + 2) (ν + g)) k))).comp
    (cutRep C Q (lamPlus ∘ gapSkip j) fun _ => False)

/-- The diagrams below a cap, turned upside down, on families of vectors. -/
noncomputable def belowAct (ρ : KLRAlgebra Q (ν + g) →ₐ[k] Module.End k N) :
    StendhalAlgebra Q lamPlus (ν + g) →ₐ[k] Module.End k (Cuts l ν → Cuts (l + 2) (ν + g) → N) :=
  (matAct (AlgHom.ofLinearMap (A := StendhalAlgebra Q lamPlus (ν + g))
    { toFun := fun b => matAct ρ (Matrix.of fun κ κ' => psi Q _
        (cutRep C Q lamPlus (· = j.succ) (StendhalAlgebra.flip Q lamPlus b) κ' κ))
      map_add' := fun b b' => by
        rw [← map_add]
        refine congrArg _ (Matrix.ext fun κ κ' => ?_)
        simp
      map_smul' := fun c b => by
        rw [RingHom.id_apply, ← map_smul]
        refine congrArg _ (Matrix.ext fun κ κ' => ?_)
        simp }
    (by
      rw [LinearMap.coe_mk, AddHom.coe_mk, ← map_one (matAct ρ)]
      refine congrArg _ (Matrix.ext fun κ κ' => ?_)
      rw [Matrix.of_apply, StendhalAlgebra.flip_one, map_one, Matrix.one_apply, Matrix.one_apply]
      split_ifs with h h' h'
      · exact KLRAlgebra.psi_one Q
      · exact absurd h.symm h'
      · exact absurd h'.symm h
      · exact map_zero _)
    fun b b' => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [← map_mul]
      refine congrArg _ (Matrix.ext fun κ κ' => ?_)
      rw [Matrix.of_apply, StendhalAlgebra.flip_mul, map_mul, Matrix.mul_apply, map_sum,
        Matrix.mul_apply]
      exact Finset.sum_congr rfl fun κ'' _ => KLRAlgebra.psi_mul Q _ _)).comp
        (Matrix.scalarAlgHom (Cuts l ν) k)

variable {C lamPlus j}

/-- The value of a diagram above the cap. -/
theorem aboveAct_apply (σ : KLRAlgebra Q ν →ₐ[k] Module.End k N)
    (a : StendhalAlgebra Q (lamPlus ∘ gapSkip j) ν) (v : Cuts l ν → Cuts (l + 2) (ν + g) → N)
    (κ : Cuts l ν) (κ' : Cuts (l + 2) (ν + g)) : aboveAct C lamPlus j σ a v κ κ' =
      ∑ κ₀, σ (cutRep C Q (lamPlus ∘ gapSkip j) (fun _ => False) a κ κ₀) (v κ₀ κ') := by
  rw [aboveAct, AlgHom.comp_apply, matAct_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun κ₀ _ => matAct_scalar σ _ _ κ'

/-- The value of a diagram below the cap. -/
theorem belowAct_flip_apply (ρ : KLRAlgebra Q (ν + g) →ₐ[k] Module.End k N)
    (b : StendhalAlgebra Q lamPlus (ν + g)) (v : Cuts l ν → Cuts (l + 2) (ν + g) → N)
    (κ : Cuts l ν) (κ' : Cuts (l + 2) (ν + g)) :
    belowAct C lamPlus j ρ (StendhalAlgebra.flip Q lamPlus b) v κ κ' =
      ∑ κ₀, ρ (psi Q _ (cutRep C Q lamPlus (· = j.succ) b κ₀ κ')) (v κ κ₀) := by
  rw [belowAct, matAct_scalar]
  change matAct ρ (Matrix.of fun κ κ' => psi Q _ (cutRep C Q lamPlus (· = j.succ)
    (StendhalAlgebra.flip Q lamPlus (StendhalAlgebra.flip Q lamPlus b)) κ' κ)) (v κ) κ' = _
  rw [matAct_apply, StendhalAlgebra.flip_flip]
  rfl

variable (C lamPlus j) in
/-- They commute. -/
theorem commute_aboveAct_belowAct {ρ : KLRAlgebra Q (ν + g) →ₐ[k] Module.End k N}
    {σ : KLRAlgebra Q ν →ₐ[k] Module.End k N} (hρσ : ∀ x y, Commute (ρ x) (σ y))
    (a : StendhalAlgebra Q (lamPlus ∘ gapSkip j) ν) (b : StendhalAlgebra Q lamPlus (ν + g)) :
    Commute (aboveAct C lamPlus j σ a) (belowAct C lamPlus j ρ b) := by
  refine LinearMap.ext fun v => funext fun κ => funext fun κ' => ?_
  rw [← StendhalAlgebra.flip_flip Q lamPlus b, Module.End.mul_apply, Module.End.mul_apply,
    aboveAct_apply, belowAct_flip_apply]
  simp only [aboveAct_apply, belowAct_flip_apply, map_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    (LinearMap.congr_fun (hρσ _ _).eq _).symm

variable (C lamPlus j) in
/-- **The action of the diagrams above and below a cap.** -/
noncomputable def capAct {ρ : KLRAlgebra Q (ν + g) →ₐ[k] Module.End k N}
    {σ : KLRAlgebra Q ν →ₐ[k] Module.End k N} (hρσ : ∀ x y, Commute (ρ x) (σ y)) :
    StendhalAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k] StendhalAlgebra Q lamPlus (ν + g) →ₐ[k]
      Module.End k (Cuts l ν → Cuts (l + 2) (ν + g) → N) :=
  Algebra.TensorProduct.lift (aboveAct C lamPlus j σ) (belowAct C lamPlus j ρ)
    (commute_aboveAct_belowAct C lamPlus j hρσ)

/-- The value of a diagram above the cap and one below it. -/
theorem capAct_tmul {ρ : KLRAlgebra Q (ν + g) →ₐ[k] Module.End k N}
    {σ : KLRAlgebra Q ν →ₐ[k] Module.End k N} (hρσ : ∀ x y, Commute (ρ x) (σ y))
    (a : StendhalAlgebra Q (lamPlus ∘ gapSkip j) ν) (b : StendhalAlgebra Q lamPlus (ν + g))
    (v : Cuts l ν → Cuts (l + 2) (ν + g) → N) : capAct C lamPlus j hρσ (a ⊗ₜ b) v =
      aboveAct C lamPlus j σ a (belowAct C lamPlus j ρ b v) := by
  rw [capAct, Algebra.TensorProduct.lift_tmul, Module.End.mul_apply]

end Cap

end FurtherNotions.Webster
