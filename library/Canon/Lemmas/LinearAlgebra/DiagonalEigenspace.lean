/-
Generalised eigenspaces of a diagonal endomorphism.
-/
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.Ring

/-!
# Generalised eigenspaces of a diagonal endomorphism

The endomorphism of `ι → K` that scales each coordinate by a given value has as generalised
eigenspace for `μ` the vectors supported on the coordinates of value `μ`.

* `Module.End.coordScaling`: the endomorphism.
* `Module.End.mem_maxGenEigenspace_coordScaling`, `Module.End.finrank_maxGenEigenspace_coordScaling`.
-/

namespace Module.End

variable {ι K : Type*} [Field K]

/-- The endomorphism that scales the coordinate `k` by `v k`. -/
def coordScaling (v : ι → K) : End K (ι → K) :=
  LinearMap.pi fun k => v k • LinearMap.proj k

@[simp] theorem coordScaling_apply (v x : ι → K) (k : ι) : coordScaling v x k = v k * x k := rfl

/-- A vector is in the generalised eigenspace for `μ` when it vanishes where the value is not
`μ`. -/
theorem mem_maxGenEigenspace_coordScaling (v : ι → K) (μ : K) (x : ι → K) :
    x ∈ (coordScaling v).maxGenEigenspace μ ↔ ∀ k, v k ≠ μ → x k = 0 := by
  have hp : ∀ (m : ℕ) (x : ι → K) k,
      ((coordScaling v - μ • (1 : End K (ι → K))) ^ m) x k = (v k - μ) ^ m * x k := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro x k
      rw [pow_succ, Module.End.mul_apply, ih]
      simp
      ring
  rw [mem_maxGenEigenspace]
  constructor
  · rintro ⟨m, hm⟩ k hk
    have := hp m x k
    rw [hm] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ (sub_ne_zero.2 hk))
  · intro h
    refine ⟨1, funext fun k => ?_⟩
    rw [hp 1 x k]
    rcases eq_or_ne (v k) μ with e | e
    · simp [e]
    · simp [h k e]

/-- The dimension of that eigenspace is the number of coordinates of value `μ`. -/
theorem finrank_maxGenEigenspace_coordScaling [Fintype ι] (v : ι → K) (μ : K)
    [DecidablePred fun k => v k = μ] :
    Module.finrank K ↥((coordScaling v).maxGenEigenspace μ) = Fintype.card {k // v k = μ} := by
  let e : ↥((coordScaling v).maxGenEigenspace μ) ≃ₗ[K] ({k // v k = μ} → K) :=
    { toFun := fun x k => (x : ι → K) k
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun y => ⟨fun k => if h : v k = μ then y ⟨k, h⟩ else 0,
        (mem_maxGenEigenspace_coordScaling v μ _).2 fun k hk => dif_neg hk⟩
      left_inv := fun x => Subtype.ext <| funext fun k => by
        by_cases h : v k = μ
        · exact dif_pos h
        · exact (dif_neg h).trans ((mem_maxGenEigenspace_coordScaling v μ _).1 x.2 k h).symm
      right_inv := fun y => funext fun k => dif_pos k.2 }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card]

/-- The dimension within the whole space. -/
theorem finrank_top_inf_maxGenEigenspace_coordScaling [Fintype ι] (v : ι → K) (μ : K)
    [DecidablePred fun k => v k = μ] :
    Module.finrank K ↥((⊤ : Submodule K (ι → K)) ⊓ (coordScaling v).maxGenEigenspace μ) =
      Fintype.card {k // v k = μ} :=
  (LinearEquiv.ofEq _ _ (top_inf_eq _)).finrank_eq.trans
    (finrank_maxGenEigenspace_coordScaling v μ)

end Module.End
