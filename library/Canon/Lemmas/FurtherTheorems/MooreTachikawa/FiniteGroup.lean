/-
Hamiltonian actions of finite groups.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.CotangentCoaction
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Evaluation
import Canon.Lemmas.Hamiltonian.PlaneGroup

/-!
# Hamiltonian actions of finite groups

A finite group has no tangent vectors, so every action of it by Poisson automorphisms is Hamiltonian,
with the moment map zero.

## Main definitions

* `FurtherTheorems.MooreTachikawa.finiteAction`: the Hamiltonian action of a finite group.
-/

noncomputable section

open TensorProduct HopfAlgebra ComplexAlgebraicGroup HamiltonianWitness

namespace FurtherTheorems.MooreTachikawa

variable {Γ : Type} [Group Γ] [Fintype Γ] [DecidableEq Γ]

/-- Every point of a finite group is an element. -/
theorem exists_constantPoint (p : (constantGroup Γ).Point) : ∃ g, p = constantPoint g :=
  AlgHom.eq_piEvalAlgHom (k := ℂ) (G := Γ) p

/-- A finite group has no tangent vectors. -/
theorem toForm_constantGroup (ξ : (constantGroup Γ).LieAlg) :
    PointDerivation.toForm ℂ (constantGroup Γ).functions ξ = 0 := by
  have he : ∀ e : (constantGroup Γ).functions, e * e = e →
      PointDerivation.toForm ℂ (constantGroup Γ).functions ξ e = 0 := fun e he ↦ by
    have h1 := PointDerivation.toForm_mul ξ e e
    have hc := congrArg (Coalgebra.counit (R := ℂ)) he
    rw [Bialgebra.counit_mul] at hc
    rw [he] at h1
    rcases IsIdempotentElem.iff_eq_zero_or_one.1 hc with h | h <;> rw [h] at h1 <;> simpa using h1
  let D : (Γ → ℂ) →ₗ[ℂ] ℂ := PointDerivation.toForm ℂ (constantGroup Γ).functions ξ
  have hs : ∀ g : Γ, (Pi.single g 1 : Γ → ℂ) * Pi.single g 1 = Pi.single g 1 := fun g ↦ by
    rw [← Pi.single_mul, one_mul]
  have hD : D = 0 := LinearMap.pi_ext' fun g ↦ LinearMap.ext_ring (he _ (hs g))
  exact hD

instance subsingleton_lieAlg : Subsingleton (constantGroup Γ).LieAlg :=
  ⟨fun ξ η ↦ PointDerivation.ext fun f ↦ by rw [toForm_constantGroup, toForm_constantGroup]⟩

variable {A : Type} [CommRing A] [Algebra ℂ A] {P : PoissonAlgebra ℂ A}

/-- The coaction of an action of a finite group on an algebra. -/
def finiteCoact (ρ : Γ →* (A ≃ₐ[ℂ] A)) : A →ₐ[ℂ] A ⊗[ℂ] (constantGroup Γ).functions :=
  (Algebra.TensorProduct.piScalarRight ℂ ℂ A Γ).symm.toAlgHom.comp
    (AlgHom.pi fun g ↦ (ρ g).toAlgHom)

theorem evalPoint_finiteCoact (ρ : Γ →* (A ≃ₐ[ℂ] A)) (g : Γ) (a : A) :
    evalPoint A (constantPoint g) (finiteCoact ρ a) = ρ g a := by
  let E : A ⊗[ℂ] (constantGroup Γ).functions →ₐ[ℂ] A :=
    (Pi.evalAlgHom ℂ (fun _ : Γ ↦ A) g).comp
      (Algebra.TensorProduct.piScalarRight ℂ ℂ A Γ).toAlgHom
  have hE : evalPoint A (constantPoint g) = E := Algebra.TensorProduct.ext' fun a f ↦
    evalPoint_tmul _ _ _
  rw [hE]
  exact congrFun ((Algebra.TensorProduct.piScalarRight ℂ ℂ A Γ).apply_symm_apply
    (fun g ↦ ρ g a)) g

/-- Every action of a finite group by Poisson automorphisms is Hamiltonian. -/
def finiteAction (ρ : Γ →* (A ≃ₐ[ℂ] A))
    (hρ : ∀ g a b, ρ g (P.bracket a b) = P.bracket (ρ g a) (ρ g b)) :
    HamiltonianAction P (constantGroup Γ) :=
  have := smooth_constantGroup Γ
  have hact : ∀ g a, TensorProduct.rid ℂ A
      ((constantPoint g).toLinearMap.lTensor A (finiteCoact ρ a)) = ρ g a := fun g a ↦ by
    rw [← evalPoint_apply, evalPoint_finiteCoact]
  { coaction := RightComodule.ofAlgHom (finiteCoact ρ)
      (RightComodule.coassoc_of_forall_point fun p q a ↦ by
        obtain ⟨g, rfl⟩ := exists_constantPoint p
        obtain ⟨h, rfl⟩ := exists_constantPoint q
        rw [hact, hact, constantPoint_mul, hact, map_mul]
        rfl)
      (LinearMap.ext fun a ↦ (hact 1 a).trans (by rw [map_one]; rfl))
    coact_one := map_one (finiteCoact ρ)
    coact_mul := map_mul (finiteCoact ρ)
    act_bracket := fun p a b ↦ by
      obtain ⟨g, rfl⟩ := exists_constantPoint p
      exact (hact g _).trans ((hρ g a b).trans (by rw [← hact, ← hact]; rfl))
    comoment := 0
    comoment_lie := fun ξ η ↦ by simp
    comoment_adjoint := fun p ξ ↦ by simp
    bracket_comoment := fun ξ a ↦ by
      rw [toForm_constantGroup]
      simp [RightComodule.formAction_apply] }

theorem finiteAction_act (ρ : Γ →* (A ≃ₐ[ℂ] A))
    (hρ : ∀ g a b, ρ g (P.bracket a b) = P.bracket (ρ g a) (ρ g b)) (g : Γ) (a : A) :
    (finiteAction ρ hρ).act (constantPoint g) a = ρ g a :=
  ((finiteAction ρ hρ).evalPoint_coact (constantPoint g) a).symm.trans
    (evalPoint_finiteCoact ρ g a)

end FurtherTheorems.MooreTachikawa
