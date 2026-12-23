/-
Vector spaces over any field as boundary conditions.
-/
import Canon.Lemmas.FurtherNotions.OpenClosed.MaximalBoundary
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Trace

/-!
# Vector spaces as boundary conditions

The finite-dimensional vector spaces over a field `k`, with the traces of matrices, are the boundary
conditions of a theory whose closed algebra is `k` (`FurtherNotions.vectorSpaces k`).

The functor `V ↦ V³` (`FurtherNotions.tripled k`) multiplies traces by three, so over a field of
characteristic two it preserves them (`FurtherNotions.isRestriction_tripled`). It is faithful, but it is
not full, and the line is not among its values.
-/

open CategoryTheory OpenClosed Module

noncomputable section

namespace FurtherNotions

variable (k : Type) [Field k]

/-- The field as the closed algebra of one point. -/
def pointAlgebra : CommFrobeniusAlgebra.{0, 0} k where
  carrier := k
  form := LinearMap.id
  isFrobeniusForm := ⟨inferInstance, fun I hI => (Submodule.eq_bot_iff I).2 fun x hx => by
    simpa using hI x hx⟩

variable {k}

/-- Morphisms of vector spaces are linear maps. -/
def homEquiv (V W : FGModuleCat.{0} k) : (V ⟶ W) ≃ₗ[k] (V →ₗ[k] W) where
  toFun f := f.hom.hom
  invFun f := ObjectProperty.homMk (ModuleCat.ofHom f)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The trace of `η ↦ ψ ≫ η ≫ χ` is the product of the traces of `ψ` and `χ`. -/
theorem trace_leftComp_rightComp (V W : FGModuleCat.{0} k) (ψ : V ⟶ V) (χ : W ⟶ W) :
    LinearMap.trace k (V ⟶ W) (Linear.leftComp k W ψ ∘ₗ Linear.rightComp k V χ) =
      LinearMap.trace k W (homEquiv W W χ) * LinearMap.trace k V (homEquiv V V ψ) := by
  let e := dualTensorHomEquiv k V W ≪≫ₗ (homEquiv V W).symm
  rw [mul_comm, ← LinearMap.trace_transpose' (homEquiv V V ψ), ← LinearMap.trace_tensorProduct']
  have h := LinearMap.trace_conj' (R := k) (M := TensorProduct k (Dual k V) W) (N := V ⟶ W)
    (TensorProduct.map (Dual.transpose (R := k) (homEquiv V V ψ)) (homEquiv W W χ)) e
  refine Eq.trans (congrArg _ (LinearMap.ext fun η => ?_)) h
  obtain ⟨z, rfl⟩ := e.surjective η
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul f w =>
    refine (homEquiv V W).injective (LinearMap.ext fun v => ?_)
    exact (χ.hom.hom.map_smul (f (ψ.hom.hom v)) w)

/-- The trace of an endomorphism of a vector space. -/
def boundaryTrace (V : FGModuleCat.{0} k) : (V ⟶ V) →ₗ[k] k :=
  LinearMap.trace k V ∘ₗ (homEquiv V V).toLinearMap

theorem boundaryTrace_comm (V W : FGModuleCat.{0} k) (ψ : V ⟶ W) (φ : W ⟶ V) :
    boundaryTrace V (ψ ≫ φ) = boundaryTrace W (φ ≫ ψ) :=
  LinearMap.trace_comp_comm' (homEquiv V W ψ) (homEquiv W V φ)

theorem eq_zero_of_boundaryTrace (V W : FGModuleCat.{0} k) (ψ : V ⟶ W)
    (h : ∀ φ : W ⟶ V, boundaryTrace V (ψ ≫ φ) = 0) : ψ = 0 := by
  refine (homEquiv V W).injective (LinearMap.ext fun v => ?_)
  refine (Module.forall_dual_apply_eq_zero_iff k _).1 fun f => ?_
  have h' := h ((homEquiv W V).symm (f.smulRight v))
  exact (LinearMap.trace_smulRight (f ∘ₗ homEquiv V W ψ) v).symm.trans h'

variable (k) in
/-- The finite-dimensional vector spaces as boundary conditions at one point. -/
def vectorSpaces : BoundaryTheory (pointAlgebra k) (FGModuleCat.{0} k) :=
  let ι (V : FGModuleCat.{0} k) : pointAlgebra k →ₐ[k] End V := Algebra.ofId k (End V)
  let adj (V : FGModuleCat.{0} k) : (V ⟶ V) →ₗ[k] pointAlgebra k := boundaryTrace V
  have spec (V : FGModuleCat.{0} k) (ψ : V ⟶ V) (c : pointAlgebra k) :
      (pointAlgebra k).form (adj V ψ * c) = boundaryTrace V (ψ ≫ ι V c) := by
    change boundaryTrace V ψ * (show k from c) = boundaryTrace V (ψ ≫ ((show k from c) • 𝟙 V))
    rw [Linear.comp_smul, Category.comp_id, map_smul, smul_eq_mul]
    exact mul_comm (G := k) _ _
  { finite := fun V W => Module.Finite.equiv (homEquiv V W).symm
    boundaryTrace := boundaryTrace
    boundaryTrace_comm := boundaryTrace_comm
    nondegenerate := eq_zero_of_boundaryTrace
    toEnd := ι
    central := fun V W c ψ => by
      change ((show k from c) • 𝟙 V) ≫ ψ = ψ ≫ ((show k from c) • 𝟙 W)
      rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
    adjoint := adj
    adjoint_spec := spec
    cardy := BoundaryMaximal.cardy_of_trace boundaryTrace boundaryTrace_comm
      eq_zero_of_boundaryTrace ι adj spec trace_leftComp_rightComp }

variable (k) in
/-- The functor `V ↦ V³`. -/
def tripled : FGModuleCat.{0} k ⥤ FGModuleCat.{0} k where
  obj V := FGModuleCat.of k (Fin 3 → V)
  map {V W} f := ObjectProperty.homMk (ModuleCat.ofHom ((homEquiv V W f).compLeft (Fin 3)))

instance : (tripled k).Additive where
  map_add := rfl

instance : (tripled k).Linear k where
  map_smul _ _ := rfl

instance : (tripled k).Faithful where
  map_injective {V W _ _} h := (homEquiv V W).injective <| LinearMap.ext fun v =>
    congrFun (congrArg (fun t : (tripled k).obj V ⟶ (tripled k).obj W =>
      t.hom.hom (fun _ : Fin 3 => v)) h) (0 : Fin 3)

/-- Over a field of characteristic two `V ↦ V³` preserves the traces. -/
theorem isRestriction_tripled [CharP k 2] :
    (vectorSpaces k).IsRestriction (vectorSpaces k) (tripled k) := by
  refine ⟨fun V ψ => ?_, fun V c => ?_⟩
  · have h : LinearMap.trace k (Fin 3 → V) (ψ.hom.hom.compLeft (Fin 3)) =
        ∑ _ : Fin 3, LinearMap.trace k V ψ.hom.hom := by
      rw [BoundaryMaximal.trace_pi]
      exact Finset.sum_congr rfl fun i _ => congrArg _ (LinearMap.ext fun v =>
        congrArg ψ.hom.hom (Pi.single_eq_same (M := fun _ => V) i v))
    refine h.trans ?_
    rw [Fin.sum_univ_three, CharTwo.add_self_eq_zero, zero_add]
    rfl
  · rfl

/-- The line is not isomorphic to a space `V³`. -/
theorem not_essSurj_tripled : ¬ (tripled k).EssSurj := fun h => by
  obtain ⟨V, ⟨e⟩⟩ := h.mem_essImage (FGModuleCat.of k k)
  have h' := (FGModuleCat.isoToLinearEquiv e).finrank_eq
  have h₁ : finrank k (Fin 3 → V) = 3 * finrank k V :=
    (finrank_pi_fintype k).trans (Fin.sum_const 3 _)
  have h₂ : finrank k k = 1 := finrank_self k
  have : 3 * finrank k V = 1 := h₁.symm.trans (h'.trans h₂)
  omega

end FurtherNotions
