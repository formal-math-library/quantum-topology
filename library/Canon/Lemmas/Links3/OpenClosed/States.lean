/-
Two examples of knowledgeable Frobenius algebras.
-/
import Canon.Frobenius.OpenClosed.KnowledgeableAlgebra
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Two examples of knowledgeable Frobenius algebras

* `Published3.OpenClosed.matrixStates`: the `2 × 2` matrices as open states.
* `Published3.OpenClosed.twoPoints s`: two points of weight `s` as closed states, no open states.
-/

noncomputable section

open Module OpenClosed

namespace Published3.OpenClosed

/-- The `2 × 2` matrices as open states, over the scalars as closed states. -/
def matrixStates : KnowledgeableAlgebra.{0, 0} ℂ where
  closedAlgebra :=
    { carrier := ℂ
      form := LinearMap.id
      isFrobeniusForm :=
        ⟨inferInstance, fun I hI => (Submodule.eq_bot_iff I).2 fun x hx => hI x hx⟩ }
  openAlgebra := Matrix (Fin 2) (Fin 2) ℂ
  openCounit := Matrix.traceLinearMap (Fin 2) ℂ ℂ
  isNondegenerateTrace :=
    { map_commutator := fun a b => by simp [Matrix.trace_mul_comm a b]
      bijective := by
        let L : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Dual ℂ (Matrix (Fin 2) (Fin 2) ℂ) :=
          (LinearMap.mul ℂ _).compr₂ (Matrix.traceLinearMap (Fin 2) ℂ ℂ)
        have hL : Function.Injective L := (injective_iff_map_eq_zero _).2 fun a ha => by
          ext i j
          have h : (a * Matrix.single j i 1).trace = 0 :=
            LinearMap.congr_fun ha (Matrix.single j i 1)
          simpa [Matrix.trace_mul_single] using h
        exact ⟨hL, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          Subspace.dual_finrank_eq.symm).1 hL⟩ }
  toOpen := Algebra.ofId ℂ _
  central c a := Algebra.commutes c a
  toClosed := Matrix.traceLinearMap (Fin 2) ℂ ℂ
  adjoint_spec a c := by
    change a.trace * c = (a * algebraMap ℂ _ c).trace
    rw [← Algebra.commutes, ← Algebra.smul_def, Matrix.trace_smul, smul_eq_mul, mul_comm]
  cardy m e e' h a := by
    let f : Fin m → Matrix (Fin 2) (Fin 2) ℂ := fun j => e j
    let g : Fin m → Matrix (Fin 2) (Fin 2) ℂ := fun j => e' j
    have hr (x : Matrix (Fin 2) (Fin 2) ℂ) : ∑ j, (x * g j).trace • f j = x := by
      refine Eq.trans (Finset.sum_congr rfl fun j _ => congrArg (· • f j) ?_) (e.sum_repr x)
      have hc : Matrix.traceLinearMap (Fin 2) ℂ ℂ ∘ₗ LinearMap.mulRight ℂ (g j) = e.coord j :=
        e.ext fun i => (h i j).trans
          (by rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply])
      exact LinearMap.congr_fun hc x
    change algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) a.trace = ∑ j, f j * a * g j
    ext p q
    have key (r t : Fin 2) : ∑ j, g j t q * f j p r = Matrix.single q t 1 p r := by
      conv_rhs => rw [← hr (Matrix.single q t 1), Matrix.sum_apply]
      exact Finset.sum_congr rfl fun j _ => by simp [Matrix.trace_single_mul]
    have hs : (∑ j, f j * a * g j) p q = ∑ r, ∑ t, a r t * ∑ j, g j t q * f j p r := by
      simp only [Matrix.sum_apply, Matrix.mul_apply, Fin.sum_univ_two, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hs]
    simp only [key, Matrix.single_apply, Matrix.algebraMap_matrix_apply, Matrix.trace]
    fin_cases p <;> fin_cases q <;> simp

/-- Two points of weight `s` as closed states, with no open states. -/
def twoPoints (s : ℂ) (hs : s ≠ 0) : KnowledgeableAlgebra.{0, 0} ℂ where
  closedAlgebra :=
    { carrier := ℂ × ℂ
      form := s • (LinearMap.fst ℂ ℂ ℂ + LinearMap.snd ℂ ℂ ℂ)
      isFrobeniusForm := ⟨inferInstance, fun I hI => (Submodule.eq_bot_iff I).2 fun x hx => by
        have h1 := hI _ (I.mul_mem_left (1, 0) hx)
        have h2 := hI _ (I.mul_mem_left (0, 1) hx)
        exact Prod.ext (by simpa [hs] using h1) (by simpa [hs] using h2)⟩ }
  openAlgebra := Fin 0 → ℂ
  openCounit := 0
  isNondegenerateTrace :=
    { map_commutator := fun _ _ => rfl
      bijective := ⟨fun _ _ _ => Subsingleton.elim _ _, fun f =>
        ⟨0, LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero]⟩⟩ }
  toOpen := AlgHom.pi (A := fun _ : Fin 0 => ℂ) fun i => i.elim0
  central _ _ := Subsingleton.elim _ _
  toClosed := 0
  adjoint_spec a c := by
    change (s • (LinearMap.fst ℂ ℂ ℂ + LinearMap.snd ℂ ℂ ℂ)) (0 * c) = 0
    rw [zero_mul, map_zero]
  cardy _ _ _ _ _ := Subsingleton.elim _ _

end Published3.OpenClosed

end
