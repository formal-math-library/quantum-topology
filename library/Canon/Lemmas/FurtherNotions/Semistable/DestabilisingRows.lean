/-
Destabilising subalgebras of the adjoint bundle of a torsor.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.Deformation
import Canon.Lemmas.FurtherNotions.Ramanathan.TraceExtension
import Canon.Lemmas.FurtherNotions.Semistable.Destabilising
import Canon.Lemmas.FurtherNotions.Semistable.RowValues
import Canon.Lemmas.FurtherProofs.SemistableCriterion.AdjointLattice
import Canon.Lemmas.FurtherProofs.SemistableCriterion.RowDegree

/-!
# Destabilising subalgebras of the adjoint bundle

Let the adjoint bundle of a torsor on a curve have a subbundle of positive degree. Then it has one
whose values at a point of the torsor over the function field form a subalgebra of the Lie algebra
that contains its orthogonal complement for a trace form, by nilpotent elements.

## Main results

* `FurtherNotions.Semistable.exists_destabilising_subalgebra`
-/

open AlgebraicSet CurveField HopfAlgebra Module TensorProduct
open ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor
open ClassicalLanglands.Picard (TwoChartCurve)
open LinearMap (BilinForm)

universe u

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FurtherNotions.Semistable

/-- An action with vanishing iterates is by nilpotent endomorphisms. -/
theorem isNilpotent_of_iterate_eq_bot {F A V : Type*} [Field F] [AddCommGroup A] [Module F A]
    [AddCommGroup V] [Module F V] {β : A →ₗ[F] V →ₗ[F] V} {n : Submodule F A} {N : ℕ}
    (hN : (Submodule.map₂ β n)^[N] ⊤ = ⊥) {a : A} (ha : a ∈ n) : IsNilpotent (β a) := by
  have h (i : ℕ) (v : V) : (β a ^ i) v ∈ (Submodule.map₂ β n)^[i] ⊤ := by
    induction i with
    | zero => trivial
    | succ i ih =>
      rw [pow_succ', End.mul_apply, Function.iterate_succ_apply']
      exact Submodule.apply_mem_map₂ β ha ih
  exact ⟨N, LinearMap.ext fun v ↦ (Submodule.mem_bot F).1 (hN ▸ h N v)⟩

variable {k H K F : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {C : TwoChartCurve k} [Field K] [IsAlgClosed K] [CharZero K]
  [Algebra k K] [Field F] [Algebra K F] [Algebra k F] [IsScalarTower k K F]
  [IsDedekindDomain (K ⊗[k] C.A₀)] [IsDedekindDomain (K ⊗[k] C.A₁)] {T : TwoChartTorsor H C K}
  {ψ : K ⊗[k] C.A →ₐ[K] F} (hψ : TwoChartCurve.IsFunctionField ψ) (p : (T.generic ψ).A →ₐ[F] F)
  {d : ℕ} (b : Basis (Fin d) k (PointDerivation k H)) (hdet : (Matrix.of (adjointCoeff b)).det = 1)
  {M : FDComod.{u, u} k H}
  (hM : ∀ x, (∀ y, LinearMap.trace k M (M.lieAction x * M.lieAction y) = 0) → x = 0)
  {f : F ⊗[k] PointDerivation k H →ₗ⁅F⁆ Module.End F (F ⊗[k] M)}
  (hf : ∀ x, f (1 ⊗ₜ x) = (M.lieAction x).baseChange F)

include hψ hdet hM hf

/-- **The destabilising subalgebra** of the adjoint bundle of a torsor. -/
theorem exists_destabilising_subalgebra {W₀ : Submodule F (T.Fibre ψ (adjointCoeff b))}
    (h₀ : 0 < bundleDegree (restrict (T.lattice ψ (adjointCoeff b)) W₀)) :
    ∃ (q : LieSubalgebra F (F ⊗[k] PointDerivation k H))
      (W : Submodule F (T.Fibre ψ (adjointCoeff b))),
      (∀ a, a ∈ W ↔ (T.generic ψ).lieValue p b a ∈ q) ∧
      0 < bundleDegree (restrict (T.lattice ψ (adjointCoeff b)) W) ∧
      ∀ x, (∀ y ∈ q, LinearMap.trace F (F ⊗[k] M) (f x * f y) = 0) → x ∈ q ∧ IsNilpotent (f x) := by
  have := hψ.isCurveField
  let m := finBasis k M
  have hc := (FDComod.isComatrix_coeff M m).transpose_antipode
  have hb := (FDComod.isComatrix_coeff (adjointComodule k H) b).transpose_antipode
  let V := T.Fibre ψ fun i l ↦ antipode k (FDComod.coeff M m l i)
  have : FiniteDimensional F V := T.finiteDimensional_fibre ψ hc
  have : FiniteDimensional F (T.Fibre ψ (adjointCoeff b)) := T.finiteDimensional_fibre ψ hb
  let E : T.Fibre ψ (adjointCoeff b) ≃ₗ[F] F ⊗[k] PointDerivation k H :=
    (T.generic ψ).lieValue p b
  let EV : V ≃ₗ[F] F ⊗[k] M := (T.generic ψ).rowValue p m
  let β : T.Fibre ψ (adjointCoeff b) →ₗ[F] V →ₗ[F] V := adjointAction b T ψ hc
  let γ := adjointAction b T ψ hb
  have hβ (a) (v : V) : EV (β a v) = -f (E a) (EV v) :=
    (T.generic ψ).rowValue_adjointAction p m b (f := f.toLinearMap) hf a v
  have hγ (a v) : E (γ a v) = -⁅E a, E v⁆ := (T.generic ψ).lieValue_adjointAction p b a v
  let B : BilinForm F (T.Fibre ψ (adjointCoeff b)) :=
    ((LinearMap.mul F (End F V)).compr₂ (LinearMap.trace F V)).compl₁₂ β β
  have hB (a v) : B a v = LinearMap.trace F (F ⊗[k] M) (f (E a) * f (E v)) := by
    have h : f (E a) * f (E v) = EV.conj (β a * β v) := by
      refine LinearMap.ext fun w ↦ ?_
      obtain ⟨w, rfl⟩ := EV.surjective w
      rw [LinearEquiv.conj_apply_apply, EV.symm_apply_apply]
      simp [hβ]
    rw [h, LinearMap.trace_conj']
    rfl
  have hsymm (a v) : B a v = B v a := LinearMap.trace_mul_comm F (β a) (β v)
  have hrefl : B.IsRefl := fun a v h ↦ (hsymm v a).trans h
  have hnd (x) (hx : ∀ y, LinearMap.trace F (F ⊗[k] M) (f x * f y) = 0) : x = 0 := by
    have h := LieHom.mem_span_of_forall_trace_eq_zero hf (W := Set.univ) fun y _ ↦ hx (1 ⊗ₜ y)
    refine (Submodule.mem_bot F).1 (Submodule.span_le.2 ?_ h)
    rintro _ ⟨z, hz, rfl⟩
    exact (congrArg _ (hM z fun y ↦ hz y trivial)).trans (tmul_zero _ _)
  have hL := T.isLatticeFamily_lattice hψ hc
  have hβL (x : Place K F) a (ha : a ∈ T.lattice ψ (adjointCoeff b) x) v
      (hv : v ∈ T.lattice ψ _ x) : β a v ∈ T.lattice ψ _ x := adjointAction_mem_lattice b hc ha hv
  obtain ⟨W, hW, hlie, horth, N, hN⟩ := exists_destabilising (T.isLatticeFamily_lattice hψ hb)
    (by rw [bundleDegree, T.chi_lattice hψ hb hdet, T.finrank_fibre ψ hb, sub_self])
    (hrefl.nondegenerate_iff_separatingLeft.2 fun a ha ↦ E.map_eq_zero_iff.1 (hnd _ fun y ↦ by
      obtain ⟨v, rfl⟩ := E.surjective y
      exact (hB a v).symm.trans (ha v))) hrefl
    (fun x a ha v hv ↦ by
      obtain ⟨e, he⟩ := hL.exists_basis x
      exact trace_mem_ring e fun w hw ↦ he ▸ hβL x a ha _ (hβL x v hv _ (he ▸ hw)))
    (γ := γ) (fun x a ha v hv ↦ adjointAction_mem_lattice b hb ha hv) hL hβL h₀
  let q : LieSubalgebra F (F ⊗[k] PointDerivation k H) :=
    { W.map E.toLinearMap with
      lie_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨v, hv, rfl⟩
        exact ⟨-γ a v, neg_mem (hlie a ha v hv), by simp [hγ]⟩ }
  have hq (a) : a ∈ W ↔ E a ∈ q := by
    refine ⟨fun h ↦ ⟨a, h, rfl⟩, ?_⟩
    rintro ⟨v, hv, h⟩
    exact E.injective h ▸ hv
  refine ⟨q, W, hq, hW, fun x hx ↦ ?_⟩
  obtain ⟨a, rfl⟩ := E.surjective x
  have ha : a ∈ B.orthogonal W := fun v hv ↦ (hsymm v a).trans ((hB a v).trans (hx _ ⟨v, hv, rfl⟩))
  refine ⟨⟨a, horth ha, rfl⟩, ?_⟩
  have hn : IsNilpotent (β a) := isNilpotent_of_iterate_eq_bot hN ha
  have hfa : f (E a) = -EV.conjRingEquiv (β a) := by
    refine LinearMap.ext fun w ↦ ?_
    obtain ⟨w, rfl⟩ := EV.surjective w
    simp [hβ]
  rw [hfa]
  exact (hn.map EV.conjRingEquiv).neg

end FurtherNotions.Semistable
