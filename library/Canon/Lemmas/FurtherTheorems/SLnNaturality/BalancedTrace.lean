/-
Quantum traces take balanced values, and the balanced algebra is a quantum torus.
-/
import Canon.Lemmas.FurtherTheorems.SLnNaturality.StateSum
import Canon.Lemmas.FurtherTheorems.SLnQuantumTrace.BalancedExponents
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# The balanced algebra of a triangulation

The balanced exponents have finite index in all exponents, so the balanced Fock–Goncharov algebra
is a quantum torus with as many generators as there are small vertices.  It contains the values of
the quantum trace.

## Main results

* `FurtherTheorems.SLnNaturality.exists_balanced_algEquiv`: the balanced algebra is a quantum torus.
* `FurtherTheorems.SLnNaturality.trace_mem_balanced`: quantum traces take balanced values.
-/

open Set Function Surface Skein SLnTriangle FurtherTheorems.SLnQuantumTrace

universe u v t

noncomputable section

namespace FurtherTheorems.SLnNaturality

variable {n : ℕ} {R : Type*} [CommRing R] {w : Rˣ}

section Torus

/-- A subgroup of finite index of `ℤ^ι` is isomorphic to `ℤ^ι`. -/
theorem nonempty_addEquiv_of_finiteIndex {ι : Type*} [Finite ι] (L : AddSubgroup (ι → ℤ))
    [L.FiniteIndex] : Nonempty ((ι → ℤ) ≃+ L) := by
  have : Module.Finite ℤ L := inferInstanceAs (Module.Finite ℤ (AddSubgroup.toIntSubmodule L))
  have : Module.Free ℤ L := inferInstanceAs (Module.Free ℤ (AddSubgroup.toIntSubmodule L))
  exact ⟨(LinearEquiv.ofFinrankEq _ _ (AddSubgroup.finrank_eq_of_finiteIndex _).symm).toAddEquiv⟩

/-- An isomorphism of lattices that carries one form to the other gives one of quantum tori. -/
theorem nonempty_algEquiv_of_addEquiv {Λ Λ' : Type*} [AddCommGroup Λ] [AddCommGroup Λ']
    {β : Λ →+ Λ →+ ℤ} {β' : Λ' →+ Λ' →+ ℤ} (e : Λ ≃+ Λ') (h : ∀ a b, β' (e a) (e b) = β a b) :
    Nonempty (QuantumTorus R w β ≃ₐ[R] QuantumTorus R w β') := by
  refine ⟨AlgEquiv.ofAlgHom (QuantumTorus.map e.toAddMonoidHom h)
    (QuantumTorus.map e.symm.toAddMonoidHom fun a b => ?_)
    (QuantumTorus.algHom_ext fun a => ?_) (QuantumTorus.algHom_ext fun a => ?_)⟩
  · rw [← h]
    exact congrArg₂ (fun x y => β' x y) (e.apply_symm_apply a) (e.apply_symm_apply b)
  · exact (congrArg _ (QuantumTorus.map_e _ _ a)).trans
      ((QuantumTorus.map_e _ _ _).trans (congrArg _ (e.apply_symm_apply a)))
  · exact (congrArg _ (QuantumTorus.map_e _ _ a)).trans
      ((QuantumTorus.map_e _ _ _).trans (congrArg _ (e.symm_apply_apply a)))

variable {S : Type*} [TopologicalSpace S] {F E : Type*} [Fintype F] (lam : IdealTriangulation S F E)

/-- The form of the small vertices is alternating. -/
theorem nForm_self (a : lam.smallVertices n → ℤ) : lam.nForm n a a = 0 := by
  have h : ∀ v w : SmallVertex n, triangleQuiver v w = -triangleQuiver w v := fun v w => by
    rw [triangleQuiver, triangleQuiver, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m _ => (neg_sub _ _).symm
  have h2 : lam.nForm n a a = -lam.nForm n a a := by
    simp only [IdealTriangulation.nForm, AddMonoidHom.mk'_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
    rw [h]
    ring
  omega

/-- **The balanced algebra is a quantum torus** with as many generators as small vertices. -/
theorem exists_balanced_algEquiv (hn : n ≠ 0) :
    ∃ Q : (lam.smallVertices n → ℤ) →+ (lam.smallVertices n → ℤ) →+ ℤ,
      (∀ a, Q a a = 0) ∧ Nonempty (balanced w lam n ≃ₐ[R] QuantumTorus R w Q) := by
  set L := balancedExponents lam n with hL
  have h1 : (nsmulAddMonoidHom (α := lam.smallVertices n → ℤ) n).range.FiniteIndex :=
    ⟨by rw [AddSubgroup.index_range_nsmul]; exact pow_ne_zero _ hn⟩
  have : L.FiniteIndex :=
    AddSubgroup.finiteIndex_of_le (H := (nsmulAddMonoidHom (α := lam.smallVertices n → ℤ) n).range)
      fun k ⟨l, hl⟩ => hl ▸ mem_balancedExponents.2 fun f => ⟨0, fun b => by simp⟩
  obtain ⟨e⟩ := nonempty_addEquiv_of_finiteIndex L
  let i := L.subtype.comp e.toAddMonoidHom
  obtain ⟨f⟩ := nonempty_algEquiv_of_addEquiv (R := R) (w := w)
    (β := ((lam.nForm n).compl₂ i).comp i)
    (β' := ((lam.nForm n).compl₂ L.subtype).comp L.subtype) e fun a b => rfl
  exact ⟨_, fun a => nForm_self lam (i a),
    ⟨(f.trans (QuantumTorus.latticeEquiv w (lam.nForm n) L)).symm⟩⟩

end Torus

open scoped Manifold ContDiff

/-- **A quantum trace takes balanced values.** -/
theorem trace_mem_balanced (hn : 2 ≤ n)
    {Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F] (lam : IdealTriangulation S F E),
        lam.IsSmooth (𝓡∂ 2) o →
          (StatedSLnSkein n o R (w ^ n) →ₐ[R] FockGoncharovTorus R w lam n)}
    (hTr : IsSLnQuantumTrace n w Tr) {S : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type v} {E : Type t} [Fintype F]
    {lam : IdealTriangulation S F E} (h : lam.IsSmooth (𝓡∂ 2) o)
    (x : StatedSLnSkein n o R (w ^ n)) : Tr S o F E lam h x ∈ balanced w lam n := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨ε, hε, hval⟩ := SLnCounit.exists_isEvaluation (w ^ n) hn
  obtain ⟨Tr', hTr', hbal⟩ := exists_isSLnQuantumTrace_balanced.{u, v, t} hn w
    (fun S S₀ _ _ _ _ _ _ o o₀ a b pr h =>
      (h.existsUnique_isSLnSplittingHom (R := R) hn (w ^ n)).exists) hε
    fun _ _ _ hL hG _ hj => SLnCounit.exists_signCount_eq_of_isValue (w ^ n) hval hL hG hj
  rw [trace_eq hn hTr hTr' h]
  refine Submodule.span_mono (image_mono fun a ha => ?_) (hbal S o F E lam h x)
  exact mem_balancedExponents.2 ha

end FurtherTheorems.SLnNaturality
