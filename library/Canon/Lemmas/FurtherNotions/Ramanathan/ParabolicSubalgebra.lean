/-
Subalgebras with a nilpotent orthogonal are parabolic.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Conjugate
import Canon.Lemmas.FurtherNotions.Ramanathan.ParabolicSubset
import Canon.Lemmas.FurtherNotions.Ramanathan.SolvableSubalgebra
import Canon.Lemmas.FurtherNotions.Ramanathan.SolvableTrace

/-!
# Parabolic subalgebras through the trace form

Let `B` be the trace form of a representation of the Lie algebra of a connected reductive group, and
suppose that it is non-degenerate.  A subalgebra `q` that contains its orthogonal for `B`, and whose
orthogonal acts by nilpotent endomorphisms, is parabolic: the orthogonal lies in the Lie algebra of
a Borel subgroup and is orthogonal to it, so `q` contains that Lie algebra.

See more: Calderbank, Noppakaew, Parabolic subalgebras, parabolic buildings and parabolic
projection, arXiv:1607.00370, Theorem 3.4 (2)⇔(3); Definition 2.21.

## Main results

* `HopfAlgebra.RootDecomposition.exists_eq_torusRootSpan`: the statement.
-/

noncomputable section

open Module RootPairing

universe u v

namespace HopfAlgebra.RootDecomposition

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {φ : H →ₐc[k] AddMonoidAlgebra k X} {ι : Type v} [Finite ι] {Y : Type u} [AddCommGroup Y]
  {R : RootDatum ι X Y} [R.IsReduced] (F : RootDecomposition φ R)

/-- A subalgebra that contains the Borel subalgebra of a base is spanned by the torus and the roots
on which some cocharacter is non-negative. -/
theorem exists_eq_torusRootSpan_of_borelSubalgebra_le (b : R.Base)
    {q : LieSubalgebra k (PointDerivation k H)} (hq : F.borelSubalgebra b ≤ q) :
    ∃ l : X →+ ℤ, q.toSubmodule = F.torusRootSpan {i | 0 ≤ l (R.root i)} := by
  have ht (l : X →+ k) : torusLie φ l ∈ q := hq (F.torusLie_mem_borelSubalgebra b l)
  obtain ⟨l, hl⟩ := b.exists_forall_mem_iff_nonneg (S := {i | F.rootVec i ∈ q})
    (fun i hi ↦ hq ((F.rootVec_mem_borelSubalgebra_iff b).2 hi)) fun i hi j hj m hm ↦ by
      have hmem : ⁅F.rootVec i, F.rootVec j⁆ ∈ q := q.lie_mem hi hj
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (F.mem_span_rootVec (i := m)
        (ξ := ⁅F.rootVec i, F.rootVec j⁆) fun l ↦ by
          rw [lie_torusLie_lie (fun l ↦ F.lie_torus l i) (fun l ↦ F.lie_torus l j), hm])
      rw [← hc] at hmem
      refine (q.toSubmodule.smul_mem_iff fun h0 ↦ ?_).1 hmem
      exact F.lie_rootVec_ne_zero hm.symm (by rw [← hc, h0, zero_smul])
  refine ⟨l, (F.eq_torusRootSpan (W := q.toSubmodule) (fun l ξ hξ ↦ q.lie_mem (ht l) hξ) ht).trans
    (congrArg F.torusRootSpan (Set.ext hl))⟩

variable [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] {V : Type*} [AddCommGroup V]
  [Module k V] [FiniteDimensional k V] {f : PointDerivation k H →ₗ⁅k⁆ Module.End k V}

/-- **Parabolic subalgebras.** Let the trace form of a representation be non-degenerate.  A
subalgebra that contains its orthogonal, and whose orthogonal acts by nilpotent endomorphisms, is
spanned by a conjugate of the torus and the roots on which some cocharacter is non-negative. -/
theorem exists_eq_torusRootSpan (hf : ∀ x, (∀ y, LinearMap.trace k V (f x * f y) = 0) → x = 0)
    {q : LieSubalgebra k (PointDerivation k H)}
    (hq : ∀ x, (∀ y ∈ q, LinearMap.trace k V (f x * f y) = 0) → x ∈ q ∧ IsNilpotent (f x)) :
    ∃ (g : H →ₐ[k] k) (l : X →+ ℤ),
      q.toSubmodule = (F.comp (pointConjugationEquiv g)).torusRootSpan {i | 0 ≤ l (R.root i)} := by
  let _ := LieRingModule.compLieHom V f
  have := LieModule.compLieHom V f
  have hinj : Function.Injective f := (injective_iff_map_eq_zero f).2 fun x hx ↦ hf x fun y ↦ by
    rw [hx, zero_mul, map_zero]
  have : FiniteDimensional k (PointDerivation k H) :=
    FiniteDimensional.of_injective f.toLinearMap hinj
  set B := LieModule.traceForm k (PointDerivation k H) V
  have hB (x y : PointDerivation k H) : B x y = LinearMap.trace k V (f x * f y) := rfl
  have hsymm := LieModule.traceForm_isSymm k (PointDerivation k H) V
  have hnd : LinearMap.BilinForm.Nondegenerate B :=
    hsymm.isRefl.nondegenerate_iff_separatingLeft.2 hf
  let n : LieSubalgebra k (PointDerivation k H) :=
    { LinearMap.BilinForm.orthogonal B q.toSubmodule with
      lie_mem' := fun {x y} hx hy z hz ↦ by
        have hx' : x ∈ q := (hq x fun w hw ↦ (hsymm.eq x w).trans (hx w hw)).1
        change B z ⁅x, y⁆ = 0
        rw [← LieModule.traceForm_apply_lie_apply]
        exact hy _ (q.lie_mem hz hx') }
  have hn (x : PointDerivation k H) (hx : x ∈ n) : IsNilpotent (f x) :=
    (hq x fun w hw ↦ (hsymm.eq x w).trans (hx w hw)).2
  have : LieAlgebra.IsSolvable n := LieAlgebra.isSolvable_of_forall_isNilpotent
    (f := f.comp n.incl) (hinj.comp Subtype.val_injective) fun x ↦ hn x x.2
  obtain ⟨J, _, hJ, hnJ⟩ := exists_borel_le_idealLie n
  have := isSolvable_idealLie hJ.prop.1 hJ.prop.2
  obtain ⟨g, b, hgb⟩ := F.exists_idealLie_eq hJ
  refine ⟨g, (F.comp (pointConjugationEquiv g)).exists_eq_torusRootSpan_of_borelSubalgebra_le b
    (hgb ▸ fun y hy ↦ ?_)⟩
  suffices h : y ∈ LinearMap.BilinForm.orthogonal B (LinearMap.BilinForm.orthogonal B
      q.toSubmodule) by
    rwa [LinearMap.BilinForm.orthogonal_orthogonal hnd hsymm.isRefl] at h
  exact fun x hx ↦ LieAlgebra.trace_mul_eq_zero_of_isSolvable (f.comp (idealLie k J).incl)
    (x := ⟨x, hnJ hx⟩) (hn x hx) ⟨y, hy⟩

end HopfAlgebra.RootDecomposition
