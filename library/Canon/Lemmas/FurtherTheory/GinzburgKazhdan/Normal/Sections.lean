import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Gluing.LegForms
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Normal.KernelLift
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Normal.LegDerivation

/-!
# Sections of the centralisers

Let `S` be an affine subspace of the dual of the Lie algebra such that all centralisers of the
members of `S` have the same dimension.  Then every element of the centraliser of a point of `S` is
the value of a regular section of the centralisers.

## Main definitions

* `FurtherTheory.GinzburgKazhdan.centraliser s`: the centraliser of a linear form.

## Main results

* `FurtherTheory.GinzburgKazhdan.exists_mem_centraliserSections`: the sections.
-/

noncomputable section

open HopfAlgebra Matrix Module TensorProduct WithConv

namespace FurtherTheory.GinzburgKazhdan

variable {G : ComplexAlgebraicGroup}

/-- The centraliser of a linear form on the Lie algebra. -/
def centraliser (s : Module.Dual ℂ G.LieAlg) : Submodule ℂ G.LieAlg where
  carrier := {x | ∀ y, s ⁅x, y⁆ = 0}
  add_mem' hx hx' y := by rw [add_lie, map_add, hx, hx', add_zero]
  zero_mem' y := by rw [zero_lie, map_zero]
  smul_mem' c x hx y := by rw [smul_lie, map_smul, hx, smul_zero]

/-- The elements of the centraliser. -/
theorem mem_centraliser {s : Module.Dual ℂ G.LieAlg} {x : G.LieAlg} :
    x ∈ centraliser s ↔ ∀ y, s ⁅x, y⁆ = 0 :=
  Iff.rfl

variable {S : Set (Module.Dual ℂ G.LieAlg)} {r : ℕ}

/-- The matrix of the bracket in a basis, as a function of a linear form. -/
def bracketMatrix (S : Set (Module.Dual ℂ G.LieAlg)) {ι : Type} (b : Basis ι ℂ G.LieAlg) :
    Matrix ι ι (SliceRing S) :=
  Matrix.of fun i j ↦ sliceLinear ⁅b j, b i⁆

variable {ι : Type} [Fintype ι]

/-- The kernel of the matrix at a point is the centraliser. -/
theorem bracketMatrix_map_mulVec_eq_zero_iff (b : Basis ι ℂ G.LieAlg) (s : S) (v : ι → ℂ) :
    (bracketMatrix S b).map (sliceEval s) *ᵥ v = 0 ↔ b.equivFun.symm v ∈ centraliser s.1 := by
  have h : ∀ i, ((bracketMatrix S b).map (sliceEval s) *ᵥ v) i =
      s.1 ⁅b.equivFun.symm v, b i⁆ := fun i ↦ by
    simp [mulVec, dotProduct, bracketMatrix, b.equivFun_symm_apply, sum_lie, mul_comm]
  refine ⟨fun h0 y ↦ ?_, fun h0 ↦ funext fun i ↦ (h i).trans (h0 _)⟩
  rw [← b.sum_repr y, lie_sum, map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [lie_smul, map_smul, ← h, h0, Pi.zero_apply, smul_zero]

/-- The rank of the matrix at a point. -/
theorem rank_bracketMatrix_map (b : Basis ι ℂ G.LieAlg) (s : S) :
    ((bracketMatrix S b).map (sliceEval s)).rank + finrank ℂ (centraliser s.1) =
      Fintype.card ι := by
  classical
  have h := LinearMap.finrank_range_add_finrank_ker
    ((bracketMatrix S b).map (sliceEval s)).mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at h
  rw [← h, Matrix.rank]
  congr 1
  have hk : LinearMap.ker ((bracketMatrix S b).map (sliceEval s)).mulVecLin =
      (centraliser s.1).map b.equivFun.toLinearMap := by
    ext v
    rw [Submodule.map_equiv_eq_comap_symm]
    exact bracketMatrix_map_mulVec_eq_zero_iff b s v
  rw [hk, LinearEquiv.finrank_map_eq]

variable [ConnectedSpace (PrimeSpectrum G.functions)]

/-- The functions on an affine subspace form a domain. -/
theorem isDomain_sliceRing (C : SliceCoordinates S r) : IsDomain (SliceRing S) :=
  have := isDomain_regularFunctions (α := Empty) C
  Function.Injective.isDomain (sliceInclusion Empty) fun _ _ h ↦ ext_sliceEval fun s ↦
    congrFun (congrFun (congrArg Subtype.val h) 1) s

/-- If the centralisers have constant dimension, every element of a centraliser is the value of a
section. -/
theorem exists_mem_centraliserSections (C : SliceCoordinates S r) {d : ℕ}
    (hd : ∀ s ∈ S, finrank ℂ (centraliser s) = d) (s : S) {x : G.LieAlg}
    (hx : x ∈ centraliser s.1) : ∃ y ∈ centraliserSections S, valueAt s y = x := by
  have := isDomain_sliceRing C
  let b := finBasis ℂ G.LieAlg
  obtain ⟨q, hq, hrank⟩ := exists_forall_rank_le (k := ℂ) (bracketMatrix S b)
  obtain ⟨t, ht⟩ : ∃ t, sliceEval t q ≠ 0 := by
    by_contra! h
    exact hq (ext_sliceEval fun t ↦ (h t).trans (map_zero _).symm)
  have h1 := rank_bracketMatrix_map b s
  have h2 := rank_bracketMatrix_map b t
  rw [hd _ s.2] at h1
  rw [hd _ t.2] at h2
  obtain ⟨y, hy, hys⟩ := exists_mulVec_eq_zero (bracketMatrix S b) (sliceEval s)
    ((hrank _ ht).trans (by omega)) (v := b.equivFun x)
    ((bracketMatrix_map_mulVec_eq_zero_iff b s _).2 (by simpa using hx))
  have hval : ∀ s : S, valueAt s (∑ j, y j ⊗ₜ[ℂ] b j) =
      b.equivFun.symm fun j ↦ sliceEval s (y j) := fun s ↦ by
    simp [b.equivFun_symm_apply]
  refine ⟨∑ j, y j ⊗ₜ b j, fun s ↦ ?_, ?_⟩
  · rw [hval]
    refine (bracketMatrix_map_mulVec_eq_zero_iff b s _).1 (funext fun i ↦ ?_)
    have h := congrArg (sliceEval s) (congrFun hy i)
    rw [Pi.zero_apply, map_zero] at h
    rw [Pi.zero_apply, ← h]
    exact ((sliceEval s).toRingHom.map_mulVec _ _ i).symm
  · rw [hval, funext hys, LinearEquiv.symm_apply_apply]

end FurtherTheory.GinzburgKazhdan
