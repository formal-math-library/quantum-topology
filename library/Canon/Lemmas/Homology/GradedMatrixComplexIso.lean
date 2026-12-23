/-
A based graded complex given height by height is the complex of its matrix.
-/
import Canon.Lemmas.Homology.GradedMatrixHomotopy
import Canon.Lemmas.GradedModule.Abelian
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.HomotopyCategory

/-!
# Complexes of free graded modules given height by height

A cochain complex built with `CochainComplex.of` from free graded modules on families of
generators, whose differentials are blocks of one homogeneous matrix read through bijections of
the families with the generators of each height, is isomorphic to `GradedMatrix.complex` of that
matrix.

## Main results

* `GradedMatrix.freeEquivIso`: free graded modules on corresponding generators.
* `GradedMatrix.ofIsoComplex`: the isomorphism of complexes.
* `GradedMatrix.nonempty_homotopyEquiv_of`: homotopy equivalent based graded complexes give
  homotopy equivalent complexes given height by height.
-/

universe u w

open CategoryTheory Matrix

namespace GradedMatrix

variable {K : Type u} [CommRing K] {σ : Type w} [SetLike σ K] [AddSubgroupClass σ K]
  {𝒜 : ℤ → σ} [GradedRing 𝒜]

variable (𝒜) in
/-- A bijection of generators that keeps the degrees gives an isomorphism of free graded
modules. -/
noncomputable def freeEquivIso {T T' : Type} [Finite T] [Finite T'] (e : T ≃ T') (d : T → ℤ)
    (d' : T' → ℤ) (h : ∀ t, d t = d' (e t)) :
    GradedModuleCatB.free 𝒜 d ≅ GradedModuleCatB.free 𝒜 d' :=
  GradedModuleCatB.isoOfLinearEquiv (LinearEquiv.funCongrLeft K K e.symm) fun n x => by
    constructor
    · intro hx t'
      have := hx (e.symm t')
      rw [h, Equiv.apply_symm_apply] at this
      exact this
    · intro hx t
      have h' : x (e.symm (e t)) ∈ 𝒜 (n - d' (e t)) := hx (e t)
      rw [Equiv.symm_apply_apply] at h'
      rwa [h]

variable {G G' : Type} [Fintype G] [Fintype G'] {gr : G → ℤ × ℤ} {gr' : G' → ℤ × ℤ}
  {M : Matrix G G K} {M' : Matrix G' G' K}

/-- **A complex given height by height.**  If the families `S i` correspond to the generators of
height `i`, with the same degrees, and the differentials act by the blocks of the matrix, the
complex is isomorphic to the complex of the matrix. -/
noncomputable def ofIsoComplex (hM : IsHomogeneous 𝒜 gr gr 1 M) (hsq : M * M = 0)
    (S : ℤ → Type) [∀ i, Fintype (S i)] (e : ∀ i, S i ≃ {x : G // (gr x).1 = i})
    (deg : ∀ i, S i → ℤ) (hdeg : ∀ i s, deg i s = (gr (e i s).1).2)
    (d : ∀ i, GradedModuleCatB.free 𝒜 (deg i) ⟶ GradedModuleCatB.free 𝒜 (deg (i + 1)))
    (hd : ∀ i (f : S i → K), (d i).1 f =
      f ᵥ* (Matrix.of fun s s' => M (e i s).1 (e (i + 1) s').1))
    (sq : ∀ i, d i ≫ d (i + 1) = 0) :
    CochainComplex.of (fun i => GradedModuleCatB.free 𝒜 (deg i)) d sq ≅ complex 𝒜 gr M hM hsq :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => freeEquivIso 𝒜 (e i) (deg i) (fun x => (gr x.1).2) (hdeg i)) (by
      intro i j hij
      obtain rfl : i + 1 = j := hij
      change _ ≫ _ = CochainComplex.of.d (fun i => GradedModuleCatB.free 𝒜 (deg i)) d i (i + 1) ≫ _
      rw [CochainComplex.of_d]
      refine GradedModuleCatB.hom_ext_apply fun f => ?_
      funext y
      change ∑ x : {x : G // (gr x).1 = i}, f ((e i).symm x) * M x.1 y.1 =
        (d i).1 f ((e (i + 1)).symm y)
      rw [← Equiv.sum_comp (e i)]
      refine Eq.trans ?_ (congrFun (hd i f) _).symm
      simp [Matrix.vecMul, dotProduct])

/-- Homotopy equivalent based graded complexes give homotopy equivalent complexes given height by
height. -/
theorem nonempty_homotopyEquiv_of [DecidableEq G] [DecidableEq G']
    {hM : IsHomogeneous 𝒜 gr gr 1 M} {hsq : M * M = 0} {hM' : IsHomogeneous 𝒜 gr' gr' 1 M'}
    {hsq' : M' * M' = 0} (h : IsHomotopyEquivalent 𝒜 gr M gr' M')
    {C C' : CochainComplex (GradedModuleCatB 𝒜) ℤ} (φ : C ≅ complex 𝒜 gr M hM hsq)
    (φ' : C' ≅ complex 𝒜 gr' M' hM' hsq') : Nonempty (HomotopyEquiv C C') := by
  obtain ⟨q⟩ := h.nonempty_homotopyEquiv (hM := hM) (hsq := hsq) (hM' := hM') (hsq' := hsq')
  exact ⟨(HomotopyEquiv.ofIso φ).trans (q.trans (HomotopyEquiv.ofIso φ'.symm))⟩

end GradedMatrix
