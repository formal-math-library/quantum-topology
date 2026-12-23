/-
Inverse images of vector bundles on the curve of a finite extension.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.Lattice.Basic
import Canon.Lemmas.ClassicalLanglands.CurveField.ValuationRing
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree

/-!
# Finite extensions of a curve field

A finite extension of a curve field is a curve field. Every place of the extension lies over a place
of the curve field, and a vector bundle has an inverse image, again a vector bundle.

## Main definitions

* `CurveField.below`: the place below.
* `CurveField.pull`: the inverse image of a vector bundle.

## Main results

* `CurveField.isCurveField_of_finiteDimensional`: finite extensions.
* `CurveField.pull_pull`: inverse images along a tower.
* `CurveField.IsLatticeFamily.pull`: the inverse image of a vector bundle is one.
-/

open AlgebraicSet Module

namespace CurveField

/-- A finite extension of a curve field is a curve field. -/
theorem isCurveField_of_finiteDimensional (k K K' : Type*) [Field k] [Field K] [Field K']
    [Algebra k K] [Algebra k K'] [Algebra K K'] [IsScalarTower k K K'] [IsCurveField k K]
    [FiniteDimensional K K'] : IsCurveField k K' where
  toEssFiniteType := Algebra.EssFiniteType.comp k K K'
  trdeg_eq_one := by
    have h := lift_trdeg_add_eq (R := k) (S := K) (A := K')
    rw [IsCurveField.trdeg_eq_one, trdeg_eq_zero] at h
    simpa using h.symm

section Place

variable {k : Type*} (K : Type*) {K' : Type*} [Field k] [Field K] [Field K'] [Algebra k K]
  [Algebra k K'] [Algebra K K'] [IsScalarTower k K K'] [IsCurveField k K] [FiniteDimensional K K']
  [IsAlgClosed k]

omit [Algebra k K] [IsScalarTower k K K'] [IsCurveField k K] [IsAlgClosed k] in
/-- The ring of a place does not contain a field of finite degree. -/
theorem comap_ring_ne_top (y : Place k K') : y.ring.comap (algebraMap K K') ≠ ⊤ := fun h ↦ by
  obtain ⟨f, hf⟩ := y.exists_notMem_ring
  let φ : K →+* y.ring := (algebraMap K K').codRestrict y.ring.toSubring fun c ↦
    h.ge (ValuationSubring.mem_top c)
  obtain ⟨p, hp, hpf⟩ := Algebra.IsIntegral.isIntegral (R := K) f
  obtain ⟨g, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1
    (⟨p.map φ, hp.map φ, by rw [Polynomial.eval₂_map]; exact hpf⟩ : IsIntegral y.ring f)
  exact hf g.2

/-- The place below a place of a finite extension. -/
def below (y : Place k K') : Place k K where
  ring := y.ring.comap (algebraMap K K')
  algebraMap_mem c := by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact y.algebraMap_mem c
  isDiscreteValuationRing := by
    obtain ⟨x, hx⟩ := exists_place_ring_eq (k := k) (y.ring.comap (algebraMap K K')) (fun c ↦ by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
      exact y.algebraMap_mem c) (comap_ring_ne_top K y)
    exact hx ▸ x.isDiscreteValuationRing

variable {K} in
/-- The ring of the place below. -/
@[simp]
theorem mem_ring_below {y : Place k K'} {f : K} :
    f ∈ (below K y).ring ↔ algebraMap K K' f ∈ y.ring :=
  Iff.rfl

variable {K}

variable (K') in
/-- Finitely many places lie over a place. -/
theorem finite_setOf_below_eq (x : Place k K) : {y : Place k K' | below K y = x}.Finite := by
  have := isCurveField_of_finiteDimensional k K K'
  obtain ⟨f, hf⟩ := x.exists_notMem_ring
  exact (finite_setOf_notMem (k := k) (algebraMap K K' f)).subset fun y hy h ↦
    hf (hy ▸ mem_ring_below.2 h)

end Place

section Pull

variable {k K K' K'' : Type*} [Field k] [Field K] [Field K'] [Field K''] [Algebra k K]
  [Algebra k K'] [Algebra k K''] [Algebra K K'] [IsScalarTower k K K'] [IsCurveField k K]
  [FiniteDimensional K K'] [IsAlgClosed k] {V V' V'' : Type*} [AddCommGroup V] [Module k V]
  [Module K V] [AddCommGroup V'] [Module k V'] [Module K V'] [Module K' V'] [AddCommGroup V'']
  [Module k V''] [Module K V''] [Module K' V''] [Module K'' V'']

/-- The inverse image of a vector bundle on the curve of a finite extension; `V'` is the extension
of scalars of `V`. -/
def pull (ι : V →ₗ[K] V') (L : Place k K → Submodule k V) (y : Place k K') : Submodule k V' :=
  Submodule.span k {w | ∃ f ∈ y.ring, ∃ v ∈ L (below K y), f • ι v = w}

/-- Elements of the inverse image. -/
theorem smul_mem_pull {ι : V →ₗ[K] V'} {L : Place k K → Submodule k V} {y : Place k K'} {f : K'}
    (hf : f ∈ y.ring) {v : V} (hv : v ∈ L (below K y)) : f • ι v ∈ pull ι L y :=
  Submodule.subset_span ⟨f, hf, v, hv, rfl⟩

/-- The inverse image along a tower of extensions. -/
theorem pull_pull [Algebra K' K''] [Algebra K K''] [IsScalarTower K K' K''] [IsScalarTower k K' K'']
    [IsScalarTower k K K''] [FiniteDimensional K' K''] [FiniteDimensional K K''] [IsCurveField k K']
    [IsScalarTower k K' V'] [IsScalarTower K K' V'] [IsScalarTower k K'' V'']
    [IsScalarTower K' K'' V''] [IsScalarTower K K' V'']
    (ι : V →ₗ[K] V') (ι' : V' →ₗ[K'] V'') (L : Place k K → Submodule k V) :
    (pull ι' (pull ι L) : Place k K'' → Submodule k V'') =
      pull (ι'.restrictScalars K ∘ₗ ι) L := by
  funext y
  have hy : below K (below K' y) = below K y := Place.ext_ring <| by
    ext f
    simp [← IsScalarTower.algebraMap_apply]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨f, hf, w, hw, rfl⟩
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨g, hg, v, hv, rfl⟩ := hw
      rw [map_smul, ← algebraMap_smul K'' g, smul_smul]
      exact smul_mem_pull (mul_mem hf hg) (hy ▸ hv)
    | zero => simp
    | add w w' _ _ h h' => rw [map_add, smul_add]; exact add_mem h h'
    | smul c w _ h =>
      rw [← algebraMap_smul K' c, map_smul, ← algebraMap_smul K'' (algebraMap k K' c),
        ← IsScalarTower.algebraMap_apply, algebraMap_smul, smul_comm]
      exact Submodule.smul_mem _ c h
  · rintro _ ⟨f, hf, v, hv, rfl⟩
    have h := smul_mem_pull (ι := ι) (L := L) (one_mem (below K' y).ring) (hy ▸ hv)
    rw [one_smul] at h
    exact smul_mem_pull hf h

end Pull

section Lattice

variable {k K K' : Type*} [Field k] [Field K] [Field K'] [Algebra k K] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] [IsCurveField k K] [FiniteDimensional K K'] [IsAlgClosed k]
  {V V' : Type*} [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V]
  [AddCommGroup V'] [Module k V'] [Module K V'] [Module K' V'] [IsScalarTower k K' V']
  [IsScalarTower K K' V'] {L : Place k K → Submodule k V} {ι : V →ₗ[K] V'}

/-- The inverse image of the lattice of a basis. -/
theorem pull_eq_basisLattice {n : Type*} [Fintype n] (hι : IsBaseChange K' ι) {y : Place k K'}
    {b : Basis n K V} (hb : L (below K y) = basisLattice b (below K y)) :
    pull ι L y = basisLattice (hι.basis b) y := by
  refine le_antisymm (Submodule.span_le.2 ?_) fun w hw ↦ ?_
  · rintro _ ⟨f, hf, v, hv, rfl⟩
    refine smul_mem_basisLattice _ hf fun i ↦ ?_
    rw [hι.basis_repr_comp_apply]
    exact mem_ring_below.1 ((hb ▸ hv : v ∈ basisLattice b _) i)
  · rw [← (hι.basis b).sum_repr w]
    refine sum_mem fun i _ ↦ ?_
    rw [hι.basis_apply]
    exact smul_mem_pull (hw i) (hb ▸ self_mem_basisLattice b _ i)

/-- The inverse image of a vector bundle is a vector bundle. -/
theorem IsLatticeFamily.pull [FiniteDimensional K V] (hL : IsLatticeFamily L)
    (hι : IsBaseChange K' ι) :
    IsLatticeFamily (CurveField.pull ι L : Place k K' → Submodule k V') := by
  have h : finrank K' V' = finrank K V := by
    simpa using finrank_eq_card_basis (hι.basis (finBasis K V))
  refine ⟨fun y ↦ ?_, ?_⟩
  · obtain ⟨b, hb⟩ := hL.exists_basis (below K y)
    rw [h]
    exact ⟨_, pull_eq_basisLattice hι hb⟩
  · obtain ⟨b, hb⟩ := hL.exists_generic
    rw [h]
    exact ⟨hι.basis b, (hb.biUnion fun x _ ↦ finite_setOf_below_eq K' x).subset fun y hy ↦
      Set.mem_biUnion (fun h ↦ hy (pull_eq_basisLattice hι h)) rfl⟩

end Lattice

end CurveField
