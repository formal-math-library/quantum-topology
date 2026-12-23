/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.DualSkeleton.Existence
import Canon.Lemmas.StateSum.Bridge
import Canon.Lemmas.StateSum.SphericalHypotheses

/-!
# The contraction vectors of the standard bases

The `6j`-symbols of Barrett and Westbury in the standard bases are the numbers of the graphs round
the vertices of the dual skeleton, for the contraction vectors that are made of these bases.

## Main definitions

* `HQFT.DualSkeleton.ColouredRegions.ContractionVectors.standard`: the contraction vectors of the
  standard bases.

## Main results

* `HQFT.DualSkeleton.ColouredRegions.ContractionVectors.tetrahedronWeight_eq_linkGraphValue`: the
  `6j`-symbols are the numbers of the graphs.
-/

open CategoryTheory MonoidalCategory TensorCat PivotalCategoryB StringDiagram TensorNetwork
open PreAbstractSimplicialComplex SpineCalculus
open HQFT.DualSkeleton.ColouredRegions.ContractionVectors (edgeObj)
open StateSum (categoryModel sphericalTrace tracePairing)

universe w v u

noncomputable section

namespace HQFT.DualSkeleton.ColouredRegions

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]
  {V : Type*} (X : ColouredRegions V C)

section Bend

variable {x y z : V} (h : x ≠ y ∧ y ≠ z ∧ z ≠ x)

/-- Bending the vectors of a rim into morphisms that split an object. -/
def splitEquiv : X.rimModule x y z ≃ₗ[k] (X.obj x z ⟶ X.obj x y ⊗ X.obj y z) :=
  letI := X.pairing h.2.2.symm
  .ofBijective (splitLastLinearMap (A := X.obj x y) (B := X.obj y z) (D := X.obj z x) (X.obj x z))
    (bijective_splitLast _)

/-- Bending the vectors of the opposite rim into morphisms that merge two objects. -/
def mergeEquiv : X.rimModule x z y ≃ₗ[k] (X.obj x y ⊗ X.obj y z ⟶ X.obj x z) :=
  letI := X.pairing h.1
  letI := X.pairing h.2.1
  .ofBijective (mergeVertexLinearMap (A := X.obj x y) (B := X.obj y z) (Z := X.obj x z) (X.obj y x)
    (X.obj z y)) (bijective_mergeVertex _ _)

end Bend

variable {k}

/-- The standard basis of the morphisms between two objects has a dual basis for the trace pairing.
Both are continued by zero. -/
theorem exists_standard (hC : IsNonDegenerate C) (A B : C) :
    ∃ b : (ℕ → (A ⟶ B)) × (ℕ → (B ⟶ A)),
      (∀ N, Module.finrank k (A ⟶ B) ≤ N →
        IsDualPair (tracePairing (sphericalTrace k) A B) (fun i : Fin N => b.1 i) fun i => b.2 i) ∧
      haveI := IsAdditiveSpherical.finite_hom (k := k) A B
      ∀ i : Fin (Module.finrank k (A ⟶ B)), b.1 i = Module.finBasis k (A ⟶ B) i := by
  have := fun A B : C => IsAdditiveSpherical.finite_hom (k := k) A B
  obtain ⟨b, b', hb⟩ := _root_.StateSum.exists_isDualPair_tracePairing k
    IsAdditiveSpherical.algebraMap_bijective hC A B
  rw [← _root_.StateSum.sphericalTrace_eq_scalarTraceForm] at hb
  obtain ⟨D, hD, -⟩ := hb.exists_dual_of_basis (Module.finBasis k (A ⟶ B))
  refine ⟨⟨fun i => if h : i < Module.finrank k (A ⟶ B) then Module.finBasis k _ ⟨i, h⟩ else 0,
    fun i => if h : i < Module.finrank k (A ⟶ B) then D ⟨i, h⟩ else 0⟩,
    fun N hN => isDualPair_fin_of_le hN (by simpa using hD) (fun i hi => dif_neg hi.not_gt)
      fun i hi => dif_neg hi.not_gt, fun i => dif_pos i.2⟩

variable [LinearOrder V] [Finite V] (K : PreAbstractSimplicialComplex V)

open Classical in
/-- The **contraction vectors of the standard bases**.  For `x > y > z` the vectors of the rim of
`x`, `y`, `z` bend into the standard basis of the morphisms `X.obj x z ⟶ X.obj x y ⊗ X.obj y z`, and
those of the opposite rim into its dual basis for the trace pairing. -/
def ContractionVectors.standard (hC : IsNonDegenerate C) : X.ContractionVectors K k :=
  let rank (x y z : V) : ℕ := Module.finrank k (X.obj x z ⟶ X.obj x y ⊗ X.obj y z)
  let e (x y z : V) := (exists_standard (k := k) hC (X.obj x z) (X.obj x y ⊗ X.obj y z)).choose
  .ofDual K (N := ⨆ p : V × V × V, rank p.1 p.2.1 p.2.2)
    (b := fun x y z i => if h : x ≠ z ∧ z ≠ y ∧ y ≠ x then
      (mergeEquiv k X h).symm ((e x z y).2 i) else 0)
    (b' := fun x y z i => if h : x ≠ z ∧ z ≠ y ∧ y ≠ x then
      (splitEquiv k X h).symm ((e x z y).1 i) else 0) fun x y z h _ _ => by
    have h' : x ≠ z ∧ z ≠ y ∧ y ≠ x := ⟨h.2.2.symm, h.2.1.symm, h.1.symm⟩
    have hp : ∀ v w, X.rimPairing k h v w = tracePairing (sphericalTrace k) _ _
        (splitEquiv k X h' w) (mergeEquiv k X h' v) := fun v w => rimPairing_eq h' v w
    have hd := (exists_standard (k := k) hC (X.obj x y) (X.obj x z ⊗ X.obj z y)).choose_spec.1 _
      (le_ciSup (Set.finite_range fun p : V × V × V => rank p.1 p.2.1 p.2.2).bddAbove (x, z, y))
    exact ⟨fun v => (mergeEquiv k X h').injective (by
        simpa [hp, h'] using hd.2 (mergeEquiv k X h' v)),
      fun w => (splitEquiv k X h').injective (by
        simpa [hp, h'] using hd.1 (splitEquiv k X h' w))⟩

namespace ContractionVectors

variable {X K} (hC : IsNonDegenerate C)

/-- The bent vectors of a triangle that split an object are the standard basis. -/
theorem split_standard (t : K.OrdTriangle) (i : Fin (standard (k := k) X K hC).card) :
    (standard (k := k) X K hC).split i t = (exists_standard (k := k) hC (edgeObj X t.edge1)
      (edgeObj X t.edge0 ⊗ edgeObj X t.edge2)).choose.1 i := by
  refine (congrArg (splitEquiv k X t.ne) ?_).trans (LinearEquiv.apply_symm_apply _ _)
  exact (if_pos ⟨t.2.2.1, t.lt02⟩).trans ((if_neg t.2.1.not_gt).trans (dif_pos t.ne))

/-- The bent vectors of a triangle that merge two objects are its dual basis. -/
theorem merge_standard (t : K.OrdTriangle) (i : Fin (standard (k := k) X K hC).card) :
    (standard (k := k) X K hC).merge i t = (exists_standard (k := k) hC (edgeObj X t.edge1)
      (edgeObj X t.edge0 ⊗ edgeObj X t.edge2)).choose.2 i := by
  refine (congrArg (mergeEquiv k X t.ne) ?_).trans (LinearEquiv.apply_symm_apply _ _)
  exact (if_pos ⟨t.lt02, t.2.2.1⟩).trans ((if_pos t.2.1).trans (dif_pos t.ne))

variable {Z : K.OrdEdge → {Y : C // IsSimpleObject k Y}} (hZ : ∀ e, (Z e : C) = edgeObj X e)
  (s : ∀ t : K.OrdTriangle, Fin (Module.finrank k
    ((categoryModel k C).H (Z t.edge0) (Z t.edge1) (Z t.edge2))))

include hZ

/-- The members of the standard bases are among the vectors. -/
theorem exists_index_standard :
    ∃ m : K.OrdTriangle → Fin (standard (k := k) X K hC).card, ∀ t, (m t : ℕ) = s t := by
  obtain ⟨hX, rfl⟩ : ∃ hX : ∀ e : K.OrdEdge, IsSimpleObject k (edgeObj X e),
      Z = fun e => ⟨edgeObj X e, hX e⟩ :=
    ⟨fun e => hZ e ▸ (Z e).2, funext fun e => Subtype.ext (hZ e)⟩
  exact ⟨fun t => ⟨s t, (s t).2.trans_le (le_ciSup (f := fun p : V × V × V =>
    Module.finrank k (X.obj p.1 p.2.2 ⟶ X.obj p.1 p.2.1 ⊗ X.obj p.2.1 p.2.2))
      (Set.finite_range _).bddAbove (t.1.2.2, t.1.2.1, t.1.1))⟩, fun t => rfl⟩

open Classical in
/-- **The `6j`-symbols** of Barrett and Westbury in the standard bases are the numbers of the graphs
round the vertices, for the contraction vectors of these bases. -/
theorem tetrahedronWeight_eq_linkGraphValue
    {m : K.OrdTriangle → Fin (standard (k := k) X K hC).card} (hm : ∀ t, (m t : ℕ) = s t)
    {P : Set (Fin 4 → V)} {σ : K.OrdTetrahedron} {π : Equiv.Perm (Fin 4)}
    (hσ : σ.toFun ∈ P ↔ Equiv.Perm.sign π = -1) :
    (categoryModel k C).tetrahedronWeight
      (fun a b c => Module.finBasis k ((categoryModel k C).H a b c)) P Z s σ =
      (standard X K hC).linkGraphValue m σ π := by
  have := fun A B : C => IsAdditiveSpherical.finite_hom (k := k) A B
  obtain ⟨hX, rfl⟩ : ∃ hX : ∀ e : K.OrdEdge, IsSimpleObject k (edgeObj X e),
      Z = fun e => ⟨edgeObj X e, hX e⟩ :=
    ⟨fun e => hZ e ▸ (Z e).2, funext fun e => Subtype.ext (hZ e)⟩
  have hD : ∀ A B : C, IsDualPair (tracePairing (sphericalTrace k) A B) (Module.finBasis k (A ⟶ B))
      fun i => (exists_standard (k := k) hC A B).choose.2 i := fun A B => by
    have h := (exists_standard (k := k) hC A B).choose_spec
    have h' := h.1 _ le_rfl
    rwa [funext h.2] at h'
  have hD' : ∀ (A B : C) f (i : Fin _), tracePairing (sphericalTrace k) A B f
      ((exists_standard (k := k) hC A B).choose.2 i) = (Module.finBasis k (A ⟶ B)).repr f i :=
    fun A B f i => by conv_rhs => rw [← (hD A B).1 f, Module.Basis.repr_sum_self]
  have hs : ∀ t, (standard (k := k) X K hC).split (m t) t =
      Module.finBasis k (edgeObj X t.edge1 ⟶ edgeObj X t.edge0 ⊗ edgeObj X t.edge2) (s t) :=
    fun t => by
      rw [split_standard, hm]
      exact (exists_standard (k := k) hC _ _).choose_spec.2 (s t)
  unfold _root_.StateSum.Model.tetrahedronWeight
  by_cases h : σ.toFun ∈ P
  · rw [if_pos h, linkGraphValue_eq_posWeight _ _ _ (hσ.1 h), hs, hs, merge_standard,
      merge_standard, hm, hm]
    exact (_root_.StateSum.repr_inverseOrZero_tracePairing₂ (sphericalTrace k)
      _ _ _ _ (hD _ _) (hD _ _) (hD' _ _) (hD' _ _) _ _ _).trans
      (_root_.StateSum.posForm_tmul _ _ _ _ _ _ _ _ _ _ _)
  · rw [if_neg h, linkGraphValue_eq_negWeight _ _ _
      ((Int.units_eq_one_or _).resolve_right fun h' => h (hσ.2 h')), hs, hs, merge_standard,
      merge_standard, hm, hm]
    exact (_root_.StateSum.repr_inverseOrZero_tracePairing₂ (sphericalTrace k)
      _ _ _ _ (hD _ _) (hD _ _) (hD' _ _) (hD' _ _) _ _ _).trans
      (_root_.StateSum.negForm_tmul _ _ _ _ _ _ _ _ _ _ _)

end ContractionVectors

end HQFT.DualSkeleton.ColouredRegions

end
