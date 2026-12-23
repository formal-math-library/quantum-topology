/-
Complements of some components of a link.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Lemmas.FundamentalGroup.KillsLoop
import Canon.Lemmas.Knot.MeridianHomology
import Canon.Lemmas.Knot.SolidTorusWinding
import Canon.Lemmas.Manifold3.SurgeryGroup.Basic

/-!
# Complements of some components of a link

* `Knot.Tube.isPathConnected_complementOf`: the complement of any set of components is
  path-connected;
* `Knot.Link.complementOf`: the complement of the components of the link `L` whose index lies in the
  finite set `S`, as an open subset of the ambient manifold.
* `Knot.Link.mem_complementOf`: a point lies in the complement of the components in `S` exactly when
  none of these components passes through it.
* `Knot.Link.complementOf_univ`: the complement of all components is the complement of the link.
* `Knot.Link.coe_complementOf_empty`: the complement of no component is the whole manifold.
* `Knot.Link.complementOf_anti`: the complement of a set of components lies in the complement of
  each of its subsets.
* `Knot.Tube.componentTube`: the `i`-th solid torus of a tube, as a tube of the `i`-th component of
  the link.
-/

open scoped Manifold ContDiff unitInterval
open Set FundamentalGroup

noncomputable section

namespace Knot

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}

namespace Link

/-- The complement of the components of the link `L` whose index lies in the finite set `S`, as
an open subset of the ambient manifold. -/
def complementOf (L : Link (𝓡 3) M n) (S : Finset (Fin n)) : TopologicalSpace.Opens M :=
  ⟨(⋃ i ∈ S, Set.range (L i))ᶜ, by
    rw [isOpen_compl_iff]
    refine isClosed_biUnion_finset fun i _ => ?_
    rw [L.range_eq_image_Icc i]
    exact (isCompact_Icc.image (L.contMDiff i).continuous).isClosed⟩

/-- A point lies in the complement of the components in `S` exactly when none of these
components passes through it. -/
theorem mem_complementOf (L : Link (𝓡 3) M n) (S : Finset (Fin n)) (x : M) :
    x ∈ L.complementOf S ↔ ∀ i ∈ S, ∀ t, L i t ≠ x := by
  change x ∈ (⋃ i ∈ S, Set.range (L i))ᶜ ↔ _
  simp

/-- The complement of all components is the complement of the link. -/
theorem complementOf_univ (L : Link (𝓡 3) M n) : L.complementOf Finset.univ = L.complement := by
  ext x
  change x ∈ L.complementOf Finset.univ ↔ x ∈ L.complement
  rw [mem_complementOf, mem_complement]
  simp

/-- The complement of no component is the whole manifold. -/
theorem coe_complementOf_empty (L : Link (𝓡 3) M n) : (L.complementOf ∅ : Set M) = univ := by
  ext x
  change x ∈ L.complementOf ∅ ↔ _
  rw [mem_complementOf]
  simp

/-- The complement of a set of components lies in the complement of each of its subsets. -/
theorem complementOf_anti (L : Link (𝓡 3) M n) {S S' : Finset (Fin n)} (h : S' ⊆ S) :
    L.complementOf S ≤ L.complementOf S' := fun x hx =>
  (L.mem_complementOf S' x).2 fun i hi => (L.mem_complementOf S x).1 hx i (h hi)

end Link

namespace Tube

variable {L : Link (𝓡 3) M n}

/-- The `i`-th solid torus of a tube, as a tube of the `i`-th component of the link. -/
def componentTube (T : Tube L) (i : Fin n) : Tube (L.component i) where
  toFun _ := T i
  contMDiff' _ := T.contMDiff i
  periodic' _ := T.periodic i
  mfderiv_injective' _ := T.mfderiv_injective i
  injective' _ _ _ _ _ _ h := ⟨Subsingleton.elim _ _, (T.injective h).2⟩
  core' _ t := T.core i t

/-- The `i`-th solid torus of a tube lies in the complement of the other components. -/
theorem apply_mem_complementOf (T : Tube L) {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S)
    (p : ℝ × ℂ) : T i p ∈ L.complementOf S := by
  rw [Link.mem_complementOf]
  intro j hj t h
  rw [← T.core j t] at h
  exact hi ((T.injective h).1 ▸ hj)

/-- The `i`-th component of a link with a tube, as a knot in the open submanifold formed by the
complement of the other components in `S`. -/
def fillKnot (T : Tube L) (S : Finset (Fin n)) (i : Fin n) :
    Link (𝓡 3) (L.complementOf (S.erase i)) 1 :=
  (L.component i).restrict (L.complementOf (S.erase i)) fun _ t => by
    have h := T.apply_mem_complementOf (Finset.notMem_erase i S) (t, 0)
    rwa [T.core i t] at h

/-- The `i`-th solid torus of a tube, as a tube of the `i`-th component in the open submanifold
formed by the complement of the other components in `S`. -/
def fillTube (T : Tube L) (S : Finset (Fin n)) (i : Fin n) : Tube (T.fillKnot S i) :=
  (T.componentTube i).restrict (L.complementOf (S.erase i)) _ fun _ p =>
    T.apply_mem_complementOf (Finset.notMem_erase i S) p

/-- A point of the complement of the components in `S` lies, for `i` in `S`, off the `i`-th
component in the open submanifold formed by the complement of the other components in `S`. -/
theorem mk_mem_compl_range_fillKnot (T : Tube L) {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S)
    (x : L.complementOf S) :
    (⟨x.1, L.complementOf_anti (Finset.erase_subset i S) x.2⟩ : L.complementOf (S.erase i)) ∈
      (Set.range (T.fillKnot S i 0))ᶜ := by
  rintro ⟨t, ht⟩
  exact (L.mem_complementOf S x.1).1 x.2 i hi t (congrArg Subtype.val ht)

/-- A point of the complement of the other components in `S` that lies off the `i`-th component
lies in the complement of the components in `S`. -/
theorem coe_mem_complementOf_of_mem_compl_range_fillKnot (T : Tube L) (S : Finset (Fin n))
    (i : Fin n) (y : ↥(Set.range (T.fillKnot S i 0))ᶜ) :
    ((y : L.complementOf (S.erase i)) : M) ∈ L.complementOf S := by
  rw [Link.mem_complementOf]
  intro j hj t h
  by_cases hji : j = i
  · rw [hji] at h
    exact y.2 ⟨t, Subtype.ext h⟩
  · exact (L.mem_complementOf (S.erase i) y.1.1).1 y.1.2 j (Finset.mem_erase.2 ⟨hji, hj⟩) t h

/-- The complement of the components in `S` is, for `i` in `S`, the complement of the `i`-th
component in the open submanifold formed by the complement of the other components in `S`. -/
def fillHomeomorph (T : Tube L) {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) :
    L.complementOf S ≃ₜ ↥(Set.range (T.fillKnot S i 0))ᶜ where
  toFun x := ⟨⟨x.1, L.complementOf_anti (Finset.erase_subset i S) x.2⟩,
    T.mk_mem_compl_range_fillKnot hi x⟩
  invFun y := ⟨y.1.1, T.coe_mem_complementOf_of_mem_compl_range_fillKnot S i y⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val
      fun x => L.complementOf_anti (Finset.erase_subset i S) x.2)
      (T.mk_mem_compl_range_fillKnot hi)
  continuous_invFun :=
    Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val)
      (T.coe_mem_complementOf_of_mem_compl_range_fillKnot S i)

/-! ### Removing one component -/

/-- If the complement of the components in `S` other than `i` is path-connected, then so is the
complement of the components in `S`. -/
theorem isPathConnected_complementOf_of_erase (T : Tube L) {S : Finset (Fin n)} {i : Fin n}
    (hi : i ∈ S) (h : IsPathConnected (L.complementOf (S.erase i) : Set M)) :
    IsPathConnected (L.complementOf S : Set M) := by
  have : PathConnectedSpace (L.complementOf (S.erase i)) :=
    isPathConnected_iff_pathConnectedSpace.1 h
  have hpc : IsPathConnected (Set.range (T.fillKnot S i 0))ᶜ :=
    (T.fillTube S i).isPathConnected_compl_range 0
  have : PathConnectedSpace ↥(Set.range (T.fillKnot S i 0))ᶜ :=
    isPathConnected_iff_pathConnectedSpace.1 hpc
  have h2 : PathConnectedSpace (L.complementOf S) :=
    (T.fillHomeomorph hi).symm.surjective.pathConnectedSpace (T.fillHomeomorph hi).symm.continuous
  exact isPathConnected_iff_pathConnectedSpace.2 h2

/-! ### Removing several components -/

/-- In a path-connected Hausdorff 3-manifold, the complement of any set of components of a link
that has a tube is path-connected. -/
theorem isPathConnected_complementOf [PathConnectedSpace M] (T : Tube L) (S : Finset (Fin n)) :
    IsPathConnected (L.complementOf S : Set M) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [L.coe_complementOf_empty]
    exact isPathConnected_univ
  | insert i S hi ih =>
    refine T.isPathConnected_complementOf_of_erase (Finset.mem_insert_self i S) ?_
    rw [Finset.erase_insert hi]
    exact ih

end Tube

end Knot
