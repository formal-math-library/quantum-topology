import Canon.Lemmas.AlgebraicTopology.KanRealization.Point
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
import Mathlib.Topology.PartitionOfUnity

/-!
# The nerve of a cover and the map given by a partition of unity

For a family `O` of subsets of `U` indexed by a linear order, a simplex of the nerve of the order
lies in the part of a subset `A` when `A` and the members of its vertices have a point in
common. A partition of unity subordinate to the family maps `A` to the realisation of this part:
a point goes to the point with the values of the functions as barycentric coordinates, in the
simplex on the finitely many indices whose supports contain it. The maps are natural in `A`.

## Main definitions

* `CoverNerve.inter`, `CoverNerve.part`: the common points of the members of a simplex; the part
  of a subset.
* `CoverNerve.partitionMap`: the map of a partition of unity.

## Main results

* `CoverNerve.toTop_map_partitionMap`: the maps are natural in the subset.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite Topology Filter
open scoped BigOperators

namespace CoverNerve

variable {U : Type u} {I : Type u} [LinearOrder I] (O : I → Set U)

/-- The common points of the members of the vertices of a simplex. -/
def inter {k : SimplexCategoryᵒᵖ} (t : (nerve I).obj k) : Set U :=
  {x | ∀ j, x ∈ O ((t : ComposableArrows I k.unop.len).obj j)}

/-- The common points grow under the simplicial operators. -/
theorem inter_subset_inter_map {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (t : (nerve I).obj k) :
    inter O t ⊆ inter O ((nerve I).map θ t) :=
  fun _ hx j => hx (θ.unop.toOrderHom j)

/-- The part of a subset `A`: the simplices whose members have a common point in `A`. -/
def part (A : Set U) : (nerve I).Subcomplex where
  obj k := {t | (A ∩ inter O t).Nonempty}
  map θ _ ht := ht.mono (Set.inter_subset_inter_right A (inter_subset_inter_map O θ _))

/-- The parts are monotone in the subset. -/
theorem part_mono {A B : Set U} (h : A ⊆ B) : part O A ≤ part O B :=
  fun _ _ ht => ht.mono (Set.inter_subset_inter_left _ h)

omit O in
/-- The chain of a monotone tuple. -/
def tuple {n : ℕ} (t : Fin (n + 1) →o I) : (nerve I).obj (op ⦋n⦌) :=
  Monotone.functor t.monotone

omit O in
/-- A finite nonempty set of indices is the set of entries of an increasing tuple. -/
theorem exists_tuple (F : Finset I) (hF : F.Nonempty) :
    ∃ (n : ℕ) (t : Fin (n + 1) →o I), Function.Injective t ∧ ∀ i, i ∈ F ↔ ∃ j, t j = i := by
  obtain ⟨n, hn⟩ : ∃ n, F.card = n + 1 :=
    ⟨F.card - 1, by have := Finset.card_pos.2 hF; omega⟩
  refine ⟨n, ⟨F.orderEmbOfFin hn, (F.orderEmbOfFin hn).monotone⟩,
    (F.orderEmbOfFin hn).injective, fun i => ?_⟩
  have h := congrArg (fun s : Set I => i ∈ s) (F.range_orderEmbOfFin hn)
  exact (iff_of_eq h).symm

variable [TopologicalSpace U] (ρ : PartitionOfUnity I U) (hρ : ρ.IsSubordinate O)

omit O [LinearOrder I] in
/-- Some support contains every point. -/
theorem fintsupport_nonempty (x : U) : (ρ.fintsupport x).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have := ρ.sum_finsupport' (Set.mem_univ x) (ρ.finsupport_subset_fintsupport x)
  rw [h, Finset.sum_empty] at this
  exact zero_ne_one this

omit O in
/-- The values at a point of the functions of an injective tuple that contains every index whose
support contains the point, as a point of the standard simplex. -/
def weights {n : ℕ} (t : Fin (n + 1) →o I) (ht : Function.Injective t) (x : U)
    (hx : ∀ i ∈ ρ.fintsupport x, ∃ j, t j = i) : _root_.stdSimplex ℝ (Fin (n + 1)) :=
  ⟨fun j => ρ (t j) x, fun j => ρ.nonneg _ _, by
    have h : ρ.finsupport x ⊆ Finset.univ.image t := fun i hi => by
      obtain ⟨j, hj⟩ := hx i (ρ.finsupport_subset_fintsupport x hi)
      exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩
    rw [← ρ.sum_finsupport' (Set.mem_univ x) h, Finset.sum_image fun a _ b _ e => ht e]⟩

include hρ in
/-- A simplex on indices whose supports contain a point of `A` lies in the part of `A`. -/
theorem tuple_mem_part {A : Set U} {x : U} (hA : x ∈ A) {n : ℕ} (t : Fin (n + 1) →o I)
    (h : ∀ j, t j ∈ ρ.fintsupport x) : tuple t ∈ (part O A).obj (op ⦋n⦌) :=
  ⟨x, hA, fun j => hρ _ ((ρ.mem_fintsupport_iff x _).1 (h j))⟩

/-- The point of a tuple in the realisation of a part. -/
def tuplePoint {A : Set U} {n : ℕ} (t : Fin (n + 1) →o I) (ht : Function.Injective t)
    (hmem : tuple t ∈ (part O A).obj (op ⦋n⦌)) (x : U)
    (hx : ∀ i ∈ ρ.fintsupport x, ∃ j, t j = i) : SSet.toTop.obj (part O A : SSet.{u}) :=
  SSet.simplexMap (X := (part O A : SSet.{u})) ⟨tuple t, hmem⟩ (weights ρ t ht x hx)

/-- The point of a tuple is that of every tuple that contains it. -/
theorem tuplePoint_eq_of_subset {A : Set U} {m n : ℕ} (t₀ : Fin (m + 1) →o I)
    (t : Fin (n + 1) →o I) (h₀ : Function.Injective t₀) (h : Function.Injective t)
    (hmem₀ : tuple t₀ ∈ (part O A).obj (op ⦋m⦌)) (hmem : tuple t ∈ (part O A).obj (op ⦋n⦌))
    (x : U) (hx₀ : ∀ i ∈ ρ.fintsupport x, ∃ j, t₀ j = i)
    (hx : ∀ i ∈ ρ.fintsupport x, ∃ j, t j = i) (hsub : ∀ j, ∃ k, t k = t₀ j) :
    tuplePoint O ρ t₀ h₀ hmem₀ x hx₀ = tuplePoint O ρ t h hmem x hx := by
  classical
  choose δ hδ using hsub
  have hδm : Monotone δ := fun a b hab => by
    by_contra hlt
    have h₁ : t₀ a ≤ t₀ b := t₀.monotone hab
    have h₂ : t (δ b) ≤ t (δ a) := t.monotone (le_of_not_ge hlt)
    rw [hδ, hδ] at h₂
    exact hlt ((h ((hδ a).trans ((le_antisymm h₁ h₂).trans (hδ b).symm))).le)
  let θ : ⦋m⦌ ⟶ ⦋n⦌ := SimplexCategory.Hom.mk ⟨δ, hδm⟩
  have e : (part O A : SSet.{u}).map θ.op ⟨tuple t, hmem⟩ = ⟨tuple t₀, hmem₀⟩ := by
    refine Subtype.ext ?_
    exact CategoryTheory.Functor.ext (fun j => hδ j) fun _ _ _ => Subsingleton.elim _ _
  rw [tuplePoint, tuplePoint, ← e]
  refine (SSet.simplexMap_map (X := (part O A : SSet.{u})) θ ⟨tuple t, hmem⟩ _).trans ?_
  refine congrArg _ (Subtype.ext (funext fun k => ?_))
  show FunOnFinite.linearMap ℝ ℝ δ (fun j => ρ (t₀ j) x) k = ρ (t k) x
  rw [FunOnFinite.linearMap_apply_apply]
  by_cases hk : ∃ j, δ j = k
  · obtain ⟨j, rfl⟩ := hk
    rw [Finset.sum_eq_single j, hδ]
    · intro b hb hbj
      exact absurd (h₀ ((hδ b).symm.trans ((congrArg t (Finset.mem_filter.1 hb).2).trans (hδ j))))
        hbj
    · intro hj
      exact absurd (by simp) hj
  · rw [Finset.sum_eq_zero fun b hb => absurd ⟨b, (Finset.mem_filter.1 hb).2⟩ hk]
    symm
    by_contra hne
    obtain ⟨j, hj⟩ := hx₀ (t k) (ρ.finsupport_subset_fintsupport x
      ((ρ.mem_finsupport x).2 (by simpa [Function.mem_support] using hne)))
    exact hk ⟨j, h ((hδ j).trans hj)⟩

/-- The indices whose supports contain a point, as a tuple. -/
theorem exists_supportTuple (x : U) :
    ∃ (n : ℕ) (t : Fin (n + 1) →o I), Function.Injective t ∧
      ∀ i, i ∈ ρ.fintsupport x ↔ ∃ j, t j = i :=
  exists_tuple _ (fintsupport_nonempty ρ x)

/-- The value of the map of a partition of unity at a point of `A`. -/
def partitionValue (A : Set U) (x : A) : SSet.toTop.obj (part O A : SSet.{u}) :=
  let h := (exists_supportTuple ρ x.1).choose_spec.choose_spec
  tuplePoint O ρ _ h.1 (tuple_mem_part O ρ hρ x.2 _ fun j => (h.2 _).2 ⟨j, rfl⟩) x.1
    fun i hi => (h.2 i).1 hi

/-- The value at a point is that of every tuple containing the indices whose supports contain
it. -/
theorem partitionValue_eq {A : Set U} (x : A) {n : ℕ} (t : Fin (n + 1) →o I)
    (ht : Function.Injective t) (hmem : tuple t ∈ (part O A).obj (op ⦋n⦌))
    (hx : ∀ i ∈ ρ.fintsupport x.1, ∃ j, t j = i) :
    partitionValue O ρ hρ A x = tuplePoint O ρ t ht hmem x.1 hx := by
  have h := (exists_supportTuple ρ x.1).choose_spec.choose_spec
  exact tuplePoint_eq_of_subset O ρ _ t _ ht _ hmem x.1 _ hx fun j =>
    hx _ ((h.2 _).2 ⟨j, rfl⟩)

/-- The map of a partition of unity on a subset. -/
def partitionMap (A : Set U) : C(A, SSet.toTop.obj (part O A : SSet.{u})) where
  toFun := partitionValue O ρ hρ A
  continuous_toFun := by
    refine continuous_iff_continuousAt.2 fun x₀ => ?_
    obtain ⟨n, t, ht, ht'⟩ := exists_supportTuple ρ x₀.1
    have hmem : tuple t ∈ (part O A).obj (op ⦋n⦌) :=
      tuple_mem_part O ρ hρ x₀.2 t fun j => (ht' _).2 ⟨j, rfl⟩
    let N : Set A := {x | ρ.fintsupport x.1 ⊆ ρ.fintsupport x₀.1}
    have hN : N ∈ 𝓝 x₀ :=
      (continuous_subtype_val.tendsto x₀).eventually (ρ.eventually_fintsupport_subset x₀.1)
    refine (ContinuousOn.continuousAt ?_ hN)
    rw [continuousOn_iff_continuous_domRestrict]
    have e : N.domRestrict (partitionValue O ρ hρ A) = fun x : N =>
        tuplePoint O ρ t ht hmem x.1.1 fun i hi => (ht' i).1 (x.2 hi) :=
      funext fun x => partitionValue_eq O ρ hρ x.1 t ht hmem _
    rw [e]
    exact (SSet.simplexMap _).continuous.comp (Continuous.subtype_mk (continuous_pi fun j =>
      (ρ (t j)).continuous.comp (continuous_subtype_val.comp continuous_subtype_val)) _)

/-- The maps of a partition of unity are natural in the subset. -/
theorem toTop_map_partitionMap {A B : Set U} (h : A ⊆ B) (x : A) :
    SSet.toTop.map (SSet.Subcomplex.homOfLE (part_mono O h)) (partitionMap O ρ hρ A x) =
      partitionMap O ρ hρ B ⟨x.1, h x.2⟩ := by
  obtain ⟨n, t, ht, ht'⟩ := exists_supportTuple ρ x.1
  have hA : tuple t ∈ (part O A).obj (op ⦋n⦌) :=
    tuple_mem_part O ρ hρ x.2 t fun j => (ht' _).2 ⟨j, rfl⟩
  show SSet.toTop.map _ (partitionValue O ρ hρ A x) = partitionValue O ρ hρ B ⟨x.1, h x.2⟩
  rw [partitionValue_eq O ρ hρ x t ht hA fun i hi => (ht' i).1 hi,
    partitionValue_eq O ρ hρ ⟨x.1, h x.2⟩ t ht (part_mono O h _ hA) fun i hi => (ht' i).1 hi]
  exact SSet.toTop_map_simplexMap _ _ _

end CoverNerve
