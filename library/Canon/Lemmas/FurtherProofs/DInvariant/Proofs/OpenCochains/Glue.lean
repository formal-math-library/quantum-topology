import Canon.Lemmas.OpenCochains.System

/-!
# Gluing classes fixed at points

Let the cochains of degree `k + 1` of a system have linear tests, each attached to a point of the
base, that kill the differentials and the cochains vanishing over a set around the point.  If,
over the open subsets of the members of a countable cover, the system is exact below degree
`k + 1`, a cocycle that passes every test with value zero is a differential, and a cocycle with
prescribed values exists, then the same holds over the whole base.

## Main definitions

* `FurtherProofs.DInvariant.OpenCochains.CochainSystem.PointTests`: the tests.
* `FurtherProofs.DInvariant.OpenCochains.CochainSystem.PointTests.Good`: the property that glues.

## Main results

* `FurtherProofs.DInvariant.OpenCochains.CochainSystem.PointTests.good_univ`.
-/

universe u v w t

namespace FurtherProofs.DInvariant.OpenCochains.CochainSystem

open _root_.OpenCochains _root_.OpenCochains.CochainSystem

open FurtherProofs.DInvariant

open Set

variable {R : Type w} [CommRing R] {B : Type u} [TopologicalSpace B]

/-- Tests attached to points on the cochains of degree `k + 1`. -/
structure PointTests (S : CochainSystem.{u, v} R B) (k : ℕ) where
  /-- The indices of the tests. -/
  Index : Type t
  /-- The point of a test. -/
  point : Index → B
  /-- The values of a test. -/
  Value : Type t
  [addCommGroup : AddCommGroup Value]
  [module : Module R Value]
  /-- The test. -/
  test : Index → S.M (k + 1) →ₗ[R] Value
  test_d : ∀ j y, test j (S.d k y) = 0
  test_vanish : ∀ j (U : Set B), point j ∈ U → ∀ x ∈ S.vanish U (k + 1), test j x = 0

namespace PointTests

variable {S : CochainSystem.{u, v} R B} {k : ℕ} (T : PointTests.{u, v, w, t} S k)

/-- The values form an abelian group. -/
instance : AddCommGroup T.Value := T.addCommGroup

/-- The property over a subset that glues: exactness below degree `k + 1`, uniqueness and
existence of a cocycle with value `v` at every point. -/
def Good (v : T.Value) (V : Set B) : Prop :=
  (∀ m ≤ k, S.IsExactAt V m) ∧
    (∀ x, S.d (k + 1) x ∈ S.vanish V (k + 2) → (∀ j, T.point j ∈ V → T.test j x = 0) →
      ∃ y, x - S.d k y ∈ S.vanish V (k + 1)) ∧
    ∃ a, S.d (k + 1) a ∈ S.vanish V (k + 2) ∧ ∀ j, T.point j ∈ V → T.test j a = v

variable {T}

/-- A test does not see a differential and a cochain vanishing around its point. -/
theorem test_eq_of_sub_mem {V : Set B} {a b : S.M (k + 1)} {y : S.M k}
    (h : b - (a + S.d k y) ∈ S.vanish V (k + 1)) {j : T.Index} (hj : T.point j ∈ V) :
    T.test j b = T.test j a := by
  have e := T.test_vanish j V hj _ h
  rwa [map_sub, map_add, T.test_d, add_zero, sub_eq_zero] at e

variable {v : T.Value}

/-- The property glues on a union. -/
theorem good_union {U V : Set B} (hU : IsOpen U) (hV : IsOpen V) (h₁ : T.Good v U)
    (h₂ : T.Good v V) (h₃ : T.Good v (U ∩ V)) : T.Good v (U ∪ V) := by
  obtain ⟨ue, uq, a, ha, hav⟩ := h₁
  obtain ⟨ve, vq, b, hb, hbv⟩ := h₂
  obtain ⟨ie, iq, -⟩ := h₃
  refine ⟨fun m hm => isExactAt_union hU hV m (ue m hm) (ve m hm) fun l hl => ie l (by omega),
    fun x hx hx0 => ?_, ?_⟩
  · obtain ⟨y₁, hy₁⟩ := uq x (S.mono subset_union_left _ hx) fun j hj => hx0 j (Or.inl hj)
    obtain ⟨y₂, hy₂⟩ := vq x (S.mono subset_union_right _ hx) fun j hj => hx0 j (Or.inr hj)
    exact exists_primitive_union hU hV (ie k le_rfl) hx hy₁ hy₂
  · obtain ⟨z, hz⟩ := iq (a - b) (by
        rw [map_sub]
        exact sub_mem (S.mono inter_subset_left _ ha) (S.mono inter_subset_right _ hb))
      fun j hj => by rw [map_sub, hav j hj.1, hbv j hj.2, sub_self]
    obtain ⟨x, hx, hxa, hxb⟩ := exists_cocycle_union hU hV ha hb hz
    refine ⟨x, hx, fun j hj => hj.elim (fun hj => ?_) fun hj => ?_⟩
    · exact (test_eq_of_sub_mem (y := 0) (by rwa [map_zero, add_zero]) hj).trans (hav j hj)
    · exact (test_eq_of_sub_mem hxb hj).trans (hbv j hj)

/-- The property glues on an increasing union. -/
theorem good_iUnion {V : ℕ → Set B} (hm : Monotone V) (hV : ∀ k, IsOpen (V k))
    (h : ∀ i, T.Good v (V i)) : T.Good v (⋃ i, V i) := by
  refine ⟨fun m hle => isExactAt_iUnion hm hV m (fun i => (h i).1 m hle)
    fun l hl i => (h i).1 l (by omega), fun x hx hx0 => ?_, ?_⟩
  · choose y hy using fun i => (h i).2.1 x (S.mono (subset_iUnion V i) _ hx)
      fun j hj => hx0 j (Set.mem_iUnion.2 ⟨i, hj⟩)
    exact exists_primitive_iUnion hm hV (fun i => (h i).1 k le_rfl) y hy
  · choose a ha hav using fun i => (h i).2.2
    obtain ⟨x, hx, hxa⟩ := exists_cocycle_iUnion hm hV a ha
      fun i => (h i).2.1 (a (i + 1) - a i) (by
          rw [map_sub]
          exact sub_mem (S.mono (hm i.le_succ) _ (ha (i + 1))) (ha i))
        fun j hj => by rw [map_sub, hav i j hj, hav (i + 1) j (hm i.le_succ hj), sub_self]
    refine ⟨x, hx, fun j hj => ?_⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hj
    obtain ⟨z, hz⟩ := hxa i
    exact (test_eq_of_sub_mem (y := z) (by rwa [← sub_sub]) hi).trans (hav i j hi)

variable (T) in
/-- The property holds over the whole base. -/
theorem good_univ {U : ℕ → Set B} (hU : ∀ i, IsOpen (U i)) (hcover : ⋃ i, U i = univ)
    (hloc : ∀ i (W : Set B), IsOpen W → W ⊆ U i → T.Good v W) : T.Good v univ :=
  property_univ (P := fun V => T.Good v V)
    (fun _ _ hU hV h₁ h₂ h₃ => good_union hU hV h₁ h₂ h₃)
    (fun _ hm hV h => good_iUnion hm hV h) hU hcover hloc

end PointTests

end FurtherProofs.DInvariant.OpenCochains.CochainSystem
