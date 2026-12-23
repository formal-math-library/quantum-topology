/-
Closed sets in convex sets that do not separate two points.
-/
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.UrysohnsLemma

/-!
# Unicoherence of convex sets

Two points of a contractible space that are separated by neither of two disjoint closed sets are not
separated by their union.  Otherwise a function that rises from the one set to the other would give
a map to the circle, constant outside the piece of the first point, and a real logarithm of this
map would have two different values at the second point.

## Main results

* `FurtherNotions.mem_connectedComponentIn_compl_union`: two disjoint closed sets in a contractible
  space.
* `FurtherNotions.mem_connectedComponentIn_diff_biUnion`: finitely many disjoint closed sets in a convex
  set.
-/

open Real Set Topology

namespace FurtherNotions

variable {Y : Type*} [TopologicalSpace Y] [ContractibleSpace Y]

/-- A map from a contractible space to the circle has a real logarithm. -/
theorem exists_exp_eq (f : C(Y, Circle)) : ∃ g : C(Y, ℝ), ∀ y, Circle.exp (g y) = f y := by
  obtain ⟨c, ⟨H⟩⟩ := id_nullhomotopic Y
  obtain ⟨r, hr⟩ := Circle.exp_surjective (f c)
  have h0 (y : Y) :
      (f.comp H.symm.toContinuousMap) (0, y) = Circle.exp (ContinuousMap.const Y r y) := by
    simp [hr]
  refine ⟨(Circle.isCoveringMap_exp.liftHomotopy _ _ h0).comp
    ((ContinuousMap.const Y 1).prodMk (ContinuousMap.id Y)), fun y => ?_⟩
  exact (congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts _ _ h0) (1, y)).trans (by simp)

/-- **Two disjoint closed sets** in a contractible space do not separate two points together when
neither of them does. -/
theorem mem_connectedComponentIn_compl_union [NormalSpace Y] [LocallyConnectedSpace Y]
    {A B : Set Y} (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) {p q : Y}
    (h : q ∈ connectedComponentIn Aᶜ p) (h' : q ∈ connectedComponentIn Bᶜ p) :
    q ∈ connectedComponentIn (A ∪ B)ᶜ p := by
  classical
  by_contra hq
  have hpA : p ∈ Aᶜ := connectedComponentIn_nonempty_iff.1 ⟨q, h⟩
  have hpB : p ∈ Bᶜ := connectedComponentIn_nonempty_iff.1 ⟨q, h'⟩
  have ho : IsOpen (A ∪ B)ᶜ := (hA.union hB).isOpen_compl
  set W := connectedComponentIn (A ∪ B)ᶜ p
  have hpW : p ∈ W := mem_connectedComponentIn fun h => h.elim hpA hpB
  have hfr : frontier W ⊆ A ∪ B := by
    rw [ho.connectedComponentIn.frontier_eq]
    rintro y ⟨hy, hyW⟩
    by_contra hyn
    obtain ⟨z, hz, hzW⟩ := mem_closure_iff.1 hy _ ho.connectedComponentIn
      (mem_connectedComponentIn hyn)
    rw [connectedComponentIn_eq hzW, ← connectedComponentIn_eq hz] at hyW
    exact hyW (mem_connectedComponentIn hyn)
  -- a map to the circle that is constant outside the piece of `p`
  obtain ⟨φ, hφA, hφB, -⟩ := exists_continuous_zero_one_of_isClosed hA hB hAB
  have h01 : Circle.exp (2 * π * 0) = 1 ∧ Circle.exp (2 * π * 1) = 1 := by simp
  have hf : Continuous (W.piecewise (fun y => Circle.exp (2 * π * φ y)) 1) := by
    refine Continuous.piecewise (fun y hy => ?_) (by fun_prop) continuous_one
    rcases hfr hy with hy | hy
    · rw [hφA hy]
      exact h01.1
    · rw [hφB hy]
      exact h01.2
  obtain ⟨g, hg⟩ := exists_exp_eq ⟨_, hf⟩
  -- the value of its logarithm at `q`, from a connected set through `p` and `q`
  have key {n : ℝ} (hn : Circle.exp (2 * π * n) = 1) {S : Set Y} (hS : IsPreconnected S)
      (hpS : p ∈ S) (hqS : q ∈ S) (hSn : ∀ y ∈ S ∩ frontier W, φ y = n) :
      g p - 2 * π * φ p = g q - 2 * π * n := by
    have hc : ContinuousOn (fun y => g y - 2 * π * W.piecewise φ (fun _ => n) y) S :=
      g.continuous.continuousOn.sub (continuousOn_const.mul
        (ContinuousOn.piecewise hSn φ.continuous.continuousOn continuousOn_const))
    have he (y : Y) : Circle.exp (g y - 2 * π * W.piecewise φ (fun _ => n) y) = 1 := by
      rw [Circle.exp_sub, hg, div_eq_one, ContinuousMap.coe_mk]
      by_cases hy : y ∈ W
      · simp only [piecewise_eq_of_mem _ _ _ hy]
      · simp only [piecewise_eq_of_notMem _ _ _ hy, hn, Pi.one_apply]
    have := Circle.isCoveringMap_exp.constOn_of_comp hS hc
      (fun y _ z _ => (he y).trans (he z).symm) hpS hqS
    simpa only [piecewise_eq_of_mem _ _ _ hpW, piecewise_eq_of_notMem _ _ _ hq] using this
  have h0 := key h01.1 isPreconnected_connectedComponentIn (mem_connectedComponentIn hpB) h'
    fun y hy => hφA ((hfr hy.2).resolve_right (connectedComponentIn_subset _ _ hy.1))
  have h1 := key h01.2 isPreconnected_connectedComponentIn (mem_connectedComponentIn hpA) h
    fun y hy => hφB ((hfr hy.2).resolve_left (connectedComponentIn_subset _ _ hy.1))
  linarith [pi_pos]

/-- Finitely many disjoint closed sets in a contractible space do not separate two points together
when none of them does. -/
theorem mem_connectedComponentIn_compl_biUnion [NormalSpace Y] [LocallyConnectedSpace Y]
    {ι : Type*} {s : Set ι} (hs : s.Finite) {A : ι → Set Y} (hA : ∀ i ∈ s, IsClosed (A i))
    (hd : s.PairwiseDisjoint A) {p q : Y} (h : ∀ i ∈ s, q ∈ connectedComponentIn (A i)ᶜ p) :
    q ∈ connectedComponentIn (⋃ i ∈ s, A i)ᶜ p := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simp [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
  | @insert i s hi hs ih =>
    rw [biUnion_insert]
    refine mem_connectedComponentIn_compl_union (hA i (mem_insert i s))
      (hs.isClosed_biUnion fun j hj => hA j (mem_insert_of_mem i hj))
      (disjoint_iUnion₂_right.2 fun j hj => hd (mem_insert i s) (mem_insert_of_mem i hj)
        fun hij => hi (hij ▸ hj)) (h i (mem_insert i s)) ?_
    exact ih (fun j hj => hA j (mem_insert_of_mem i hj)) (hd.subset (subset_insert i s))
      fun j hj => h j (mem_insert_of_mem i hj)

omit [ContractibleSpace Y] in
/-- The pieces of a subspace without a set. -/
theorem mem_connectedComponentIn_preimage_iff {X A : Set Y} {p q : X} :
    q ∈ connectedComponentIn (Subtype.val ⁻¹' A)ᶜ p ↔ q.1 ∈ connectedComponentIn (X \ A) p.1 := by
  constructor
  · intro h
    refine (isPreconnected_connectedComponentIn.image Subtype.val
      continuous_subtype_val.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem _ (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨q, h⟩)))
        ?_ (mem_image_of_mem _ h)
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x.2, connectedComponentIn_subset _ _ hx⟩
  · intro h
    have hsub := connectedComponentIn_subset (X \ A) p.1
    have hS : IsPreconnected (Subtype.val ⁻¹' connectedComponentIn (X \ A) p.1 : Set X) := by
      rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
        inter_eq_right.2 (hsub.trans sdiff_subset)]
      exact isPreconnected_connectedComponentIn
    exact hS.subset_connectedComponentIn
      (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, h⟩))
      (fun x hx => (hsub hx).2) h

/-- **Finitely many disjoint closed sets** in a convex set do not separate two points together when
none of them does. -/
theorem mem_connectedComponentIn_diff_biUnion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} (hX : Convex ℝ X) {ι : Type*} {s : Set ι} (hs : s.Finite) {A : ι → Set E}
    (hA : ∀ i ∈ s, IsClosed (Subtype.val ⁻¹' A i : Set X))
    (hd : s.Pairwise fun i j => Disjoint (X ∩ A i) (A j)) {p q : E} (hp : p ∈ X) (hq : q ∈ X)
    (h : ∀ i ∈ s, q ∈ connectedComponentIn (X \ A i) p) :
    q ∈ connectedComponentIn (X \ ⋃ i ∈ s, A i) p := by
  have := hX.contractibleSpace ⟨p, hp⟩
  have := Convex.locallyPathConnectedSpace E hX
  rw [← mem_connectedComponentIn_preimage_iff (p := ⟨p, hp⟩) (q := ⟨q, hq⟩), preimage_iUnion₂]
  exact mem_connectedComponentIn_compl_biUnion hs hA (fun i hi j hj hij => disjoint_left.2
    fun x hx hx' => disjoint_left.1 (hd hi hj hij) ⟨x.2, hx⟩ hx')
    fun i hi => mem_connectedComponentIn_preimage_iff.2 (h i hi)

end FurtherNotions
