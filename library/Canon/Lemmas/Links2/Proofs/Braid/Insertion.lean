import Canon.Lemmas.Braid.StrandTraversal
import Canon.Lemmas.Links2.Proofs.GoussarovMove.BrunnianMove
import Canon.Published2.Braid.Insertion
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# The insertion of a braid into a knot

The proofs replace the braid of a word by straight strands in a wide box, and compare knot types.
Officially a braid is inserted into a knot, which is possible for pure braids only.  For pure braids
the two are the same.

## Main results

* `Published2.Links.Braid.strandPerm_eq_one`: only pure braids can be inserted.
* `Published2.Links.Braid.isInsertion_iff`: the two notions agree for pure braids.
-/

open scoped Manifold
open Knot (Link)
open Set

namespace Published2.Links.Braid
open _root_.Braid (strandPerm braidBox geometricBraid)
open _root_.Braid.Traversal

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}
  {k k' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}

/-- A connected part of a geometric braid lies on one strand. -/
theorem exists_strand {s : Set (EuclideanSpace ℝ (Fin 3))} (hs : IsPreconnected s)
    (hw : s ⊆ geometricBraid w) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ s) :
    ∃ j, ∀ q ∈ s, q = point w j (1 - q 2) := by
  let F (i : Fin n) : Set (EuclideanSpace ℝ (Fin 3)) := {q | q = point w i (1 - q 2)}
  have hF (i : Fin n) : IsClosed (F i) := isClosed_eq continuous_id
    ((continuous_point w i).comp (continuous_const.sub (continuous_coord 2)))
  obtain ⟨j, hj, -⟩ := eq_point_of_mem_geometricBraid (hw hp)
  have h := isPreconnected_iff_subset_of_disjoint_closed.1 hs (F j) (⋃ i ∈ {i | i ≠ j}, F i) (hF j)
    (Set.Finite.isClosed_biUnion (Set.toFinite _) fun i _ => hF i) (fun q hq => ?_) ?_
  · refine ⟨j, h.resolve_right fun h' => ?_⟩
    obtain ⟨i, hi, hi'⟩ := mem_iUnion₂.1 (h' hp)
    exact hi (point_injective w ((show p = _ from hi').symm.trans hj))
  · obtain ⟨i, hi, -⟩ := eq_point_of_mem_geometricBraid (hw hq)
    by_cases h : i = j
    · exact Or.inl (h ▸ hi)
    · exact Or.inr (mem_iUnion₂.2 ⟨i, h, hi⟩)
  · refine eq_empty_of_forall_notMem fun q ⟨_, h1, h2⟩ => ?_
    obtain ⟨i, hi, hi'⟩ := mem_iUnion₂.1 h2
    exact hi (point_injective w ((show q = _ from hi').symm.trans h1))

/-- A knot that meets the box in a geometric braid leaves the box at the ends of the strands. -/
theorem exists_notMem_braidBox (hk : k.carrier ∩ braidBox n = geometricBraid w) {j : Fin n}
    {e a : ℝ} (he : e = 0 ∨ e = 1) (ha : k 0 a = point w j e) {ε : ℝ} (hε : 0 < ε) :
    ∃ u, |u - a| < ε ∧ k 0 u ∉ braidBox n := by
  by_contra! H
  obtain ⟨δ, hδ, hδε, hδπ⟩ : ∃ δ, 0 < δ ∧ δ < ε ∧ δ < Real.pi :=
    ⟨min ε Real.pi / 2, by positivity, by linarith [min_le_left ε Real.pi],
      by linarith [min_le_right ε Real.pi, Real.pi_pos]⟩
  have hmem {u : ℝ} (hu : u ∈ Icc (a - δ) (a + δ)) : k 0 u ∈ geometricBraid w :=
    hk ▸ ⟨mem_iUnion.2 ⟨0, u, rfl⟩, H u (abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)⟩
  obtain ⟨i, hi⟩ := exists_strand (w := w) (isPreconnected_Icc.image _
    (continuous_knot k).continuousOn) (image_subset_iff.2 fun u hu => hmem hu)
    (mem_image_of_mem (k 0) (x := a) ⟨by linarith, by linarith⟩)
  have hinj : InjOn (fun u => k 0 u 2) (Icc (a - δ) (a + δ)) := fun u hu v hv h => by
    refine eq_of_apply_eq (K := k) ?_ (abs_lt.2
      ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩)
    rw [hi _ (mem_image_of_mem _ hu), hi _ (mem_image_of_mem _ hv)]
    exact congrArg (fun z => point w i (1 - z)) h
  have hh {u : ℝ} (hu : u ∈ Icc (a - δ) (a + δ)) : 0 ≤ k 0 u 2 ∧ k 0 u 2 ≤ 1 := by
    obtain ⟨_, -, h0, h1⟩ := eq_point_of_mem_geometricBraid (hmem hu)
    exact ⟨by linarith, by linarith⟩
  have hae : k 0 a 2 = 1 - e := by rw [ha, point_apply_two]
  have hl := hh (u := a - δ) ⟨le_rfl, by linarith⟩
  have hr := hh (u := a + δ) ⟨by linarith, le_rfl⟩
  have h1 : a - δ ∈ Icc (a - δ) (a + δ) := ⟨le_rfl, by linarith⟩
  have h2 : a + δ ∈ Icc (a - δ) (a + δ) := ⟨by linarith, le_rfl⟩
  have h3 : a ∈ Icc (a - δ) (a + δ) := ⟨by linarith, by linarith⟩
  rcases ContinuousOn.strictMonoOn_of_injOn_Icc' (by linarith)
    ((continuous_coord 2).comp (continuous_knot k)).continuousOn hinj with hm | hm
  · have e1 : k 0 (a - δ) 2 < k 0 a 2 := hm h1 h3 (by linarith)
    have e2 : k 0 a 2 < k 0 (a + δ) 2 := hm h3 h2 (by linarith)
    rcases he with rfl | rfl <;> linarith
  · have e1 : k 0 a 2 < k 0 (a - δ) 2 := hm h1 h3 (by linarith)
    have e2 : k 0 (a + δ) 2 < k 0 a 2 := hm h3 h2 (by linarith)
    rcases he with rfl | rfl <;> linarith

/-- Only a pure braid can be inserted into a knot. -/
theorem strandPerm_eq_one (h : Knot.IsGoussarovMove.IsReplacement (braidBox n) (geometricBraid w)
    (geometricBraid ([] : List (Fin (n - 1) × Bool))) k k') : strandPerm w = 1 := by
  obtain ⟨hk, hk', hout⟩ := h
  have hmem (t : ℝ) (ht : k 0 t ∈ braidBox n) : k' 0 t ∈ braidBox n := by
    by_contra h'
    exact h' (hout t (Or.inr h') ▸ ht)
  have hend {j : Fin n} {e a : ℝ} (he : e = 0 ∨ e = 1) (ha : k 0 a = point w j e) :
      k' 0 a = point w j e := by
    rw [← ha, eq_comm]
    have hc : IsClosed {u | k 0 u = k' 0 u} := isClosed_eq (continuous_knot k) (continuous_knot k')
    refine hc.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
    obtain ⟨u, hu, hu'⟩ := exists_notMem_braidBox hk he ha hε
    exact ⟨u, hout u (Or.inl hu'), by rwa [dist_comm]⟩
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let κ : AddCircle (2 * Real.pi) → EuclideanSpace ℝ (Fin 3) := (k.periodic 0).lift
  let κ' : AddCircle (2 * Real.pi) → EuclideanSpace ℝ (Fin 3) := (k'.periodic 0).lift
  have hκ : Continuous κ := (continuous_knot k).quotient_lift _
  have hκ' : Continuous κ' := (continuous_knot k').quotient_lift _
  have hi : Function.Injective κ := by
    intro x y hxy
    induction x using QuotientAddGroup.induction_on with | H s => ?_
    induction y using QuotientAddGroup.induction_on with | H t => ?_
    obtain ⟨-, m, hm⟩ := k.injective (show k 0 s = k 0 t from hxy)
    refine (QuotientAddGroup.eq_iff_sub_mem.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨m, ?_⟩))
    rw [hm, zsmul_eq_mul]
  refine Equiv.ext fun j => ?_
  have hs {e : ℝ} (he : e ∈ Icc (0 : ℝ) 1) : ∃ a, k 0 a = point w j e := by
    have h1 : point w j e ∈ k.carrier :=
      (hk.symm.subset (point_mem_geometricBraid w j he.1 he.2)).1
    obtain ⟨i, a, ha⟩ := mem_iUnion.1 h1
    obtain rfl := Subsingleton.elim i 0
    exact ⟨a, ha⟩
  have hA : IsPreconnected (κ ⁻¹' (point w j '' Icc 0 1)) := by
    refine (isPreconnected_Icc.image _ (continuous_point w j).continuousOn).preimage_of_isClosedMap
      hi hκ.isClosedMap ?_
    rintro _ ⟨e, he, rfl⟩
    obtain ⟨a, ha⟩ := hs he
    exact ⟨a, ha⟩
  obtain ⟨a, ha⟩ := hs (e := 0) ⟨le_rfl, zero_le_one⟩
  obtain ⟨b, hb⟩ := hs (e := 1) ⟨zero_le_one, le_rfl⟩
  have ha' : k' 0 a ∈ κ' '' (κ ⁻¹' (point w j '' Icc 0 1)) :=
    ⟨a, ⟨0, ⟨le_rfl, zero_le_one⟩, ha.symm⟩, rfl⟩
  have hb' : k' 0 b ∈ κ' '' (κ ⁻¹' (point w j '' Icc 0 1)) :=
    ⟨b, ⟨1, ⟨zero_le_one, le_rfl⟩, hb.symm⟩, rfl⟩
  obtain ⟨i, hi'⟩ := exists_strand (w := ([] : List (Fin (n - 1) × Bool)))
    (hA.image κ' hκ'.continuousOn) (by
      rintro _ ⟨x, ⟨e, he, hx⟩, rfl⟩
      induction x using QuotientAddGroup.induction_on with | H t => ?_
      have ht : k 0 t ∈ braidBox n :=
        (hk.symm.subset ((show point w j e = k 0 t from hx) ▸
          point_mem_geometricBraid w j he.1 he.2)).2
      exact hk'.subset ⟨mem_iUnion.2 ⟨0, t, rfl⟩, hmem t ht⟩) ha'
  have e1 := hi' _ ha'
  have e2 := hi' _ hb'
  rw [hend (Or.inl rfl) ha, point_apply_two, sub_sub_cancel, point_zero, point_zero] at e1
  rw [hend (Or.inr rfl) hb, point_apply_two, sub_sub_cancel, point_one, point_one] at e2
  have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) e1
  have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) e2
  simp at h1 h2
  exact Fin.ext (h2.trans h1.symm)

/-- Every knot type is related to itself by the replacement of the braid without strands. -/
theorem replacement_zero (w : List (Fin (0 - 1) × Bool))
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    Canon.BraidWord.Replacement w K.toPeriodOneKnot.type K.toPeriodOneKnot.type := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall 0).1
    (isCompact_Icc.image (continuous_knot K) (s := Icc 0 (2 * Real.pi))).isBounded
  have hr' (t : ℝ) : ‖K 0 t‖ ≤ r := by
    obtain ⟨s, hs, hst⟩ := (K.periodic 0).exists_mem_Ico₀ Real.two_pi_pos t
    rw [hst]
    exact mem_closedBall_zero_iff.1 (hr ⟨s, Ico_subset_Icc_self hs, rfl⟩)
  let L := K.translateBy (EuclideanSpace.single 0 (r + 2)) 1
  have hL : L.toPeriodOneKnot.type = K.toPeriodOneKnot.type :=
    (Link.type_toPeriodOneKnot_eq_iff.2 (K.isotopicB_translateBy _)).symm
  have hout : range L.toPeriodOneKnot.curve ∩ Canon.BraidWord.box 0 = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro _ ⟨⟨t, rfl⟩, ⟨-, h⟩, -⟩
    have h1 : K 0 (2 * Real.pi * t) 0 + (1 : ℝ) * (r + 2) ≤ ((0 : ℕ) : ℝ) + 1 := by
      simpa [L, Link.translateBy] using h
    have h2 := (abs_le.1 ((PiLp.norm_apply_le _ 0).trans (hr' (2 * Real.pi * t)))).1
    push_cast at h1
    linarith
  have hg (v : List (Fin (0 - 1) × Bool)) : Canon.BraidWord.geometricBraid v = ∅ :=
    iUnion_of_empty _
  refine ⟨L.toPeriodOneKnot, L.toPeriodOneKnot, hL, hL, by rw [hout, hg], by rw [hout, hg], rfl,
    fun s t h _ => ?_⟩
  obtain ⟨-, m, hm⟩ := L.toPeriodOneKnot.1.eq_imp _ _ _ _ h
  have hd : deriv L.toPeriodOneKnot.curve s = deriv L.toPeriodOneKnot.curve t := by
    rw [hm, ← deriv_comp_add_const]
    exact congrArg (deriv · s)
      (funext fun x => by simpa using (L.toPeriodOneKnot.periodic_curve.int_mul m x).symm)
  rw [hd]

/-- **The insertions of a braid into a knot agree.** For every word `w` and all knots `K` and `K'`,
the knot `K` is `K'` with the braid of `w` inserted, in the sense of `Published2.Braid.IsInsertion`,
exactly when the braid is pure and the types of the two knots are related by
`Canon.BraidWord.Replacement w`. -/
theorem isInsertion_iff
    {K K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} :
    Published2.Braid.IsInsertion w K K' ↔ strandPerm w = 1 ∧
      Canon.BraidWord.Replacement w K.toPeriodOneKnot.type K'.toPeriodOneKnot.type := by
  constructor
  · rintro ⟨k, k', e, e', h⟩
    have hw := strandPerm_eq_one h
    refine ⟨hw, ?_⟩
    rw [← Link.type_toPeriodOneKnot_eq_iff.2 e, ← Link.type_toPeriodOneKnot_eq_iff.2 e']
    rcases n.eq_zero_or_pos with rfl | hn
    · have hkk : k = k' := Link.ext fun i t => by
        obtain rfl := Subsingleton.elim i 0
        refine h.2.2 t (Or.inl fun ht => ?_)
        obtain ⟨j, -⟩ := h.1.subset ⟨mem_iUnion.2 ⟨0, t, rfl⟩, ht⟩
        exact j.elim0
      exact hkk ▸ replacement_zero w k
    · exact GoussarovMove.replacement_of_isReplacement hn hw h
  · rintro ⟨hw, h⟩
    obtain ⟨k, k', e, e', h⟩ := Knot.IsGoussarovMove.exists_inPosition_of_replacement hw h
    exact ⟨k, k', Link.type_toPeriodOneKnot_eq_iff.1 e, Link.type_toPeriodOneKnot_eq_iff.1 e', h⟩

end Published2.Links.Braid
