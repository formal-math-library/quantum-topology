/-
The relation of a positive curl and Khovanov's chain map of the first move.
-/
import Canon.Lemmas.Checks.Transverse.CurlFormula
import Canon.Lemmas.Links3.Khovanov.CurlHomology

/-!
# The chain map of a positive curl

The isomorphism of a transverse first move is given by a relation between cycles, in which the curl
is at the last crossing and its loop is a circle that the smoothed diagram has more.  Khovanov's
chain map `ρ₁` names the curl by the dart at which its loop leaves the crossing.  On cycles the
two agree.

## Main results

* `KhovanovB.exists_dart_of_curl`: the dart of the curl.
* `KhovanovB.exists_curlRelation_iff`: the relation of a positive curl is `ρ₁`, on cycles.
-/

namespace KhovanovB

open Diagram TensorProduct Checks.CurlFormula

variable {D' : PD} {a : D'.Crossing} (h : D'.resolve a false = (D'.resolve a true).addLoop)

include h

/-- The arc that is the loop of a curl. -/
theorem exists_dart_of_curl : ∃ i : ZMod 4, D'.edge (a, i) = D'.rot (a, i) ∧
    D'.isOver (a, i) = false ∧ ∃ l : Fin (D'.resolve a false).loops,
      l.1 = (D'.resolve a true).loops ∧ D'.LiesOn a false (D'.edgeOf (a, i)) (Sum.inr l) := by
  have hl : (D'.resolve a true).loops < (D'.resolve a false).loops := by
    rw [loops_resolve_of_kink h]
    exact Nat.lt_succ_self _
  obtain ⟨j, hj, hwl⟩ : ∃ j : ZMod 4, (j = 0 ∨ j = 2) ∧
      D'.LiesOn a false (D'.edgeOf (a, j)) (Sum.inr ⟨(D'.resolve a true).loops, hl⟩) := by
    rcases PD.MeetsSmoothing.liesOn (D := D') (c := a) (e := false)
      (Or.inr ⟨⟨(D'.resolve a true).loops, hl⟩, Nat.le_add_right _ _, rfl⟩) with hw | hw
    · exact ⟨0, Or.inl rfl, hw⟩
    · exact ⟨2, Or.inr rfl, hw⟩
  let s : D'.State := fun _ => false
  have hs : s a = false := rfl
  have hc : D'.dartCircle s (D'.edge (a, j)) = D'.dartCircle s (a, j) := D'.dartCircle_edge s _
  -- the loop does not leave the crossing
  have hv : (D'.edge (a, j)).1 = a := by
    by_contra hne
    obtain ⟨u, hu⟩ := D'.exists_resolveDart_eq a false hne
    have h1 := D'.liesOn_edgeOf_resolveDart a false u s hs
    have h2 := hwl s hs
    rw [hu, D'.circleOf_edgeOf, hc] at h1
    rw [D'.circleOf_edgeOf, h1] at h2
    exact (D'.resolve a false).dartCircle_ne_loopCircle _ _ _ (resolveCircle_injective hs
      ((resolveCircle_circleOf hs _).trans (h2.trans (resolveCircle_circleOf hs _).symm)))
  -- so it returns along the smoothing
  have hw : D'.edge (a, j) = D'.smooth s (a, j) := by
    have hne := (kink_merge h D'.isPlanar hs rfl).1
    rcases D'.eq_of_fst_eq a s hv with e | e | e | e <;> rcases hj with rfl | rfl
    · exact absurd e (D'.edge_ne _)
    · rw [e] at hc
      exact absurd hc hne
    · exact e
    · rw [e, D'.dartCircle_smooth] at hc
      exact absurd hc hne
    · rw [e] at hc
      exact absurd hc.symm hne
    · exact absurd e (D'.edge_ne _)
    · rw [e, D'.dartCircle_smooth] at hc
      exact absurd hc.symm hne
    · exact e
  by_cases ho : D'.isOver (a, j) = false
  · exact ⟨j, hw.trans (if_pos ho), ho, _, rfl, hwl⟩
  · have hw' : D'.edge (a, j) = (a, j - 1) := hw.trans (if_neg ho)
    have hr : D'.rot (a, j - 1) = (a, j) := Prod.ext rfl (sub_add_cancel j 1)
    refine ⟨j - 1, ?_, ?_, ⟨_, hl⟩, rfl, ?_⟩
    · rw [hr, ← hw', D'.edge_edge]
    · have := D'.isOver_rot a (j - 1)
      rw [sub_add_cancel] at this
      cases hb : D'.isOver (a, j - 1)
      · rfl
      · rw [hb] at this
        exact absurd this ho
    · intro t ht
      rw [← hw', D'.circleOf_edgeOf, D'.dartCircle_edge]
      exact hwl t ht

variable (R : Type*) [CommRing R]

/-- Multiplication by `x` at the loop of a curl carries `y ⊗ 1` to `y ⊗ x`. -/
theorem basepointMap_kinkIncl {w : D'.Edge} {l : Fin (D'.resolve a false).loops}
    (hl : l.1 = (D'.resolve a true).loops) (hw : D'.LiesOn a false w (Sum.inr l))
    (y : EnhancedState (D'.resolve a true) → R) :
    basepointMap R D' w (kinkIncl R h 1 y) = kinkIncl R h DualNumber.eps y := by
  show basepointMap R D' w (kinkChain R h (y ⊗ₜ[R] 1)) = kinkChain R h (y ⊗ₜ[R] DualNumber.eps)
  rw [← resolveIncl_eqRec_circleTensor, ← resolveIncl_eqRec_circleTensor,
    basepointMap_resolveIncl R hw, basepointMap_eqRec R h _ l (Fin.last _) hl,
    basepointMap_circleTensor]

/-- Splitting off the loop of a curl with the label `1` is the tensor product with `1`. -/
theorem splitOff_resolveIncl_of_curl (ha : ∀ c, c ≤ a) {i : ZMod 4}
    (hd : D'.edge (a, i) = D'.rot (a, i)) (hu : D'.isOver (a, i) = false)
    {l : Fin (D'.resolve a false).loops} (hl : l.1 = (D'.resolve a true).loops)
    (hw : D'.LiesOn a false (D'.edgeOf (a, i)) (Sum.inr l))
    (y : EnhancedState (D'.resolve a true) → R) :
    splitOff R D' a (a, i) false (resolveIncl R D' a true y) = kinkIncl R h 1 y := by
  refine Published3.Khovanov.apply_eq_of_forall_single
    (f := splitOff R D' a (a, i) false ∘ₗ resolveIncl R D' a true) (g := kinkIncl R h 1)
    fun x _ => ?_
  rw [LinearMap.comp_apply, resolveIncl_single]
  have hx : kinkIncl R h 1 (Pi.single x 1) = Pi.single (kinkLift h x false) 1 :=
    kinkIncl_single R h x false
  rw [hx]
  refine Published3.Khovanov.splitOff_single_curl (d := (a, i)) R hd hu ?_
  -- the label of the loop
  have hlab : (kinkLift h x false).label
      (D'.dartCircle (kinkLift h x false).state (a, i)) = false := by
    by_contra hne
    have h1 := basepointMap_kinkIncl h ℤ hl hw (Pi.single x 1)
    have hx1 : kinkIncl ℤ h 1 (Pi.single x 1) = Pi.single (kinkLift h x false) 1 :=
      kinkIncl_single ℤ h x false
    have hx2 : kinkIncl ℤ h DualNumber.eps (Pi.single x 1) = Pi.single (kinkLift h x true) 1 :=
      kinkIncl_single ℤ h x true
    rw [hx1, hx2, Checks.MarkedPoint.basepointMap_single, if_pos] at h1
    · have := congrFun h1 (kinkLift h x true)
      simp at this
    · exact Bool.not_eq_false _ ▸ hne
  obtain ⟨T, hT⟩ := Published3.Khovanov.exists_isSplitOff_curl' (d := (a, i)) hd hu
    (kinkLift_state_self h x false) hlab
  have h1 := Published3.Khovanov.incidence_curl (d := (a, i)) hd hu hT x.lift_state_self
  rw [incidence_kinkLift_false h D'.isPlanar ha x x.lift_state_self, x.restrict_lift,
    if_pos rfl] at h1
  split_ifs at h1 with h2
  · rwa [h2]
  · exact absurd h1 (pow_ne_zero _ (by decide))

/-- Khovanov's map `ρ₁` at the loop of a curl sends `z` to `z ⊗ x - x_p z ⊗ 1`, where `p` is the arc
that carries the curl. -/
theorem curlMap_eq_sub (ha : ∀ c, c ≤ a) {i : ZMod 4} (hd : D'.edge (a, i) = D'.rot (a, i))
    (hu : D'.isOver (a, i) = false) {l : Fin (D'.resolve a false).loops}
    (hl : l.1 = (D'.resolve a true).loops)
    (hw : D'.LiesOn a false (D'.edgeOf (a, i)) (Sum.inr l)) {p : (D'.resolve a true).Edge}
    (hp : D'.LiesOn a true (D'.edgeOf (a, i)) p) (z : EnhancedState (D'.resolve a true) → R) :
    Published3.Khovanov.curlMap (d := (a, i)) R hd hu z = kinkIncl R h DualNumber.eps z -
      kinkIncl R h 1 (basepointMap R (D'.resolve a true) p z) := by
  rw [Published3.Khovanov.curlMap_eq]
  show basepointMap R D' _ (splitOff R D' a (a, i) false (resolveIncl R D' a true z)) -
    splitOff R D' a (a, i) false (basepointMap R D' _ (resolveIncl R D' a true z)) = _
  rw [basepointMap_resolveIncl R hp, splitOff_resolveIncl_of_curl h R ha hd hu hl hw,
    splitOff_resolveIncl_of_curl h R ha hd hu hl hw, basepointMap_kinkIncl h R hl hw]

/-- **The relation of a positive curl is Khovanov's map `ρ₁`**, on cycles. -/
theorem exists_curlRelation_iff (ha : ∀ c, c ≤ a) :
    ∃ (i : ZMod 4) (hd : D'.edge (a, i) = D'.rot (a, i)) (hu : D'.isOver (a, i) = false),
      ∀ z w, differential ℤ (D'.resolve a true) z = 0 → differential ℤ D' w = 0 →
        (curlRelation a h z w ↔ w = Published3.Khovanov.curlMap (d := (a, i)) ℤ hd hu z) := by
  obtain ⟨i, hd, hu, l, hl, hw⟩ := exists_dart_of_curl h
  obtain ⟨p, hp⟩ := D'.exists_liesOn_resolve a true (D'.edgeOf (a, i))
  refine ⟨i, hd, hu, fun z w hz hw' => ?_⟩
  have hrel : curlRelation a h z w ↔ ∃ y, w = kinkIncl ℤ h 1 y + kinkIncl ℤ h DualNumber.eps z := by
    refine exists_congr fun y => ?_
    rw [resolveIncl_eqRec_circleTensor, map_add]
    rfl
  rw [hrel, curlMap_eq_sub h ℤ ha hd hu hl hw hp]
  constructor
  · rintro ⟨y, rfl⟩
    have h1 := Published3.Khovanov.differential_curlMap (d := (a, i)) ℤ hd hu z
    have h2 := Published3.Khovanov.splitOff_differential_splitOff (d := (a, i)) ℤ hd hu
      (resolveIncl ℤ D' a true (y + basepointMap ℤ (D'.resolve a true) p z))
    rw [curlMap_eq_sub h ℤ ha hd hu hl hw hp, hz, map_zero, map_sub, sub_eq_zero] at h1
    rw [map_add, h1, ← map_add, ← map_add] at hw'
    rw [splitOff_resolveIncl_of_curl h ℤ ha hd hu hl hw, hw', map_zero, map_zero, map_add] at h2
    rw [eq_neg_of_add_eq_zero_left h2.symm]
    abel
  · rintro rfl
    exact ⟨-basepointMap ℤ _ p z, by rw [map_neg]; abel⟩

end KhovanovB
