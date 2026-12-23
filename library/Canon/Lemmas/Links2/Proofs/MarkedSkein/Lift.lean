/-
The tangle over a link of the proofs, and the official one.
-/
import Canon.Bridge.Proofs.MullerSkein.Lift
import Canon.Lemmas.Links2.Proofs.MarkedSurface.MulticurveLink
import Canon.Published2.MarkedSkein.Lift

/-!
# Lifting links to the thickened surface

The proofs lift a link of a marked surface to a tangle at any heights which keep the crossings and
separate the ends at every marked point (`Canon.MarkedSurface.liftTangle`).  Officially the heights
have to keep the order of the ends as well (`Published2.MarkedSkein.liftedTangle`).  So the tangle
of the proofs is the official tangle over the link whose ends are ordered by the heights, and it is
the official tangle over the given link exactly if the heights keep the order of its ends.

## Main definitions and results

* `Published2.Links.MarkedSkein.isAdmissible_iff`: the admissible heights.
* `Published2.Links.MarkedSkein.liftedTangle_eq`: the two tangles at such heights are equal.
* `Published2.Links.MarkedSkein.withHeights`: the link whose ends are ordered by the heights; it
  has the same curves and crossings (`Published2.Links.MarkedSkein.isOver_withHeights`).
* `Published2.Links.MarkedSkein.liftTangle_eq`: every tangle of the proofs is an official one.
-/

noncomputable section

open Set Skein Skein.HomotopicMulticurves
open scoped Manifold ContDiff

namespace Published2.Links.MarkedSkein

open Canon.MarkedSurface (CurveDiagram Link IsLiftHeight liftTangle liftBand paramDomain
  innerDomain endParam)
open Published2.Links.MarkedSurface Published2.MarkedSkein
open MulticurveLink (normParam)

variable {S : Canon.MarkedSurface} {L : Link S} {h : Fin L.numCurves → ℝ → ℝ} {r : ℝ}

/-- A height has the same value at a strand and at its counted parameter. -/
theorem apply_normParam {l : Bool} {f : ℝ → ℝ} (hf : l = false → Function.Periodic f 1) (t : ℝ) :
    f (normParam (!l) t) = f t := by
  cases l
  · have := (hf rfl).sub_int_mul_eq ⌊t⌋ (x := t)
    rwa [mul_one] at this
  · rfl

/-- An inner parameter, brought to the first period, is a counted parameter with the same point
and the same heights. -/
theorem exists_normParam {i : Fin L.numCurves} (hh : L.isArc i = false → Function.Periodic (h i) 1)
    {t : ℝ} (ht : t ∈ innerDomain (L.isArc i)) :
    ∃ s ∈ MarkedCurve.params (!L.isArc i), L.curve i s = L.curve i t ∧
      L.height i s = L.height i t ∧ h i s = h i t ∧ ∃ k : ℤ, s = t + k := by
  cases hi : L.isArc i
  · refine ⟨Int.fract t, by simp [MarkedCurve.params, Int.fract_nonneg, Int.fract_lt_one],
      ?_, ?_, ?_, -⌊t⌋, by push_cast; exact sub_eq_add_neg t _⟩
    · have := (L.isTransverse.periodic hi).sub_int_mul_eq ⌊t⌋ (x := t)
      rwa [mul_one] at this
    · have := (L.periodic_height i hi).sub_int_mul_eq ⌊t⌋ (x := t)
      rwa [mul_one] at this
    · have := (hh hi).sub_int_mul_eq ⌊t⌋ (x := t)
      rwa [mul_one] at this
  · rw [hi] at ht
    exact ⟨t, Ioo_subset_Icc_self ht, rfl, rfl, rfl, 0, by simp⟩

/-- An inner counted parameter is not the final end. -/
theorem ne_one_of_mem {l : Bool} {t : ℝ} (ht : t ∈ MarkedCurve.params (!l))
    (ht' : t ∈ innerDomain l) : t ≠ 1 := by
  cases l
  exacts [ne_of_lt ht.2, ne_of_lt ht'.2]

/-- The marked points are isolated. -/
theorem isTotallyDisconnected_marked : IsTotallyDisconnected (S.marked : Set S.carrier) :=
  fun _ ht hc => not_nontrivial_iff.1 fun hn =>
    hc.infinite_of_nontrivial hn (S.marked.finite_toSet.subset ht)

/-- A height along an arc, continued by its values at the ends. -/
def continuedHeight (l : Bool) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  bif l then f (projIcc 0 1 zero_le_one t) else f t

/-- Along the arc the continued height is the given one. -/
theorem eqOn_continuedHeight (l : Bool) (f : ℝ → ℝ) :
    EqOn (continuedHeight l f) f (paramDomain l) := by
  cases l
  · exact fun _ _ => rfl
  · exact fun t ht => congrArg (fun s : Icc (0 : ℝ) 1 => f s) (projIcc_of_mem zero_le_one ht)

/-- The link with the same curves and crossings in which the ends are ordered by the heights. -/
def withHeights (H : IsLiftHeight L h r) : Link S where
  toCurveDiagram := L.toCurveDiagram
  height i := continuedHeight (L.isArc i) (h i)
  continuous_height i := by
    have hc := (H.contDiffOn i).continuousOn
    cases hi : L.isArc i
    · rw [hi] at hc
      exact continuousOn_univ.1 hc
    · rw [hi] at hc
      exact hc.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
        fun t => (projIcc (0 : ℝ) 1 zero_le_one t).2
  periodic_height i hi t := by
    rw [hi]
    exact H.periodic i hi t
  height_ne i j s hs t ht he hne := by
    rw [eqOn_continuedHeight _ _ (Canon.MarkedSurface.innerDomain_subset _ hs),
      eqOn_continuedHeight _ _ (Canon.MarkedSurface.innerDomain_subset _ ht)]
    intro e
    have := H.crossing_gap i j s hs t ht he hne
    rw [e, sub_self, abs_zero] at this
    linarith [H.width_pos]

/-- At one place of a curve inside there is one height. -/
theorem height_eq_of_eq_add {L : Link S} {i : Fin L.numCurves} {s t : ℝ}
    (hs : s ∈ innerDomain (L.isArc i)) (ht : t ∈ innerDomain (L.isArc i)) {k : ℤ}
    (hk : t = s + k) : L.height i t = L.height i s := by
  cases hi : L.isArc i
  · have := (L.periodic_height i hi).int_mul k s
    rwa [mul_one, ← hk] at this
  · rw [hi] at hs ht
    have h1 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hs.1, ht.2]
    have h2 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith [hs.2, ht.1]
    rw [Int.cast_lt] at h1 h2
    rw [hk, show k = 0 by omega, Int.cast_zero, add_zero]

/-- Ordering the ends by heights does not change the crossings. -/
theorem isOver_withHeights (H : IsLiftHeight L h r) {x : S.carrier} (hx : x ∉ S.marked) :
    (withHeights H).IsOver x = L.IsOver x := by
  funext u w
  refine propext (exists_congr fun i => exists_congr fun s => and_congr_right fun hs =>
    exists_congr fun j => exists_congr fun t => and_congr_right fun ht => and_congr_right fun hsx =>
    and_congr_right fun htx => and_congr_left' ?_)
  have hsi := CurveDiagram.mem_innerDomain_of_notMem_marked (D := L.toCurveDiagram) hs (hsx ▸ hx)
  have hti := CurveDiagram.mem_innerDomain_of_notMem_marked (D := L.toCurveDiagram) ht (htx ▸ hx)
  by_cases hne : i = j ∧ ∃ k : ℤ, t = s + k
  · obtain ⟨rfl, k, hk⟩ := hne
    rw [height_eq_of_eq_add (L := L) hsi hti hk,
      height_eq_of_eq_add (L := withHeights H) hsi hti hk]
    exact iff_of_false (lt_irrefl _) (lt_irrefl _)
  · have := H.crossing i j s hsi t hti (hsx.trans htx.symm) hne
    rw [show (withHeights H).height i s = h i s from eqOn_continuedHeight _ _ hs,
      show (withHeights H).height j t = h j t from eqOn_continuedHeight _ _ ht, ← sub_pos,
      ← sub_pos (b := L.height j t)]
    exact pos_iff_pos_of_mul_pos this

variable [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]

open Classical in
/-- Heights along the curves of a link, as heights along its official curves. -/
def officialHeight (L : Link S) (h : Fin L.numCurves → ℝ → ℝ) :
    (toMulticurveLink L).curves → ℝ → ℝ := fun x =>
  h ((memberEquiv (toMarkedCurve L.toCurveDiagram)).symm x)

open Classical in
/-- The height along an official curve is that along the curve of the link with its index. -/
theorem officialHeight_memberEquiv (i : Fin L.numCurves) :
    officialHeight L h (memberEquiv (toMarkedCurve L.toCurveDiagram) i) = h i :=
  congrArg h (Equiv.symm_apply_apply _ i)

/-- The heights are admissible exactly if they are smooth, and periodic along loops, and if of two
different strands through one point the one which is at or above the other in the link is higher by
more than the width of a band. -/
theorem isAdmissible_iff_strands : IsAdmissible (toMulticurveLink L) (officialHeight L h) r ↔
    0 < r ∧ (∀ i, ContDiffOn ℝ ∞ (h i) (paramDomain (L.isArc i)) ∧
      (L.isArc i = false → Function.Periodic (h i) 1)) ∧
    ∀ i, ∀ s ∈ MarkedCurve.params (!L.isArc i), ∀ j, ∀ t ∈ MarkedCurve.params (!L.isArc j),
      L.curve i s = L.curve j t → ¬(i = j ∧ s = t) → L.height j t ≤ L.height i s →
        h j t + 2 * r < h i s := by
  classical
  refine and_congr_right fun _ => and_congr ?_ ?_
  · refine ((memberEquiv (toMarkedCurve L.toCurveDiagram)).forall_congr fun {i} => ?_).symm
    have hl : (toMarkedCurve L.toCurveDiagram i).loop = !L.isArc i := rfl
    rw [officialHeight_memberEquiv, memberEquiv_fst, hl, ← Export.paramDomain_eq_domain,
      Bool.not_not, Bool.not_eq_true']
  · constructor
    · intro H i s hs j t ht he hne hle
      have := H _ _ (over_toMulticurveLink_iff.2 ⟨hs, ht, he, hle⟩) fun e => hne
        ⟨(memberEquiv _).injective (congrArg Prod.fst e), congrArg Prod.snd e⟩
      simpa only [officialHeight_memberEquiv] using this
    · rintro H ⟨x, s⟩ ⟨y, t⟩ hO hne
      obtain ⟨i, rfl⟩ := (memberEquiv (toMarkedCurve L.toCurveDiagram)).surjective x
      obtain ⟨j, rfl⟩ := (memberEquiv (toMarkedCurve L.toCurveDiagram)).surjective y
      obtain ⟨hs, ht, he, hle⟩ := over_toMulticurveLink_iff.1 hO
      simp only [officialHeight_memberEquiv]
      exact H i s hs j t ht he (fun e => hne (by rw [e.1, e.2])) hle

/-- **Admissible heights.**  Heights are officially admissible for a link exactly if they are
heights for its lift in the sense of the proofs and order the ends at every marked point as the
link does. -/
theorem isAdmissible_iff : IsAdmissible (toMulticurveLink L) (officialHeight L h) r ↔
    IsLiftHeight L h r ∧ ∀ i, L.isArc i = true → ∀ a j, L.isArc j = true → ∀ b,
      L.curve i (endParam a) = L.curve j (endParam b) →
        (h j (endParam b) ≤ h i (endParam a) ↔
          L.height j (endParam b) ≤ L.height i (endParam a)) := by
  rw [isAdmissible_iff_strands]
  have hend : ∀ {i}, L.isArc i = true → ∀ a, endParam a ∈ MarkedCurve.params (!L.isArc i) :=
    fun {i} hi a => by
      rw [hi]
      cases a <;> simp [MarkedCurve.params, endParam]
  have hinj : ∀ {a b}, endParam a = endParam b → a = b := fun {a b} e => by
    cases a <;> cases b <;> simp_all [endParam]
  constructor
  · rintro ⟨hr, hsm, H⟩
    have key : ∀ i j, ∀ s ∈ innerDomain (L.isArc i), ∀ t ∈ innerDomain (L.isArc j),
        L.curve i s = L.curve j t → ¬(i = j ∧ ∃ k : ℤ, t = s + k) →
          (L.height j t < L.height i s ∧ h j t + 2 * r < h i s) ∨
            (L.height i s < L.height j t ∧ h i s + 2 * r < h j t) := by
      intro i j s hs t ht he hne
      have hlt := L.height_ne i j s hs t ht he hne
      obtain ⟨s', hs', e1, e2, e3, k, hk⟩ := exists_normParam (hsm i).2 hs
      obtain ⟨t', ht', e4, e5, e6, l, hl⟩ := exists_normParam (hsm j).2 ht
      have hne' : ¬(i = j ∧ s' = t') := fun e => hne ⟨e.1, k - l, by push_cast; linarith [e.2]⟩
      rw [← e1, ← e4] at he
      rw [← e3, ← e6, ← e2, ← e5]
      rw [← e2, ← e5] at hlt
      exact hlt.lt_or_gt.symm.imp (fun h' => ⟨h', H i s' hs' j t' ht' he hne' h'.le⟩)
        fun h' => ⟨h', H j t' ht' i s' hs' he.symm (fun e => hne' ⟨e.1.symm, e.2.symm⟩) h'.le⟩
    have key' : ∀ i, L.isArc i = true → ∀ a j, L.isArc j = true → ∀ b,
        L.curve i (endParam a) = L.curve j (endParam b) → ¬(i = j ∧ a = b) →
          L.height j (endParam b) ≤ L.height i (endParam a) →
            h j (endParam b) + 2 * r < h i (endParam a) := fun i hi a j hj b he hne =>
      H i _ (hend hi a) j _ (hend hj b) he fun e => hne ⟨e.1, hinj e.2⟩
    have key'' : ∀ i, L.isArc i = true → ∀ a j, L.isArc j = true → ∀ b,
        L.curve i (endParam a) = L.curve j (endParam b) → ¬(i = j ∧ a = b) →
          2 * r < |h i (endParam a) - h j (endParam b)| := fun i hi a j hj b he hne =>
      (le_total (L.height j (endParam b)) (L.height i (endParam a))).elim
        (fun h' => lt_abs.2 (.inl (by linarith [key' i hi a j hj b he hne h'])))
        fun h' => lt_abs.2 (.inr (by
          linarith [key' j hj b i hi a he.symm (fun e => hne ⟨e.1.symm, e.2.symm⟩) h']))
    refine ⟨{ contDiffOn := fun i => (hsm i).1, periodic := fun i => (hsm i).2, crossing := ?_,
              end_ne := ?_, width_pos := hr, crossing_gap := ?_, end_gap := key'' }, ?_⟩
    · intro i j s hs t ht he hne
      rcases key i j s hs t ht he hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact mul_pos (by linarith) (by linarith)
      · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    · intro i hi a j hj b he hne e
      have := key'' i hi a j hj b he hne
      rw [e, sub_self, abs_zero] at this
      linarith
    · intro i j s hs t ht he hne
      rcases key i j s hs t ht he hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact lt_abs.2 (.inl (by linarith))
      · exact lt_abs.2 (.inr (by linarith))
    · intro i hi a j hj b he
      by_cases hne : i = j ∧ a = b
      · obtain ⟨rfl, rfl⟩ := hne
        exact iff_of_true le_rfl le_rfl
      · refine ⟨fun h' => le_of_not_gt fun h'' => ?_, fun h' => ?_⟩
        · linarith [key' j hj b i hi a he.symm (fun e => hne ⟨e.1.symm, e.2.symm⟩) h''.le]
        · linarith [key' i hi a j hj b he hne h']
  · rintro ⟨HL, Hend⟩
    refine ⟨HL.width_pos, fun i => ⟨HL.contDiffOn i, HL.periodic i⟩, ?_⟩
    intro i s hs j t ht he hne hle
    have hs' := params_subset _ hs
    have ht' := params_subset _ ht
    by_cases hm : L.curve i s ∈ S.marked
    · obtain ⟨hi, a, rfl⟩ := (L.isTransverse.mem_marked_iff hs').1 hm
      obtain ⟨hj, b, rfl⟩ := (L.isTransverse.mem_marked_iff ht').1 (he ▸ hm)
      have h1 := HL.end_gap i hi a j hj b he fun e => hne ⟨e.1, by rw [e.2]⟩
      have h2 := (Hend i hi a j hj b he).2 hle
      rw [abs_of_nonneg (by linarith)] at h1
      linarith
    · have hsi := CurveDiagram.mem_innerDomain_of_notMem_marked hs' hm
      have htj := CurveDiagram.mem_innerDomain_of_notMem_marked ht' (he ▸ hm)
      have hne' : ¬(i = j ∧ ∃ k : ℤ, t = s + k) := by
        rintro ⟨rfl, k, hk⟩
        exact hne ⟨rfl, (eq_of_eq_add_intCast hs (ne_one_of_mem hs hsi) ht (ne_one_of_mem ht htj)
          hk).symm⟩
      have h1 := HL.crossing_gap i j s hsi t htj he hne'
      have h2 := HL.crossing i j s hsi t htj he hne'
      have h3 : 0 < h i s - h j t := pos_of_mul_pos_left h2 (by linarith)
      rw [abs_of_pos h3] at h1
      linarith

/-- The marked points being on the boundary, the curves of a link meet the boundary in marked
points only. -/
theorem mem_boundary_iff (hS : S.BoundaryMarked) (L : Link S) :
    ∀ c ∈ (toMulticurveLink L).curves, ∀ t, c.toFun t ∈ (𝓡∂ 2).boundary S.carrier ↔
      c.toFun t ∈ (S.marked : Set S.carrier) := by
  intro c hc t
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1
    (show c ∈ Finset.univ.val.map (toMarkedCurve L.toCurveDiagram) from hc)
  refine ⟨fun hb => ?_, fun hm => hS hm⟩
  have hmem : (toMarkedCurve L.toCurveDiagram i).toFun t ∈ L.component i :=
    range_toMarkedCurve L.toCurveDiagram i ▸ mem_range_self t
  obtain ⟨s, hs, e⟩ := hmem
  rw [← e] at hb ⊢
  by_contra hm
  exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (L.isTransverse.isInteriorPoint
    (CurveDiagram.mem_innerDomain_of_notMem_marked hs hm)) hb

open Classical in
/-- **The tangle over a link.**  At heights which order the ends of a link as the link does, the
tangle of the proofs is the official tangle over the link. -/
theorem liftedTangle_eq (hS : S.BoundaryMarked) (H : IsLiftHeight L h r)
    (A : IsAdmissible (toMulticurveLink L) (officialHeight L h) r) :
    liftedTangle (toMulticurveLink L) isTotallyDisconnected_marked (mem_boundary_iff hS L) A =
      liftTangle hS H := by
  have h1 : (liftedTangle (toMulticurveLink L) isTotallyDisconnected_marked
      (mem_boundary_iff hS L) A).1.1 = (liftTangle hS H).1.1 := by
    ext p
    rw [Canon.MarkedSurface.mem_liftTangle_iff]
    refine mem_iUnion.trans ((memberEquiv (toMarkedCurve L.toCurveDiagram)).exists_congr
      fun i => ?_).symm
    have hl : (toMarkedCurve L.toCurveDiagram i).loop = !L.isArc i := rfl
    rw [officialHeight_memberEquiv, memberEquiv_fst, hl, ← Export.paramDomain_eq_domain,
      Bool.not_not]
    have hb : ∀ t ∈ paramDomain (L.isArc i), ∀ s, verticalBand
        (toMarkedCurve L.toCurveDiagram i).toFun (h i) r (t, s) = liftBand L h r i (t, s) :=
      fun t ht s => Prod.ext (eqOn_officialCurve _ _ ht) rfl
    constructor
    · rintro ⟨t, ht, s, hs, rfl⟩
      exact ⟨(t, s), ⟨ht, hs⟩, hb t ht s⟩
    · rintro ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
      exact ⟨t, ht, s, hs, (hb t ht s).symm⟩
  refine Subtype.ext (Prod.ext h1 (funext fun l => Set.ext fun p => ?_))
  rw [Canon.MarkedSurface.mem_liftTangle_ends_iff, ← h1]
  rfl

/-- Heights for the lift of a link are admissible for the link whose ends they order. -/
theorem isAdmissible_withHeights (H : IsLiftHeight L h r) :
    IsAdmissible (toMulticurveLink (withHeights H)) (officialHeight (withHeights H) h) r := by
  have hin : ∀ {i t}, t ∈ paramDomain (L.isArc i) → (withHeights H).height i t = h i t :=
    fun {i t} ht => eqOn_continuedHeight _ _ ht
  have hend : ∀ {i}, L.isArc i = true → ∀ a, endParam a ∈ paramDomain (L.isArc i) :=
    fun {i} hi a => hi ▸ Canon.MarkedSurface.endParam_mem_paramDomain a
  refine isAdmissible_iff.2 ⟨{ H with crossing := fun i j s hs t ht he hne => ?_ },
    fun i hi a j hj b _ => ?_⟩
  · rw [hin (Canon.MarkedSurface.innerDomain_subset _ hs),
      hin (Canon.MarkedSurface.innerDomain_subset _ ht)]
    exact mul_self_pos.2 (left_ne_zero_of_mul (H.crossing i j s hs t ht he hne).ne')
  · rw [hin (hend hi a), hin (hend hj b)]

/-- **Every tangle of the proofs is an official one**: the tangle over a link at given heights is
the official tangle over the link whose ends are ordered by these heights. -/
theorem liftTangle_eq (hS : S.BoundaryMarked) (H : IsLiftHeight L h r) :
    liftTangle hS H = liftedTangle (toMulticurveLink (withHeights H)) isTotallyDisconnected_marked
      (mem_boundary_iff hS _) (isAdmissible_withHeights H) :=
  (liftedTangle_eq hS (L := withHeights H) (isAdmissible_iff.1 (isAdmissible_withHeights H)).1
    (isAdmissible_withHeights H)).symm

end Published2.Links.MarkedSkein
