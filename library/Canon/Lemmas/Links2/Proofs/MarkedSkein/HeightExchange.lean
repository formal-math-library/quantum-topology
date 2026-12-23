/-
The height exchange relation of the proofs, and the official one.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.MullerSkein.Value
import Canon.Lemmas.Links2.Proofs.MarkedSkein.Lift
import Canon.Published2.MarkedSkein.HeightExchange

/-!
# The height exchange relation

In the proofs the exchange law (`Canon.MarkedSurface.HasLiftExchange`) compares the classes of the
lifts of one link at two choices of heights, in which two neighbouring ends at a marked point are
exchanged.  Officially (`Published2.MarkedSkein.HasHeightExchange`) the relation compares the values
of a function at the tangles over two links which differ by the exchange of two ends.  For the
classes in the skein module the two agree, apart from links with an end tangent to the boundary: the
proofs have no such links.

## Main results

* `Published2.Links.MarkedSkein.isClockwiseFrom_iff`: the order of the ends at a boundary point.
* `Published2.Links.MarkedSkein.over_exchangeStrands_iff`: the exchange of two ends.
* `Published2.Links.MarkedSkein.hasLiftExchange_iff`: the exchange law of the proofs is the official
  relation for the links whose curves are inner curves.
-/

noncomputable section

open Set Skein Skein.HomotopicMulticurves
open scoped Manifold ContDiff

namespace Published2.Links.MarkedSkein

open Canon.MarkedSurface (CurveDiagram Link IsLiftHeight HasLiftExchange liftTangle endParam)
open Published2.Links.MarkedSurface Published2.MarkedSkein
open Skein.MullerSkein (IsQuantumBracelet.IsPositivePair)

variable {S : Canon.MarkedSurface}

/-- The positive pairs of vectors are the positive frames of the proofs. -/
theorem isPositivePair_iff {x : S.carrier} {v w : EuclideanSpace ℝ (Fin 2)} :
    IsQuantumBracelet.IsPositivePair (S.orientation.orient x) v w ↔
      Canon.MarkedSurface.IsPositiveFrame x v w := by
  have hn := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)
  have key : ∀ β : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
      (EuclideanSpace ℝ (Fin 2)), (fun i => ![β (Fin.cast hn.symm 0), β (Fin.cast hn.symm 1)]
        (Fin.cast hn i)) = β := fun β => funext fun i => by
    obtain ⟨j, rfl⟩ := (Fin.castOrderIso hn.symm).surjective i
    fin_cases j <;> rfl
  constructor
  · rintro ⟨e, β, ho, rfl, rfl⟩
    obtain rfl : e = Fin.castOrderIso hn.symm := Subsingleton.elim _ _
    refine Eq.mpr (congrArg (Canon.IsPositiveFrame _) (key β)) ?_
    exact ho ▸ Canon.isPositiveFrame_orientation_self β
  · intro h
    have hli : LinearIndependent ℝ fun i => ![v, w] (Fin.cast hn i) := by
      obtain ⟨f, -, -, hf⟩ := h
      by_contra hd
      exact hf.ne' (f.map_linearDependent _ hd)
    have : Nonempty (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) := ⟨Fin.cast hn.symm 0⟩
    let β := basisOfLinearIndependentOfCardEqFinrank hli (Fintype.card_fin _)
    have hβ : ⇑β = _ := coe_basisOfLinearIndependentOfCardEqFinrank _ _
    refine ⟨Fin.castOrderIso hn.symm, β, ((Canon.isPositiveFrame_basis_iff _ β).1 ?_).symm, ?_, ?_⟩
    · rw [hβ]
      exact h
    · rw [hβ]; rfl
    · rw [hβ]; rfl

/-- Of two rays which leave a boundary point into the interior of the surface, the first is
officially clockwise from the second exactly if they form a positive frame. -/
theorem isClockwiseFrom_iff {x : S.carrier} (hx : x ∈ S.boundary) {v w : EuclideanSpace ℝ (Fin 2)}
    (hv : 0 < v 0) (hw : 0 < w 0) :
    MulticurveLink.IsClockwiseFrom (Manifold.Orientation.ofOther S.orientation) x v w ↔
      Canon.MarkedSurface.IsPositiveFrame x v w := by
  obtain ⟨k, -, hk⟩ := Canon.MarkedSurface.exists_isPositiveFrame_iff x
  have h0 : extChartAt (𝓡∂ 2) x x 0 = 0 := by
    have := (𝓡∂ 2).isBoundaryPoint_iff.1 hx
    rw [frontier_range_modelWithCornersEuclideanHalfSpace] at this
    exact this.symm
  have hin : ∀ {c : EuclideanSpace ℝ (Fin 2)}, MulticurveLink.IsInward (I := 𝓡∂ 2) x c ↔
      0 ≤ c 0 := by
    intro c
    have : ∀ ε : ℝ, 0 < ε → (extChartAt (𝓡∂ 2) x x + ε • c ∈ range (𝓡∂ 2) ↔ 0 ≤ c 0) := by
      intro ε hε
      rw [range_modelWithCornersEuclideanHalfSpace, mem_ofPred_eq, PiLp.add_apply, h0, zero_add]
      exact mul_nonneg_iff_of_pos_left hε
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨ε, h, hε⟩ := (h.and self_mem_nhdsWithin).exists
      exact (this ε hε).1 h
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (this ε hε).2 h
  constructor
  · rintro ⟨c, hc, h1, h2⟩
    replace h1 := (hk _ _).1 ((isPositivePair_iff (S := S)).1 h1)
    replace h2 := (hk _ _).1 ((isPositivePair_iff (S := S)).1 h2)
    rw [hk]
    have hc0 := hin.1 hc
    have h3 : 0 < c 0 * (k * (v 0 * w 1 - w 0 * v 1)) := by
      linear_combination v 0 * h2 + w 0 * h1
    exact pos_of_mul_pos_right h3 hc0
  · intro h
    have h' := (hk _ _).1 h
    refine ⟨v + w, hin.2 ?_, isPositivePair_iff.2 ((hk _ _).2 ?_),
      isPositivePair_iff.2 ((hk _ _).2 ?_)⟩ <;> simp only [PiLp.add_apply] <;> linarith

/-! ### Heights at a point -/

/-- Two numbers compare like two others exactly if the differences have one sign. -/
theorem pos_iff_same_order {u v u' v' : ℝ} (h : u ≠ v) (h' : u' ≠ v') :
    0 < (u - v) * (u' - v') ↔ (v ≤ u ↔ v' ≤ u') := by
  rcases h.lt_or_gt with h | h <;> rcases h'.lt_or_gt with h' | h' <;>
    simp [mul_pos_iff, h, h', h.not_ge, h'.not_ge, h.le, h'.le, h.not_gt, h'.not_gt]

/-- **Exchange of neighbours.**  Let `a` and `b` be ends at one point.  That they are neighbours for
the heights `g`, that they are exchanged for the heights `k`, and that all other pairs of ends are
ordered by `g` as by `k`, is the same as that they are neighbours for `k`, with `a` above `b`, and
that `g` orders the ends as `k` does after the exchange of `a` and `b`. -/
theorem exchange_order_iff {T P : Type*} [DecidableEq T] {e : T → P} {g k : T → ℝ} {a b : T}
    (hab : e a = e b) (hne : a ≠ b) (hg : ∀ x y, e x = e y → x ≠ y → g x ≠ g y)
    (hk : ∀ x y, e x = e y → x ≠ y → k x ≠ k y) :
    (g a < g b ∧ (∀ z, e z = e a → ¬(g a < g z ∧ g z < g b)) ∧ k b < k a ∧
      ∀ x y, e x = e y → x ≠ y → ¬((x = a ∧ y = b) ∨ (x = b ∧ y = a)) →
        0 < (g x - g y) * (k x - k y)) ↔
    k b ≤ k a ∧ (∀ z, e z = e a → z ≠ a → z ≠ b → (k a ≤ k z ↔ k b ≤ k z)) ∧
      ∀ x y, e x = e y → (g y ≤ g x ↔ k (Equiv.swap a b y) ≤ k (Equiv.swap a b x)) := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    replace h4 : ∀ x y, e x = e y → x ≠ y → ¬((x = a ∧ y = b) ∨ (x = b ∧ y = a)) →
        (g y ≤ g x ↔ k y ≤ k x) := fun x y h h' h'' =>
      (pos_iff_same_order (hg x y h h') (hk x y h h')).1 (h4 x y h h' h'')
    refine ⟨h3.le, fun z hz hza hzb => ?_, fun x y hxy => ?_⟩
    · grind
    · simp only [Equiv.swap_apply_def]
      grind
  · rintro ⟨h1, h2, h3⟩
    have h4 : k b < k a := lt_of_le_of_ne h1 (hk b a hab.symm hne.symm)
    simp only [Equiv.swap_apply_def] at h3
    refine ⟨by grind, fun z hz => by grind, h4, fun x y hxy hne' hnot => ?_⟩
    rw [pos_iff_same_order (hg x y hxy hne') (hk x y hxy hne'), h3 x y hxy]
    grind

/-! ### Ends and strands -/

variable [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] {L : Link S}
  {h h' : Fin L.numCurves → ℝ → ℝ} {r r' : ℝ}

open Classical in
variable (L) in
/-- An end of a link as a strand of the official link. -/
def endStrand (a : L.ends) : (toMulticurveLink L).curves × ℝ :=
  (memberEquiv (toMarkedCurve L.toCurveDiagram) a.1.1, endParam a.1.2)

open Classical in
variable (L) in
/-- Different ends are different strands. -/
theorem endStrand_injective : Function.Injective (endStrand L) := by
  rintro ⟨⟨i, a⟩, ha⟩ ⟨⟨j, b⟩, hb⟩ e
  obtain rfl : i = j := (memberEquiv _).injective (congrArg Prod.fst e)
  have h : endParam a = endParam b := congrArg Prod.snd e
  obtain rfl : a = b := by cases a <;> cases b <;> simp_all [endParam]
  rfl

omit [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] in
/-- The parameter of an end is a counted one. -/
theorem endParam_mem_params (a : L.ends) :
    endParam a.1.2 ∈ MarkedCurve.params (!L.isArc a.1.1) := by
  rw [CurveDiagram.isArc_of_mem_ends a]
  cases a.1.2 <;> simp [MarkedCurve.params, endParam]

open Classical in
/-- The point of an end is that of its strand. -/
theorem endStrand_mem_iff {a : L.ends} {p : S.carrier} :
    endStrand L a ∈ multicurveStrands (toMulticurveLink L).curves p ↔ L.endPoint a = p :=
  (mem_strands_toMarkedCurve_iff (D := L.toCurveDiagram)).trans
    (and_iff_right (endParam_mem_params a))

open Classical in
/-- The strands at a marked point are its ends. -/
theorem exists_endStrand_eq {p : S.carrier} (hp : p ∈ S.marked)
    {x : (toMulticurveLink L).curves × ℝ}
    (hx : x ∈ multicurveStrands (toMulticurveLink L).curves p) :
    ∃ a : L.ends, endStrand L a = x := by
  obtain ⟨x, t⟩ := x
  obtain ⟨i, rfl⟩ := (memberEquiv (toMarkedCurve L.toCurveDiagram)).surjective x
  obtain ⟨ht, rfl⟩ := mem_strands_toMarkedCurve_iff.1 hx
  obtain ⟨hi, a, rfl⟩ := (L.isTransverse.mem_marked_iff (params_subset _ ht)).1 hp
  exact ⟨⟨(i, a), Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩, rfl⟩

open Classical in
/-- An end leaves its point along the vector which points into the arc. -/
theorem outward_endStrand (a : L.ends) :
    ((endStrand L a).1.1.outward (endStrand L a).2 : EuclideanSpace ℝ (Fin 2)) = L.endVec a := by
  have ha := CurveDiagram.isArc_of_mem_ends a
  obtain ⟨⟨i, c⟩, hc⟩ := a
  have hi : endParam c ∈ Canon.MarkedSurface.paramDomain (L.isArc i) :=
    ha ▸ Canon.MarkedSurface.endParam_mem_paramDomain c
  refine (congrArg (MarkedCurve.outward · _) (memberEquiv_fst _ i)).trans ?_
  refine (outward_toMarkedCurve hi).trans ?_
  rw [CurveDiagram.endVec, Canon.MarkedSurface.endVelocity, ha]
  cases c <;> simp [endParam]

open Classical in
/-- Of two ends at one point the official link puts the first at or above the second exactly if it
is not lower. -/
theorem over_endStrand_iff {x y : L.ends} :
    (toMulticurveLink L).Over (endStrand L x) (endStrand L y) ↔ L.endPoint x = L.endPoint y ∧
      L.height y.1.1 (endParam y.1.2) ≤ L.height x.1.1 (endParam x.1.2) :=
  over_toMulticurveLink_iff.trans ((and_iff_right (endParam_mem_params x)).trans
    (and_iff_right (endParam_mem_params y)))

open Classical in
/-- Of two ends the first is officially clockwise from the second at its point exactly if their
directions form a positive frame there. -/
theorem isClockwiseFrom_endStrand_iff (hS : S.BoundaryMarked) (a b : L.ends) :
    MulticurveLink.IsClockwiseFrom (Manifold.Orientation.ofOther S.orientation) (L.endPoint a)
        ((endStrand L a).1.1.outward (endStrand L a).2)
        ((endStrand L b).1.1.outward (endStrand L b).2) ↔
      Canon.MarkedSurface.IsPositiveFrame (L.endPoint a) (L.endVec a) (L.endVec b) := by
  have hpos : ∀ z : L.ends, 0 < L.endVec z 0 := fun z =>
    Canon.MarkedSurface.endVelocity_zero_pos (CurveDiagram.isArc_of_mem_ends z) _
      (hS (CurveDiagram.endPoint_mem_marked z))
  exact (iff_of_eq (congrArg₂ (MulticurveLink.IsClockwiseFrom _ _) (outward_endStrand a)
    (outward_endStrand b))).trans
      (isClockwiseFrom_iff (hS (CurveDiagram.endPoint_mem_marked a)) (hpos a) (hpos b))

/-! ### Exchanged strands -/

omit [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] in
/-- The heights of the link whose ends are ordered by given heights. -/
theorem height_withHeights (H : IsLiftHeight L h r) {i : Fin L.numCurves} {t : ℝ}
    (ht : t ∈ MarkedCurve.params (!L.isArc i)) : (withHeights H).height i t = h i t :=
  eqOn_continuedHeight _ _ (params_subset _ ht)

omit [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] in
/-- The heights for the lift of a link are those for the lift of the link with other ends. -/
theorem isLiftHeight_withHeights_iff (H : IsLiftHeight L h r) :
    IsLiftHeight (withHeights H) h' r' ↔ IsLiftHeight L h' r' := by
  have key : ∀ i j, ∀ s ∈ Canon.MarkedSurface.innerDomain (L.isArc i),
      ∀ t ∈ Canon.MarkedSurface.innerDomain (L.isArc j), L.curve i s = L.curve j t →
      ¬(i = j ∧ ∃ k : ℤ, t = s + k) →
        0 < ((withHeights H).height i s - (withHeights H).height j t) *
          (L.height i s - L.height j t) := fun i j s hs t ht he hne => by
    have hin := fun i => Canon.MarkedSurface.innerDomain_subset (L.isArc i)
    rw [show (withHeights H).height i s = h i s from eqOn_continuedHeight _ _ (hin i hs),
      show (withHeights H).height j t = h j t from eqOn_continuedHeight _ _ (hin j ht)]
    exact H.crossing i j s hs t ht he hne
  have hmul : ∀ {a b c : ℝ}, 0 < b * c → (0 < a * b ↔ 0 < a * c) := fun {a b c} h => by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨p, q⟩ | ⟨p, q⟩ <;>
      simp [mul_pos_iff, p, q, p.not_gt, q.not_gt]
  constructor
  · exact fun H' => { H' with
      crossing := fun i j s hs t ht he hne =>
        (hmul (key i j s hs t ht he hne)).1 (H'.crossing i j s hs t ht he hne) }
  · exact fun H' => { H' with
      crossing := fun i j s hs t ht he hne =>
        (hmul (key i j s hs t ht he hne)).2 (H'.crossing i j s hs t ht he hne) }

open Classical in
/-- Ordering the ends by heights does not change the official order at the other points. -/
theorem over_withHeights_iff (H : IsLiftHeight L h r) {p : S.carrier} (hp : p ∉ S.marked)
    {x y : (toMulticurveLink L).curves × ℝ}
    (hx : x ∈ multicurveStrands (toMulticurveLink L).curves p)
    (hy : y ∈ multicurveStrands (toMulticurveLink L).curves p) :
    (toMulticurveLink (withHeights H)).Over x y ↔ (toMulticurveLink L).Over x y := by
  obtain ⟨x, s⟩ := x
  obtain ⟨i, rfl⟩ := (memberEquiv (toMarkedCurve L.toCurveDiagram)).surjective x
  obtain ⟨y, t⟩ := y
  obtain ⟨j, rfl⟩ := (memberEquiv (toMarkedCurve L.toCurveDiagram)).surjective y
  obtain ⟨hs, hsp⟩ := mem_strands_toMarkedCurve_iff.1 hx
  obtain ⟨ht, htp⟩ := mem_strands_toMarkedCurve_iff.1 hy
  refine (over_toMulticurveLink_iff (L := withHeights H)).trans
    (Iff.trans ?_ (over_toMulticurveLink_iff (L := L)).symm)
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun he => ?_
  rw [height_withHeights H hs, height_withHeights H ht]
  by_cases hne : i = j ∧ s = t
  · obtain ⟨rfl, rfl⟩ := hne
    exact iff_of_true le_rfl le_rfl
  · have hsi := CurveDiagram.mem_innerDomain_of_notMem_marked (params_subset _ hs) (hsp ▸ hp)
    have hti := CurveDiagram.mem_innerDomain_of_notMem_marked (params_subset _ ht) (htp ▸ hp)
    have hc := H.crossing i j s hsi t hti he fun ⟨e, k, hk⟩ => hne ⟨e, by
      subst e
      exact (eq_of_eq_add_intCast hs (ne_one_of_mem hs hsi) ht (ne_one_of_mem ht hti) hk).symm⟩
    rw [← sub_nonneg, ← sub_nonneg (b := L.height j t)]
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hc with ⟨p, q⟩ | ⟨p, q⟩
    · exact iff_of_true p.le q.le
    · exact iff_of_false p.not_ge q.not_ge

open Classical in
/-- **Exchanged strands.**  Let heights for the lift of a link compare the ends at every marked
point as the link compares them after an exchange of the ends `a` and `b`.  Then the official link
whose ends are ordered by these heights is the given one with the two strands exchanged. -/
theorem over_exchangeStrands_iff (H : IsLiftHeight L h r) {a b : L.ends} {p : S.carrier}
    (ha : endStrand L a ∈ multicurveStrands (toMulticurveLink L).curves p)
    (hb : endStrand L b ∈ multicurveStrands (toMulticurveLink L).curves p)
    (hσ : ∀ x y : L.ends, L.endPoint x = L.endPoint y →
      (h y.1.1 (endParam y.1.2) ≤ h x.1.1 (endParam x.1.2) ↔
        L.height (Equiv.swap a b y).1.1 (endParam (Equiv.swap a b y).1.2) ≤
          L.height (Equiv.swap a b x).1.1 (endParam (Equiv.swap a b x).1.2)))
    (x y : (toMulticurveLink L).curves × ℝ) :
    (exchangeStrands (toMulticurveLink L) ha hb).Over x y ↔
      (toMulticurveLink (withHeights H)).Over x y := by
  by_cases hxy : ∃ q, x ∈ multicurveStrands (toMulticurveLink L).curves q ∧
      y ∈ multicurveStrands (toMulticurveLink L).curves q
  · obtain ⟨q, hx, hy⟩ := hxy
    change (toMulticurveLink L).Over (Equiv.swap _ _ _) (Equiv.swap _ _ _) ↔ _
    by_cases hq : q ∈ S.marked
    · obtain ⟨x, rfl⟩ := exists_endStrand_eq hq hx
      obtain ⟨y, rfl⟩ := exists_endStrand_eq hq hy
      have hpt : ∀ z, L.endPoint (Equiv.swap a b z) = L.endPoint z := fun z => by
        have hab := (endStrand_mem_iff.1 ha).trans (endStrand_mem_iff.1 hb).symm
        rw [Equiv.swap_apply_def]
        split_ifs with h1 h2
        · rw [h1, hab]
        · rw [h2, hab]
        · rfl
      have he := (endStrand_mem_iff.1 hx).trans (endStrand_mem_iff.1 hy).symm
      rw [(endStrand_injective L).swap_apply, (endStrand_injective L).swap_apply,
        over_endStrand_iff, hpt, hpt, and_iff_right he, ← hσ x y he]
      refine Iff.trans ?_ (over_endStrand_iff (L := withHeights H) (x := x) (y := y)).symm
      rw [height_withHeights H (endParam_mem_params x),
        height_withHeights H (endParam_mem_params y)]
      exact (and_iff_right he).symm
    · have hne : ∀ z ∈ multicurveStrands (toMulticurveLink L).curves q, ∀ c : L.ends,
          z ≠ endStrand L c := fun z hz c e =>
        hq (endStrand_mem_iff.1 (e ▸ hz) ▸ CurveDiagram.endPoint_mem_marked c)
      rw [over_withHeights_iff H hq hx hy, Equiv.swap_apply_of_ne_of_ne (hne x hx a) (hne x hx b),
        Equiv.swap_apply_of_ne_of_ne (hne y hy a) (hne y hy b)]
  · exact iff_of_false
      (fun h => hxy (MulticurveLink.mem_of_over (exchangeStrands (toMulticurveLink L) ha hb) x y h))
      fun h => hxy (MulticurveLink.mem_of_over (toMulticurveLink (withHeights H)) x y h)

/-! ### The relation -/

variable {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]

open Classical in
/-- The official height exchange relation for the ends of the link `X`. -/
def ExchangesEnds (o : Manifold.Orientation (𝓡∂ 2) S.carrier) (q : Rˣ)
    (f : MarkedTangle (𝓡∂ 2) (S.marked : Set S.carrier) → N)
    (X : MulticurveLink (𝓡∂ 2) (S.marked : Set S.carrier)) : Prop :=
  ∀ (hX : ∀ x ∈ X.curves, ∀ t, x.toFun t ∈ (𝓡∂ 2).boundary S.carrier ↔
      x.toFun t ∈ (S.marked : Set S.carrier)) (p : S.carrier) (a b)
    (ha : a ∈ multicurveStrands X.curves p) (hb : b ∈ multicurveStrands X.curves p),
    p ∈ (S.marked : Set S.carrier) → a ≠ b → X.Over a b →
    (∀ x ∈ multicurveStrands X.curves p, x ≠ a → x ≠ b → (X.Over x a ↔ X.Over x b)) →
    MulticurveLink.IsClockwiseFrom o p (a.1.1.outward a.2) (b.1.1.outward b.2) →
    ∀ (η η') (r r') (h : IsAdmissible X η r) (h' : IsAdmissible (exchangeStrands X ha hb) η' r'),
      f (liftedTangle X isTotallyDisconnected_marked hX h) =
        (q : R) • f (liftedTangle (exchangeStrands X ha hb) isTotallyDisconnected_marked hX h')

/-- The official relation for a function is the one for the ends of every link. -/
theorem hasHeightExchange_iff {o : Manifold.Orientation (𝓡∂ 2) S.carrier} {q : Rˣ}
    {f : MarkedTangle (𝓡∂ 2) (S.marked : Set S.carrier) → N} :
    HasHeightExchange o isTotallyDisconnected_marked q f ↔ ∀ X, ExchangesEnds o q f X := Iff.rfl

omit [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] in
/-- Different ends at one point have different heights. -/
theorem apply_end_ne (H : IsLiftHeight L h r) (x y : L.ends) (e : L.endPoint x = L.endPoint y)
    (hxy : x ≠ y) : h x.1.1 (endParam x.1.2) ≠ h y.1.1 (endParam y.1.2) :=
  H.end_ne _ (CurveDiagram.isArc_of_mem_ends x) _ _ (CurveDiagram.isArc_of_mem_ends y) _ e
    fun e' => hxy (Subtype.ext (Prod.ext e'.1 e'.2))

omit [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] in
/-- The heights of the ends at the marked points can be permuted. -/
theorem exists_isLiftHeight_perm (hS : S.BoundaryMarked) (H : IsLiftHeight L h r)
    (σ : Equiv.Perm L.ends) (hσ : ∀ z, L.endPoint (σ z) = L.endPoint z) :
    ∃ h' r', IsLiftHeight L h' r' ∧
      ∀ z : L.ends, h' z.1.1 (endParam z.1.2) = h (σ z).1.1 (endParam (σ z).1.2) := by
  let z : ∀ i, L.isArc i = true → Bool → L.ends := fun i hi c =>
    ⟨(i, c), Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
  obtain ⟨G, hG, he⟩ := Canon.MarkedSurface.exists_heightField hS L fun i c =>
    if hi : L.isArc i = true then h (σ (z i hi c)).1.1 (endParam (σ (z i hi c)).1.2) else 0
  have he' : ∀ i (hi : L.isArc i = true) c, Canon.MarkedSurface.fieldHeight G L i (endParam c) =
      h (σ (z i hi c)).1.1 (endParam (σ (z i hi c)).1.2) := fun i hi c =>
    (he i hi c).trans (dif_pos hi)
  have H' := hG.isLinkHeight fun i hi a j hj b e hne => by
    rw [he' i hi, he' j hj]
    refine apply_end_ne H _ _ ((hσ (z i hi a)).trans (e.trans (hσ (z j hj b)).symm))
      fun e' => hne ?_
    have := congrArg Subtype.val (σ.injective e')
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  obtain ⟨r', H'⟩ := H'.exists_isLiftHeight hS
  exact ⟨_, r', H', fun z => he' _ (CurveDiagram.isArc_of_mem_ends z) _⟩

/-- **The exchange law.**  The classes of lifts satisfy the exchange law of the proofs exactly if
the class of a tangle satisfies the official height exchange relation, with the parameter `v²` and
the orientation of the surface, for the ends of all links whose curves leave the boundary
transversely and have their other points in the interior of the surface. -/
theorem hasLiftExchange_iff (hS : S.BoundaryMarked)
    (o : Manifold.Orientation (𝓡∂ 2) S.carrier) (v : Rˣ) :
    HasLiftExchange hS o v ↔ ∀ X : MulticurveLink (𝓡∂ 2) (S.marked : Set S.carrier),
      (∀ c ∈ X.curves, IsInnerCurve c) → ExchangesEnds (Manifold.Orientation.ofOther S.orientation)
        (v ^ 2) (MullerSkein.mk o (S.marked : Set S.carrier) R (v ^ 2)) X := by
  classical
  constructor
  · intro hex X hX
    obtain ⟨L, rfl⟩ := exists_toMulticurveLink_eq_iff.2 hX
    intro hbd p a b ha hb hp hne hov hnb hcw η η' r r' A A'
    obtain ⟨a, rfl⟩ := exists_endStrand_eq hp ha
    obtain ⟨b, rfl⟩ := exists_endStrand_eq hp hb
    obtain rfl := endStrand_mem_iff.1 ha
    have hab : L.endPoint a = L.endPoint b := (endStrand_mem_iff.1 hb).symm
    have hab' : a ≠ b := fun e => hne (e ▸ rfl)
    obtain ⟨h, rfl⟩ : ∃ h, officialHeight L h = η :=
      ⟨fun i => η (memberEquiv _ i), funext fun x => congrArg η (Equiv.apply_symm_apply _ x)⟩
    obtain ⟨h', rfl⟩ : ∃ h', officialHeight L h' = η' :=
      ⟨fun i => η' (memberEquiv _ i), funext fun x => congrArg η' (Equiv.apply_symm_apply _ x)⟩
    obtain ⟨H, E⟩ := isAdmissible_iff.1 A
    have hσ : ∀ z, L.endPoint (Equiv.swap a b z) = L.endPoint z := fun z => by
      rw [Equiv.swap_apply_def]
      split_ifs with h1 h2
      · rw [h1, hab]
      · rw [h2, hab]
      · rfl
    obtain ⟨h₂, r₂, H₂, e₂⟩ := exists_isLiftHeight_perm hS H (Equiv.swap a b) hσ
    have E : ∀ x y : L.ends, L.endPoint x = L.endPoint y →
        (h y.1.1 (endParam y.1.2) ≤ h x.1.1 (endParam x.1.2) ↔
          L.height y.1.1 (endParam y.1.2) ≤ L.height x.1.1 (endParam x.1.2)) := fun x y e =>
      E _ (CurveDiagram.isArc_of_mem_ends x) _ _ (CurveDiagram.isArc_of_mem_ends y) _ e
    have hO := over_exchangeStrands_iff H₂ ha hb fun x y e => by
      rw [e₂, e₂]
      exact E _ _ ((hσ x).trans (e.trans (hσ y).symm))
    have A₂ : IsAdmissible (toMulticurveLink (withHeights H₂)) (officialHeight (withHeights H₂) h')
        r' := ⟨A'.1, A'.2.1, fun x y hxy => A'.2.2 x y ((hO x y).2 hxy)⟩
    obtain ⟨H₃, E₃⟩ := isAdmissible_iff.1 A₂
    have H' := (isLiftHeight_withHeights_iff H₂).1 H₃
    have hw : ∀ z : L.ends, (withHeights H₂).height z.1.1 (endParam z.1.2) =
        h (Equiv.swap a b z).1.1 (endParam (Equiv.swap a b z).1.2) := fun z =>
      (height_withHeights H₂ (endParam_mem_params z)).trans (e₂ z)
    obtain ⟨h1, h2, h3, h4⟩ := (exchange_order_iff (e := L.endPoint)
      (g := fun z => h' z.1.1 (endParam z.1.2)) (k := fun z => h z.1.1 (endParam z.1.2)) hab hab'
      (apply_end_ne H') (apply_end_ne H)).2 ⟨(E a b hab).2 (over_endStrand_iff.1 hov).2,
        fun z hz hza hzb => by
          have := hnb _ (endStrand_mem_iff.2 hz) ((endStrand_injective L).ne hza)
            ((endStrand_injective L).ne hzb)
          rw [over_endStrand_iff, over_endStrand_iff, and_iff_right hz,
            and_iff_right (hz.trans hab)] at this
          exact (E z a hz).trans (this.trans (E z b (hz.trans hab)).symm),
        fun x y e => (E₃ _ (CurveDiagram.isArc_of_mem_ends x) _ _
          (CurveDiagram.isArc_of_mem_ends y) _ e).trans
            (iff_of_eq (congrArg₂ (· ≤ ·) (hw y) (hw x)))⟩
    have key := hex L h' h r' r H' H a b (Link.mem_inversions.2
      ⟨⟨hab, (isClockwiseFrom_endStrand_iff hS a b).1 hcw⟩, h1⟩) h2 h3 h4
    have e1 : liftedTangle (toMulticurveLink L) isTotallyDisconnected_marked hbd A =
      liftTangle hS H := liftedTangle_eq hS H A
    have e2 : liftedTangle (exchangeStrands (toMulticurveLink L) ha hb) isTotallyDisconnected_marked
        hbd A' = liftTangle hS H' := (Subtype.ext rfl).trans (liftedTangle_eq hS H₃ A₂)
    rw [Canon.MarkedSurface.liftClass, Canon.MarkedSurface.liftClass] at key
    rw [e1, e2, key, smul_smul, Units.mul_inv, one_smul]
  · intro hex L h h' r r' H H' a b hab hnb hlt hkeep
    obtain ⟨⟨hp, hf⟩, hl⟩ := Link.mem_inversions.1 hab
    have hne : a ≠ b := fun e => by simp [e] at hl
    obtain ⟨h1, h2, h3⟩ := (exchange_order_iff (e := L.endPoint)
      (g := fun z => h z.1.1 (endParam z.1.2)) (k := fun z => h' z.1.1 (endParam z.1.2)) hp hne
      (apply_end_ne H) (apply_end_ne H')).1 ⟨hl, hnb, hlt, hkeep⟩
    have HL := (isLiftHeight_withHeights_iff H').2 H
    have ha := (endStrand_mem_iff (L := withHeights H') (a := a)).2 rfl
    have hb := (endStrand_mem_iff (L := withHeights H') (a := b)).2 hp.symm
    have hw : ∀ z : L.ends, (withHeights H').height z.1.1 (endParam z.1.2) =
        h' z.1.1 (endParam z.1.2) := fun z => height_withHeights H' (endParam_mem_params z)
    have hO := over_exchangeStrands_iff HL ha hb fun x y e =>
      (h3 x y e).trans (iff_of_eq (congrArg₂ (· ≤ ·) (hw _).symm (hw _).symm))
    have A : IsAdmissible (exchangeStrands (toMulticurveLink (withHeights H')) ha hb)
        (officialHeight (withHeights HL) h) r := by
      have A := isAdmissible_withHeights HL
      exact ⟨A.1, A.2.1, fun x y hxy => A.2.2 x y ((hO x y).1 hxy)⟩
    have key := hex (toMulticurveLink (withHeights H')) (exists_toMulticurveLink_eq_iff.1 ⟨_, rfl⟩)
      (mem_boundary_iff hS _) _ _ _ ha hb (CurveDiagram.endPoint_mem_marked a)
      (fun e => hne (endStrand_injective (withHeights H') e))
      (over_endStrand_iff.2 ⟨hp, (hw b).trans_le (h1.trans_eq (hw a).symm)⟩)
      (fun x hx hxa hxb => by
        obtain ⟨z, rfl⟩ := exists_endStrand_eq (CurveDiagram.endPoint_mem_marked a) hx
        have hz := endStrand_mem_iff.1 hx
        refine over_endStrand_iff.trans (Iff.trans ?_ over_endStrand_iff.symm)
        refine and_congr (iff_of_true hz (hz.trans hp)) ?_
        refine (iff_of_eq (congrArg₂ (· ≤ ·) (hw a) (hw z))).trans
          ((h2 z hz (fun e => hxa (e ▸ rfl)) fun e => hxb (e ▸ rfl)).trans ?_)
        exact iff_of_eq (congrArg₂ (· ≤ ·) (hw b).symm (hw z).symm))
      ((isClockwiseFrom_endStrand_iff hS (L := withHeights H') a b).2 hf)
      _ _ _ _ (isAdmissible_withHeights H') A
    have e : liftTangle hS H = liftedTangle (exchangeStrands (toMulticurveLink (withHeights H'))
        ha hb) isTotallyDisconnected_marked (mem_boundary_iff hS (withHeights H')) A :=
      (liftTangle_eq hS HL).trans (Subtype.ext rfl)
    rw [← liftTangle_eq hS H', ← e] at key
    rw [Canon.MarkedSurface.liftClass, Canon.MarkedSurface.liftClass, key, smul_smul,
      Units.inv_mul, one_smul]

end Published2.Links.MarkedSkein
