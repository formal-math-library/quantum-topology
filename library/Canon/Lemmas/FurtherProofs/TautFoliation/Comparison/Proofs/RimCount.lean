/-
The region of a basepoint in a rim counts one.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Comparison.Proofs.PointMaps
import Canon.Lemmas.FurtherProofs.TautFoliation.Comparison.Proofs.RegionPolygon
import Canon.Lemmas.FurtherProofs.TautFoliation.Comparison.Rims
import Canon.Lemmas.FurtherProofs.TautFoliation.Polygon.Proofs.Count

/-!
# The count of one step

On a diagram with rims the region of a basepoint is a polygon without curves inside.  So near the
complex structure the operator of the basepoint takes each state once to the state with this
basepoint added.

## Main results

* `FurtherProofs.TautFoliation.Rims.isPolygonDomain`
* `FurtherProofs.TautFoliation.Rims.eventually_pointMap_eq_one`
-/

open Set Filter Topology HeegaardFloer FloerAnalysis FloerAnalysis.Cells
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.TautFoliation.Rims

variable {D : PointedDiagram} {L : Type*} (R : Rims D L)

/-- A short crossing, as a crossing of the diagram. -/
def crossing (b : Bool) (l : L) : (cellPair D).Crossing :=
  ⟨R.point b l, mem_iUnion.2 ⟨_, (R.point_mem b l).1⟩, mem_iUnion.2 ⟨_, (R.point_mem b l).2⟩⟩

/-- The short crossings are different. -/
theorem injective_point : Function.Injective fun x : Bool × L => R.point x.1 x.2 := by
  rintro ⟨b, l⟩ ⟨b', l'⟩ (h : R.point b l = R.point b' l')
  obtain rfl : l = l' := R.low.injective (by
    by_contra hne
    exact disjoint_left.1 (D.lower_disjoint hne) (R.point_mem b l).1 (h ▸ (R.point_mem b' l').1))
  have := R.point_ne l
  cases b <;> cases b' <;> simp_all

/-- At a short crossing the region of the basepoint has one corner. -/
theorem exists_dartValue (b : Bool) (l : L) : ∃ j, ∀ k,
    (cellPair D).dartValue ((baseRegion D (R.disc l)).indicator 1) (R.crossing b l, k) =
      if k = j then 1 else 0 := by
  obtain ⟨e₁, e₂, h₁, h₂, h⟩ := CornerChart.exists_quarterFlip
    (fun q hq r hr => isRegionConstant_indicator (R.disc l) q hq r hr)
    ((cellPair D).isCrossingChart_frame (R.crossing b l))
    (CornerChart.isCrossingChart_onUniv (R.isStraightening b l).target_eq
      (R.isStraightening b l).mem_source (R.isStraightening b l).map_self
      fun z hz => ⟨R.mem_lower_iff b l z hz, R.mem_upper_iff b l z hz⟩)
  refine ⟨CornerChart.quarterFlip e₁ e₂ (cond b 3 2), fun k => (h k).trans ?_⟩
  rw [R.indicator_quadrantPoint]
  have hi := IND.involutive_quarterFlip h₁ h₂
  exact if_congr ⟨fun h => by rw [← h, hi], fun h => by rw [h, hi]⟩ rfl rfl

/-- At the other crossings the region of the basepoint has no corner. -/
theorem dartValue_eq_zero {m : Fin D.k} {p : (cellPair D).Crossing}
    (h : ∀ b l, R.disc l = m → R.crossing b l ≠ p) (k : ZMod 4) :
    (cellPair D).dartValue ((baseRegion D m).indicator 1) (p, k) = 0 := by
  refine indicator_of_notMem (fun hk => ?_) _
  have h1 : (cellPair D).cornerRegion (p, k) = baseRegion D m :=
    (cellPair D).cornerPoint_mem_regionOf_iff.1 hk
  obtain ⟨b, l, hl, hp⟩ :=
    R.exists_eq_point m p (h1 ▸ (cellPair D).mem_closure_cornerRegion (p, k)) p.2
  exact h b l hl (Subtype.ext hp)

include R in
/-- The region of a basepoint has at most one corner at each crossing. -/
theorem eq_of_cornerRegion_eq {m : Fin D.k} {a b : (cellPair D).Dart}
    (ha : (cellPair D).cornerRegion a = baseRegion D m)
    (hb : (cellPair D).cornerRegion b = baseRegion D m) (hab : a.1 = b.1) : a = b := by
  obtain ⟨p, j⟩ := a
  obtain ⟨p', j'⟩ := b
  obtain rfl : p = p' := hab
  have h1 : ∀ {i}, (cellPair D).cornerRegion (p, i) = baseRegion D m →
      (cellPair D).dartValue ((baseRegion D m).indicator 1) (p, i) = 1 := fun h =>
    indicator_of_mem ((cellPair D).cornerPoint_mem_regionOf_iff.2 h) _
  by_cases hex : ∃ b l, R.disc l = m ∧ R.crossing b l = p
  · obtain ⟨b, l, rfl, rfl⟩ := hex
    obtain ⟨i, hi⟩ := R.exists_dartValue b l
    have key : ∀ {k}, (cellPair D).cornerRegion (R.crossing b l, k) = baseRegion D (R.disc l) →
        k = i := fun h => by
      by_contra hk
      have := h1 h
      rw [hi, if_neg hk] at this
      exact zero_ne_one this
    rw [key ha, key hb]
  · push Not at hex
    exact absurd (h1 ha) (by rw [R.dartValue_eq_zero hex]; exact zero_ne_one)

omit R in
/-- The region of a basepoint is where its characteristic function is one. -/
theorem setOf_indicator_eq (m : Fin D.k) :
    {q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) |
      (baseRegion D m).indicator (1 : D.Surface → ℤ) q = 1} = baseRegion D m := by
  ext q
  refine ⟨fun h => ?_, fun h => ⟨connectedComponentIn_subset _ _ h, indicator_of_mem h _⟩⟩
  by_contra hq
  exact zero_ne_one ((indicator_of_notMem hq _).symm.trans h.2)

include R in
/-- The closure of the region of a basepoint is a closed disc without curves inside. -/
theorem nonempty_homeomorph_closure (m : Fin D.k) :
    Nonempty (closure (baseRegion D m) ≃ₜ Metric.closedBall (0 : ℂ) 1) ∧
      interior (closure (baseRegion D m)) ⊆ offCurves (range ∘ D.lower) (range ∘ D.upper) := by
  obtain ⟨l, rfl⟩ := R.surjective_disc m
  obtain ⟨j, hj⟩ := R.exists_dartValue false l
  set e : (cellPair D).Dart := (R.crossing false l, j)
  have he : (cellPair D).cornerRegion e = baseRegion D (R.disc l) := by
    refine (cellPair D).cornerPoint_mem_regionOf_iff.1 ?_
    by_contra h
    have := hj j
    rw [if_pos rfl] at this
    exact zero_ne_one ((indicator_of_notMem h _).symm.trans this)
  rw [← he]
  have hinj : ∀ a b : (cellPair D).Dart, (cellPair D).cornerRegion a = (cellPair D).cornerRegion e →
      (cellPair D).cornerRegion b = (cellPair D).cornerRegion e → a.1 = b.1 → a = b :=
    fun a b ha hb => R.eq_of_cornerRegion_eq (ha.trans he) (hb.trans he)
  have hR : Nonempty ((cellPair D).cornerRegion e ≃ₜ Metric.ball (0 : ℂ) 1) :=
    he ▸ R.nonempty_homeomorph _
  exact ⟨nonempty_homeomorph_closure_regionOf hR hinj, interior_closure_regionOf_subset hR hinj⟩

open Classical in
/-- The mean of the characteristic function at a crossing. -/
theorem pointMeasureAt_indicator (m : Fin D.k) (p : (cellPair D).Crossing) :
    pointMeasureAt (range ∘ D.lower) (range ∘ D.upper) ((baseRegion D m).indicator 1) p =
      if ∃ b l, R.disc l = m ∧ R.crossing b l = p then 1 / 4 else 0 := by
  refine (CurvePair.pointMeasureAt_eq (isRegionConstant_indicator _) p).trans ?_
  split_ifs with h
  · obtain ⟨b, l, rfl, rfl⟩ := h
    obtain ⟨j, hj⟩ := R.exists_dartValue b l
    simp [hj]
  · push Not at h
    simp [R.dartValue_eq_zero h]

/-- **The region of a basepoint is a polygon** between two states. -/
theorem isPolygonDomain (hd : 2 ≤ D.d) {A : Finset (Fin D.k)} {m : Fin D.k} (hm : m ∉ A) :
    IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) {l | R.disc l = m}.ncard (R.state A).1
      (R.state (insert m A)).1 ((baseRegion D m).indicator 1) := by
  classical
  have hL : Finite L := .of_equiv _ R.low.symm
  have hcross : ∀ {p}, IsCrossing (range ∘ D.lower) (range ∘ D.upper) p ↔
      p ∈ (cellPair D).crossings := (cellPair D).isCrossing_iff
  obtain ⟨hclosure, hint⟩ := R.nonempty_homeomorph_closure m
  refine ⟨R.hasDomain_state hd hm, fun p _ => ?_, by rwa [setOf_indicator_eq], ?_, fun p hp => ?_,
    fun p hp h => ?_⟩
  · by_cases hp : p ∈ baseRegion D m
    exacts [.inr (indicator_of_mem hp _), .inl (indicator_of_notMem hp _)]
  · have himg : {p | IsCrossing (range ∘ D.lower) (range ∘ D.upper) p ∧ pointMeasureAt
        (range ∘ D.lower) (range ∘ D.upper) ((baseRegion D m).indicator 1) p = 1 / 4} =
        (fun x : Bool × L => R.point x.1 x.2) '' (univ ×ˢ {l | R.disc l = m}) := by
      ext p
      refine ⟨fun ⟨hp, h⟩ => ?_, ?_⟩
      · rw [R.pointMeasureAt_indicator m ⟨p, hcross.1 hp⟩] at h
        split_ifs at h with hex
        · obtain ⟨b, l, hl, hp⟩ := hex
          exact ⟨(b, l), ⟨mem_univ _, hl⟩, congrArg Subtype.val hp⟩
        · norm_num at h
      · rintro ⟨⟨b, l⟩, ⟨-, hl⟩, rfl⟩
        exact ⟨hcross.2 (R.crossing b l).2,
          (R.pointMeasureAt_indicator m (R.crossing b l)).trans (if_pos ⟨b, l, hl, rfl⟩)⟩
    rw [himg, R.injective_point.injOn.encard_image, encard_prod, ← (toFinite _).cast_ncard_eq,
      ← (toFinite {l | _}).cast_ncard_eq, ncard_univ]
    simp
  · rw [R.pointMeasureAt_indicator m ⟨p, hcross.1 hp⟩]
    split_ifs <;> norm_num
  · rw [setOf_indicator_eq] at h
    have hp' : p ∈ (cellPair D).crossings := hp.elim
      (CurvePair.mem_crossings_of_mem_points (P := cellPair D) (R.state A).2)
      (CurvePair.mem_crossings_of_mem_points (P := cellPair D) (R.state _).2)
    exact (cellPair D).mem_off_iff.1 (hint h) false hp'.1

/-- **The operators of the basepoints along the states**, near the complex structure. -/
theorem eventually_pointMap_eq_one (hadm : D.IsAdmissible) (hd : 2 ≤ D.d) {gr : D.Generator → ℤ}
    (hgr : Link.IsMaslovRule D gr) (T : AnalyticData D) :
    ∀ᶠ (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
      𝓝[{K | T.IsPath K}] complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d),
      ∀ A m, m ∉ A → pointMap D J m (Finsupp.single (R.state A) 1) (R.state (insert m A)) = 1 := by
  have hL : Finite L := .of_equiv _ R.low.symm
  have : Finite ↥(torus (range ∘ D.lower) ∩ torus (range ∘ D.upper)) := D.finite_generator
  refine eventually_all.2 fun A => eventually_all.2 fun m => ?_
  by_cases hm : m ∈ A
  · exact .of_forall fun J h => absurd hm h
  have hpoly := R.isPolygonDomain hd hm
  have hn : 0 < {l | R.disc l = m}.ncard := (ncard_pos (toFinite _)).2 (R.surjective_disc m)
  have hoff := (R.nonempty_homeomorph_closure m).2
  rw [← setOf_indicator_eq] at hoff
  have hw : ∀ i, (baseRegion D m).indicator (1 : D.Surface → ℤ) (D.w i) =
      (Finsupp.single m 1 : Fin D.k →₀ ℕ) i := fun i => by
    have h := sum_indicator_baseRegion {m} (w_mem_baseRegion i)
    rw [Finset.sum_singleton] at h
    rw [h]
    simp [Finsupp.single_apply, eq_comm]
  filter_upwards [eventually_diskCount_eq_one_of_isPolygonDomain T hn hpoly hoff] with J hJ _
  refine ((coefficientMap_single_apply _ _ _).trans
    (Link.coeff_minusDifferential_apply (J := J) hgr _ _ (Finsupp.single m 1))).trans
    (hJ _ (fun φ hφ => ⟨fun μ hμ => ?_, fun i n => ?_⟩) fun φ g hg hpos hQ => ?_)
  · exact (TR.existsUnique_isMaslovIndex φ).unique hμ
      (isMaslovIndex_one_of_isPolygonDomain hn hpoly hoff hφ)
  · exact (hφ _ (D.w_notMem i) n).trans (by rw [hw])
  · refine HasDomain.eqOn_of_nonneg hadm ⟨φ, hg⟩ hpoly.1 hpos
      (fun p _ h => indicator_of_notMem (h m) _) fun i => ?_
    exact ((hQ.2 i _).1 ((hg _ (D.w_notMem i) _).2 rfl)).trans (hw i).symm

end FurtherProofs.TautFoliation.Rims

end
