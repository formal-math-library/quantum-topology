/-
Vertical bands over the curves of a multicurve form a tangle.
-/
import Canon.Lemmas.Skein.VerticalArcParam
import Canon.Lemmas.Skein.VerticalBandFamily
import Canon.Skein.MulticurveLink

/-!
# Vertical bands over a multicurve

The curves of a transverse multicurve are given heights which differ, at every point where two
strands meet, by more than the width of a band.  The vertical bands over the curves at these
heights then form a tangle of the marked surface.

## Main results

* `Published2.MulticurveBands.isTangleParam`: the bands parametrise a tangle.
* `Published2.MulticurveBands.bandSystemSet_eq`, `Published2.MulticurveBands.bandEnds_eq`: the
  points of the bands and of their ends.
-/

open Set
open scoped Manifold ContDiff

namespace Published2.MulticurveBands

open Skein Skein.HomotopicMulticurves

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {M : Set S} {X : Multiset (MarkedCurve I S M)}

/-- A function of period one takes the same value at a parameter and at its fractional part. -/
theorem apply_normParam {α : Type*} {f : ℝ → α} {loop : Bool}
    (hf : loop = true → Function.Periodic f 1) (t : ℝ) :
    f (MulticurveLink.normParam loop t) = f t := by
  cases loop
  · rfl
  · have h := (hf rfl).sub_int_mul_eq ⌊t⌋ (x := t)
    rw [mul_one] at h
    exact h

open Classical in
/-- Every parameter of a curve gives a strand. -/
theorem strandAt_mem (x : X) {t : ℝ} (ht : t ∈ MarkedCurve.domain x.1.loop) :
    MulticurveLink.strandAt x t ∈ multicurveStrands X (x.1.toFun t) := by
  refine ⟨?_, apply_normParam x.1.2.1 t⟩
  show MulticurveLink.normParam x.1.loop t ∈ MarkedCurve.params x.1.loop
  cases h : x.1.loop
  · rw [h] at ht
    exact ht
  · exact ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩

open Classical in
/-- Let the heights `η` of two different strands through one point differ by more than `2 r`.
Then two parameters at which curves of the multicurve pass through one point are the same point
of one curve, or the heights there differ by more than `2 r`. -/
theorem eq_or_lt {η : X → ℝ → ℝ} {r : ℝ}
    (hp : ∀ x, x.1.loop = true → Function.Periodic (η x) 1)
    (hsep : ∀ p, ∀ a ∈ multicurveStrands X p, ∀ b ∈ multicurveStrands X p, a ≠ b →
      r + r < |η a.1 a.2 - η b.1 b.2|) {x y : X} {s t : ℝ}
    (hs : s ∈ MarkedCurve.domain x.1.loop) (ht : t ∈ MarkedCurve.domain y.1.loop)
    (he : x.1.toFun s = y.1.toFun t) :
    (x = y ∧ MulticurveLink.normParam x.1.loop s = MulticurveLink.normParam x.1.loop t) ∨
      r + r < |η x s - η y t| := by
  have ha := strandAt_mem x hs
  have hb := strandAt_mem y ht
  rw [← he] at hb
  have hηx : η x (MulticurveLink.normParam x.1.loop s) = η x s := apply_normParam (hp x) s
  have hηy : η y (MulticurveLink.normParam y.1.loop t) = η y t := apply_normParam (hp y) t
  by_cases hab : MulticurveLink.strandAt x s = MulticurveLink.strandAt y t
  · obtain ⟨rfl, h2⟩ := Prod.ext_iff.1 hab
    exact Or.inl ⟨rfl, h2⟩
  · right
    have := hsep _ _ ha _ hb hab
    simpa only [MulticurveLink.strandAt, hηx, hηy] using this

/-- A point of an arc is marked exactly when it is an end. -/
theorem arc_mem_iff {x : MarkedCurve I S M} (hx : x.loop = false) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : x.toFun t ∈ M ↔ t = 0 ∨ t = 1 := by
  refine ⟨fun hm => ?_, ?_⟩
  · by_contra hne
    push Not at hne
    exact x.2.2.2.2.2.2 t (Or.inr ⟨lt_of_le_of_ne ht.1 (Ne.symm hne.1),
      lt_of_le_of_ne ht.2 hne.2⟩) hm
  · have := x.2.2.2.2.2.1 hx
    rintro (rfl | rfl)
    exacts [this.1, this.2]

section Bands

variable {n m : ℕ}

open Classical in
/-- **The vertical bands over a multicurve form a tangle.**  The marked points are isolated, and
the curves meet the boundary of the surface exactly in the marked points.  The heights are smooth
along every curve, and separate the strands by more than the width `2 r` of a band.  Then the
bands, the loops and the arcs being numbered by `e` and `f`, parametrise a tangle. -/
theorem isTangleParam (hM : IsTotallyDisconnected M)
    (hX : ∀ c ∈ X, ∀ t, c.toFun t ∈ I.boundary S ↔ c.toFun t ∈ M) {η : X → ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (hη : ∀ x, ContDiffOn ℝ ∞ (η x) (MarkedCurve.domain x.1.loop))
    (hp : ∀ x, x.1.loop = true → Function.Periodic (η x) 1)
    (hsep : ∀ p, ∀ a ∈ multicurveStrands X p, ∀ b ∈ multicurveStrands X p, a ≠ b →
      r + r < |η a.1 a.2 - η b.1 b.2|)
    (e : Fin n ≃ {x : X // x.1.loop = true}) (f : Fin m ≃ {x : X // x.1.loop = false}) :
    IsTangleParam I M (fun i => verticalBand (e i).1.1.toFun (η (e i).1) r)
      fun j => verticalBand (f j).1.1.toFun (η (f j).1) r := by
  have hmem : ∀ x : X, x.1 ∈ X := fun x => Multiset.coe_mem
  have hfD : ∀ j, MarkedCurve.domain (f j).1.1.loop = Icc (0 : ℝ) 1 := fun j => by
    rw [(f j).2]
    rfl
  have heD : ∀ i, MarkedCurve.domain (e i).1.1.loop = univ := fun i => by
    rw [(e i).2]
    rfl
  have hfM : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ((f j).1.1.toFun t ∈ M ↔ t = 0 ∨ t = 1) :=
    fun j t ht => arc_mem_iff (f j).2 ht
  refine isTangleParam_verticalArcs ?_ ?_ ?_ ?_ ?_ (fun _ => hr) ?_ ?_ ?_ ?_
  · refine isBandFamily_verticalBand (fun _ => hr) (fun i => ?_) (fun i => ?_)
      (fun i => (e i).1.1.2.1 (e i).2) (fun i => hp _ (e i).2) (fun i t => ?_)
      (fun i j s t hst => ?_) fun i t => ?_
    · exact contMDiffOn_univ.1 (heD i ▸ (e i).1.1.2.2.2.1)
    · exact contDiffOn_univ.1 (heD i ▸ hη (e i).1)
    · have := (e i).1.1.2.2.2.2.1 t ((heD i).symm ▸ mem_univ t)
      change mfderivWithin _ _ _ (MarkedCurve.domain (e i).1.1.loop) t ≠ 0 at this
      rw [heD i, mfderivWithin_univ] at this
      exact this
    · refine (eq_or_lt hp hsep ((heD i).symm ▸ mem_univ s) ((heD j).symm ▸ mem_univ t)
        hst).imp_left ?_
      rintro ⟨hij, hst⟩
      refine ⟨e.injective (Subtype.ext hij), ?_⟩
      rw [(e i).2] at hst
      obtain ⟨k, hk⟩ := Int.fract_eq_fract.1 (hst : Int.fract s = Int.fract t)
      exact ⟨-k, by push_cast; linarith⟩
    · refine (I.isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb => ?_
      exact (e i).1.1.2.2.2.2.2.2 t (Or.inl (e i).2) ((hX _ (hmem _) t).1 hb)
  · rw [disjoint_left]
    rintro _ ⟨i, s, t, ht, rfl⟩ hq
    obtain ⟨j, ⟨u, v⟩, hu, he⟩ := mem_iUnion.1 hq
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
    rcases eq_or_lt hp hsep ((hfD j).symm ▸ hu.1) ((heD i).symm ▸ mem_univ s) h1 with
      ⟨hji, -⟩ | hlt
    · have := (f j).2
      rw [hji, (e i).2] at this
      exact Bool.false_ne_true this.symm
    · exact absurd (abs_sub_le_of_verticalArc_eq hr.le hr.le hu.2 (abs_le.1 ht) h2) (not_le.2 hlt)
  · exact fun j => hfD j ▸ (f j).1.1.2.2.2.1
  · intro j t ht
    have := (f j).1.1.2.2.2.2.1 t ((hfD j).symm ▸ ht)
    change mfderivWithin _ _ _ (MarkedCurve.domain (f j).1.1.loop) t ≠ 0 at this
    rwa [hfD j] at this
  · exact fun j => hfD j ▸ hη (f j).1
  · intro i j s hs t ht hst
    refine (eq_or_lt hp hsep ((hfD i).symm ▸ hs) ((hfD j).symm ▸ ht) hst).imp_left ?_
    rintro ⟨hij, hst⟩
    rw [(f i).2] at hst
    exact ⟨f.injective (Subtype.ext hij), hst⟩
  · exact fun j t ht => (hX _ (hmem _) t).trans (hfM j t ht)
  · exact fun j => ⟨(hfM j 0 (left_mem_Icc.2 zero_le_one)).2 (Or.inl rfl),
      (hfM j 1 (right_mem_Icc.2 zero_le_one)).2 (Or.inr rfl)⟩
  · intro i j s hs t ht hst
    have hs' : s ∈ Icc (0 : ℝ) 1 := by
      rcases hs with rfl | rfl <;> simp
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      rcases ht with rfl | rfl <;> simp
    have he : (f i).1.1.toFun s = (f j).1.1.toFun t := by
      refine hM _ (connectedComponentIn_subset M _) isPreconnected_connectedComponentIn
        (mem_connectedComponentIn ((hfM i s hs').2 hs)) ?_
      rw [hst]
      exact mem_connectedComponentIn ((hfM j t ht').2 ht)
    refine (eq_or_lt hp hsep ((hfD i).symm ▸ hs') ((hfD j).symm ▸ ht') he).imp_left ?_
    rintro ⟨hij, hst⟩
    rw [(f i).2] at hst
    exact ⟨f.injective (Subtype.ext hij), hst⟩

open Classical in
/-- The points of the bands over a multicurve, the loops and the arcs being numbered. -/
theorem bandSystemSet_eq (η : X → ℝ → ℝ) (r : ℝ) (e : Fin n ≃ {x : X // x.1.loop = true})
    (f : Fin m ≃ {x : X // x.1.loop = false}) :
    bandSystemSet (fun i => verticalBand (e i).1.1.toFun (η (e i).1) r)
      (fun j => verticalBand (f j).1.1.toFun (η (f j).1) r) =
      ⋃ x : X, verticalBand x.1.toFun (η x) r '' (MarkedCurve.domain x.1.loop ×ˢ Icc (-1) 1) := by
  have hfD : ∀ j, MarkedCurve.domain (f j).1.1.loop = Icc (0 : ℝ) 1 := fun j => by
    rw [(f j).2]
    rfl
  have heD : ∀ i, MarkedCurve.domain (e i).1.1.loop = univ := fun i => by
    rw [(e i).2]
    rfl
  ext q
  constructor
  · rintro (⟨i, t, v, hv, rfl⟩ | hq)
    · exact mem_iUnion.2 ⟨(e i).1, (t, v), ⟨(heD i).symm ▸ mem_univ t, abs_le.1 hv⟩, rfl⟩
    · obtain ⟨j, ⟨t, v⟩, ht, rfl⟩ := mem_iUnion.1 hq
      exact mem_iUnion.2 ⟨(f j).1, (t, v), ⟨(hfD j).symm ▸ ht.1, ht.2⟩, rfl⟩
  · intro hq
    obtain ⟨x, ⟨t, v⟩, ht, rfl⟩ := mem_iUnion.1 hq
    cases hx : x.1.loop
    · refine Or.inr (mem_iUnion.2 ⟨f.symm ⟨x, hx⟩, (t, v), ⟨?_, ht.2⟩, ?_⟩)
      · have := ht.1
        rw [hx] at this
        exact this
      · exact congrArg (fun z : {x : X // x.1.loop = false} =>
          verticalBand z.1.1.toFun (η z.1) r (t, v)) (f.apply_symm_apply ⟨x, hx⟩)
    · exact Or.inl ⟨e.symm ⟨x, hx⟩, t, v, abs_le.2 ht.2,
        congrArg (fun z : {x : X // x.1.loop = true} =>
          verticalBand z.1.1.toFun (η z.1) r (t, v)) (e.apply_symm_apply ⟨x, hx⟩)⟩

open Classical in
/-- The ends of the bands over a multicurve are the points of the bands over the marked points. -/
theorem bandEnds_eq (η : X → ℝ → ℝ) (r : ℝ) (f : Fin m ≃ {x : X // x.1.loop = false}) :
    bandEnds (fun j => verticalBand (f j).1.1.toFun (η (f j).1) r) (fun _ _ => ()) () =
      (⋃ x : X, verticalBand x.1.toFun (η x) r '' (MarkedCurve.domain x.1.loop ×ˢ Icc (-1) 1)) ∩
        Prod.fst ⁻¹' M := by
  have hfD : ∀ j, MarkedCurve.domain (f j).1.1.loop = Icc (0 : ℝ) 1 := fun j => by
    rw [(f j).2]
    rfl
  ext q
  constructor
  · rintro ⟨j, v, hv, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
    · exact ⟨mem_iUnion.2 ⟨(f j).1, (0, v), ⟨(hfD j).symm ▸ left_mem_Icc.2 zero_le_one, hv⟩, rfl⟩,
        (arc_mem_iff (f j).2 (left_mem_Icc.2 zero_le_one)).2 (Or.inl rfl)⟩
    · exact ⟨mem_iUnion.2 ⟨(f j).1, (1, v), ⟨(hfD j).symm ▸ right_mem_Icc.2 zero_le_one, hv⟩, rfl⟩,
        (arc_mem_iff (f j).2 (right_mem_Icc.2 zero_le_one)).2 (Or.inr rfl)⟩
  · rintro ⟨hq, hqM⟩
    obtain ⟨x, ⟨t, v⟩, ht, rfl⟩ := mem_iUnion.1 hq
    have hx : x.1.loop = false := by
      by_contra hne
      exact x.1.2.2.2.2.2.2 t (Or.inl (Bool.eq_true_of_not_eq_false hne)) hqM
    have ht1 : t ∈ Icc (0 : ℝ) 1 := by
      have := ht.1
      rw [hx] at this
      exact this
    refine ⟨f.symm ⟨x, hx⟩, v, ht.2, ?_⟩
    simp only [Equiv.apply_symm_apply, true_and]
    exact ((arc_mem_iff hx ht1).1 hqM).imp (fun h => by rw [h]) fun h => by rw [h]

end Bands

end Published2.MulticurveBands
