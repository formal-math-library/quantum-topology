import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.BentPush
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Drawing.PushedLoop
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Drawing.RimField

/-!
# The pairing of a change of stems

Side paths to the circles that start as the stems do give, with the arcs back to the ends of the
stems and the stems reversed, closed loops.  The averaged pairing of this cycle with the stems,
less that of the new paths with the arcs, is minus the sum of the turns of the drawn loops about
the centres of the left sides, for every push transverse to the circles.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.CutDrawing.isSidePath_stem`: the stems are
  side paths.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.CutDrawing.eventually_crossCount_side`: the
  pushed counts.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.CutDrawing.pairing_change_stems`: **the
  pairing**. -/

noncomputable section

open Set Filter FloerAnalysis FloerAnalysis.IND FloerAnalysis.Increment
  FloerAnalysis.TransverseField HeegaardFloer HeegaardFloer.CurveFamily

open scoped Manifold ContDiff Topology Real ComplexConjugate

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {n : ℕ} {z : S} {D : Set S} {a : Fin n → Circle → S} {σ : S → ℂ} {stem : Fin n → ℝ → S}
  {β : Fin n → ℝ}

namespace CutDrawing

variable {C : CutDrawing z D a σ stem β} {i j : Fin n} {γ δ Y : ℝ → S} {Φ : ℝ → S → S} {V : S → ℂ}
  {ς s : ℝ} {W : Set S}

omit [RiemannSurface S] [Nonempty S] in
/-- The stems are side paths. -/
theorem isSidePath_stem (C : CutDrawing z D a σ stem β) (hc : Continuous (stem i))
    (h0 : stem i 0 = z) : C.IsSidePath i (stem i) := by
  have e : ∀ t ∈ Icc (0 : ℝ) 1, C.track i t = stem i t := C.track_eq i
  refine ⟨hc, h0, ?_, fun t ht => e t ⟨ht.1.le, ht.2.le⟩ ▸ C.track_mem i t ht, ?_⟩
  · rw [← e 1 ⟨zero_le_one, le_rfl⟩, C.track_one]
    exact mem_range_self _
  · filter_upwards [C.track_side i, Ioo_mem_nhdsLT zero_lt_one] with t ht ht'
    rwa [← e t ⟨ht'.1.le, ht'.2.le⟩]

omit [RiemannSurface S] [Nonempty S] in
/-- The drawing goes to infinity at the start of the stems. -/
theorem tendsto_stem_atTop (C : CutDrawing z D a σ stem β) (j : Fin n) :
    Tendsto (fun t => ‖C.draw (stem j t)‖) (𝓝[>] 0) atTop := by
  refine (C.track_far j).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  rw [C.track_eq j ⟨ht.1.le, ht.2.le⟩]

omit [RiemannSurface S] [Nonempty S] in
/-- A side path meets the circles only at its end. -/
theorem IsSidePath.notMem_of_ne (h : C.IsSidePath j Y) (ha : IsCurveFamily a)
    (hz : z ∉ ⋃ k, range (a k)) (hij : i ≠ j) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Y t ∉ range (a i) := by
  rcases ht.1.eq_or_lt with rfl | h0
  · exact fun hh => hz (h.start ▸ mem_iUnion.2 ⟨i, hh⟩)
  rcases h.mem_or ⟨h0, ht.2⟩ with hh | hh
  · exact fun hh' => notMem_cutDomain_of_mem_range hh' hh
  · exact fun hh' => (ha.disjoint hij).notMem_of_mem_left hh' hh

omit [RiemannSurface S] [Nonempty S] in
/-- A side path is drawn to the rim at its end. -/
theorem IsSidePath.tendsto_rim (h : C.IsSidePath j Y) :
    Tendsto (fun t => ‖C.draw (Y t) - C.centre (sideA j)‖) (𝓝[<] 1) (𝓝 (C.radius (sideA j))) := by
  have hmem := (C.range_subset j h.end_mem).1
  have hc : ContinuousAt (fun t => ‖C.sideMap (sideA j) (Y t) - C.centre (sideA j)‖) 1 :=
    ((((C.sideMap_smooth _).continuousOn.continuousAt
      ((C.isOpen_sideSet _).mem_nhds hmem)).comp h.continuous.continuousAt).sub
        continuousAt_const).norm
  have he : ‖C.sideMap (sideA j) (Y 1) - C.centre (sideA j)‖ = C.radius (sideA j) :=
    (C.sideA_rim j _ hmem).2 h.end_mem
  refine Tendsto.congr' ?_ (he ▸ hc.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [h.side] with t ht
  rw [(C.sideMap_eq _ _ ht.1 ht.2).2]

/-- The data of one pushed loop: the new path and the stem agree near their start and are pushed
apart, with the arc, from their ends. -/
structure IsPushedLoop (C : CutDrawing z D a σ stem β) (Φ : ℝ → S → S) (s : ℝ) (W : Set S)
    (i : Fin n) (γ : ℝ → S) (θ u₀ : ℝ) : Prop where
  /-- The new path. -/
  side : C.IsSidePath i γ
  /-- The stem. -/
  side_stem : C.IsSidePath i (stem i)
  /-- The new end. -/
  end_eq : γ 1 = a i (Circle.exp θ)
  /-- A time inside the interval. -/
  mem_Ioo : u₀ ∈ Ioo (0 : ℝ) 1
  /-- The common start. -/
  eqOn : EqOn γ (stem i) (Icc 0 u₀)
  /-- The new path is pushed apart. -/
  pushable : IsPushablePath Φ s W γ
  /-- The stem is pushed apart. -/
  pushable_stem : IsPushablePath Φ s W (stem i)
  /-- The arc is pushed apart. -/
  pushable_arc : IsPushablePath Φ s W (arc (a i) θ (β i))

variable {θ u₀ : ℝ}

omit [RiemannSurface S] [Nonempty S] in
/-- The new path is drawn from infinity. -/
theorem IsPushedLoop.tendsto_atTop (h : IsPushedLoop C Φ s W i γ θ u₀) :
    Tendsto (fun t => ‖C.draw (γ t)‖) (𝓝[>] 0) atTop := by
  refine (C.tendsto_stem_atTop i).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT h.mem_Ioo.1] with t ht
  rw [h.eqOn ⟨ht.1.le, ht.2.le⟩]

/-- **The pushed counts of a path with a loop**: at both signs if it goes to another circle, and
at the sign of the left side in any case, they are the turns about the centre of its side; there
the arc crosses neither of the other two pieces. -/
theorem eventually_crossCount_side (hΦ : IsPush Φ V) (ha : IsCurveFamily a)
    (hz : z ∉ ⋃ k, range (a k)) (hs : s ≠ 0)
    (hV : ∀ t, 0 < ς * (conj (velocity (a i) t) * V (a i t)).im)
    (hl : IsPushedLoop C Φ s W i γ θ u₀) (hY : C.IsSidePath j Y) (hYp : IsPushablePath Φ s W Y)
    (hYfar : Tendsto (fun t => ‖C.draw (Y t)‖) (𝓝[>] 0) atTop) :
    ∀ᶠ u in 𝓝[≠] (0 : ℝ), i ≠ j ∨ 0 < u * ς →
      ((FloerTheory.AbsoluteGrading.crossCount (Φ u) Y γ + FloerTheory.AbsoluteGrading.crossCount (Φ u)
          Y (arc (a i) θ (β i)) -
          FloerTheory.AbsoluteGrading.crossCount (Φ u) Y (stem i) : ℤ) : ℝ) * (2 * π) =
        C.loopAngle i γ u₀ θ (C.centre (sideA j)) ∧
      (0 < u * ς → FloerTheory.AbsoluteGrading.crossCount (Φ u) (arc (a i) θ (β i)) γ = 0 ∧
        FloerTheory.AbsoluteGrading.crossCount (Φ u) (arc (a i) θ (β i)) (stem i) = 0) := by
  obtain ⟨hγ, hδ, hγ1, hu₀, heq, hγp, hδp, hAp⟩ := hl
  set A := arc (a i) θ (β i)
  have hac : ∀ k, Continuous (a k) := ha.continuous
  set Cs : Set S := ⋃ k, range (a k)
  have hCs : IsClosed Cs := isClosed_iUnion_of_finite fun k => (isCompact_range (hac k)).isClosed
  set K := γ '' Icc 0 1 ∪ stem i '' Icc 0 1 ∪ range (a i)
  have hKc : IsCompact K := ((isCompact_Icc.image hγ.continuous).union
    (isCompact_Icc.image hδ.continuous)).union (isCompact_range (hac i))
  have hzc : z ∉ range (a i) := fun h => hz (mem_iUnion.2 ⟨i, h⟩)
  have hKC : K ∩ Cs ⊆ range (a i) := by
    have key : ∀ {X : ℝ → S}, C.IsSidePath i X → ∀ t ∈ Icc (0 : ℝ) 1, X t ∈ Cs →
        X t ∈ range (a i) := fun {X} hX t ht hh => by
      rcases ht.1.eq_or_lt with rfl | h0
      · exact absurd (hX.start ▸ hh) hz
      · exact (hX.mem_or ⟨h0, ht.2⟩).resolve_left fun h => h (Or.inr hh)
    rintro _ ⟨(⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | hx, hh⟩
    exacts [key hγ t ht hh, key hδ t ht hh, hx]
  have hrad : ∀ x ∈ range (a i), ∃ w : ℂ,
      w = (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (C.sideMap (sideA i)) x : ℂ →L[ℝ] ℂ) (V x) ∧
        0 < ς * (conj (C.sideMap (sideA i) x - C.centre (sideA i)) * w).re := by
    rintro _ ⟨t, rfl⟩
    exact C.exists_radial ha i t (hV t)
  have hς : ς ≠ 0 := left_ne_zero_of_mul (hV 1).ne'
  have hzW : z ∈ W := hγ.start ▸ hγp.start_mem
  have hapart : ∀ᶠ u in 𝓝[≠] (0 : ℝ), ∀ x ∈ K, Φ u x ≠ z := by
    have hcirc : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ x ∈ range (a i), Φ u x ≠ z := by
      refine (isCompact_range (hac i)).eventually_forall_of_forall_eventually fun x hx => ?_
      exact (isOpen_ne_fun hΦ.continuous continuous_const).mem_nhds (x := ((0 : ℝ), x))
        (show Φ 0 x ≠ z from by rw [hΦ.apply_zero]; exact fun e => hzc (e ▸ hx))
    filter_upwards [hcirc.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
      ((continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually
        (Iic_mem_nhds (abs_pos.2 hs))).filter_mono nhdsWithin_le_nhds] with u h1 (hu : u ≠ 0) hus
    rintro _ ((⟨t, -, rfl⟩ | ⟨t, -, rfl⟩) | hx)
    exacts [((hγp.mono hus).apart.ne hΦ.apply_zero hu le_rfl hzW (mem_range_self t)).symm,
      ((hδp.mono hus).apart.ne hΦ.apply_zero hu le_rfl hzW (mem_range_self t)).symm, h1 _ hx]
  set F : Set S := if i = j then ∅ else Y '' Icc 0 1 with hFd
  have hF : IsClosed F := by
    rw [hFd]
    split_ifs
    exacts [isClosed_empty, (isCompact_Icc.image hY.continuous).isClosed]
  have hAF : Disjoint (range (a i)) F := by
    rw [hFd]
    split_ifs with h
    · exact disjoint_empty _
    · exact Set.disjoint_right.2 fun x ⟨t, ht, e⟩ => e ▸ hY.notMem_of_ne ha hz h ht
  obtain ⟨L, hL, hev⟩ := exists_bentPush (U := C.sideSet (sideA i)) (c := C.centre (sideA i))
    (r := C.radius (sideA i)) hΦ hCs hKc (isCompact_range (hac i)) hF hzc hAF hKC
    (C.isOpen_sideSet _) (C.sideMap_smooth _) hς
    (fun x hx hr hxC => (C.sideMap_eq _ x hx hr).1 (Or.inr hxC))
    (fun x hx => ⟨(C.range_subset i hx.2).1, by
      filter_upwards [hγ.eventually_radius_le hz hx.2, hδ.eventually_radius_le hz hx.2]
        with y h1 h2
      rintro ((h | h) | h)
      exacts [h1 h, h2 h, C.radius_le_of_mem_range h], hrad x hx.2⟩) hapart
  have hδ1 : stem i 1 = a i (Circle.exp (β i)) := by
    rw [← C.track_eq i ⟨zero_le_one, le_rfl⟩, C.track_one]
  have hturn := C.eventually_closedTurns_pushed hΦ hac hz hγ hδ hγ1 hδ1 hu₀ heq hL hrad (sideA j)
  have eangle : C.loopAngle i γ u₀ θ (C.centre (sideA j)) =
      (increment (fun t => C.sideDrawn i (γ t) - C.centre (sideA j)) u₀ 1).im +
        (increment (fun x => C.sideMap (sideA i) (a i (Circle.exp x)) - C.centre (sideA j)) θ
          (β i)).im -
        (increment (fun t => C.sideDrawn i (stem i t) - C.centre (sideA j)) u₀ 1).im := by
    rw [loopAngle, increment_congr (f := fun t => C.sideDrawn i (C.track i t) - C.centre (sideA j))
      (g := fun t => C.sideDrawn i (stem i t) - C.centre (sideA j)) fun t ht => by
        rw [uIcc_of_le hu₀.2.le] at ht
        simp only [C.track_eq i ⟨hu₀.1.le.trans ht.1, ht.2⟩]]
  filter_upwards [hev, hturn.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
    ((continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually
      (Iic_mem_nhds (abs_pos.2 hs))).filter_mono nhdsWithin_le_nhds]
    with u ⟨τ, hτ, hτu, hτL, hτK, hτσ, hτF⟩ hT (hu : u ≠ 0) hus hcase
  set f := fun x => Φ (τ x) x
  have hf : Continuous f := hΦ.continuous.comp (hτ.prodMk continuous_id)
  have hmK : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ K ∧ A t ∈ K ∧ stem i t ∈ K := fun t ht =>
    ⟨Or.inl (Or.inl ⟨t, ht, rfl⟩), Or.inr (mem_range_self _), Or.inl (Or.inr ⟨t, ht, rfl⟩)⟩
  have hfO : ∀ t ∈ Icc (0 : ℝ) 1, f (γ t) ∈ cutDomain z a ∧ f (A t) ∈ cutDomain z a ∧
      f (stem i t) ∈ cutDomain z a := fun t ht =>
    ⟨hτK _ (hmK t ht).1, hτK _ (hmK t ht).2.1, hτK _ (hmK t ht).2.2⟩
  have hY0 : Y 0 ∉ cutDomain z a := fun h => h (Or.inl hY.start)
  have hY1 : Y 1 ∉ cutDomain z a := notMem_cutDomain_of_mem_range hY.end_mem
  have hoff : ∀ x, τ x ≠ u → ∀ r ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      Y t ≠ Φ ((1 - r) * u + r * τ x) x := fun x hx r hr t ht => by
    rcases hcase with h | h
    · exact hτF x hx r hr _ (by rw [hFd, if_neg h]; exact ⟨t, ht, rfl⟩)
    · exact absurd (hτσ h x) hx
  have hends : ∀ {X : ℝ → S}, IsPushablePath Φ s W X →
      (∀ t ∈ Icc (0 : ℝ) 1, f (X t) ∈ cutDomain z a) → EndsApart Y (f ∘ X) 0 1 0 1 := by
    intro X hX hXO
    refine endsApart_iff.2 ⟨fun t ht => ?_, fun t ht =>
      ⟨fun e => hY0 (e ▸ hXO t ht), fun e => hY1 (e ▸ hXO t ht)⟩⟩
    obtain ⟨b₁, b₂⟩ := endsApart_iff.1 (endsApart_push hΦ hu (hYp.mono hus) (hX.mono hus))
    constructor
    · by_cases e : τ (X 0) = u
      · simpa [f, e] using (b₁ t ht).1
      · simpa [f] using hoff _ e 1 ⟨zero_le_one, le_rfl⟩ t ht
    · by_cases e : τ (X 1) = u
      · simpa [f, e] using (b₁ t ht).2
      · simpa [f] using hoff _ e 1 ⟨zero_le_one, le_rfl⟩ t ht
  have hbend : ∀ {X : ℝ → S}, IsPushablePath Φ s W X →
      FloerTheory.AbsoluteGrading.crossCount f Y X = FloerTheory.AbsoluteGrading.crossCount (Φ
          u) Y X := fun {X} hX =>
    crossCount_bend hΦ hτ hX.continuous hY.continuous
      (endsApart_push hΦ hu (hYp.mono hus) (hX.mono hus))
      fun x _ hx t ht r hr => hoff _ hx r hr t ht
  have hclose : IsClosedCurve (f ∘ γ) (f ∘ A) (f ∘ stem i) :=
    ⟨(hf.comp hγ.continuous).continuousOn, (hf.comp hAp.continuous).continuousOn,
      (hf.comp hδ.continuous).continuousOn, congrArg f (hγ.start.trans hδ.start.symm),
      congrArg f ((arc_zero _ _ _).trans hγ1.symm), congrArg f ((arc_one _ _ _).trans hδ1.symm)⟩
  have key := crossCount_closing (isOpen_cutDomain hac) C.smooth C.preserves C.injOn hf hγ.continuous
    hAp.continuous hδ.continuous hclose hfO hY.continuous hY.mem hY0 hY1
    (hends hγp fun t ht => (hfO t ht).1) (hends hAp fun t ht => (hfO t ht).2.1)
    (hends hδp fun t ht => (hfO t ht).2.2) hYfar hY.tendsto_rim
    fun x hx => C.radius_lt_draw hx (sideA j)
  rw [hbend hγp, hbend hAp, hbend hδp] at key
  refine ⟨?_, fun hpos => ?_⟩
  · rw [eangle, ← hT τ hτ hτu hτL hτK]
    have := congrArg Complex.im key
    simpa [Function.comp_def, f] using this
  · have hzero : ∀ {X : ℝ → S}, Continuous X → (∀ t ∈ Icc (0 : ℝ) 1, f (X t) ∈ cutDomain z a) →
        FloerTheory.AbsoluteGrading.crossCount (Φ u) A X = 0 := fun {X} hX hXO => by
      rw [FloerTheory.AbsoluteGrading.crossCount, pairIncrement_eq_zero hAp.continuous
          ((continuous_push hΦ u).comp hX)
        fun p hp e => notMem_cutDomain_of_mem_range (mem_range_self (Circle.exp _)) (by
          rw [uIcc_of_le zero_le_one] at hp
          have h := hXO p.2 hp.2
          simp only [f, hτσ hpos] at h
          simp only [A, arc, Function.comp_apply] at e
          rw [← e] at h
          exact h)]
      simp
    exact ⟨hzero hγ.continuous fun t ht => (hfO t ht).1,
      hzero hδ.continuous fun t ht => (hfO t ht).2.2⟩

/-- A side path and the arcs of another circle do not cross at small times. -/
theorem eventually_crossCount_eq_zero_of_ne (hΦ : IsPush Φ V) (ha : IsCurveFamily a)
    (hz : z ∉ ⋃ k, range (a k)) (hY : C.IsSidePath j Y) (hij : i ≠ j) (p q : ℝ) :
    ∀ᶠ u in 𝓝 (0 : ℝ), FloerTheory.AbsoluteGrading.crossCount (Φ u) Y (arc (a i) p q) = 0 := by
  have hev : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set Circle),
      Y z.1 ≠ Φ u (a i z.2) := by
    refine (isCompact_Icc.prod isCompact_univ).eventually_forall_of_forall_eventually fun w hw => ?_
    exact (isOpen_ne_fun (hY.continuous.comp (continuous_fst.comp continuous_snd))
      (hΦ.continuous.comp (continuous_fst.prodMk ((ha.continuous i).comp
        (continuous_snd.comp continuous_snd))))).mem_nhds (x := ((0 : ℝ), w))
      (show Y w.1 ≠ Φ 0 (a i w.2) from by
        rw [hΦ.apply_zero]
        exact fun e => hY.notMem_of_ne ha hz hij hw.1 ⟨w.2, e.symm⟩)
  filter_upwards [hev] with u hu
  have hAc : Continuous (arc (a i) p q) :=
    (ha.continuous i).comp (Circle.exp.continuous.comp (by fun_prop))
  rw [FloerTheory.AbsoluteGrading.crossCount, pairIncrement_eq_zero hY.continuous
      ((continuous_push hΦ u).comp hAc)
    fun w hw => hu (w.1, Circle.exp (p + w.2 * (q - p)))
      ⟨uIcc_of_le (zero_le_one (α := ℝ)) ▸ hw.1, mem_univ _⟩]
  simp

variable {γs : Fin n → ℝ → S} {θs u₀s ςs : Fin n → ℝ}

/-- **The pairing of a change of stems** is minus the sum of the angles of the drawn loops about
the centres of the left sides, over a full turn. -/
theorem pairing_change_stems (hΦ : IsPush Φ V) (ha : IsCurveFamily a)
    (hz : z ∉ ⋃ k, range (a k)) (hs : s ≠ 0)
    (hV : ∀ i t, 0 < ςs i * (conj (velocity (a i) t) * V (a i t)).im)
    (hl : ∀ i, IsPushedLoop C Φ s W i (γs i) (θs i) (u₀s i))
    (hself : ∀ i, ∀ᶠ u in 𝓝[≠] (0 : ℝ),
      FloerTheory.AbsoluteGrading.crossCount (Φ u) (γs i) (γs
          i) = FloerTheory.AbsoluteGrading.crossCount (Φ u) (stem i) (stem i)) :
    ((pairing Φ s (∑ i, Finsupp.single (γs i) 1 + arcs a θs β - ∑ i, Finsupp.single (stem i) 1)
          (∑ i, Finsupp.single (stem i) 1) -
        pairing Φ s (∑ i, Finsupp.single (γs i) 1) (arcs a θs β) : ℚ) : ℝ) * (2 * π) =
      -∑ i, ∑ j, C.loopAngle i (γs i) (u₀s i) (θs i) (C.centre (sideA j)) := by
  set A : Fin n → ℝ → S := fun i => arc (a i) (θs i) (β i)
  have hneg : Tendsto (fun u : ℝ => -u) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_neg (G := ℝ)).tendsto' 0 0 neg_zero).mono_left
      nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun u hu => neg_ne_zero.2 hu⟩
  have e₁ := eventually_all.2 fun i => eventually_all.2 fun j =>
    eventually_crossCount_side hΦ ha hz hs (hV i) (hl i) (hl j).side_stem (hl j).pushable_stem
      (C.tendsto_stem_atTop j)
  have e₂ := eventually_all.2 fun i =>
    eventually_crossCount_side hΦ ha hz hs (hV i) (hl i) (hl i).side (hl i).pushable
      (hl i).tendsto_atTop
  have e₃ : ∀ᶠ u in 𝓝[≠] (0 : ℝ), ∀ i j, i ≠ j →
      FloerTheory.AbsoluteGrading.crossCount (Φ u) (γs j) (A
          i) = 0 := eventually_all.2 fun i => eventually_all.2 fun j => by
    by_cases h : i = j
    · exact Eventually.of_forall fun u hne => absurd h hne
    · exact ((eventually_crossCount_eq_zero_of_ne hΦ ha hz (hl j).side h (θs i) (β i)).filter_mono
        nhdsWithin_le_nhds).mono fun u hu _ => hu
  have hsmall : ∀ᶠ u in 𝓝[≠] (0 : ℝ), |u| ≤ |s| :=
    ((continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually
      (Iic_mem_nhds (abs_pos.2 hs))).filter_mono nhdsWithin_le_nhds
  have ev := e₁.and (e₂.and (e₃.and (eventually_all.2 hself)))
  obtain ⟨u, ⟨⟨f₁, f₂, f₃, f₄⟩, g₁, g₂, g₃, g₄⟩, hus, (hu : u ≠ 0)⟩ :=
    ((ev.and (hneg.eventually ev)).and (hsmall.and self_mem_nhdsWithin)).exists
  have hγ : ∀ i, IsPushablePath Φ u W (γs i) := fun i => (hl i).pushable.mono hus
  have hA : ∀ i, IsPushablePath Φ u W (A i) := fun i => (hl i).pushable_arc.mono hus
  have hδ : ∀ i, IsPushablePath Φ u W (stem i) := fun i => (hl i).pushable_stem.mono hus
  -- one pair of a loop and a stem
  have term : ∀ i j, ((pairWeight Φ u (γs i) (stem j) + pairWeight Φ u (A i) (stem j) -
        pairWeight Φ u (stem i) (stem j) - pairWeight Φ u (γs j) (A i) : ℚ) : ℝ) * (2 * π) =
      -C.loopAngle i (γs i) (u₀s i) (θs i) (C.centre (sideA j)) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have one : ∀ v, |v| = |u| → 0 < v * ςs i →
          ((pairWeight Φ v (γs i) (stem i) + pairWeight Φ v (A i) (stem i) +
            pairWeight Φ v (A i) (γs i) : ℚ) : ℝ) * (2 * π) =
          -C.loopAngle i (γs i) (u₀s i) (θs i) (C.centre (sideA i)) := fun v hv hvς => by
        have hv0 : v ≠ 0 := left_ne_zero_of_mul hvς.ne'
        obtain ⟨h1, hz0⟩ : _ ∧ _ := by
          rcases abs_eq_abs.1 hv with rfl | rfl
          exacts [f₁ i i (Or.inr hvς), g₁ i i (Or.inr hvς)]
        obtain ⟨h2, -⟩ : _ ∧ _ := by
          rcases abs_eq_abs.1 hv with rfl | rfl
          exacts [f₂ i (Or.inr hvς), g₂ i (Or.inr hvς)]
        have hse : FloerTheory.AbsoluteGrading.crossCount (Φ v) (γs i) (γs
            i) = FloerTheory.AbsoluteGrading.crossCount (Φ v) (stem i) (stem i) := by
          rcases abs_eq_abs.1 hv with rfl | rfl
          exacts [f₄ i, g₄ i]
        rw [pairWeight_closing_self hΦ hv0 ((hγ i).mono hv.le) ((hA i).mono hv.le)
          ((hδ i).mono hv.le) (hz0 hvς).1 (hz0 hvς).2 hse rfl
          (Int.cast_injective (α := ℝ) (mul_right_cancel₀ Real.two_pi_pos.ne' (h2.trans h1.symm)))]
        push_cast
        push_cast at h1
        linarith
      have hself0 : pairWeight Φ u (stem i) (stem i) = 0 := by
        have := FloerTheory.AbsoluteGrading.crossCount_swap hΦ hu (hδ i) (hδ i)
        rw [pairWeight, this]
        push_cast
        ring
      have hsw : pairWeight Φ u (γs i) (A i) = -pairWeight Φ u (A i) (γs i) := by
        rw [pairWeight, pairWeight, FloerTheory.AbsoluteGrading.crossCount_swap hΦ hu (hγ i) (hA i),
          FloerTheory.AbsoluteGrading.crossCount_swap hΦ (neg_ne_zero.2 hu) (hγ i).neg (hA
              i).neg, neg_neg]
        push_cast
        ring
      have hsym : ∀ X Y : ℝ → S, pairWeight Φ (-u) X Y = pairWeight Φ u X Y := fun X Y => by
        rw [pairWeight, pairWeight, neg_neg, add_comm]
      rw [hself0, hsw, sub_zero, sub_neg_eq_add]
      rcases lt_or_gt_of_ne (mul_ne_zero hu (left_ne_zero_of_mul (hV i 1).ne')) with h | h
      · simpa [hsym] using one (-u) (abs_neg u) (by linarith)
      · exact one u rfl h
    · have h0 : pairWeight Φ u (γs j) (A i) = 0 := by
        simp [pairWeight, f₃ i j hij, g₃ i j hij]
      have h1 := (f₁ i j (Or.inl hij)).1
      have h1' := (g₁ i j (Or.inl hij)).1
      rw [h0, sub_zero, pairWeight_closing hΦ hu (hγ i) (hA i) (hδ i) (hδ j) fun v hv => by
        rcases abs_eq_abs.1 hv with rfl | rfl
        exacts [rfl, Int.cast_injective (α := ℝ)
          (mul_right_cancel₀ Real.two_pi_pos.ne' (h1'.trans h1.symm))]]
      push_cast
      push_cast at h1
      linarith
  have hPγ : IsPushable Φ s W (∑ i, Finsupp.single (γs i) 1) :=
    IsPushable.sum _ fun i _ => isPushable_single (hl i).pushable 1
  have hPA : IsPushable Φ s W (arcs a θs β) :=
    IsPushable.sum _ fun i _ => isPushable_single (hl i).pushable_arc 1
  have hPδ : IsPushable Φ s W (∑ i, Finsupp.single (stem i) 1) :=
    IsPushable.sum _ fun i _ => isPushable_single (hl i).pushable_stem 1
  rw [← pairing_time_eq hΦ hs hu hus ((hPγ.add hPA).sub hPδ) hPδ,
    ← pairing_time_eq hΦ hs hu hus hPγ hPA]
  calc _ = ((∑ i, ∑ j, (pairWeight Φ u (γs i) (stem j) + pairWeight Φ u (A i) (stem j) -
        pairWeight Φ u (stem i) (stem j) - pairWeight Φ u (γs j) (A i)) : ℚ) : ℝ) * (2 * π) := by
        congr 2
        simp only [arcs, map_add, map_sub, map_sum, LinearMap.coe_sum, Finset.sum_apply,
          LinearMap.add_apply, LinearMap.sub_apply, pairing_single_single, one_mul, A,
          Finset.sum_add_distrib, Finset.sum_sub_distrib]
        rw [Finset.sum_comm (f := fun i j => pairWeight Φ u (γs i) (stem j)),
          Finset.sum_comm (f := fun i j => pairWeight Φ u (arc (a i) (θs i) (β i)) (stem j)),
          Finset.sum_comm (f := fun i j => pairWeight Φ u (stem i) (stem j))]
    _ = _ := by
        rw [Rat.cast_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Rat.cast_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => term i j

end CutDrawing

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

end
