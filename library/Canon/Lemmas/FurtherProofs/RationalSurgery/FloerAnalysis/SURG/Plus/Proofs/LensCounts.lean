/-
The lenses of a nice table are counted oddly for generic paths.
-/
import Canon.Lemmas.FloerAnalysis.BP.PolygonDifferential
import Canon.Lemmas.FloerAnalysis.NICE.Proofs.Assembly
import Canon.Lemmas.FloerAnalysis.NICE.Proofs.ModelOrbit
import Canon.Lemmas.FloerAnalysis.NICE.Proofs.Parity
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Plus.LensOperators

/-!
# The counts of lenses

Let every domain that avoids the basepoint vanish on the marked regions of a table of lenses.  Then
index at most zero forces the zero domain, so parities do not depend on the path, a lens with a
closed disc as closure is a bigon, and for generic paths the discs with the domain of a lens from
a tuple to its flip are odd in number.

## Main results

* `FloerAnalysis.Isotopy.LensTable.holdsForGenericPath_oddLenses_of_flat`: the counts.
-/

open Set Function Manifold3 HeegaardFloer HeegaardFloer.CurveFamily
open FloerAnalysis.Degeneration (Disc)
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Isotopy.LensTable

open _root_.FloerAnalysis _root_.FloerAnalysis.Isotopy _root_.FloerAnalysis.Isotopy.LensTable
open FurtherProofs.RationalSurgery

section Corners

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {a b : Fin d → Set S}
  {W : Set S} {ι C : Type*} {T : RegionTable a b W (ι × Bool) C} {e : ι × Bool → C}

/-- The values of one lens on the bands. -/
theorem pairValue_single [DecidableEq ι] (i j : ι) (s : Bool) :
    pairValue (Pi.single (i, s) (1 : ℤ) : ι × Bool → ℤ) j = if j = i then 1 else 0 := by
  cases s <;> by_cases hj : j = i <;> simp [pairValue, hj]

/-- A lens has the corners of a tuple and its flip. -/
theorem hasCorners_spread_single [DecidableEq ι] (hinj : Injective e)
    (he : ∀ c j, T.quarter (e c) j = (lensQuarter c.2 j).map (Prod.mk c.1))
    (hne : ∀ c ∉ range e, ∀ j, T.quarter c j = none) {y x : SymmetricProductSpace S d} {i : ι}
    (s : Bool) (hflip : IsFlip T e y x i) :
    DomainBoundary.HasCorners (curveUnion a) (curveUnion b) (T.spread (Pi.single (i, s) 1))
      y x := by
  classical
  intro p hp
  obtain ⟨c, hc⟩ := T.crossing.surjective ⟨p, hp⟩
  obtain rfl : (T.crossing c : S) = p := congrArg Subtype.val hc
  refine ⟨T.chart c, T.straightening c, T.axes c, ?_⟩
  rw [T.alternatingSum_eq]
  have hcount := hflip c
  by_cases hcr : c ∈ range e
  · obtain ⟨⟨j, r⟩, rfl⟩ := hcr
    rw [(quarterValue_sums he _ (j, r)).1, pairValue_single]
    simp only [hinj.eq_iff, Prod.mk.injEq] at hcount
    by_cases hj : j = i
    · subst hj
      cases r <;> simp at hcount ⊢ <;> omega
    · simp only [hj, false_and, if_false, mul_zero, add_zero] at hcount ⊢
      omega
  · simp only [RegionTable.quarterValue, hne c hcr, Option.elim_none, sub_self, add_zero]
    rw [if_neg fun h => hcr ⟨_, h.symm⟩, if_neg fun h => hcr ⟨_, h.symm⟩] at hcount
    omega

end Corners

/-- Discs of index one with one domain, counted as orbits over the classes with that domain. -/
theorem odd_natCard_discs {D : PointedDiagram} {y x : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) y.1 x.1}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1) {f : D.Surface → ℤ}
    (hφ : FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    {J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
    (hodd : Odd (⋃ (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) y.1 x.1)
        (_ : FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f),
      unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) y.1 x.1 ψ).ncard) :
    Odd (Nat.card {t : Disc D.lower D.upper J y x //
      FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) t.1.1 f}) := by
  rw [← Nat.card_coe_set_eq] at hodd
  let F : {t : Disc D.lower D.upper J y x //
      FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) t.1.1 f} →
      ↥(⋃ (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) y.1 x.1)
        (_ : FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f),
        unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) y.1 x.1 ψ) :=
    fun t => ⟨t.1.2.1, mem_iUnion₂.2 ⟨t.1.1.1, t.2, t.1.2.2⟩⟩
  rwa [← Nat.card_eq_of_bijective F ?_] at hodd
  constructor
  · rintro ⟨⟨⟨ψ, hψ⟩, O, hO⟩, h₁⟩ ⟨⟨⟨ψ', hψ'⟩, O', hO'⟩, h₂⟩ hOO
    obtain rfl : O = O' := congrArg Subtype.val hOO
    obtain rfl := eq_of_mem_unparametrizedModuli hO hO'
    rfl
  · rintro ⟨O, hO⟩
    obtain ⟨ψ, hψ, hO'⟩ := mem_iUnion₂.1 hO
    refine ⟨⟨⟨⟨ψ, ?_⟩, O, hO'⟩, hψ⟩, rfl⟩
    obtain ⟨ν, hν, -⟩ := TR.existsUnique_isMaslovIndex (D := D) (x := y) (y := x) ψ
    obtain rfl : ν = 1 := (D.isMaslovIndex_eq_of_eqOn hμ hν hφ hψ fun p _ => rfl).symm
    exact hν

variable {D : PointedDiagram} {W : Set D.Surface} {ι C : Type*} [Fintype ι]

section Flat

variable {T : RegionTable (range ∘ D.lower) (range ∘ D.upper) W (ι × Bool) C} {e : ι × Bool → C}
  (hinj : Injective e)
  (he : ∀ c j, T.quarter (e c) j = (lensQuarter c.2 j).map (Prod.mk c.1))
  (hne : ∀ c ∉ range e, ∀ j, T.quarter c j = none)
  (hk : D.k = 1) (hW : range D.w ⊆ W)
  (hflat : ∀ (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) f,
    FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f → (∀ m, f (D.w m) =
        0) → ∀ p ∈ W, f p = 0)
  (hchoice : ∀ x : D.Generator, IsBandChoice T e x.1)

omit [Fintype ι] in
include hinj he hne hchoice in
/-- **A lens with a closed disc as closure is a bigon.** -/
theorem isPolygonDomain_single [DecidableEq ι]
    (hclosed : ∀ n, Nonempty (closure (T.region n) ≃ₜ Metric.closedBall (0 : ℂ) 1))
    {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1} {n : ι × Bool}
    (hφ : FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ (T.spread (Pi.single n 1))) :
    IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 x.1 y.1 (T.spread (Pi.single n 1)) := by
  classical
  obtain ⟨i, t⟩ := n
  set v : ι × Bool → ℤ := Pi.single (i, t) 1 with hv
  have h01 : ∀ p, T.spread v p = 0 ∨ T.spread v p = 1 := fun p => by
    rw [RegionTable.spread]
    split_ifs with h
    · rw [hv, Pi.single_apply]
      split_ifs <;> simp
    · simp
  have hone : {p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) | T.spread v p = 1} =
      T.region (i, t) := by
    ext p
    refine ⟨fun ⟨_, h⟩ => ?_, fun h => ⟨RegionTable.mem_offCurves (T.region_mem _) h, ?_⟩⟩
    · rw [RegionTable.spread] at h
      split_ifs at h with hp
      · rw [hv, Pi.single_apply] at h
        split_ifs at h with e
        · exact e ▸ hp.choose_spec
        · exact absurd h zero_ne_one
      · exact absurd h zero_ne_one
    · rw [T.spread_apply _ h, hv, Pi.single_eq_same]
  have hsum : ∀ c, ∑ j, T.quarterValue v c j = if c = e (i, true) ∨ c =
    e (i, false) then 1 else 0 :=
    fun c => by
    by_cases hc : c ∈ range e
    · obtain ⟨⟨j, r⟩, rfl⟩ := hc
      rw [(quarterValue_sums he v (j, r)).2, hv, pairValue_single]
      simp only [hinj.eq_iff, Prod.mk.injEq]
      cases r <;> simp
    · rw [if_neg fun h => hc (h.elim (fun e => ⟨_, e.symm⟩) fun e => ⟨_, e.symm⟩)]
      simp [RegionTable.quarterValue, hne c hc]
  have hmeas : ∀ p, IsCrossing (range ∘ D.lower) (range ∘ D.upper) p →
      ∃ c, (T.crossing c : D.Surface) = p ∧ pointMeasureAt (range ∘ D.lower) (range ∘ D.upper)
        (T.spread v) p = if c = e (i, true) ∨ c = e (i, false) then 1 / 4 else 0 := fun p hp => by
    obtain ⟨c, hc⟩ : ∃ c, (T.crossing c : D.Surface) = p :=
      ⟨T.crossingEquiv.symm ⟨p, hp⟩, congrArg Subtype.val (T.crossingEquiv.apply_symm_apply
        ⟨p, hp⟩)⟩
    refine ⟨c, hc, ?_⟩
    rw [← hc, T.pointMeasureAt_eq, hsum]
    split_ifs <;> simp
  refine ⟨⟨φ, hφ⟩, fun p _ => h01 p, hone ▸ hclosed _, ?_, fun p hp h34 => ?_,
    fun p hp hint => ?_⟩
  · rw [show {p | IsCrossing (range ∘ D.lower) (range ∘ D.upper) p ∧
        pointMeasureAt (range ∘ D.lower) (range ∘ D.upper) (T.spread v) p = 1 / 4} =
      {(T.crossing (e (i, true)) : D.Surface), (T.crossing (e (i, false)) : D.Surface)} from ?_,
      encard_pair fun h => by simpa using hinj (T.crossing.injective (Subtype.ext h))]
    · rfl
    ext p
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hp, h⟩
      obtain ⟨c, rfl, hc⟩ := hmeas p hp
      rw [hc] at h
      split_ifs at h with hcase
      · exact hcase.imp (congrArg fun c => (T.crossing c : D.Surface))
          (congrArg fun c => (T.crossing c : D.Surface))
      · norm_num at h
    · rintro (rfl | rfl) <;> refine ⟨T.isCrossing _, ?_⟩ <;>
        rw [T.pointMeasureAt_eq, hsum] <;> simp
  · obtain ⟨c, -, hc⟩ := hmeas p hp
    rw [hc] at h34
    split_ifs at h34 <;> norm_num at h34
  · -- a crossing inside would have the lens in all four quarters
    obtain ⟨c, rfl⟩ : ∃ c, (T.crossing c : D.Surface) = p :=
      hp.elim (fun h => (hchoice x).1 p h) fun h => (hchoice y).1 p h
    rw [hone] at hint
    obtain ⟨j, hj⟩ : ∃ j, T.quarter c j = none := by
      by_cases hc : c ∈ range e
      · obtain ⟨⟨k, r⟩, rfl⟩ := hc
        exact ⟨if r then 1 else 0, by rw [he]; cases r <;> rfl⟩
      · exact ⟨0, hne c hc 0⟩
    have h0 : (0 : ℂ) ∈ closure (sector j) := by
      set p₀ : ℂ := ⟨(-1) ^ ((j.val + 1) / 2) / 4, (-1) ^ (j.val / 2) / 4⟩ with hp₀
      refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ)) (f := fun r : ℝ => (r : ℂ) * p₀)
        (((Complex.continuous_ofReal.mul continuous_const).tendsto' 0 0 (by simp)).mono_left
          nhdsWithin_le_nhds) ?_
      filter_upwards [Ioo_mem_nhdsGT one_pos] with r hr
      refine (mem_sector_iff j _).2 ⟨?_, ?_, ?_⟩
      · have h1 : ‖p₀‖ ≤ 1 := (Complex.norm_le_abs_re_add_abs_im _).trans (by
          simp [hp₀, abs_div]; norm_num)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
        nlinarith [hr.1, hr.2, norm_nonneg p₀]
      all_goals
        simp only [hp₀, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, add_zero]
        rw [mul_left_comm, ← mul_div_assoc, ← mul_pow]
        norm_num
        exact hr.1
    set Φ := CornerChart.onUniv (T.chart c) with hΦ
    have hΦ0 : (0 : ℂ) ∈ Φ.target := (T.isCrossingChart c).1 ▸ Metric.mem_ball_self one_pos
    have hpc : (T.crossing c : D.Surface) ∈ closure (cornerSet Φ j) := by
      rw [← (T.isCrossingChart c).2.1]
      exact ((continuous_subtype_val.continuousAt.comp
        (Φ.continuousAt_symm hΦ0)).continuousWithinAt).mem_closure_image h0
    obtain ⟨r, hr, hrj⟩ := mem_closure_iff.1 hpc _ isOpen_interior hint
    have hsub := (T.isCrossingChart c).cornerSet_subset j
    rw [← compl_eq_univ_sdiff] at hsub
    have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
    have hopen : IsOpen (offCurves (range ∘ D.lower) (range ∘ D.upper)) :=
      ((isClosed_iUnion_of_finite fun k => (D.isClosed_circles k).1).union
        (isClosed_iUnion_of_finite fun k => (D.isClosed_circles k).2)).isOpen_compl
    obtain ⟨s, hs, hsR⟩ := mem_closure_iff.1 (interior_subset hr) _
      hopen.connectedComponentIn (mem_connectedComponentIn (hsub hrj))
    have hmem : quadrantPoint Φ j ∈ T.region (i, t) := by
      rw [← RegionTable.eq_component (T.region_mem _) hsR, ← connectedComponentIn_eq hs]
      exact ((T.isCrossingChart c).isPreconnected_cornerSet j).subset_connectedComponentIn hrj hsub
        (mem_image_of_mem _ (CornerChart.middle_mem_sector j))
    rw [T.quadrantPoint_mem_region_iff, hj] at hmem
    exact absurd hmem (by simp)

open scoped Classical in
include hinj he hne hk hW hflat hchoice in
/-- **The lenses are counted oddly** also when regions off the bands see no lens but are not
marked, as long as domains that avoid the basepoint vanish there. -/
theorem holdsForGenericPath_oddLenses_of_flat (hd : Nonempty ι → 2 ≤ D.d)
    (hclosed : ∀ n, Nonempty (closure (T.region n) ≃ₜ Metric.closedBall (0 : ℂ) 1))
    (A : AnalyticData D) :
    A.HoldsForGenericPath fun J => ∀ (y x : D.Generator) i s, IsFlip T e y.1 x.1 i →
      Odd (Nat.card {t : Disc D.lower D.upper J y x //
        FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) t.1.1 (T.spread
            (Pi.single (i, s) 1))}) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hflat' : Cells.HasNoFlatDomains D := fun x y φ f μ hf hw hpos hμ hμ0 => by
    obtain ⟨ν, hν, -⟩ := TR.existsUnique_isMaslovIndex (D := D) (x := x) (y := y) φ
    obtain rfl : ν = μ := by exact_mod_cast (D.maslovIndex_eq_measures x y hν hf).trans hμ.symm
    have h0 := eq_zero_of_index_nonpos hinj he hne hk hchoice hν hf (hflat x y φ f hf hw) hpos hμ0
    exact ⟨h0, Cells.eq_of_dartValue_eq_zero hf (funext fun a =>
      h0 _ ((Cells.cellPair D).cornerPoint_mem_off a))⟩
  obtain ⟨G, hG, hdense, hP⟩ := NICE.holdsForGenericPath_counts A hp hp'
    (TR.hasDiscIndex_of_smooth hp hp' (TR.hasSmoothDiscs A))
    (fun x y f _ h => NICE.ncard_eq_one_and_isRegularDisc_of_isEmptyPolygon A hp hp'
      (TR.hasDiscIndex_of_smooth hp hp' (TR.hasSmoothDiscs A)) h)
    (fun J J' hJ hJ' x y φ hw hμ =>
      NICE.finite_and_ncard_mod_two_eq A hflat' hp hp' J J' hJ hJ' x y φ hw hμ)
    (fun x y φ f hf hpos hw hμ => by
      obtain ⟨ν, hν, -⟩ := TR.existsUnique_isMaslovIndex (D := D) (x := x) (y := y) φ
      obtain rfl : ν = 1 := by exact_mod_cast (D.maslovIndex_eq_measures x y hν hf).trans hμ.symm
      obtain ⟨i, s, heq, -⟩ := exists_single_of_index_one hinj he hne hk hchoice hν hf
        (hflat x y φ f hf hw) hpos rfl
      exact Or.inl (BP.isEmptyPolygon_congr heq.symm (isPolygonDomain_single hinj he hne hchoice
        hclosed fun p hp n => heq hp ▸ hf p hp n)))
  refine ⟨G, hG, hdense, fun J hJ y x i s hflip => ?_⟩
  set v : ι × Bool → ℤ := Pi.single (i, s) 1 with hv
  have hcor := hasCorners_spread_single hinj he hne s hflip
  obtain ⟨φ, hφ⟩ := D.exists_isDomain_of_hasCorners (hd ⟨i⟩) y x
    (fun p hp q hq => T.spread_constant v p hp q hq) hcor
  have hzero : ∀ p ∈ W, T.spread v p = 0 := fun p hp => by
    rw [RegionTable.spread, dif_neg]
    rintro ⟨n, hn⟩
    exact disjoint_left.1 (T.disjoint_marked n) hn hp
  have hwf : IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ :=
    (hφ.isWFree_iff D.w_notMem).2 fun m => hzero _ (hW (mem_range_self m))
  obtain ⟨μ, hμ, -⟩ := TR.existsUnique_isMaslovIndex (D := D) (x := y) (y := x) φ
  obtain rfl : μ = 1 := by
    have h := maslovIndex_eq_lowerCount (n := 0) hinj he hne hk (hchoice y) (hchoice x) hμ hφ hzero
    rw [hflip.lowerCount_eq hinj] at h
    push_cast at h
    linarith
  exact odd_natCard_discs hμ hφ ((hP J hJ y x φ hwf hμ).1 _ hφ
    (Or.inl (isPolygonDomain_single hinj he hne hchoice hclosed hφ))).2

end Flat

end FurtherProofs.RationalSurgery.FloerAnalysis.Isotopy.LensTable
