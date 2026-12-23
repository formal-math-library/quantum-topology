/-
The lenses of the proofs are the thin bigons between two circles of a Heegaard diagram.
-/
import Canon.Lemmas.FloerAnalysis.HS.LensClasses
import Canon.Lemmas.FloerAnalysis.NICE.CellsRegionBoundary
import Canon.Lemmas.Links2.Proofs.FloerAnalysis.DomainCorners
import Canon.Lemmas.Links2.Proofs.HeegaardBigon.RegionDisc
import Canon.Published2.Heegaard.ThinBigon

/-!
# Lenses and thin bigons

The proofs call a region between two circles of a Heegaard diagram a lens when its Euler
characteristic is one and it is a quarter with a given number of a positive chart at each of its two
corners.  The official thin bigons are open discs with two corners, in no order, and come in pairs.

## Main results

* `Published2.Links.HeegaardBigon.xor_isLens_iff`: a region is a lens with the corners `x` and `y`
  in one of the two orders exactly when it is a bigon region with these corners, the only common
  points of the two circles.
* `Published2.Links.HeegaardBigon.isThinBigon_iff`: a region is a thin bigon with the corners `x`
  and `y` exactly when it is such a lens and a second one meets it in the corners only.
* `Published2.Links.HeegaardBigon.isCornerQuarter_iff`: the quarters of a region at a crossing.
-/

open Published2.Heegaard
open Set Filter Metric Topology Manifold3 Complex
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.HeegaardBigon

open FloerAnalysis FloerAnalysis.CornerChart FloerAnalysis.Cells FloerAnalysis.HS
open HeegaardFloer HeegaardFloer.CurveFamily

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-! ### Corners in straightening charts -/

/-- A straightening chart turned by half a turn. -/
theorem isStraightening_neg {p : S} {Ψ : OpenPartialHomeomorph S ℂ} (h : IsStraightening 1 p Ψ) :
    IsStraightening 1 p (Ψ.trans (Homeomorph.neg ℂ).toOpenPartialHomeomorph) := by
  set Ψ' := Ψ.trans (Homeomorph.neg ℂ).toOpenPartialHomeomorph with hΨ'
  have happ : ∀ z, Ψ' z = -Ψ z := fun z => rfl
  have hsrc : Ψ'.source = Ψ.source := by simp [hΨ']
  have hmem : ∀ {w : ℂ}, w ∈ ball (0 : ℂ) 1 → -w ∈ ball (0 : ℂ) 1 := fun {w} hw => by
    simpa using hw
  set L : ℂ →L[ℝ] ℂ := -ContinuousLinearMap.id ℝ ℂ with hL
  have hF : chartAt ℂ p ∘ Ψ'.symm = (chartAt ℂ p ∘ Ψ.symm) ∘ L := rfl
  have hdetL : L.det = 1 := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr, hL]
  refine ⟨?_, hsrc ▸ h.mem_source, by rw [happ, h.map_self, neg_zero], hsrc ▸ h.source_subset,
    ?_, ?_, fun w hw => ?_⟩
  · ext w
    simp [hΨ', h.target_eq]
  · rw [hF]
    exact h.contDiffOn.comp L.contDiff.contDiffOn fun w hw => hmem hw
  · rw [hsrc]
    exact h.contDiffOn_symm.neg
  · have hd : HasFDerivAt (chartAt ℂ p ∘ Ψ.symm) (fderiv ℝ (chartAt ℂ p ∘ Ψ.symm) (L w)) (L w) :=
      ((h.contDiffOn.differentiableOn one_ne_zero).differentiableAt
        (isOpen_ball.mem_nhds (hmem hw))).hasFDerivAt
    rw [hF, (hd.comp w L.hasFDerivAt).fderiv]
    show 0 < LinearMap.det ((fderiv ℝ (chartAt ℂ p ∘ Ψ.symm) (L w) : ℂ →ₗ[ℝ] ℂ) ∘ₗ
      (L : ℂ →ₗ[ℝ] ℂ))
    rw [LinearMap.det_comp]
    have h1 : (0 : ℝ) < L.det := by
      rw [hdetL]
      exact one_pos
    exact mul_pos (h.det_pos _ (hmem hw)) h1

variable [RiemannSurface S] {d : ℕ} (P : CurvePair S d)

/-- In a straightening chart at a crossing a region has the same quarters as in the chosen frame, up
to half a turn. -/
theorem exists_turn {p : P.Crossing} {Ψ : OpenPartialHomeomorph S ℂ}
    (hΨ : IsStraightening 1 (p : S) Ψ)
    (hax : ∀ x ∈ Ψ.source, (x ∈ P.union false ↔ (Ψ x).im = 0) ∧ (x ∈ P.union true ↔ (Ψ x).re = 0))
    (z : S) : ∃ t : ZMod 4, (t = 0 ∨ t = 2) ∧ ∀ k,
      quadrantPoint (onUniv Ψ) k ∈ P.regionOf z ↔ P.cornerRegion (p, k + t) = P.regionOf z := by
  classical
  have hc := isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax
  have hc' := P.isCrossingChart_frame p
  obtain ⟨L, hL, hd⟩ := Published2.Links.Domains.exists_hasFDerivAt_frame P p
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hΨd : HasFDerivAt (fun w => chartAt ℂ (p : S) ((onUniv Ψ).symm w : S))
      (fderiv ℝ (chartAt ℂ (p : S) ∘ Ψ.symm) 0) 0 :=
    ((hΨ.contDiffOn.differentiableOn one_ne_zero).differentiableAt
      (isOpen_ball.mem_nhds h0)).hasFDerivAt
  obtain ⟨r, e, hr, he, hT⟩ :=
    Published2.Domains.exists_equal_signs hc hc' hΨd hL (hΨ.det_pos 0 h0) hd
  set f : S → ℤ := fun x => if x ∈ P.regionOf z then 1 else 0 with hf
  have hfR : P.IsRegionConstant f := by
    intro q hq x hx
    have : x ∈ P.regionOf z ↔ q ∈ P.regionOf z := by
      unfold CurvePair.regionOf at hx ⊢
      refine ⟨fun h => ?_, fun h => connectedComponentIn_eq h ▸ hx⟩
      rw [connectedComponentIn_eq h, ← connectedComponentIn_eq hx]
      exact mem_connectedComponentIn hq
    simp [hf, this]
  have key := apply_quadrantPoint_eq (Published2.Domains.isTwoChain_indicator_iff.1
    ((Published2.Links.Domains.isRegionConstant_iff P f).1 hfR)) hc hc' hr he he hT
  refine ⟨if e = 1 then 0 else 2, by split_ifs <;> simp, fun k => ?_⟩
  have hk := key k
  rw [P.quadrantPoint_frame] at hk
  have hq : quarterFlip e e k = k + if e = 1 then 0 else 2 := by
    rw [quarterFlip, if_pos rfl]
    split_ifs <;> simp
  rw [hq] at hk
  rw [← P.cornerPoint_mem_regionOf_iff]
  by_cases h1 : quadrantPoint (onUniv Ψ) k ∈ P.regionOf z <;>
    by_cases h2 : P.cornerPoint (p, k + if e = 1 then 0 else 2) ∈ P.regionOf z <;>
      simp [hf, h1, h2] at hk ⊢

/-- A region is one quarter of a positive chart at a crossing, with an even or an odd number,
exactly when it has one corner there, with an even or an odd number in the chosen frame. -/
theorem isCornerQuarter_iff {p : P.Crossing} {q : ZMod 4} {z : S} :
    IsCornerQuarter (P.union false) (P.union true) (P.regionOf z) (p : S) q ↔
      ∃ j, endFamily j = endFamily q ∧ ∀ k, P.cornerRegion (p, k) = P.regionOf z ↔ k = j := by
  have hpar : ∀ {j q : ZMod 4}, endFamily j = endFamily q → j = q ∨ j = q + 2 := by decide
  have hpar' : ∀ {q t : ZMod 4}, t = 0 ∨ t = 2 → endFamily (q + t) = endFamily q := by decide
  constructor
  · rintro ⟨Ψ, hΨ, hax, hk⟩
    obtain ⟨t, ht, h⟩ := exists_turn P hΨ hax z
    refine ⟨q + t, hpar' ht, fun k => ?_⟩
    rw [← sub_add_cancel k t, ← h, hk, add_left_inj]
  · rintro ⟨j, hj, h⟩
    obtain ⟨i, θ, hθ⟩ := P.exists_path_eq p.2.1
    obtain ⟨i', φ, hφ⟩ := P.exists_path_eq p.2.2
    obtain ⟨-, -, Ψ, -, -, -, -, hΨ, -, -, -, hax⟩ := exists_straightening_crossing (n := 1)
      one_ne_zero (P.isCurveFamily false) (P.isCurveFamily true) P.crosses
      (P.isCurveFamily false).contMDiff (P.isCurveFamily true).contMDiff (hθ.trans hφ.symm) univ_mem
    change IsStraightening 1 (P.path false i θ) Ψ at hΨ
    change ∀ x ∈ Ψ.source, (x ∈ P.union false ↔ _) ∧ (x ∈ P.union true ↔ _) at hax
    rw [hθ] at hΨ
    obtain ⟨t, ht, hk⟩ := exists_turn P hΨ hax z
    have hcase : j = q + t ∨ j = q + 2 + t := by
      rcases hpar hj with rfl | rfl <;> rcases ht with rfl | rfl <;>
        simp [add_assoc, show (2 + 2 : ZMod 4) = 0 from rfl]
    rcases hcase with rfl | rfl
    · exact ⟨Ψ, hΨ, hax, fun k => by rw [hk, h, add_left_inj]⟩
    · refine ⟨_, isStraightening_neg hΨ, fun x hx => ?_, fun k => ?_⟩
      · have := hax x (by simpa using hx)
        simpa using this
      · have hq : quadrantPoint (onUniv (Ψ.trans (Homeomorph.neg ℂ).toOpenPartialHomeomorph)) k =
            quadrantPoint (onUniv Ψ) (k + 2) := by
          simp only [quadrantPoint, onUniv_symm_apply]
          refine congrArg Ψ.symm ?_
          rcases Manifold3.quarter_cases k with rfl | rfl | rfl | rfl <;>
            simp [show (1 : ZMod 4).val = 1 from rfl, show (2 : ZMod 4).val = 2 from rfl,
              show (3 : ZMod 4).val = 3 from rfl, show (1 + 2 : ZMod 4) = 3 from rfl,
              show (2 + 2 : ZMod 4) = 0 from rfl, show (3 + 2 : ZMod 4) = 1 from rfl]
        rw [hq, hk, h, add_left_inj, add_left_inj]

/-! ### The corners of a region between two circles -/

section

variable {i : Fin d} {z : S} (hcl : closure (P.regionOf z) ⊆
  P.regionOf z ∪ (range (P.curve false i) ∪ range (P.curve true i)))

include hcl in
/-- An edge of a region between two circles lies on one of the two. -/
theorem curveIndex_eq {a : P.Dart} {v : Bool}
    (h : P.cornerRegion (if v = P.forward a then a else (a.1, a.2 - 1)) = P.regionOf z) :
    P.curveIndex a = i := by
  have hl := (P.len_spec a).1
  have ht : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hside := P.side_edge a (u := P.len a * (1 / 2))
    ⟨mul_pos hl ht.1, mul_lt_of_lt_one_right hl ht.2⟩ v
  rw [h] at hside
  have hz : P.cornerPoint (if v = P.forward a then a else (a.1, a.2 - 1)) ∈ P.regionOf z :=
    P.cornerPoint_mem_regionOf_iff.2 h
  have hev := (hside ▸ hz :).2
  have hmem : P.edgePath a (1 / 2) ∈ closure (P.regionOf z) := by
    refine mem_closure_of_tendsto (P.tendsto_sidePoint _ _ _ v) ?_
    have : P.regionOf (P.cornerPoint (if v = P.forward a then a else (a.1, a.2 - 1))) =
      P.regionOf z := h
    rwa [this] at hev
  have hnot : P.edgePath a (1 / 2) ∉ P.regionOf z := fun h' =>
    P.mem_off_iff.1 (connectedComponentIn_subset _ _ h') _ (P.edgePath_mem_union a _)
  have hnc := P.edgePath_not_mem_crossings a ht
  have hon : ∃ c, P.edgePath a (1 / 2) ∈ range (P.curve c i) := by
    rcases (hcl hmem).resolve_left hnot with h' | h'
    exacts [⟨false, h'⟩, ⟨true, h'⟩]
  obtain ⟨c, θ, hθ⟩ := hon
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective θ
  by_cases hc : c = P.family a
  · subst hc
    exact (P.eq_of_path_eq (j := P.curveIndex a) hθ).1.symm
  · refine absurd (P.path_mem_crossings_iff.2 ?_) hnc
    rw [← Bool.eq_not.2 hc]
    exact mem_iUnion.2 ⟨i, Circle.exp θ, hθ⟩

include hcl in
/-- The corners of a region between two circles are common points of the two. -/
theorem corner_mem {e : P.Dart} (he : P.cornerRegion e = P.regionOf z) :
    (e.1 : S) ∈ range (P.curve false i) ∩ range (P.curve true i) := by
  have h1 : P.curveIndex e = i := curveIndex_eq P hcl (v := P.forward e) (by simpa using he)
  have h2 : P.curveIndex (e.1, e.2 + 1) = i :=
    curveIndex_eq P hcl (v := !P.forward (e.1, e.2 + 1)) (by simpa using he)
  have h3 : (e.1 : S) ∈ range (P.curve (P.family e) i) :=
    ⟨_, by have := P.path_angleOf e; rwa [h1] at this⟩
  have h4 : (e.1 : S) ∈ range (P.curve (P.family (e.1, e.2 + 1)) i) :=
    ⟨_, by have := P.path_angleOf (e.1, e.2 + 1); rwa [h2] at this⟩
  have h5 : P.family (e.1, e.2 + 1) = !P.family e := endFamily_add_one e.2
  rw [h5] at h4
  cases hf : P.family e <;> rw [hf] at h3 h4
  exacts [⟨h3, h4⟩, ⟨h4, h3⟩]

end

/-- A disc region with `n` corners in the chosen frames is a polygon region with `n` corners. -/
theorem isPolygonRegion_of_encard {z : S} {n : ℕ} (hz : z ∈ P.off)
    (hd : Nonempty (P.regionOf z ≃ₜ ball (0 : ℂ) 1))
    (hn : {e : P.Dart | P.cornerRegion e = P.regionOf z}.encard = n) :
    IsPolygonRegion univ (P.union false) (P.union true) n (P.regionOf z) := by
  refine ⟨⟨z, ⟨mem_univ z, hz⟩, by rw [← compl_eq_univ_sdiff]; rfl⟩, hd,
    fun p => onUniv (P.frame p).chart, fun p => P.isCrossingChart_frame p, ?_⟩
  rw [← hn]
  refine congrArg Set.encard (Set.ext fun (e : P.Dart) => ?_)
  have hset : cornerSet (onUniv (P.frame e.1).chart) e.2 = P.quarter e := by
    rw [cornerSet, CurvePair.quarter]
    rfl
  show cornerSet (onUniv (P.frame e.1).chart) e.2 ⊆ P.regionOf z ↔ P.cornerRegion e = P.regionOf z
  rw [hset]
  exact ⟨fun h => P.cornerPoint_mem_regionOf_iff.1 (h (P.cornerPoint_mem_quarter e)),
    fun h => h ▸ P.quarter_subset_cornerRegion e⟩

/-- The corners of a bigon region with two different corner points: they have numbers of different
parity, and the boundary of the region consists of the edges that start there. -/
theorem exists_corners [CompactSpace S] {z : S} {x y : P.Crossing} (hxy : x ≠ y)
    (h : IsPolygonRegion univ (P.union false) (P.union true) 2 (P.regionOf z))
    (hx : (x : S) ∈ closure (P.regionOf z)) (hy : (y : S) ∈ closure (P.regionOf z)) :
    ∃ j k, {e : P.Dart | P.cornerRegion e = P.regionOf z} = {(x, j), (y, k)} ∧
      endFamily k = (!endFamily j) ∧
      frontier (P.regionOf z) ⊆ range (P.edgePath (x, j)) ∪ range (P.edgePath (y, k)) := by
  obtain ⟨j, hj⟩ := P.exists_corner_of_mem_frontier hx
  obtain ⟨k, hk⟩ := P.exists_corner_of_mem_frontier hy
  have hne : ((x, j) : P.Dart) ≠ (y, k) := fun h => hxy (congrArg Prod.fst h)
  have hset : {e : P.Dart | P.cornerRegion e = P.regionOf z} = {(x, j), (y, k)} := by
    refine (Set.eq_of_subset_of_ncard_le ?_ ?_).symm
    · rintro e (rfl | rfl)
      exacts [hj, hk]
    · rw [P.ncard_of_isPolygonRegion h, ncard_pair hne]
  have hdisc : Nonempty (P.regionOf z ≃ₜ ball (0 : ℂ) 1) := h.2.1
  have hnext : P.dartMap.next (x, j) = (y, k) := by
    have hmem : P.dartMap.next (x, j) ∈ ({(x, j), (y, k)} : Set P.Dart) := by
      rw [← hset]
      exact (P.cornerRegion_next _).trans hj
    refine hmem.resolve_left fun hfix => hne ?_
    exact ((P.sameCycle_of_isDisc hdisc hj hk).eq_of_left hfix)
  refine ⟨j, k, hset, ?_, ?_⟩
  · have h1 := (P.flipDart_spec (x, j)).1
    rw [P.dartMap_next] at hnext
    have h2 : (P.flipDart (x, j)).2 = k + 1 := eq_add_of_sub_eq (congrArg Prod.snd hnext)
    have h3 : endFamily (k + 1) = endFamily j := h2 ▸ h1
    rw [endFamily_add_one] at h3
    rw [← h3, Bool.not_not]
  · rw [← hj] at hdisc
    rw [← hj, P.frontier_cornerRegion hdisc]
    refine iUnion₂_subset fun a ha => ?_
    have : a ∈ ({(x, j), (y, k)} : Set P.Dart) := by
      rw [← hset]
      exact (P.cornerRegion_eq_of_mem_face ha).trans hj
    rcases this with rfl | rfl
    exacts [(image_subset_range _ _).trans subset_union_left,
      (image_subset_range _ _).trans subset_union_right]

/-! ### Lenses and thin bigons -/

variable {D : PointedDiagram} {i : Fin D.d} {x y : D.Surface} {R : Set D.Surface}

/-- A lens is a bigon region with the same corners. -/
theorem isPolygonRegion_of_isLens (h : IsLens D i R x y) :
    IsPolygonRegion univ (circleSet D.lower) (circleSet D.upper) 2 R ∧ {x, y} ⊆ closure R := by
  set P := cellPair D
  obtain ⟨z, hz, rfl⟩ : ∃ z ∈ P.off, P.regionOf z = R := h.mem_regions
  have hmem : ∀ {p : D.Surface}, p ∈ ({x, y} : Set D.Surface) → p ∈ P.crossings := fun {p} hp => by
    rw [← h.inter_eq] at hp
    exact ⟨mem_iUnion.2 ⟨i, hp.1⟩, mem_iUnion.2 ⟨i, hp.2⟩⟩
  set x' : P.Crossing := ⟨x, hmem (mem_insert x _)⟩
  set y' : P.Crossing := ⟨y, hmem (mem_insert_of_mem _ rfl)⟩
  obtain ⟨j, -, hj⟩ := (isCornerQuarter_iff P (p := x')).1 h.isCornerQuarter_top
  obtain ⟨k, -, hk⟩ := (isCornerQuarter_iff P (p := y')).1 h.isCornerQuarter_bot
  have hset : {e : P.Dart | P.cornerRegion e = P.regionOf z} = {(x', j), (y', k)} := by
    refine Subset.antisymm (fun ⟨p, l⟩ he => ?_) ?_
    · have hp := corner_mem P (i := i) h.closure_subset he
      rw [show range (P.curve false i) ∩ range (P.curve true i) = {x, y} from h.inter_eq] at hp
      rcases hp with hp | hp
      · obtain rfl : p = x' := Subtype.ext hp
        exact Or.inl (congrArg _ ((hj l).1 he))
      · obtain rfl : p = y' := Subtype.ext hp
        exact Or.inr (congrArg _ ((hk l).1 he))
    · rintro e (rfl | rfl)
      exacts [(hj j).2 rfl, (hk k).2 rfl]
  have hdisc : Nonempty (P.regionOf z ≃ₜ ball (0 : ℂ) 1) :=
    nonempty_homeomorph_ball_of_eulerCharacteristic D.d_pos D.isCurveFamily_lower
      D.isCurveFamily_upper D.crosses D.contMDiff_lower D.contMDiff_upper h.mem_regions h.euler
  refine ⟨isPolygonRegion_of_encard P hz hdisc ?_, ?_⟩
  · rw [hset, encard_pair fun h' => h.ne (congrArg (fun e : P.Dart => (e.1 : D.Surface)) h')]
    rfl
  · rintro p (rfl | rfl)
    · exact (hj j).2 rfl ▸ P.mem_closure_cornerRegion (x', j)
    · exact (hk k).2 rfl ▸ P.mem_closure_cornerRegion (y', k)

/-- A bigon region whose corners are the only common points of the two circles is a lens, with its
corners in one of the two orders. -/
theorem isLens_of_isPolygonRegion
    (h : IsPolygonRegion univ (circleSet D.lower) (circleSet D.upper) 2 R)
    (hi : range (D.lower i) ∩ range (D.upper i) = {x, y}) (hne : x ≠ y) (hR : {x, y} ⊆ closure R) :
    IsLens D i R x y ∨ IsLens D i R y x := by
  set P := cellPair D
  obtain ⟨z, hz, rfl⟩ : ∃ z ∈ P.off, P.regionOf z = R := by
    obtain ⟨z, hz, hR⟩ := h.1
    exact ⟨z, hz.2, by rw [hR, ← compl_eq_univ_sdiff]; rfl⟩
  have hmem : ∀ {p : D.Surface}, p ∈ ({x, y} : Set D.Surface) →
      ∀ c, p ∈ range (P.curve c i) := fun {p} hp c => by
    rw [← hi] at hp
    cases c
    exacts [hp.1, hp.2]
  have hcr : ∀ {p : D.Surface}, p ∈ ({x, y} : Set D.Surface) → p ∈ P.crossings := fun {p} hp =>
    ⟨mem_iUnion.2 ⟨i, hmem hp false⟩, mem_iUnion.2 ⟨i, hmem hp true⟩⟩
  have hxm : x ∈ ({x, y} : Set D.Surface) := mem_insert x _
  have hym : y ∈ ({x, y} : Set D.Surface) := mem_insert_of_mem _ rfl
  set x' : P.Crossing := ⟨x, hcr hxm⟩
  set y' : P.Crossing := ⟨y, hcr hym⟩
  have hxy : x' ≠ y' := fun h' => hne (congrArg Subtype.val h')
  obtain ⟨j, k, hset, hjk, hfr⟩ := exists_corners P hxy h (hR hxm) (hR hym)
  have hx : ∀ l, P.cornerRegion (x', l) = P.regionOf z ↔ l = j := fun l => by
    simpa [hxy] using Set.ext_iff.1 hset (x', l)
  have hy : ∀ l, P.cornerRegion (y', l) = P.regionOf z ↔ l = k := fun l => by
    simpa [hxy.symm] using Set.ext_iff.1 hset (y', l)
  have hedge : ∀ e : P.Dart, (e.1 : D.Surface) ∈ ({x, y} : Set D.Surface) →
      range (P.edgePath e) ⊆ range (D.lower i) ∪ range (D.upper i) := by
    rintro e he _ ⟨t, rfl⟩
    have hi : P.curveIndex e = i := by
      obtain ⟨w, hw⟩ := hmem he (P.family e)
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
      exact (P.eq_of_path_eq ((P.path_angleOf e).trans hw.symm)).1
    have ht : P.edgePath e t ∈ range (P.curve (P.family e) i) := hi ▸ mem_range_self _
    cases hf : P.family e <;> rw [hf] at ht
    exacts [Or.inl ht, Or.inr ht]
  have hcl : closure (P.regionOf z) ⊆ P.regionOf z ∪ (range (D.lower i) ∪ range (D.upper i)) := by
    rw [closure_eq_self_union_frontier]
    exact union_subset_union_right _
      (hfr.trans (union_subset (hedge (x', j) hxm) (hedge (y', k) hym)))
  have hχ := eulerCharacteristic_of_homeomorph_ball h.2.1
  have hreg : P.regionOf z ∈ regions (range ∘ D.lower) (range ∘ D.upper) := ⟨z, hz, rfl⟩
  cases hj : endFamily j <;> rw [hj] at hjk
  · exact Or.inl ⟨hreg, hχ, hcl, hi, hne,
      (isCornerQuarter_iff P (p := x')).2 ⟨j, hj, hx⟩,
      (isCornerQuarter_iff P (p := y')).2 ⟨k, hjk, hy⟩⟩
  · exact Or.inr ⟨hreg, hχ, hcl, hi.trans (pair_comm x y), hne.symm,
      (isCornerQuarter_iff P (p := y')).2 ⟨k, hjk, hy⟩,
      (isCornerQuarter_iff P (p := x')).2 ⟨j, hj, hx⟩⟩

/-- **Lenses are bigon regions.**  A region is a lens of the two circles with number `i`, with the
corners `x`, `y` or with the corners `y`, `x`, exactly when it is a bigon region with these corners
and the circles have no other common points.  Only one of the two orders is possible: the
orientation of the surface gives it. -/
theorem xor_isLens_iff :
    Xor (IsLens D i R x y) (IsLens D i R y x) ↔
      IsPolygonRegion univ (circleSet D.lower) (circleSet D.upper) 2 R ∧
        range (D.lower i) ∩ range (D.upper i) = {x, y} ∧ x ≠ y ∧ {x, y} ⊆ closure R := by
  refine ⟨fun h => ?_, fun ⟨h, hi, hne, hR⟩ => ?_⟩
  · rcases h with ⟨h, -⟩ | ⟨h, -⟩
    · have h' := isPolygonRegion_of_isLens h
      exact ⟨h'.1, h.inter_eq, h.ne, h'.2⟩
    · have h' := isPolygonRegion_of_isLens h
      exact ⟨h'.1, h.inter_eq.trans (pair_comm y x), h.ne.symm, pair_comm y x ▸ h'.2⟩
  · have hno : ¬ (IsLens D i R x y ∧ IsLens D i R y x) := by
      rintro ⟨h1, h2⟩
      set P := cellPair D
      obtain ⟨z, hz, rfl⟩ : ∃ z ∈ P.off, P.regionOf z = R := h1.mem_regions
      have hx : x ∈ range (D.lower i) ∩ range (D.upper i) := h1.inter_eq ▸ mem_insert x _
      set x' : P.Crossing := ⟨x, mem_iUnion.2 ⟨i, hx.1⟩, mem_iUnion.2 ⟨i, hx.2⟩⟩
      obtain ⟨j, hj, hj'⟩ := (isCornerQuarter_iff P (p := x')).1 h1.isCornerQuarter_top
      obtain ⟨k, hk, hk'⟩ := (isCornerQuarter_iff P (p := x')).1 h2.isCornerQuarter_bot
      obtain rfl := (hk' j).1 ((hj' j).2 rfl)
      exact absurd (hj.symm.trans hk) (by decide)
    exact (isLens_of_isPolygonRegion h hi hne hR).elim
      (fun h1 => Or.inl ⟨h1, fun h2 => hno ⟨h1, h2⟩⟩) fun h2 => Or.inr ⟨h2, fun h1 => hno ⟨h1, h2⟩⟩

/-- **Thin bigons are lenses.**  A region is a thin bigon between the two circles with number `i`,
with corners `x` and `y`, exactly when it is a lens with these corners and a second lens meets it in
the corners only. -/
theorem isThinBigon_iff :
    IsThinBigon D.lower D.upper i x y R ↔ Xor (IsLens D i R x y) (IsLens D i R y x) ∧
      ∃ R', Xor (IsLens D i R' x y) (IsLens D i R' y x) ∧ closure R ∩ closure R' = {x, y} := by
  simp only [xor_isLens_iff]
  refine ⟨fun h => ?_, fun ⟨⟨h, hi, hne, _⟩, R', ⟨h', _⟩, hR'⟩ => ⟨h, hi, hne, R', h', hR'⟩⟩
  obtain ⟨R', h', hR'⟩ := h.exists_closure_inter_eq
  exact ⟨⟨h.isPolygonRegion, h.inter_eq, h.ne, h.subset_closure⟩, R',
    ⟨h', h.inter_eq, h.ne, hR' ▸ inter_subset_right⟩, hR'⟩

end Published2.Links.HeegaardBigon
