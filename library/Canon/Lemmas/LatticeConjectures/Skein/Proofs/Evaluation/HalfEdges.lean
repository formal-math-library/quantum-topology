/-
A state and its probe outside the boxes in the middle of the edges.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Box.Outer
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.Star
import Canon.Lemmas.RibbonGraph.StructureDiagrams

/-!
# Half edges on two layers

A layer is a state (`false`, in the sheet `z = 0`, with coupons from the unit) or a probe
(`true`, in the sheet `z = 3 / 4`, facing down, with coupons to the unit). For boxes at the
middles of the edges the layers outside the boxes are a coupon at each vertex and, for each dart,
the straight half of its edge from the coupon to the face of the box.

## Main definitions

* `LatticeConjectures.Skein.IsCutBoxes`: boxes that the middles of the layers cross straight.
* `LatticeConjectures.Skein.layerHeight`, `LatticeConjectures.Skein.layerFraming`,
  `LatticeConjectures.Skein.layerSquare`: the sheet, framing and coupon square of a layer.
* `LatticeConjectures.Skein.halfCut`, `LatticeConjectures.Skein.halfHeight`: the position along a
  half edge, reaching the face of the box at unit speed.
* `LatticeConjectures.Skein.bandOrient`, `LatticeConjectures.Skein.ThickGraph.away`: the direction
  of a band and of the state along it.
* `LatticeConjectures.Skein.ThickGraph.halfStrand`,
  `LatticeConjectures.Skein.ThickGraph.halfFraming`, `LatticeConjectures.Skein.ThickGraph.halfBase`,
  `LatticeConjectures.Skein.ThickGraph.halfRibbonColour`: half edges and their bases and colours.
* `LatticeConjectures.Skein.ThickGraph.halfShape`: the layers outside the boxes.

## Main results

* `LatticeConjectures.Skein.ThickGraph.isOuter_halfShape`: they are data outside the boxes.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB Set Function RibbonGraphB Filter
open scoped ContDiff Topology

noncomputable section

namespace LatticeConjectures.Skein

/-- The cut-off that keeps the length of a half edge bounded. -/
def halfCut (s : ℝ) : ℝ :=
  smoothStep (-(1 / 4)) (-(1 / 8)) s * (1 - smoothStep (9 / 8) (5 / 4) s)

/-- The second coordinate along a half edge in the star of its vertex: from `3 / 4` on the coupon
to `5 / 2`, which it reaches at unit speed, on the face of the box. -/
def halfHeight (s : ℝ) : ℝ :=
  5 / 2 + (s - 1) * halfCut s - 3 / 4 * (1 - smoothStep (1 / 4) (3 / 4) s)

/-- The height of a layer. -/
def layerHeight (probe : Bool) : ℝ :=
  if probe then 3 / 4 else 0

/-- The framing of a layer across the sheets. -/
def layerFraming (probe : Bool) : ℝ :=
  -outward probe * (3 / 128)

/-- The square of a coupon of a layer. -/
def layerSquare (probe : Bool) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (29 / 25 * bend (2 * q.1 - 1), 1 / 2 + -outward probe * (1 / 4 * bend (2 * q.2 - 1)),
    layerHeight probe)

/-- The coordinates of a band run from the end at which its layers point into the box. -/
def bandOrient (up : Bool) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  bif up then q else (1 - q.1, -q.2.1, q.2.2)

/-- The length of a half edge is smooth. -/
theorem contDiff_halfHeight : ContDiff ℝ ∞ halfHeight := by
  have := contDiff_smoothStep
  unfold halfHeight halfCut
  fun_prop

/-- Near the unit interval the cut-off is `1`. -/
theorem halfCut_eq_one {s : ℝ} (h : s ∈ Ioo (-(1 / 16) : ℝ) (17 / 16)) : halfCut s = 1 := by
  rw [halfCut, smoothStep_of_ge (by norm_num) (by linarith [h.1]),
    smoothStep_of_le (by norm_num) (by linarith [h.2])]
  norm_num

/-- The values at the two ends, and near the box. -/
theorem halfHeight_ends : halfHeight 0 = 3 / 4 ∧
    ∀ s ∈ Ioo (3 / 4 : ℝ) (17 / 16), halfHeight s = 5 / 2 + (s - 1) := by
  refine ⟨?_, fun s hs => ?_⟩
  · rw [halfHeight, halfCut_eq_one (by norm_num), smoothStep_of_le (by norm_num) (by norm_num)]
    norm_num
  · rw [halfHeight, halfCut_eq_one ⟨by linarith [hs.1], hs.2⟩,
      smoothStep_of_ge (by norm_num) hs.1.le]
    ring

/-- The length of a half edge stays in the star. -/
theorem halfHeight_mem (s : ℝ) : halfHeight s ∈ Icc (1 / 2 : ℝ) (11 / 4) := by
  have a0 := smoothStep_nonneg (-(1 / 4)) (-(1 / 8)) s
  have a1 := smoothStep_le_one (-(1 / 4)) (-(1 / 8)) s
  have b0 := smoothStep_nonneg (9 / 8) (5 / 4) s
  have b1 := smoothStep_le_one (9 / 8) (5 / 4) s
  have c0 := smoothStep_nonneg (1 / 4) (3 / 4) s
  have c1 := smoothStep_le_one (1 / 4) (3 / 4) s
  have hc : 0 ≤ halfCut s ∧ halfCut s ≤ 1 :=
    ⟨mul_nonneg a0 (by linarith), mul_le_one₀ a1 (by linarith) (by linarith)⟩
  have key : -(5 / 4) ≤ (s - 1) * halfCut s ∧ (s - 1) * halfCut s ≤ 1 / 4 := by
    rcases le_or_gt s (-(1 / 4)) with h | h
    · rw [halfCut, smoothStep_of_le (by norm_num) h]
      norm_num
    rcases le_or_gt (5 / 4) s with h' | h'
    · rw [halfCut, smoothStep_of_ge (show (9 / 8 : ℝ) < 5 / 4 by norm_num) h']
      norm_num
    constructor <;> nlinarith [hc.1, hc.2]
  rw [halfHeight]
  constructor <;> nlinarith [key.1, key.2]

/-- Along a half edge the length grows at positive speed. -/
theorem exists_hasDerivAt_halfHeight {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ δ > 0, HasDerivAt halfHeight δ s := by
  have hev : halfHeight =ᶠ[𝓝 s]
      fun s => 5 / 2 + (s - 1) - 3 / 4 * (1 - smoothStep (1 / 4) (3 / 4) s) := by
    filter_upwards [Ioo_mem_nhds (by linarith [hs.1] : -(1 / 16) < s)
      (by linarith [hs.2] : s < 17 / 16)] with x hx
    rw [halfHeight, halfCut_eq_one hx, mul_one]
  have hm := (monotone_smoothStep (show (1 / 4 : ℝ) < 3 / 4 by norm_num)).deriv_nonneg (x := s)
  refine ⟨1 - 3 / 4 * -deriv (smoothStep (1 / 4) (3 / 4)) s, by linarith,
    HasDerivAt.congr_of_eventuallyEq ?_ hev⟩
  exact (((hasDerivAt_id' s).sub_const 1).const_add (5 / 2)).sub
    ((((contDiff_smoothStep _ _).differentiable (by simp) s).hasDerivAt.const_sub 1).const_mul _)

/-- The length of a half edge increases. -/
theorem strictMonoOn_halfHeight : StrictMonoOn halfHeight (Icc 0 1) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) contDiff_halfHeight.continuous.continuousOn
    fun x hx => by
      obtain ⟨δ, hδ, hd⟩ := exists_hasDerivAt_halfHeight (interior_subset hx)
      rwa [hd.deriv]

/-- A point of a half edge lies in the star, in the chart of the vertex or in its column. -/
theorem halfLine_mem {L : ℝ} (hL : L = -1 ∨ L = 0 ∨ L = 1) (probe : Bool) (s : ℝ) :
    ((L, halfHeight s, layerHeight probe) : ℝ × ℝ × ℝ) ∈ starDom := by
  obtain ⟨h1, h2⟩ := halfHeight_mem s
  have hz : layerHeight probe ∈ Ioo (-1 : ℝ) 1 := by cases probe <;> norm_num [layerHeight]
  rcases lt_or_ge (halfHeight s) 2 with h | h
  · exact Or.inl ⟨⟨by rcases hL with rfl | rfl | rfl <;> norm_num,
      by rcases hL with rfl | rfl | rfl <;> norm_num⟩, ⟨by linarith, h⟩, hz⟩
  · have : ((L, halfHeight s, layerHeight probe) : ℝ × ℝ × ℝ) ∈ starColumn L :=
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, hz⟩
    refine Or.inr ?_
    rcases hL with rfl | rfl | rfl
    exacts [Or.inl (Or.inl this), Or.inl (Or.inr this), Or.inr this]

/-- The square of a layer lies in the body of the chart. -/
theorem layerSquare_mem (probe : Bool) (q : ℝ × ℝ) :
    layerSquare probe q ∈ vertexDom ∧ (layerSquare probe q).2.1 ≤ 1 := by
  obtain ⟨h1, h2⟩ := bend_mem (2 * q.1 - 1)
  obtain ⟨h3, h4⟩ := bend_mem (2 * q.2 - 1)
  cases probe <;> simp only [layerSquare, layerHeight, vertexDom, mem_prod, mem_Ioo, outward,
    if_true, if_false, Bool.false_eq_true] <;>
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩ <;> linarith

/-- The square of a layer reaches the height `3 / 4` only on the base of its legs. -/
theorem layerSquare_height {probe : Bool} {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    (layerSquare probe q).2.1 ≤ 3 / 4 ∧
      ((layerSquare probe q).2.1 = 3 / 4 → q.2 = level (!probe)) := by
  have key := fun x hx => couponSquare_height (q := ((0 : ℝ), x)) ⟨⟨le_rfl, zero_le_one⟩, hx⟩
  cases probe
  · obtain ⟨h1, h2⟩ := key q.2 hq.2
    simp only [layerSquare, couponSquare, outward, Bool.false_eq_true, if_false, neg_neg,
      one_mul] at h1 h2 ⊢
    exact ⟨h1, fun h => by simpa [level] using h2 h⟩
  · obtain ⟨h1, h2⟩ := key (1 - q.2) ⟨by linarith [hq.2.2], by linarith [hq.2.1]⟩
    have hb : bend (2 * (1 - q.2) - 1) = -bend (2 * q.2 - 1) := by
      rw [show 2 * (1 - q.2) - 1 = -(2 * q.2 - 1) by ring, bend, bend, neg_sq]
      ring
    simp only [layerSquare, couponSquare, outward, if_true, hb] at h1 h2 ⊢
    refine ⟨by linarith, fun h => ?_⟩
    have := h2 (by linarith)
    simp [level]
    linarith

universe u v w

variable {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*}
  {Γ : CombinatorialMapB D V E F}

/-- Boxes in the middles of the edges that the layers of height `layerHeight (ly p)` cross
straight, at the places `pos p` of their faces, in the direction `up`. -/
structure IsCutBoxes [Fintype E] (G : ThickGraph Γ) (up : E → Bool) {P : Type} (ly : P → Bool)
    (pos : P → ℝ) (σ : Fin (Fintype.card E) → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) : Prop where
  boxes : IsBoxes σ
  outer : ∀ e p top, ∀ᶠ t in 𝓝 (0 : ℝ),
    σ (Fintype.equivFin E e) (1 / 2, pos p, level top - outward top * t) =
        G.bandMap e (bandOrient (up e)
          (3 / 8 + (level top - outward top * t) / 4, 0, layerHeight (ly p))) ∧
      fderiv ℝ (σ (Fintype.equivFin E e)) (1 / 2, pos p, level top - outward top * t) (1, 0, 0) =
        fderiv ℝ (G.bandMap e) (bandOrient (up e)
          (3 / 8 + (level top - outward top * t) / 4, 0, layerHeight (ly p)))
          (0, 0, layerFraming (ly p))
  image_subset : ∀ e, σ (Fintype.equivFin E e) '' Icc 0 1 ⊆
    G.bandMap e '' (Icc (3 / 8) (5 / 8) ×ˢ Ioo (-1) 1 ×ˢ Ioo (-1) 1)

namespace ThickGraph

variable (G : ThickGraph Γ)

/-- Whether the state is directed away from the vertex of a dart along its edge. -/
def away (up : E → Bool) (d : D) : Bool :=
  G.isHead d != up (Γ.edge d)

/-- The half edge of a dart in a layer, in space. -/
def halfStrand (d : D) (probe : Bool) (s : ℝ) : ℝ × ℝ × ℝ :=
  G.starMap (Γ.vert d) (legPosition Γ G.base d, halfHeight s, layerHeight probe)

/-- The framing of a half edge of a layer. -/
def halfFraming (d : D) (probe : Bool) (s : ℝ) : ℝ × ℝ × ℝ :=
  fderiv ℝ (G.starMap (Γ.vert d)) (legPosition Γ G.base d, halfHeight s, layerHeight probe)
    (0, 0, layerFraming probe)

variable {G}

/-- The three places of the legs. -/
theorem legPosition_places (d : D) :
    legPosition Γ G.base d = -1 ∨ legPosition Γ G.base d = 0 ∨ legPosition Γ G.base d = 1 := by
  unfold legPosition
  split_ifs <;> simp

/-- The half edges are smooth. -/
theorem contDiff_half (hΓ : Γ.IsTrivalent) (d : D) (probe : Bool) :
    ContDiff ℝ ∞ (G.halfStrand d probe) ∧ ContDiff ℝ ∞ (G.halfFraming d probe) := by
  have hl : ContDiff ℝ ∞ fun s =>
      ((legPosition Γ G.base d, halfHeight s, layerHeight probe) : ℝ × ℝ × ℝ) :=
    contDiff_const.prodMk (contDiff_halfHeight.prodMk contDiff_const)
  have hmem := halfLine_mem (legPosition_places (G := G) d) probe
  have hm := fun s => (isPositiveMap_starMap (G := G) hΓ (Γ.vert d)).contDiffOn.contDiffAt
    (isOpen_starDom.mem_nhds (hmem s))
  exact ⟨contDiff_iff_contDiffAt.2 fun s => (hm s).comp s hl.contDiffAt,
    contDiff_iff_contDiffAt.2 fun s => (((hm s).fderiv_right (m := ∞) (by simp)).comp s
      hl.contDiffAt).clm_apply contDiffAt_const⟩

/-- The velocity of a half edge. -/
theorem exists_hasDerivAt_halfStrand (hΓ : Γ.IsTrivalent) (d : D) (probe : Bool) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ δ > (0 : ℝ), HasDerivAt (G.halfStrand d probe)
      (δ • fderiv ℝ (G.starMap (Γ.vert d))
        (legPosition Γ G.base d, halfHeight s, layerHeight probe) (0, 1, 0)) s := by
  obtain ⟨δ, hδ, hd⟩ := exists_hasDerivAt_halfHeight hs
  refine ⟨δ, hδ, ?_⟩
  have hl : HasDerivAt
      (fun s => ((legPosition Γ G.base d, halfHeight s, layerHeight probe) : ℝ × ℝ × ℝ))
      (δ • (0, 1, 0)) s :=
    ((hasDerivAt_const s (legPosition Γ G.base d)).prodMk
      (hd.prodMk (hasDerivAt_const s (layerHeight probe)))).congr_deriv (by simp)
  have hm := ((isPositiveMap_starMap (G := G) hΓ (Γ.vert d)).contDiffOn.contDiffAt
    (isOpen_starDom.mem_nhds
      (halfLine_mem (legPosition_places (G := G) d) probe s))).differentiableAt (by simp)
  exact (hm.hasFDerivAt.comp_hasDerivAt s hl).congr_deriv (by rw [map_smul])

/-- Where the half edge of a dart is the straight line of its band. -/
theorem halfStrand_band (hΓ : Γ.IsTrivalent) (up : E → Bool) (d : D) (probe : Bool) {s : ℝ}
    (hs : s ∈ Ioo (15 / 16 : ℝ) (17 / 16)) :
    G.halfStrand d probe s = G.bandMap (Γ.edge d) (bandOrient (up (Γ.edge d))
        (3 / 8 + (level (!G.away up d) - outward (!G.away up d) * (s - 1)) / 4, 0,
          layerHeight probe)) ∧
      G.halfFraming d probe s = fderiv ℝ (G.bandMap (Γ.edge d)) (bandOrient (up (Γ.edge d))
        (3 / 8 + (level (!G.away up d) - outward (!G.away up d) * (s - 1)) / 4, 0,
          layerHeight probe)) (0, 0, layerFraming probe) := by
  have hy := halfHeight_ends.2 s ⟨by linarith [hs.1], hs.2⟩
  have hp : ((legPosition Γ G.base d, halfHeight s, layerHeight probe) : ℝ × ℝ × ℝ) ∈
      starColumn (legPosition Γ G.base d) := by
    rw [hy]
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
    cases probe <;> norm_num [layerHeight]
  have hev := starMap_eventuallyEq (G := G) hΓ d hp
  have hpt : legBand (G.isHead d) (legPosition Γ G.base d)
      (legPosition Γ G.base d, halfHeight s, layerHeight probe) = bandOrient (up (Γ.edge d))
        (3 / 8 + (level (!G.away up d) - outward (!G.away up d) * (s - 1)) / 4, 0,
          layerHeight probe) := by
    rw [hy, away]
    cases G.isHead d <;> cases up (Γ.edge d) <;>
      simp [legBand, bandOrient, level, outward] <;> ring
  refine ⟨by rw [halfStrand, hev.self_of_nhds, Function.comp_apply, hpt], ?_⟩
  obtain ⟨A, hA, -, hz⟩ := hasFDerivAt_legBand (G.isHead d) (legPosition Γ G.base d)
    (legPosition Γ G.base d, halfHeight s, layerHeight probe)
  have hb := ((G.bandMap_positive (Γ.edge d)).contDiffOn.contDiffAt (isOpen_bandDom.mem_nhds
    (legBand_mem (head := G.isHead d) hp).1)).differentiableAt (by simp)
  rw [halfFraming, hev.fderiv_eq, (hb.hasFDerivAt.comp _ hA).fderiv,
    ContinuousLinearMap.comp_apply, hz, hpt]

/-- A half edge is framed. -/
theorem linearIndependent_half (hΓ : Γ.IsTrivalent) (d : D) (probe : Bool) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![deriv (G.halfStrand d probe) s, G.halfFraming d probe s] := by
  obtain ⟨δ, hδ, hd⟩ := exists_hasDerivAt_halfStrand (G := G) hΓ d probe hs
  rw [hd.deriv, halfFraming, LinearIndependent.pair_iff]
  intro a b h
  rw [← map_smul, ← map_smul, ← map_smul, ← map_add] at h
  have := (map_eq_zero_iff _ (injective_of_det3_pos _
    ((isPositiveMap_starMap (G := G) hΓ _).det_pos _
      (halfLine_mem (legPosition_places (G := G) d) probe s)))).1 h
  have hc : layerFraming probe ≠ 0 := by cases probe <;> simp [layerFraming, outward]
  simpa [Prod.ext_iff, hδ.ne', hc] using this

/-- The square of a layer is immersed. -/
theorem injective_fderiv_layerSquare (v : V) (probe : Bool) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    Function.Injective (fderiv ℝ (G.vertexMap v ∘ layerSquare probe) q) := by
  obtain ⟨δ₁, hδ₁, h₁⟩ := exists_hasDerivAt_bend_affine hq.1
  obtain ⟨δ₂, hδ₂, h₂⟩ := exists_hasDerivAt_bend_affine hq.2
  have hk : HasFDerivAt (layerSquare probe)
      (((29 / 25 * δ₁ : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (((-outward probe * (1 / 4 * δ₂) : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0)) q :=
    ((h₁.const_mul _).comp_hasFDerivAt (f := Prod.fst) q hasFDerivAt_fst).prodMk
      (((((h₂.const_mul _).const_mul _).const_add _).comp_hasFDerivAt (f := Prod.snd) q
        hasFDerivAt_snd).prodMk (hasFDerivAt_const _ q))
  rw [((((G.vertexMap_positive _).contDiffOn.contDiffAt (isOpen_vertexDom.mem_nhds
    (layerSquare_mem _ q).1)).differentiableAt (by simp)).hasFDerivAt.comp q hk).fderiv]
  refine (injective_of_det3_pos _ ((G.vertexMap_positive _).det_pos _
    (layerSquare_mem _ q).1)).comp fun a b hab => ?_
  have ho : outward probe ≠ 0 := by cases probe <;> simp [outward]
  simpa [hδ₁.ne', hδ₂.ne', ho, Prod.ext_iff] using hab

/-- The half edges are disjoint and embedded. -/
theorem halfStrand_inj (hΓ : Γ.IsTrivalent) {d d' : D} {l l' : Bool} {s s' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (h : G.halfStrand d l s = G.halfStrand d' l' s') : d = d' ∧ l = l' ∧ s = s' := by
  obtain ⟨hv, hp⟩ := starMap_inj hΓ (halfLine_mem (legPosition_places (G := G) d) l s)
    (halfLine_mem (legPosition_places (G := G) d') l' s') h
  simp only [Prod.mk.injEq] at hp
  refine ⟨G.legPosition_inj hΓ hv hp.1, ?_, strictMonoOn_halfHeight.injOn hs hs' hp.2.1⟩
  have := hp.2.2
  cases l <;> cases l' <;> first | rfl | norm_num [layerHeight] at this

/-- The squares of the layers are disjoint and embedded. -/
theorem vertexMap_layerSquare_inj {v v' : V} {l l' : Bool} {q q' : ℝ × ℝ}
    (hq : q ∈ unitSquare) (hq' : q' ∈ unitSquare)
    (h : G.vertexMap v (layerSquare l q) = G.vertexMap v' (layerSquare l' q')) :
    v = v' ∧ l = l' ∧ q = q' := by
  obtain ⟨hv, hp⟩ := G.vertexMap_inj (layerSquare_mem _ q).1 (layerSquare_mem _ q').1 h
  simp only [layerSquare, Prod.mk.injEq, mul_eq_mul_left_iff, add_right_inj] at hp
  have hl : l = l' := by
    have := hp.2.2
    cases l <;> cases l' <;> first | rfl | norm_num [layerHeight] at this
  subst hl
  refine ⟨hv, rfl, Prod.ext (injOn_bend_affine hq.1 hq'.1 (hp.1.resolve_right (by norm_num)))
    (injOn_bend_affine hq.2 hq'.2 ?_)⟩
  have h2 := hp.2.1
  cases l <;> simpa [outward] using h2

/-- A half edge meets a square of a layer only by its end on the base of the legs. -/
theorem halfStrand_eq_layerSquare (hΓ : Γ.IsTrivalent) {d : D} {v : V} {l l' : Bool} {s : ℝ}
    {q : ℝ × ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hq : q ∈ unitSquare)
    (h : G.halfStrand d l s = G.vertexMap v (layerSquare l' q)) :
    Γ.vert d = v ∧ l = l' ∧ s = 0 ∧ q.2 = level (!l') := by
  obtain ⟨hy, hy'⟩ := layerSquare_height (probe := l') hq
  have hpd := (layerSquare_mem l' q).1
  rw [← starMap_of_mem hpd] at h
  obtain ⟨hv, hp⟩ :=
    starMap_inj hΓ (halfLine_mem (legPosition_places (G := G) d) l s) (Or.inl hpd) h
  obtain ⟨-, hp1, hp2⟩ : _ ∧ _ ∧ _ := by simpa [layerSquare, Prod.ext_iff] using hp
  have hl : l = l' := by
    cases l <;> cases l' <;> first | rfl | norm_num [layerHeight] at hp2
  have h0 := strictMonoOn_halfHeight.monotoneOn (left_mem_Icc.2 zero_le_one) hs hs.1
  rw [halfHeight_ends.1] at h0
  have hq2 : (layerSquare l' q).2.1 = 3 / 4 := by
    simp only [layerSquare] at hy ⊢
    linarith
  refine ⟨hv, hl, strictMonoOn_halfHeight.injOn hs (by simp) ?_, hy' hq2⟩
  simp only [layerSquare] at hq2
  linarith [halfHeight_ends.1]

/-- A half edge reaches the middle of a band only by its free end. -/
theorem eq_one_of_halfStrand_mem_band (hΓ : Γ.IsTrivalent) {d : D} {probe : Bool} {e : E}
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : G.halfStrand d probe s ∈
      G.bandMap e '' (Icc (3 / 8) (5 / 8) ×ˢ Ioo (-1) 1 ×ˢ Ioo (-1) 1)) : s = 1 := by
  obtain ⟨⟨t, u, z⟩, ⟨ht, hu, hz⟩, hq⟩ := h
  have hb : ((t, u, z) : ℝ × ℝ × ℝ) ∈ bandDom :=
    ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hu, hz⟩
  by_contra hne
  have hs1 : s < 1 := lt_of_le_of_ne hs.2 hne
  have hlt := strictMonoOn_halfHeight hs (right_mem_Icc.2 zero_le_one) hs1
  rw [halfHeight_ends.2 1 (by norm_num)] at hlt
  rcases starDom_cases (G := G) hΓ (Γ.vert d)
    (halfLine_mem (legPosition_places (G := G) d) probe s) with hp | hp
  · rw [halfStrand, starMap_of_mem hp] at hq
    rcases G.overlap e _ hb _ _ hp hq with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith [ht.1, ht.2]
  · have hp' : ((legPosition Γ G.base d, halfHeight s, layerHeight probe) : ℝ × ℝ × ℝ) ∈
        starColumn (legPosition Γ G.base d) :=
      ⟨⟨by linarith, by linarith⟩, hp.2⟩
    rw [halfStrand, (starMap_eventuallyEq hΓ d hp').self_of_nhds, Function.comp_apply] at hq
    have hb' := (legBand_mem (head := G.isHead d) hp').1
    obtain rfl : e = Γ.edge d := by
      by_contra he
      exact Set.disjoint_left.1 (G.bandMap_disjoint he) (mem_image_of_mem _ hb)
        (hq ▸ mem_image_of_mem _ hb')
    have ht' := congrArg Prod.fst ((G.bandMap_positive _).injOn hb hb' hq)
    cases hh : G.isHead d <;> simp only [hh, legBand, cond_true, cond_false] at ht' <;>
      linarith [ht.1, ht.2]

section Shape

variable [Fintype V] {P : Type} [Fintype P] (ly : P → Bool)
  {C : Type w} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The graph of half edges: for each dart and layer a ribbon, and for each vertex and layer a
coupon with the three legs on the base towards them. -/
abbrev halfGraph [Fintype D] (G : ThickGraph Γ) (hΓ : Γ.IsTrivalent) (up : E → Bool) :
    RibbonGraphB where
  ribbons := Fintype.card (D × P)
  coupons := Fintype.card (V × P)
  dir r :=
    let z := (Fintype.equivFin (D × P)).symm r
    bif ly z.2 then !G.away up z.1 else G.away up z.1
  annular _ := false
  legs c top :=
    let z := (Fintype.equivFin (V × P)).symm c
    bif top == !ly z.2 then
      [Γ.rot (Γ.rot (G.base z.1)), Γ.rot (G.base z.1), G.base z.1].map
        fun d => (Fintype.equivFin (D × P) (d, z.2), false)
    else []
  legs_nodup c top := by
    dsimp only
    cases top == !ly ((Fintype.equivFin (V × P)).symm c).2
    · exact List.nodup_nil
    · refine List.Nodup.map (fun d d' h => ?_) (by simp [(hΓ _).2, hΓ.rot_rot_ne])
      simpa using h
  legs_disjoint c top c' top' hne := by
    intro x hx hx'
    dsimp only at hx hx'
    cases h : top == !ly ((Fintype.equivFin (V × P)).symm c).2
    · simp [h] at hx
    cases h' : top' == !ly ((Fintype.equivFin (V × P)).symm c').2
    · simp [h'] at hx'
    simp only [h, h', cond_true, List.mem_map] at hx hx'
    obtain ⟨d, hd, rfl⟩ := hx
    obtain ⟨d', hd', hdd⟩ := hx'
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq, and_true] at hdd
    obtain ⟨rfl, hp⟩ := hdd
    have hv : ∀ {w : V} {d : D}, d ∈ [Γ.rot (Γ.rot (G.base w)), Γ.rot (G.base w), G.base w] →
        Γ.vert d = w := fun {w d} h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl <;> simp [Γ.vert_rot_apply, G.vert_base]
    have hc : c = c' := (Fintype.equivFin (V × P)).symm.injective
      (Prod.ext ((hv hd).symm.trans (hv hd')) hp.symm)
    subst hc
    exact hne (Prod.ext rfl ((beq_iff_eq.1 h).trans (beq_iff_eq.1 h').symm))
  annular_not_leg _ _ _ _ h := by simp at h

variable (G) (col : P → E → C) (up : E → Bool)

/-- The object at a base of a coupon of a layer. -/
def halfBase (p : P) (top : Bool) (v : V) : C :=
  bif top == !ly p then G.coupColour up (col p) v else 𝟙_ C

variable [Fintype D] (hΓ : Γ.IsTrivalent)

/-- The colour of the ribbon of a dart in a layer is that of its edge. -/
def halfRibbonColour (r : Fin (G.halfGraph ly hΓ up).ribbons) : C :=
  col ((Fintype.equivFin (D × P)).symm r).2 (Γ.edge ((Fintype.equivFin (D × P)).symm r).1)

/-- A base of a coupon of the half edges carries `halfBase`. -/
theorem baseColour_halfGraph (c : Fin (G.halfGraph ly hΓ up).coupons) (top : Bool) :
    (G.halfGraph ly hΓ up).baseColour (G.halfRibbonColour ly col up hΓ) c top =
      G.halfBase ly col up ((Fintype.equivFin (V × P)).symm c).2 top
        ((Fintype.equivFin (V × P)).symm c).1 := by
  simp only [baseColour, halfBase, halfGraph]
  cases htop : top == !ly ((Fintype.equivFin (V × P)).symm c).2
  · rfl
  simp only [cond_true, coupColour, List.map_map]
  congr 1
  refine List.map_congr_left fun d _ => ?_
  obtain rfl := beq_iff_eq.1 htop
  have key : ∀ l a : Bool, ((false == (bif l then !a else a)) == !(!l)) = a := by decide
  simp only [Function.comp_apply, legColour, upward, halfRibbonColour, Equiv.symm_apply_apply,
    key, away]
  have key' : ∀ a b : Bool, (a != b) = ((a == b) == false) := by decide
  rw [key']
  split_ifs
  · rfl
  · exact congrArg (fun z : D × P => (col z.2 (Γ.edge z.1))ᘁ) (Equiv.symm_apply_apply _ _)

/-- The layers outside the boxes in the middles of the edges, with coupons coloured by `φ`. -/
abbrev halfShape (φ : ∀ v p, G.halfBase ly col up p false v ⟶ G.halfBase ly col up p true v) :
    Shape C :=
  Shape.mk (G.halfGraph ly hΓ up)
    { ribbon := G.halfRibbonColour ly col up hΓ
      coupon := fun c => eqToHom (G.baseColour_halfGraph ly col up hΓ c false) ≫
        φ ((Fintype.equivFin (V × P)).symm c).1 ((Fintype.equivFin (V × P)).symm c).2 ≫
          eqToHom (G.baseColour_halfGraph ly col up hΓ c true).symm }
    (fun r => G.halfStrand ((Fintype.equivFin (D × P)).symm r).1
      (ly ((Fintype.equivFin (D × P)).symm r).2))
    (fun r => G.halfFraming ((Fintype.equivFin (D × P)).symm r).1
      (ly ((Fintype.equivFin (D × P)).symm r).2))
    (fun c q => G.vertexMap ((Fintype.equivFin (V × P)).symm c).1
      (layerSquare (ly ((Fintype.equivFin (V × P)).symm c).2) q))

variable {G ly col up}

/-- The legs of a coupon of the half edges are the starts of the ribbons of its vertex and
layer, on the base towards them. -/
theorem mem_legs_halfGraph (c : Fin (G.halfGraph ly hΓ up).coupons) (top : Bool)
    (z : Fin (G.halfGraph ly hΓ up).ribbons × Bool) :
    z ∈ (G.halfGraph ly hΓ up).legs c top ↔
      top = (!ly ((Fintype.equivFin (V × P)).symm c).2) ∧ z.2 = false ∧
        Γ.vert ((Fintype.equivFin (D × P)).symm z.1).1 =
          ((Fintype.equivFin (V × P)).symm c).1 ∧
        ((Fintype.equivFin (D × P)).symm z.1).2 = ((Fintype.equivFin (V × P)).symm c).2 := by
  set τ := (Fintype.equivFin (D × P)).symm
  set κ := (Fintype.equivFin (V × P)).symm
  simp only [halfGraph]
  cases h : top == !ly (κ c).2
  · simpa [κ] using fun e => absurd e (beq_eq_false_iff_ne.1 h)
  simp only [κ, cond_true, List.mem_map] at h ⊢
  constructor
  · rintro ⟨d, hd, rfl⟩
    refine ⟨beq_iff_eq.1 h, rfl, ?_, by simp [τ]⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> simp [τ, Γ.vert_rot_apply, G.vert_base]
  · rintro ⟨-, h2, h3, h4⟩
    refine ⟨(τ z.1).1, ?_, Prod.ext ?_ h2.symm⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rcases hΓ.eq_or_eq_or_eq_of_vert_eq (h3.trans (G.vert_base _).symm) with e | e | e <;>
        tauto
    · rw [← h4]
      simp [τ]

omit [Fintype V] [Fintype P] [Fintype D] in
/-- The end of a half edge is a leg on the square of its coupon at the place of its leg. -/
theorem isLegAt_half (hΓ : Γ.IsTrivalent) (d : D) (probe : Bool) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hpos : 29 / 25 * bend (2 * x - 1) = legPosition Γ G.base d) :
    IsLegAt (G.halfStrand d probe) (G.halfFraming d probe)
      (G.vertexMap (Γ.vert d) ∘ layerSquare probe) false (!probe) x := by
  obtain ⟨δ, hδ, hd⟩ := exists_hasDerivAt_halfStrand (G := G) hΓ d probe (s := 0) (by simp)
  obtain ⟨δx, hδx, hbx⟩ := exists_hasDerivAt_bend_affine hx
  obtain ⟨δy, hδy, hby⟩ :=
    exists_hasDerivAt_bend_affine (x := level (!probe)) (by cases probe <;> simp [level])
  have hq : layerSquare probe (x, level (!probe)) =
      (legPosition Γ G.base d, 3 / 4, layerHeight probe) := by
    cases probe <;> simp only [layerSquare, hpos] <;> norm_num [level, bend, outward]
  have hk : HasFDerivAt (layerSquare probe)
      (((29 / 25 * δx : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (((-outward probe * (1 / 4 * δy) : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0))
      (x, level (!probe)) :=
    ((hbx.const_mul (29 / 25)).comp_hasFDerivAt (f := Prod.fst) (x, level (!probe))
      hasFDerivAt_fst).prodMk
      (((((hby.const_mul (1 / 4)).const_mul (-outward probe)).const_add (1 / 2)).comp_hasFDerivAt
        (f := Prod.snd) (x, level (!probe)) hasFDerivAt_snd).prodMk (hasFDerivAt_const _ _))
  obtain ⟨hmem, -⟩ := layerSquare_mem probe (x, level (!probe))
  have hm := ((G.vertexMap_positive (Γ.vert d)).contDiffOn.contDiffAt
    (isOpen_vertexDom.mem_nhds hmem)).differentiableAt (by simp)
  have hfd := (hm.hasFDerivAt.comp (x, level (!probe)) hk).fderiv
  have hdet := (G.vertexMap_positive (Γ.vert d)).det_pos _ hmem
  have hev : G.starMap (Γ.vert d) =ᶠ[𝓝 (legPosition Γ G.base d, 3 / 4, layerHeight probe)]
      G.vertexMap (Γ.vert d) :=
    eventually_of_mem (isOpen_vertexDom.mem_nhds (hq ▸ hmem)) fun _ h => starMap_of_mem h
  rw [hq] at hfd hdet
  rw [halfHeight_ends.1, hev.fderiv_eq] at hd
  have hν : G.halfFraming d probe 0 = fderiv ℝ (G.vertexMap (Γ.vert d))
      (legPosition Γ G.base d, 3 / 4, layerHeight probe) (0, 0, layerFraming probe) := by
    rw [halfFraming, halfHeight_ends.1, hev.fderiv_eq]
  have hl : level false = (0 : ℝ) := by simp [level]
  refine ⟨?_, ⟨0, δ / (1 / 4 * δy), by positivity, ?_⟩, ?_⟩
  · rw [hl, halfStrand, halfHeight_ends.1, hev.self_of_nhds, Function.comp_apply, hq]
  · rw [hl, hd.deriv, hfd, zero_smul, zero_add]
    simp only [ContinuousLinearMap.comp_apply, ← map_smul]
    congr 1
    cases probe <;> simp [outward] <;> field_simp
  · rw [hl, hν, hfd]
    simp only [ContinuousLinearMap.comp_apply]
    rw [det3_map]
    refine mul_pos hdet ?_
    cases probe <;> simp [det3, outward, layerFraming] <;> positivity

/-- The legs are attached to the squares of their coupons in the order of the places. -/
theorem forall₂_legs_halfShape
    (φ : ∀ v p, G.halfBase ly col up p false v ⟶ G.halfBase ly col up p true v)
    (c : Fin (G.halfGraph ly hΓ up).coupons) :
    List.Forall₂ (fun z x => IsLegAt ((G.halfShape ly col up hΓ φ).strand z.1)
        ((G.halfShape ly col up hΓ φ).framing z.1) ((G.halfShape ly col up hΓ φ).plaque c) z.2
        (!ly ((Fintype.equivFin (V × P)).symm c).2) x)
      ((G.halfGraph ly hΓ up).legs c (!ly ((Fintype.equivFin (V × P)).symm c).2))
      [1 / 10, 1 / 2, 9 / 10] := by
  set τ := (Fintype.equivFin (D × P)).symm
  set κ := (Fintype.equivFin (V × P)).symm
  have key : ∀ (d : D) (x : ℝ), Γ.vert d = (κ c).1 → x ∈ Icc (0 : ℝ) 1 →
      29 / 25 * bend (2 * x - 1) = legPosition Γ G.base d →
      IsLegAt ((G.halfShape ly col up hΓ φ).strand (Fintype.equivFin (D × P) (d, (κ c).2)))
        ((G.halfShape ly col up hΓ φ).framing (Fintype.equivFin (D × P) (d, (κ c).2)))
        ((G.halfShape ly col up hΓ φ).plaque c) false (!ly (κ c).2) x := fun d x hd hx hpos => by
    have h := isLegAt_half (G := G) hΓ d (ly (κ c).2) hx hpos
    rw [hd] at h
    have e : τ (Fintype.equivFin (D × P) (d, (κ c).2)) = (d, (κ c).2) :=
      Equiv.symm_apply_apply _ _
    change IsLegAt (G.halfStrand (τ _).1 (ly (τ _).2)) (G.halfFraming (τ _).1 (ly (τ _).2))
      (fun q => G.vertexMap (κ c).1 (layerSquare (ly (κ c).2) q)) false (!ly (κ c).2) x
    rw [e]
    exact h
  obtain ⟨hp1, hp0, hp2⟩ := G.legPosition_values hΓ (κ c).1
  change List.Forall₂ _ (bif (!ly (κ c).2) == !ly (κ c).2 then _ else []) _
  rw [beq_self_eq_true, cond_true]
  refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil))
  all_goals
    refine key _ _ (by simp [Γ.vert_rot_apply, G.vert_base, κ]) (by norm_num) ?_
    simp only [κ] at hp0 hp1 hp2
    simp only [hp0, hp1, hp2]
    norm_num [bend]

omit [Fintype V] [Fintype P] [Fintype D] in
/-- The half edge of an end of an edge reaches the face of the box at the place of its layer. -/
theorem halfStrand_endDart_face [Fintype E] (hΓ : Γ.IsTrivalent) {pos : P → ℝ}
    {σ : Fin (Fintype.card E) → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hσ : IsCutBoxes G up ly pos σ) (e : E)
    (p : P) (top : Bool) :
    G.halfStrand (G.endDart e (top == up e)) (ly p) 1 =
      σ (Fintype.equivFin E e) (1 / 2, pos p, level top) := by
  have hd : G.away up (G.endDart e (top == up e)) = !top := by
    rw [away, isHead_endDart, edge_endDart]
    cases top <;> cases up e <;> rfl
  have ha := (halfStrand_band (G := G) hΓ up (G.endDart e (top == up e)) (ly p) (s := 1)
    (by norm_num)).1
  have hb := (hσ.outer e p top).self_of_nhds.1
  rw [edge_endDart, hd] at ha
  simp only [mul_zero, sub_zero, sub_self, Bool.not_not] at ha hb
  exact ha.trans hb.symm

/-- **The layers are data outside the boxes.** -/
theorem isOuter_halfShape [Fintype E] (hly : Function.Injective ly) {pos : P → ℝ}
    {σ : Fin (Fintype.card E) → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hσ : IsCutBoxes G up ly pos σ)
    {R : Fin (Fintype.card E) → Boundary C}
    (hR : ∀ e, (R (Fintype.equivFin E e)).pts =
      range fun p => ((1 / 2, pos p), (1, 0), col p e, !ly p))
    (φ : ∀ v p, G.halfBase ly col up p false v ⟶ G.halfBase ly col up p true v) :
    IsOuter σ R R (G.halfShape ly col up hΓ φ) := by
  set τ := (Fintype.equivFin (D × P)).symm
  set κ := (Fintype.equivFin (V × P)).symm
  have hlegs : ∀ c top z, z ∈ (G.halfGraph ly hΓ up).legs c top ↔
      top = (!ly (κ c).2) ∧ z.2 = false ∧ Γ.vert (τ z.1).1 = (κ c).1 ∧
        (τ z.1).2 = (κ c).2 := mem_legs_halfGraph hΓ
  have hfree : ∀ b, (G.halfGraph ly hΓ up).IsFree b → b.2 = true := by
    rintro ⟨r, e⟩ ⟨-, hb⟩
    by_contra he
    exact hb (Fintype.equivFin (V × P) (Γ.vert (τ r).1, (τ r).2)) (!ly (τ r).2)
      ((hlegs _ _ _).2 ⟨by simp [κ], Bool.eq_false_iff.2 he, by simp [κ], by simp [κ]⟩)
  have htrue : ∀ r, (G.halfGraph ly hΓ up).IsFree (r, true) := fun r =>
    ⟨rfl, fun c top h => by simpa using ((hlegs c top _).1 h).2.1⟩
  exact
  { strand_contDiff := fun r => (contDiff_half hΓ _ _).1
    framing_contDiff := fun r => (contDiff_half hΓ _ _).2
    plaque_contDiff := fun c => contDiff_iff_contDiffAt.2 fun q =>
      ((G.vertexMap_positive _).contDiffOn.contDiffAt
        (isOpen_vertexDom.mem_nhds (layerSquare_mem _ q).1)).comp q
        (by
          have := contDiff_bend
          unfold layerSquare
          fun_prop)
    framing_independent := fun r s hs => linearIndependent_half hΓ _ _ hs
    plaque_immersion := fun c q hq => injective_fderiv_layerSquare _ _ hq
    annular_periodic := fun r h => by simp at h
    strand_injective := fun r r' s hs s' hs' h => by
      obtain ⟨hd, hl, hs⟩ := halfStrand_inj hΓ hs hs' h
      exact ⟨τ.injective (Prod.ext hd (hly hl)), Or.inl hs⟩
    plaque_injective := fun c c' q hq q' hq' h => by
      obtain ⟨hv, hl, hq⟩ := vertexMap_layerSquare_inj hq hq' h
      exact ⟨κ.injective (Prod.ext hv (hly hl)), hq⟩
    strand_plaque := fun r c s hs q hq h => by
      obtain ⟨hv, hl, rfl, hq2⟩ := halfStrand_eq_layerSquare hΓ hs hq h
      exact ⟨false, !ly (κ c).2, (hlegs _ _ _).2 ⟨rfl, rfl, hv, hly hl⟩, by simp [level], hq2⟩
    legs_attached := fun c top => by
      by_cases htop : top = !ly (κ c).2
      swap
      · exact ⟨[], by simp [List.sortedLT_iff_pairwise], by simp,
          by simp [show (top == !ly ((Fintype.equivFin (V × P)).symm c).2) = false from
            beq_eq_false_iff_ne.2 htop]⟩
      refine ⟨[1 / 10, 1 / 2, 9 / 10], by simp [List.sortedLT_iff_pairwise]; norm_num,
        by simp; norm_num, ?_⟩
      subst htop
      exact forall₂_legs_halfShape hΓ φ c
    free_end := fun b hb => by
      obtain ⟨r, e⟩ := b
      obtain rfl : e = true := hfree _ hb
      refine ⟨Fintype.equivFin E (Γ.edge (τ r).1), !G.away up (τ r).1,
        ((1 / 2, pos (τ r).2), (1, 0),
        col (τ r).2 (Γ.edge (τ r).1), !ly (τ r).2), by simp [hR]; exact ⟨_, rfl, rfl, rfl⟩,
        rfl, ?_, ?_⟩
      · change (!ly (τ r).2) = ((true == (bif ly (τ r).2 then !G.away up (τ r).1
          else G.away up (τ r).1)) == !(!G.away up (τ r).1))
        cases ly (τ r).2 <;> cases G.away up (τ r).1 <;> rfl
      refine isOuterEnd_of_eventuallyEq ?_ ?_
      all_goals
        have ht : Tendsto (fun s : ℝ => toEnd true s) (𝓝 (level true)) (𝓝 0) := by
          have : Continuous fun s : ℝ => toEnd true s := by unfold toEnd; fun_prop
          simpa [toEnd] using this.tendsto (level true)
        filter_upwards [Ioo_mem_nhds (show (15 / 16 : ℝ) < level true by norm_num [level])
          (show level true < 17 / 16 by norm_num [level]),
          ht.eventually (hσ.outer (Γ.edge (τ r).1) (τ r).2 (!G.away up (τ r).1))] with s hs hbox
        have ha := halfStrand_band (G := G) hΓ up (τ r).1 (ly (τ r).2) hs
        have hte : toEnd true s = s - 1 := by simp [toEnd, outward, level]
        simp only [hte] at hbox ⊢
      · exact ha.1.trans hbox.1.symm
      · exact ha.2.trans hbox.2.symm
    boundary_covered := fun j top a ha => by
      obtain ⟨e, rfl⟩ := (Fintype.equivFin E).surjective j
      obtain ⟨p, rfl⟩ : ∃ p, ((1 / 2, pos p), (1, 0), col p e, !ly p) = a := by
        cases top <;> simpa [hR] using ha
      refine ⟨(Fintype.equivFin (D × P) (G.endDart e (top == up e), p), true), htrue _, ?_⟩
      have he : τ (Fintype.equivFin (D × P) (G.endDart e (top == up e), p)) =
          (G.endDart e (top == up e), p) := Equiv.symm_apply_apply _ _
      change G.halfStrand (τ _).1 (ly (τ _).2) (level true) = _
      rw [he]
      simpa [facePoint, level] using halfStrand_endDart_face hΓ hσ e p top
    strand_box := fun j r s hs hbox => by
      obtain ⟨e, rfl⟩ := (Fintype.equivFin E).surjective j
      exact ⟨true, htrue r, by
        simpa [level] using eq_one_of_halfStrand_mem_band hΓ hs (hσ.image_subset e hbox)⟩
    plaque_box := fun j c q hq hbox => by
      obtain ⟨e, rfl⟩ := (Fintype.equivFin E).surjective j
      obtain ⟨⟨t, u, z⟩, ⟨ht, hu, hz⟩, hqq⟩ := hσ.image_subset e hbox
      exact G.bandMap_ne_vertexMap e
        (q := (t, u, z)) ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hu, hz⟩ _
        (layerSquare_mem _ q).1 (layerSquare_mem _ q).2 hqq }

end Shape

end ThickGraph

end LatticeConjectures.Skein
