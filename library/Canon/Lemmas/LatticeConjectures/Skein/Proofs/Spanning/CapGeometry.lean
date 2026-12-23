/-
Where the content boxes of the vertices meet the capped parts of the boxes of the edges.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.BandBox
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.VertexRow
import Canon.Lemmas.RibbonGraph.Surface.CubeBoundary
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The places of the caps

In the box of an edge two caps stand over the heights `[1 / 6, 1 / 3]` and `[5 / 6, 11 / 12]`
with the middle lane between them. For suitable profiles their outer bases touch the tops of the
content boxes of the two ends in the points of the legs and these boxes meet the box of the edge
between the outer bases nowhere else.

## Main definitions

* `LatticeConjectures.Skein.IsCapProfile`: the profiles.
* `LatticeConjectures.Skein.ThickGraph.legPoint`: the point of a leg on a content box.
* `LatticeConjectures.Skein.capPlace`, `LatticeConjectures.Skein.lanePlace`: caps and lane.

## Main results

* `LatticeConjectures.Skein.ThickGraph.mem_boundary_vertexRow_iff`: the points of the legs.
* `LatticeConjectures.Skein.IsCapProfile.bandBox_eq_contentBox`: where the boxes meet.
* `LatticeConjectures.Skein.IsCapProfile.isLegAt_content`: the contents are attached to the caps.
* `LatticeConjectures.Skein.IsCapProfile.isLegAt_lane`: so are the lanes.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB Set Filter RibbonGraphB RibbonDiagramB
open scoped ContDiff Topology

universe v w u

noncomputable section

namespace LatticeConjectures.Skein

/-- The height of the outer base of a cap in the box of an edge. -/
def capLevel (b : Bool) : ℝ :=
  bif b then 11 / 12 else 1 / 6

/-- The square of the cap at an end of an edge, in the cube of the box of the edge. -/
def capPlace (b : Bool) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, 1 / 4 + q.1 / 2, bif b then 5 / 6 + q.2 / 12 else 1 / 6 + q.2 / 6)

/-- The lane between the two caps, in the cube of the box of the edge. -/
def lanePlace (s : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, 1 / 2, 1 / 3 + s / 2)

/-- The lower cap is the square of a coupon in the lower half. -/
theorem squeeze_square_eq_capPlace (q : ℝ × ℝ) : squeeze false (square q) = capPlace false q := by
  simp [squeeze, square, capPlace, level]
  ring

/-- The upper cap is the square of a coupon in the upper quarter. -/
theorem squeeze_squeeze_square_eq_capPlace (q : ℝ × ℝ) :
    squeeze true (squeeze true (square q)) = capPlace true q := by
  simp [squeeze, square, capPlace, level]
  ring

/-- The caps are smooth. -/
theorem contDiff_capPlace (b : Bool) : ContDiff ℝ ∞ (capPlace b) := by
  cases b <;> (unfold capPlace; simp only [cond_true, cond_false]; fun_prop)

/-- The lane is smooth. -/
theorem contDiff_lanePlace : ContDiff ℝ ∞ lanePlace := by
  unfold lanePlace
  fun_prop

/-- The differential of a cap. -/
theorem fderiv_capPlace (b : Bool) (q z : ℝ × ℝ) :
    fderiv ℝ (capPlace b) q z = (0, z.1 / 2, (bif b then 1 / 12 else 1 / 6) * z.2) := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => 1 / 4 + q.1 / 2)
      ((1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) q := by
    simpa [div_eq_inv_mul] using
      ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q)).const_mul (1 / 2)).const_add (1 / 4)
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => bif b then 5 / 6 + q.2 / 12 else 1 / 6 + q.2 / 6)
      ((bif b then 1 / 12 else 1 / 6 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
    cases b <;> simp only [cond_true, cond_false]
    · simpa [div_eq_inv_mul] using
        ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q)).const_mul (1 / 6)).const_add (1 / 6)
    · simpa [div_eq_inv_mul] using
        ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q)).const_mul (1 / 12)).const_add
          (5 / 6)
  rw [show fderiv ℝ (capPlace b) q = _ from
    ((hasFDerivAt_const (1 / 2 : ℝ) q).prodMk (h1.prodMk h2)).fderiv]
  simp
  ring

/-- The velocity of the lane. -/
theorem deriv_lanePlace (s : ℝ) : deriv lanePlace s = (0, 0, 1 / 2) :=
  ((hasDerivAt_const s (1 / 2 : ℝ)).prodMk ((hasDerivAt_const s (1 / 2 : ℝ)).prodMk
    (((hasDerivAt_id s).div_const 2).const_add (1 / 3)))).deriv

/-- The caps keep to the heights between `1 / 6` and `11 / 12`. -/
theorem capPlace_height {b : Bool} {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    (capPlace b q).2.2 ∈ Icc (1 / 6 : ℝ) (11 / 12) := by
  obtain ⟨h0, h1⟩ := hq.2
  cases b <;> simp only [capPlace, cond_true, cond_false] <;> constructor <;> linarith

/-- A cap reaches a height of an outer base only in its own outer base. -/
theorem eq_of_capPlace_height {b b' : Bool} {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (h : (capPlace b q).2.2 = capLevel b') : b = b' ∧ q.2 = level b := by
  obtain ⟨h0, h1⟩ := hq.2
  cases b <;> cases b' <;> simp [capPlace, capLevel, level] at h ⊢ <;> linarith

/-- The lane meets a cap only in its end on the inner base of the cap. -/
theorem eq_of_lanePlace_eq_capPlace {b : Bool} {q : ℝ × ℝ} {s : ℝ} (hq : q ∈ unitSquare)
    (hs : s ∈ Icc (0 : ℝ) 1) (h : lanePlace s = capPlace b q) :
    s = level b ∧ q.2 = level (!b) := by
  obtain ⟨h0, h1⟩ := hq.2
  obtain ⟨h2, h3⟩ := hs
  cases b <;> simp [lanePlace, capPlace, level] at h ⊢ <;> constructor <;> linarith [h.2]

/-- The two caps have no common point. -/
theorem capPlace_injective {b b' : Bool} {q q' : ℝ × ℝ} (hq : q ∈ unitSquare)
    (hq' : q' ∈ unitSquare) (h : capPlace b q = capPlace b' q') : b = b' ∧ q = q' := by
  obtain ⟨h0, h1⟩ := hq.2
  obtain ⟨h0', h1'⟩ := hq'.2
  cases b <;> cases b' <;> simp only [capPlace, one_div, cond_false, Prod.ext_iff, add_right_inj,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, div_left_inj', true_and, cond_true,
    Bool.false_eq_true, false_and, Bool.true_eq_false] at h ⊢ <;>
    first | linarith [h.2] | (constructor <;> linarith [h.1, h.2])

variable {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*}
  {Γ : CombinatorialMapB D V E F} (G : ThickGraph Γ)

/-- The profiles of the content boxes and of the boxes of the edges for capped data: the legs
lie at the places of the row, the content boxes end at the level `39 / 32` and the outer bases
of the caps lie at this level too. -/
structure IsCapProfile (P : V → BoxProfile) (Q : BandProfile) : Prop where
  across_left : ∀ v, (P v).across (1 / 4) = -1
  across_middle : ∀ v, (P v).across (5 / 8) = 0
  across_right : ∀ v, (P v).across (7 / 8) = 1
  height_two : ∀ v, (P v).height 2 = 39 / 32
  band_across : Q.across (1 / 2) = 0
  along_start : Q.along (1 / 6) = 7 / 128
  along_stop : Q.along (11 / 12) = 121 / 128

namespace ThickGraph

/-- The place of a leg in the row of its vertex. -/
def legY (d : D) : ℝ :=
  if d = G.base (Γ.vert d) then 7 / 8
  else if d = Γ.rot (G.base (Γ.vert d)) then 5 / 8 else 1 / 4

/-- The point of a leg on the top of the cube of the content box of its vertex. -/
def legPoint (d : D) : ℝ × ℝ × ℝ :=
  (1 / 2, G.legY d, 1)

variable {C : Type w}

/-- The points of the row of a vertex are those of the legs. -/
theorem mem_boundary_vertexRow_iff (hΓ : Γ.IsTrivalent) (up : E → Bool) (col : E → C) {v : V}
    {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} :
    a ∈ (boundary (G.vertexRow up col v)).pts ↔
      ∃ d, Γ.vert d = v ∧ a = ((1 / 2, G.legY d), (1, 0), G.legEnd up col d) := by
  let f : Fin 3 → D := ![Γ.rot (Γ.rot (G.base v)), Γ.rot (G.base v), G.base v]
  have hrow : G.vertexRow up col v = listRow (List.ofFn fun i => G.legEnd up col (f i)) := by
    simp [vertexRow, legDarts, f, List.ofFn_succ]
  have hv : ∀ i, Γ.vert (f i) = v := fun i => by
    fin_cases i <;> simp [f, Γ.vert_rot_apply, G.vert_base]
  have hy : ∀ i : Fin 3, G.legY (f i) = laneY 3 i := fun i => by
    rw [legY, hv]
    fin_cases i <;> norm_num [f, laneY, (hΓ _).2, hΓ.rot_rot_ne, hΓ.rot_rot_ne_rot]
  rw [hrow, mem_boundary_listRow_ofFn]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨f i, hv i, by rw [hy]⟩
  · rintro ⟨d, hd, rfl⟩
    have : d = f 0 ∨ d = f 1 ∨ d = f 2 := by
      rcases hΓ.eq_or_eq_or_eq_of_vert_eq (r := G.base v) (d := d)
        (hd.trans (G.vert_base v).symm) with e | e | e <;> simp [f, e]
    rcases this with rfl | rfl | rfl <;> exact ⟨_, by rw [hy]⟩

/-- The point where a leg enters its box, in the chart of its vertex. -/
theorem legTop_mem_vertexDom (d : D) :
    ((legPosition Γ G.base d, 39 / 32, 0) : ℝ × ℝ × ℝ) ∈ vertexDom :=
  G.legLine_mem_vertexDom ⟨by norm_num, by norm_num⟩

end ThickGraph

namespace IsCapProfile

variable {P : V → BoxProfile} {Q : BandProfile} {G}
variable (h : IsCapProfile P Q)

include h

omit [Finite D] [DecidableEq D] in
/-- The bending is undone at the top of a content box. -/
theorem coords_top (v : V) (x : ℝ × ℝ × ℝ) (hx : x.2.2 = 1) :
    (P v).coords (heightMap (fun z => 2 * z) x) =
      ((P v).across x.2.1, 39 / 32, (P v).depth x.1) := by
  have hb : bendWeight 2 = 0 := by
    rw [bendWeight, smoothStep_of_ge (by norm_num) (by norm_num), sub_self]
  simp [BoxProfile.coords, heightMap, hx, unbend, hb, h.height_two v]

/-- The place of a leg lies over its position. -/
theorem across_legY (d : D) :
    (P (Γ.vert d)).across (G.legY d) = legPosition Γ G.base d := by
  unfold ThickGraph.legY legPosition
  split_ifs
  exacts [h.across_right _, h.across_middle _, h.across_left _]

/-- The legs at one vertex have different places. -/
theorem legY_inj (hΓ : Γ.IsTrivalent) {d d' : D} (hv : Γ.vert d = Γ.vert d')
    (he : G.legY d = G.legY d') : d = d' :=
  G.legPosition_inj hΓ hv (by rw [← h.across_legY d, ← h.across_legY d', hv, he])

/-- The point of a leg in space. -/
theorem contentBox_legPoint (d : D) :
    (P (Γ.vert d)).contentBox G (Γ.vert d) (G.legPoint d) =
      G.vertexMap (Γ.vert d) (legPosition Γ G.base d, 39 / 32, 0) := by
  change G.vertexMap _ _ = _
  rw [h.coords_top _ _ rfl]
  simp only [ThickGraph.legPoint, h.across_legY, (P _).depth_half]

/-- **The boxes of the edges meet the content boxes**, between the outer bases of their caps,
only in these bases, at the tops of the content boxes of their ends. -/
theorem bandBox_eq_contentBox {e : E} {v : V} {p x : ℝ × ℝ × ℝ}
    (hp : p.2.2 ∈ Icc (1 / 6 : ℝ) (11 / 12)) (hx : x.2.2 ≤ 1)
    (he : Q.bandBox G e p = (P v).contentBox G v x) :
    ∃ b, p.2.2 = capLevel b ∧ v = Γ.vert (G.endDart e b) ∧ x.2.2 = 1 ∧
      (P v).across x.2.1 =
        legPosition Γ G.base (G.endDart e b) - outward b * Q.across p.2.1 / 4 := by
  have hm := (P v).deriv_height_pos
  have hmono := strictMono_of_deriv_pos Q.deriv_along_pos
  have hq := bandCoreDom_subset (Q.coords_mem p)
  obtain ⟨hu1, hu2⟩ := Q.across_mem p.2.1
  have hd := (bandDepth_mem p.1)
  have hy := vertexCoreDom_subset ((P v).coords_mem (heightMap (fun z => 2 * z) x))
  have ht := Q.along_mem p.2.2
  rcases G.overlap e _ hq v _ hy he with ⟨h4, rfl⟩ | ⟨h4, rfl⟩
  · have hl := legPosition_mem (Γ := Γ) G.base (G.tail e)
    have hmem : ((legPosition Γ G.base (G.tail e) - -Q.across p.2.1 / 4, 1 + 4 * Q.along p.2.2,
        bandDepth p.1) : ℝ × ℝ × ℝ) ∈ vertexDom := by
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
        simp only [BandProfile.coords] at h4 ⊢ <;>
        linarith [hl.1, hl.2, ht.1, ht.2, hd.1, hd.2]
    obtain ⟨-, hc⟩ := G.vertexMap_inj hy hmem (he.symm.trans (G.bandMap_start e _ hq h4))
    simp only [BoxProfile.coords, heightMap, Prod.mk.injEq] at hc
    have h1 : Q.along (1 / 6) ≤ Q.along p.2.2 := hmono.monotone hp.1
    have h2 : 2 ≤ 2 * x.2.2 := (strictMono_of_deriv_pos hm).le_iff_le.1
      (by rw [h.height_two, hc.2.1]; linarith [h.along_start ▸ h1])
    have hx1 : x.2.2 = 1 := by linarith
    have h3 : p.2.2 = 1 / 6 := hmono.injective (by
      have := hc.2.1
      rw [hx1, mul_one, h.height_two] at this
      rw [h.along_start]
      linarith)
    refine ⟨false, by simpa [capLevel] using h3, rfl, hx1, ?_⟩
    have := congrArg Prod.fst (h.coords_top (Γ.vert (G.tail e)) x hx1)
    simp only [BoxProfile.coords, heightMap] at this
    rw [← this, hc.1]
    simp [outward, ThickGraph.endDart]
  · have hl := legPosition_mem (Γ := Γ) G.base (Γ.flip (G.tail e))
    have hmem : ((legPosition Γ G.base (Γ.flip (G.tail e)) + -Q.across p.2.1 / 4,
        1 + 4 * (1 - Q.along p.2.2), bandDepth p.1) : ℝ × ℝ × ℝ) ∈ vertexDom := by
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
        simp only [BandProfile.coords] at h4 ⊢ <;>
        linarith [hl.1, hl.2, ht.1, ht.2, hd.1, hd.2]
    obtain ⟨-, hc⟩ := G.vertexMap_inj hy hmem (he.symm.trans (G.bandMap_end e _ hq h4))
    simp only [BoxProfile.coords, heightMap, Prod.mk.injEq] at hc
    have h1 : Q.along p.2.2 ≤ Q.along (11 / 12) := hmono.monotone hp.2
    have h2 : 2 ≤ 2 * x.2.2 := (strictMono_of_deriv_pos hm).le_iff_le.1
      (by rw [h.height_two, hc.2.1]; linarith [h.along_stop ▸ h1])
    have hx1 : x.2.2 = 1 := by linarith
    have h3 : p.2.2 = 11 / 12 := hmono.injective (by
      have := hc.2.1
      rw [hx1, mul_one, h.height_two] at this
      rw [h.along_stop]
      linarith)
    refine ⟨true, by simpa [capLevel] using h3, rfl, hx1, ?_⟩
    have := congrArg Prod.fst (h.coords_top (Γ.vert (Γ.flip (G.tail e))) x hx1)
    simp only [BoxProfile.coords, heightMap] at this
    rw [← this, hc.1]
    simp [outward, ThickGraph.endDart]
    ring

/-- A point of a leg in the box of an edge is the end of this edge. -/
theorem eq_endDart_of_across (hΓ : Γ.IsTrivalent) {d : D} {e : E} {b : Bool} {r : ℝ}
    (hv : Γ.vert d = Γ.vert (G.endDart e b))
    (he : (P (Γ.vert d)).across (G.legY d) =
      legPosition Γ G.base (G.endDart e b) - outward b * Q.across r / 4) :
    d = G.endDart e b := by
  refine G.legPosition_inj hΓ hv ?_
  rw [h.across_legY] at he
  obtain ⟨h1, h2⟩ := Q.across_mem r
  have hbd : |outward b * Q.across r / 4| < 1 / 2 := by
    rw [abs_lt]
    cases b <;> constructor <;> simp [outward] <;> linarith
  rw [abs_lt] at hbd
  unfold legPosition at he ⊢
  split_ifs at he ⊢ <;> linarith

/-- The outer base of a cap is at the point of its leg. -/
theorem bandBox_capLevel (e : E) (b : Bool) :
    Q.bandBox G e (1 / 2, 1 / 2, capLevel b) = G.vertexMap (Γ.vert (G.endDart e b))
      (legPosition Γ G.base (G.endDart e b), 39 / 32, 0) := by
  cases b
  · have hq := bandCoreDom_subset (Q.coords_mem (1 / 2, 1 / 2, 1 / 6))
    change G.bandMap e (Q.coords (1 / 2, 1 / 2, 1 / 6)) = _
    rw [G.bandMap_start e _ hq (by
      simp only [BandProfile.coords, h.along_start]
      norm_num)]
    simp only [BandProfile.coords, h.band_across, bandDepth_half, h.along_start,
      ThickGraph.endDart, cond_false]
    norm_num
  · have hq := bandCoreDom_subset (Q.coords_mem (1 / 2, 1 / 2, 11 / 12))
    change G.bandMap e (Q.coords (1 / 2, 1 / 2, 11 / 12)) = _
    rw [G.bandMap_end e _ hq (by
      simp only [BandProfile.coords, h.along_stop]
      norm_num)]
    simp only [BandProfile.coords, h.band_across, bandDepth_half, h.along_stop,
      ThickGraph.endDart, cond_true]
    norm_num

/-- The differential of the box of an edge at the outer base of a cap. -/
theorem fderiv_bandBox_capLevel (e : E) (b : Bool) (z : ℝ × ℝ × ℝ) :
    fderiv ℝ (Q.bandBox G e) (1 / 2, 1 / 2, capLevel b) z =
      fderiv ℝ (G.vertexMap (Γ.vert (G.endDart e b)))
        (legPosition Γ G.base (G.endDart e b), 39 / 32, 0)
        (-(outward b * deriv Q.across (1 / 2) / 4 * z.2.1),
          -(outward b * 4 * deriv Q.along (capLevel b) * z.2.2),
          deriv bandDepth (1 / 2) * z.1) := by
  set p₀ : ℝ × ℝ × ℝ := (1 / 2, 1 / 2, capLevel b) with hp₀
  set d := G.endDart e b with hd
  let g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p =>
    (legPosition Γ G.base d - outward b / 4 * Q.across p.2.1,
      (bif b then 5 else 1) - outward b * 4 * Q.along p.2.2, bandDepth p.1)
  have hA := (Q.contDiff_across.differentiable (by simp) (1 / 2)).hasDerivAt.comp_hasFDerivAt
    p₀ ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) (p := p₀)).fst)
  have hB := (Q.contDiff_along.differentiable (by simp) (capLevel b)).hasDerivAt.comp_hasFDerivAt
    p₀ ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) (p := p₀)).snd)
  have hC := (contDiff_bandDepth.differentiable (by simp) (1 / 2)).hasDerivAt.comp_hasFDerivAt
    p₀ (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) (p := p₀))
  have hg0 : g p₀ = (legPosition Γ G.base d, 39 / 32, 0) := by
    cases b <;> simp only [g, hp₀, capLevel, cond_true, cond_false, h.band_across, h.along_start,
      h.along_stop, bandDepth_half, outward] <;> norm_num
  have hg : HasFDerivAt g _ p₀ := ((hA.const_mul (outward b / 4)).const_sub _).prodMk
    (((hB.const_mul (outward b * 4)).const_sub _).prodMk hC)
  have hm : DifferentiableAt ℝ (G.vertexMap (Γ.vert d)) (g p₀) := by
    rw [hg0]
    exact ((G.vertexMap_positive _).contDiffOn.contDiffAt
      (isOpen_vertexDom.mem_nhds (G.legTop_mem_vertexDom d))).differentiableAt (by simp)
  have hev : Q.bandBox G e =ᶠ[𝓝 p₀] G.vertexMap (Γ.vert d) ∘ g := by
    have hc : ContinuousAt (fun p => (Q.coords p).1) p₀ :=
      (continuous_fst.comp Q.contDiff_coords.continuous).continuousAt
    cases b
    · have h0 : (Q.coords p₀).1 < 1 / 4 := by
        simp only [hp₀, BandProfile.coords, capLevel, cond_false, h.along_start]; norm_num
      filter_upwards [hc.eventually (gt_mem_nhds h0)] with p hp
      change G.bandMap e (Q.coords p) = G.vertexMap _ (g p)
      rw [G.bandMap_start e _ (bandCoreDom_subset (Q.coords_mem p)) hp]
      simp [g, hd, BandProfile.coords, ThickGraph.endDart, outward]
      ring_nf
    · have h0 : 3 / 4 < (Q.coords p₀).1 := by
        simp only [hp₀, BandProfile.coords, capLevel, cond_true, h.along_stop]; norm_num
      filter_upwards [hc.eventually (lt_mem_nhds h0)] with p hp
      change G.bandMap e (Q.coords p) = G.vertexMap _ (g p)
      rw [G.bandMap_end e _ (bandCoreDom_subset (Q.coords_mem p)) hp]
      simp [g, hd, BandProfile.coords, ThickGraph.endDart, outward]
      ring_nf
  rw [hev.fderiv_eq, fderiv_comp p₀ hm hg.differentiableAt, hg.fderiv, hg0]
  simp only [ContinuousLinearMap.comp_apply]
  congr 1
  simp only [one_div, ContinuousLinearMap.prod_apply, neg_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst',
    smul_eq_mul, Prod.mk.injEq, neg_inj, and_true]
  refine ⟨?_, ?_⟩ <;> ring

/-- The differential of a content box at the point of a leg, on the vertical vector. -/
theorem fderiv_contentBox_vertical (d : D) (c : ℝ) :
    fderiv ℝ ((P (Γ.vert d)).contentBox G (Γ.vert d)) (G.legPoint d) (0, 0, c) =
      fderiv ℝ (G.vertexMap (Γ.vert d)) (legPosition Γ G.base d, 39 / 32, 0)
        (0, 2 * deriv (P (Γ.vert d)).height 2 * c, 0) := by
  set v := Γ.vert d
  have hc : (fun z : ℝ => (P v).coords (heightMap (fun t => 2 * t) (1 / 2, G.legY d, z))) =ᶠ[𝓝 1]
      fun z => ((P v).across (G.legY d), (P v).height (2 * z), (0 : ℝ)) := by
    filter_upwards [lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)] with z hz
    have hb : bendWeight (2 * z) = 0 := by
      rw [bendWeight, smoothStep_of_ge (by norm_num) (by linarith), sub_self]
    simp only [BoxProfile.coords, heightMap, unbend, hb, (P v).depth_half]
    simp
  have hh : HasDerivAt (fun z => (P v).height (2 * z)) (deriv (P v).height 2 * 2) 1 := by
    have h1 : HasDerivAt (fun z : ℝ => 2 * z) 2 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).const_mul 2
    exact ((P v).contDiff_height.differentiable (by simp) _).hasDerivAt.comp_of_eq 1 h1
      (by norm_num)
  have hin : HasDerivAt (fun z : ℝ => (P v).coords (heightMap (fun t => 2 * t)
      (1 / 2, G.legY d, z))) (0, deriv (P v).height 2 * 2, 0) 1 :=
    ((hasDerivAt_const _ _).prodMk (hh.prodMk (hasDerivAt_const _ _))).congr_of_eventuallyEq hc
  have h0 : (P v).coords (heightMap (fun t => 2 * t) (1 / 2, G.legY d, 1)) =
      (legPosition Γ G.base d, 39 / 32, 0) := by
    rw [h.coords_top v _ rfl, h.across_legY, (P v).depth_half]
  have hm : DifferentiableAt ℝ (G.vertexMap v) (legPosition Γ G.base d, 39 / 32, 0) :=
    ((G.vertexMap_positive _).contDiffOn.contDiffAt
      (isOpen_vertexDom.mem_nhds (G.legTop_mem_vertexDom d))).differentiableAt (by simp)
  have e1 := hm.hasFDerivAt.comp_hasDerivAt_of_eq (1 : ℝ) hin h0.symm
  have e2 := (((contDiffOn_univ.1 ((P v).isPositiveMap_contentBox G v).contDiffOn).differentiable
    (by simp)) (G.legPoint d)).hasFDerivAt.comp_hasDerivAt (1 : ℝ)
      ((hasDerivAt_const (1 : ℝ) (1 / 2 : ℝ)).prodMk
        ((hasDerivAt_const (1 : ℝ) (G.legY d)).prodMk (hasDerivAt_id 1)))
  have e3 := e2.unique e1
  rw [show ((0, 0, c) : ℝ × ℝ × ℝ) = c • (0, 0, 1) by simp, map_smul, e3, ← map_smul]
  congr 1
  simp
  ring

/-- The differential of a content box at the point of a leg, on the vector across the sheets. -/
theorem fderiv_contentBox_depth (d : D) :
    fderiv ℝ ((P (Γ.vert d)).contentBox G (Γ.vert d)) (G.legPoint d) (1, 0, 0) =
      fderiv ℝ (G.vertexMap (Γ.vert d)) (legPosition Γ G.base d, 39 / 32, 0)
        (0, 0, deriv (P (Γ.vert d)).depth (1 / 2)) := by
  set v := Γ.vert d
  have hin : HasDerivAt (fun z : ℝ => (P v).coords (heightMap (fun t => 2 * t)
      (z, G.legY d, 1))) (0, 0, deriv (P v).depth (1 / 2)) (1 / 2) := by
    have hc : (fun z : ℝ => (P v).coords (heightMap (fun t => 2 * t) (z, G.legY d, 1))) =
        fun z => ((P v).across (G.legY d), (39 / 32 : ℝ), (P v).depth z) :=
      funext fun z => h.coords_top v _ rfl
    rw [hc]
    exact (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk
      ((P v).contDiff_depth.differentiable (by simp) _).hasDerivAt)
  have h0 : (P v).coords (heightMap (fun t => 2 * t) (1 / 2, G.legY d, 1)) =
      (legPosition Γ G.base d, 39 / 32, 0) := by
    rw [h.coords_top v _ rfl, h.across_legY, (P v).depth_half]
  have hm : DifferentiableAt ℝ (G.vertexMap v) (legPosition Γ G.base d, 39 / 32, 0) :=
    ((G.vertexMap_positive _).contDiffOn.contDiffAt
      (isOpen_vertexDom.mem_nhds (G.legTop_mem_vertexDom d))).differentiableAt (by simp)
  have e1 := hm.hasFDerivAt.comp_hasDerivAt_of_eq (1 / 2 : ℝ) hin h0.symm
  have e2 := (((contDiffOn_univ.1 ((P v).isPositiveMap_contentBox G v).contDiffOn).differentiable
    (by simp)) (G.legPoint d)).hasFDerivAt.comp_hasDerivAt (1 / 2 : ℝ)
      ((hasDerivAt_id (1 / 2 : ℝ)).prodMk (hasDerivAt_const (1 / 2 : ℝ) ((G.legY d), (1 : ℝ))))
  exact e2.unique e1

/-- A curve that ends at the point of a leg from below, upright, framed across the sheets, is
attached by the content box to the outer base of the cap there. -/
theorem isLegAt_content {e : E} {b e' : Bool} {γ ν : ℝ → ℝ × ℝ × ℝ} {μ : ℝ}
    (hγ : Differentiable ℝ γ) (hp : γ (level e') = G.legPoint (G.endDart e b))
    (hν : ν (level e') = (1, 0, 0)) (hd : deriv γ (level e') = (0, 0, μ))
    (hμ : 0 < outward e' * μ) :
    IsLegAt
      (fun s => (P (Γ.vert (G.endDart e b))).contentBox G (Γ.vert (G.endDart e b)) (γ s))
      (fun s => fderiv ℝ
        ((P (Γ.vert (G.endDart e b))).contentBox G (Γ.vert (G.endDart e b))) (γ s) (ν s))
      (fun q => Q.bandBox G e (capPlace b q)) e' b (1 / 2) := by
  set d := G.endDart e b
  have hplace : capPlace b (1 / 2, level b) = (1 / 2, 1 / 2, capLevel b) := by
    cases b <;> norm_num [capPlace, capLevel, level]
  have hQ : Differentiable ℝ (Q.bandBox G e) :=
    (contDiffOn_univ.1 (Q.isPositiveMap_bandBox G e).contDiffOn).differentiable (by simp)
  have hP : Differentiable ℝ ((P (Γ.vert d)).contentBox G (Γ.vert d)) :=
    (contDiffOn_univ.1 ((P _).isPositiveMap_contentBox G _).contDiffOn).differentiable (by simp)
  have hk : ∀ z : ℝ × ℝ, fderiv ℝ (fun q => Q.bandBox G e (capPlace b q)) (1 / 2, level b) z =
      fderiv ℝ (G.vertexMap (Γ.vert d)) (legPosition Γ G.base d, 39 / 32, 0)
        (-(outward b * deriv Q.across (1 / 2) / 4 * (z.1 / 2)),
          -(outward b * 4 * deriv Q.along (capLevel b) * ((bif b then 1 / 12 else 1 / 6) * z.2)),
          0) := fun z => by
    rw [fderiv_comp_space (hQ _) ((contDiff_capPlace b).differentiable (by simp) _), hplace,
      fderiv_capPlace, h.fderiv_bandBox_capLevel]
    simp [d]
  have hdet := (G.vertexMap_positive (Γ.vert d)).det_pos _ (G.legTop_mem_vertexDom d)
  set H := 2 * deriv (P (Γ.vert d)).height 2 with hH
  have hH0 : 0 < H := mul_pos two_pos ((P _).deriv_height_pos 2)
  set k : ℝ := 4 * deriv Q.along (capLevel b) * (bif b then 1 / 12 else 1 / 6) with hk'
  have hk0 : 0 < k := by
    have := Q.deriv_along_pos (capLevel b)
    cases b <;> simp only [hk', one_div, cond_false, inv_pos, Nat.ofNat_pos,
      mul_pos_iff_of_pos_right, mul_pos_iff_of_pos_left, gt_iff_lt, cond_true] <;> positivity
  refine ⟨?_, ⟨0, outward e' * μ * H / k, div_pos (mul_pos hμ hH0) hk0, ?_⟩, ?_⟩
  · change (P (Γ.vert d)).contentBox G _ (γ _) = Q.bandBox G e (capPlace b _)
    rw [hp, h.contentBox_legPoint, hplace, h.bandBox_capLevel]
  · rw [deriv_comp_space (hP _) (hγ _), hd, hp, h.fderiv_contentBox_vertical, hk, hk, zero_smul,
      zero_add, ← map_smul, ← map_smul]
    congr 1
    simp only [Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, neg_zero, zero_div, Prod.mk.injEq,
      and_true, true_and]
    have hb := outward_mul_self b
    rw [hH]
    field_simp
    rw [hk']
    linear_combination
      (4 * deriv Q.along (capLevel b) * (bif b then 1 / 12 else 1 / 6) * outward e' * μ *
        deriv (P (Γ.vert d)).height 2) * hb
  · beta_reduce
    rw [hν, hp, h.fderiv_contentBox_depth, hk, hk, det3_map]
    refine mul_pos hdet ?_
    have hb := outward_mul_self b
    have h1 := Q.deriv_across_pos (1 / 2)
    have h3 := (P (Γ.vert d)).deriv_depth_pos (1 / 2)
    refine lt_of_lt_of_eq
      (b := deriv Q.across (1 / 2) / 8 * (k * deriv (P (Γ.vert d)).depth (1 / 2)))
      (by positivity) ?_
    simp only [det3, hk']
    linear_combination (-(deriv Q.across (1 / 2) / 8 * (4 * deriv Q.along (capLevel b) *
      (bif b then 1 / 12 else 1 / 6) * deriv (P (Γ.vert d)).depth (1 / 2)))) * hb

omit h in
/-- The lane is attached to the inner bases of the two caps. -/
theorem isLegAt_lane (Q : BandProfile) (e : E) (b : Bool) :
    IsLegAt (fun s => Q.bandBox G e (lanePlace s))
      (fun s => fderiv ℝ (Q.bandBox G e) (lanePlace s) (1, 0, 0))
      (fun q => Q.bandBox G e (capPlace b q)) b (!b) (1 / 2) := by
  have hplace : capPlace b (1 / 2, level (!b)) = lanePlace (level b) := by
    cases b <;> norm_num [capPlace, lanePlace, level]
  have hQ : Differentiable ℝ (Q.bandBox G e) :=
    (contDiffOn_univ.1 (Q.isPositiveMap_bandBox G e).contDiffOn).differentiable (by simp)
  have hk : ∀ z : ℝ × ℝ,
      fderiv ℝ (fun q => Q.bandBox G e (capPlace b q)) (1 / 2, level (!b)) z =
        fderiv ℝ (Q.bandBox G e) (lanePlace (level b))
          (0, z.1 / 2, (bif b then 1 / 12 else 1 / 6) * z.2) := fun z => by
    rw [fderiv_comp_space (hQ _) ((contDiff_capPlace b).differentiable (by simp) _), hplace,
      fderiv_capPlace]
  refine ⟨congrArg (Q.bandBox G e) hplace.symm,
    ⟨0, (bif b then 6 else 3), by cases b <;> norm_num, ?_⟩, ?_⟩
  · rw [deriv_comp_space (hQ _) (contDiff_lanePlace.differentiable (by simp) _), deriv_lanePlace,
      hk, hk, zero_smul, zero_add, ← map_smul, ← map_smul]
    congr 1
    cases b <;> norm_num [outward]
  · rw [hk, hk, det3_map]
    refine mul_pos ((Q.isPositiveMap_bandBox G e).det_pos _ (mem_univ _)) ?_
    cases b <;> norm_num [det3]

end IsCapProfile

variable {C : Type w} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- At a free end on the top face a ribbon of a diagram points upwards out of the cube. -/
theorem exists_deriv_top_end {A B : Boundary C} (L : Diagram A B)
    {r : Fin L.graph.ribbons} {e : Bool} (hf : L.graph.IsFree (r, e))
    (ht : (L.strand r (level e)).2.2 = 1) :
    ∃ μ, 0 < outward e * μ ∧ deriv (L.strand r) (level e) = (0, 0, μ) := by
  obtain ⟨top, a, -, -, -, hv⟩ := L.free_end (r, e) hf
  have hs := (L.strand_contDiff r).differentiable (by simp)
  set μ := (deriv (L.strand r) (level e)).2.2
  have hd : deriv (L.strand r) (level e) = (0, 0, μ) := hv.deriv_eq hs
  refine ⟨μ, ?_, hd⟩
  have hne : μ ≠ 0 := fun h0 =>
    (L.framing_independent r _ (level_mem_Icc e)).ne_zero 0 (by simp [hd, h0])
  have hg : HasDerivAt (fun τ => (L.strand r (fromEnd e τ)).2.2) (outward e * μ) 0 := by
    have h1 := HasDerivAt.scomp_of_eq (𝕜 := ℝ) (0 : ℝ) (hs (level e)).hasDerivAt
      (hasDerivAt_fromEnd e 0) (fromEnd_zero e).symm
    exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1)
  refine lt_of_le_of_ne ?_ (mul_ne_zero (outward_ne_zero e) hne).symm
  refine ge_of_tendsto (hg.tendsto_slope.mono_left
    (nhdsWithin_mono (0 : ℝ) fun x (hx : x ∈ Iio (0 : ℝ)) => ne_of_lt hx)) ?_
  filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 0 by norm_num)] with τ hτ
  have hle := (L.mem_openSquare_and_mem_Icc_of_mem_support (Or.inl (mem_iUnion.2
    ⟨r, mem_image_of_mem _ (fromEnd_mem (e := e) ⟨hτ.1.le, hτ.2.le⟩)⟩))).2.2
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (by simp only [fromEnd_zero, ht]; linarith) (by linarith [hτ.2])

namespace ThickGraph

/-- A content box is smooth. -/
theorem contDiff_contentBox (P : BoxProfile) (v : V) : ContDiff ℝ ∞ (P.contentBox G v) :=
  contDiffOn_univ.1 (P.isPositiveMap_contentBox G v).contDiffOn

/-- Content boxes are injective, with disjoint images at different vertices. -/
theorem contentBox_eq_imp {P : V → BoxProfile} {v v' : V} {x x' : ℝ × ℝ × ℝ}
    (h : (P v).contentBox G v x = (P v').contentBox G v' x') : v = v' ∧ x = x' := by
  obtain ⟨rfl, -⟩ := G.vertexMap_inj (vertexCoreDom_subset ((P v).coords_mem _))
    (vertexCoreDom_subset ((P v').coords_mem _)) h
  exact ⟨rfl, ((P v).isPositiveMap_contentBox G v).injOn (mem_univ x) (mem_univ x') h⟩

/-- The boxes of the edges are injective, with disjoint images for different edges. -/
theorem bandBox_eq_imp {Q : BandProfile} {e e' : E} {x x' : ℝ × ℝ × ℝ}
    (h : Q.bandBox G e x = Q.bandBox G e' x') : e = e' ∧ x = x' := by
  obtain ⟨he, hx⟩ := G.bandMap_inj (bandCoreDom_subset (Q.coords_mem x))
    (bandCoreDom_subset (Q.coords_mem x')) h
  exact ⟨he, Q.injective_coords hx⟩

end ThickGraph

/-- A lane between two caps misses the contents. -/
theorem IsCapProfile.lane_ne_content {P : V → BoxProfile} {Q : BandProfile}
    (h : IsCapProfile P Q) {e : E} {v : V} {s : ℝ} {x : ℝ × ℝ × ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hx : x.2.2 ≤ 1) : Q.bandBox G e (lanePlace s) ≠ (P v).contentBox G v x := by
  intro he
  obtain ⟨b, hb, -⟩ := h.bandBox_eq_contentBox
    (show (lanePlace s).2.2 ∈ Icc (1 / 6 : ℝ) (11 / 12) from
      ⟨by simp only [lanePlace]; linarith [hs.1], by simp only [lanePlace]; linarith [hs.2]⟩) hx he
  cases b <;> simp [lanePlace, capLevel] at hb <;> linarith [hs.1, hs.2]

end LatticeConjectures.Skein
