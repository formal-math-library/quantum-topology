/-
The data outside the boxes of the vertices at the end of the move, and outside bent boxes.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.BandBend
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.LaneOuter
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.VertexStack

/-!
# The data outside the boxes of the vertices

At the end of the move the part of a loop and a state between the boxes of the vertices consists
of straight lanes along the bands, any number of them on one band, each at its own distance from
the middle. When a bent box lies over the middle of each band, the two short pieces of each lane
between the boxes are data outside all the boxes: they leave the boxes of the vertices vertically
through their tops, at the places in the rows of their distance from the legs, and enter the
bottoms of the bent boxes vertically.

## Main definitions

* `LatticeConjectures.Skein.ThickGraph.laneEndPlace`: the place across of an end of a lane in
  the chart of its vertex.

## Main results

* `LatticeConjectures.Skein.ThickGraph.lane_near`: near its ends a lane runs along the legs.
* `LatticeConjectures.Skein.ThickGraph.isBoxes_stackBendBox`: with the bent boxes of the edges
  these are disjoint boxes.
* `LatticeConjectures.Skein.ThickGraph.exists_segmentOuter`: the short pieces of the lanes are
  data outside all the boxes.
-/

open CombinatorialMapB Set Function RibbonGraphB Filter
open CategoryTheory MonoidalCategory
open scoped ContDiff Topology

noncomputable section

namespace LatticeConjectures.Skein

universe u v w

variable {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*}
  {Γ : CombinatorialMapB D V E F}

namespace StackProfile

variable (K : StackProfile)

/-- The middle of the cube is carried into the plane of the vertex. -/
theorem coords_middle (r h : ℝ) :
    K.coords (1 / 2, r, h) = (K.across r, K.upright h, 0) := by
  simp only [coords, depthPlace_half]

/-- In the middle of the cube the first coordinate points across the sheets. -/
theorem fderiv_stackBox_middle (G : ThickGraph Γ) (v : V) (r h : ℝ) :
    fderiv ℝ (K.stackBox G v) (1 / 2, r, h) (1, 0, 0) =
      deriv depthPlace (1 / 2) •
        fderiv ℝ (G.vertexMap v) (K.across r, K.upright h, 0) (0, 0, 1) := by
  rw [stackBox, fderiv_comp _
    (((G.vertexMap_positive v).contDiffOn.contDiffAt (isOpen_vertexDom.mem_nhds
      (vertexCoreDom_subset (K.coords_mem _)))).differentiableAt (by simp))
    (K.contDiff_coords.differentiable (by simp) _), ContinuousLinearMap.comp_apply,
    K.fderiv_coords_apply, K.coords_middle, ← map_smul]
  simp

end StackProfile

namespace ThickGraph

variable (G : ThickGraph Γ)

/-- The place across of an end of the lane at distance `u` to the left of the middle of an edge,
in the chart of the vertex of that end. -/
def laneEndPlace (e : E) (u : ℝ) (b : Bool) : ℝ :=
  legPosition Γ G.base (G.endDart e b) + outward b * (u / 4)

/-- The places of the ends of lanes lie between the sides of the boxes. -/
theorem laneEndPlace_mem (e : E) (b : Bool) {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    G.laneEndPlace e u b ∈ Icc (-(95 / 64) : ℝ) (11 / 8) := by
  obtain ⟨h1, h2⟩ := legPosition_mem Γ G.base (G.endDart e b)
  cases b <;> simp only [laneEndPlace, outward, Bool.false_eq_true, if_false, if_true] <;>
    constructor <;> linarith [hu.1, hu.2]

/-- Near an end of an edge a lane runs along the leg of the vertex. -/
theorem lane_near (e : E) (b : Bool) {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) {y : ℝ}
    (hy : y ∈ Ioo (0 : ℝ) 2) :
    G.lanePoint e u (endLength b y) =
        G.vertexMap (Γ.vert (G.endDart e b)) (G.laneEndPlace e u b, y, 0) ∧
      G.laneFraming e u (endLength b y) = fderiv ℝ (G.vertexMap (Γ.vert (G.endDart e b)))
        (G.laneEndPlace e u b, y, 0) (0, 0, 1) := by
  have h1 : 1 + 4 * ((y - 1) / 4) = y := by ring
  have h2 : 1 + 4 * (1 - (1 - (y - 1) / 4)) = y := by ring
  cases b <;>
    simp only [endLength, endDart, laneEndPlace, outward, lanePoint, laneFraming, cond_false,
      cond_true, Bool.false_eq_true, if_false, if_true, neg_one_mul, one_mul, ← sub_eq_add_neg]
  · by_cases h : (y - 1) / 4 ≤ 0
    · simp only [h, ↓reduceIte, h1, and_self]
    · have hf := G.band_start_frame e hu (t := (y - 1) / 4) ⟨not_le.1 h, by linarith [hy.2]⟩
      rw [h1] at hf
      simp only [h, show (y - 1) / 4 < 1 by linarith [hy.2], ↓reduceIte]
      exact hf
  · have h0 : ¬ 1 - (y - 1) / 4 ≤ 0 := by linarith [hy.2]
    by_cases h : 1 - (y - 1) / 4 < 1
    · have hf := G.band_end_frame e hu (t := 1 - (y - 1) / 4) ⟨by linarith [hy.2], h⟩
      rw [h2] at hf
      simp only [h0, h, ↓reduceIte]
      exact hf
    · simp only [h0, h, ↓reduceIte, h2, and_self]

/-- A lane goes on vertically in the box of the vertex of each of its ends, through the top. -/
theorem exists_stackEnd (K : StackProfile) {e : E} {b : Bool} {v : V}
    (hv : Γ.vert (G.endDart e b) = v) {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    ∃ (φ : ℝ → ℝ) (c : ℝ), ContDiff ℝ ∞ φ ∧ (∀ s, 0 < deriv φ s) ∧
      φ (level b) = endLength b (K.upright 1) ∧ 0 < c ∧
      IsOuterEnd (K.stackBox G v) (fun s => G.lanePoint e u (φ s))
        (fun s => c • G.laneFraming e u (φ s)) b true
        (1 / 2, K.rowAt (G.laneEndPlace e u b)) (1, 0) := by
  subst hv
  obtain ⟨c, hc, hcd⟩ := hasDerivAt_depthPlace (1 / 2)
  refine ⟨fun s => endLength b (K.upright (1 - toEnd b s)), c, ?_, fun s => ?_,
    by simp [toEnd], hc, ?_⟩
  · have hd : ContDiff ℝ ∞ fun s => K.upright (1 - toEnd b s) :=
      K.contDiff_upright.comp (contDiff_const.sub (by unfold toEnd; fun_prop))
    cases b <;> simp only [endLength, cond_false, cond_true]
    exacts [(hd.sub contDiff_const).div_const _,
      contDiff_const.sub ((hd.sub contDiff_const).div_const _)]
  · have hp := K.deriv_upright_pos (1 - toEnd b s)
    have h : HasDerivAt (fun s => K.upright (1 - toEnd b s))
        (deriv K.upright (1 - toEnd b s) * -outward b) s :=
      (K.contDiff_upright.differentiable (by simp) _).hasDerivAt.comp s
        (by simpa [toEnd] using (((hasDerivAt_id s).sub_const (level b)).const_mul
          (outward b)).const_sub 1)
    cases b <;> simp only [endLength, cond_false, cond_true]
    · rw [((h.sub_const 1).div_const 4).deriv]
      simpa [outward] using hp
    · rw [(((h.sub_const 1).div_const 4).const_sub 1).deriv]
      simpa [outward, neg_div] using hp
  · have ht : ∀ᶠ τ in 𝓝 (0 : ℝ), K.upright (1 - τ) ∈ Ioo (0 : ℝ) 2 := by
      filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with τ hτ
      have := strictMono_of_deriv_pos K.deriv_upright_pos
        (show 0 < 1 - τ by linarith [show τ < 1 from hτ])
      rw [K.upright_zero] at this
      exact ⟨this, by linarith [(K.upright_mem (1 - τ)).2]⟩
    have hacr := K.across_rowAt (K.mem_range_across (G.laneEndPlace_mem e b hu))
    filter_upwards [ht] with τ hτ
    have hl : level true - outward true * τ = 1 - τ := by simp [level, outward]
    obtain ⟨hp, hf⟩ := G.lane_near e b hu hτ
    simp only [toEnd_fromEnd, hl, hp, hf]
    exact ⟨by rw [StackProfile.stackBox, Function.comp_apply, K.coords_middle, hacr],
      by rw [K.fderiv_stackBox_middle, hacr, hcd.deriv]⟩

/-- A lane goes on vertically in the bent box of its edge, through the bottom, where the
coordinates of the box run along it. -/
theorem exists_bendEnd (β : BendProfile) {e : E} {u : ℝ} (a : ℝ) (s : Bool) (y : ℝ) {l : ℝ}
    (hl : β.along a = l) (hc : ∀ τ ∈ Icc (-β.width) β.width,
      β.coords (1 / 2, y, τ) = (β.along (a + outward (!s) * τ), u, 0)) :
    ∃ (φ : ℝ → ℝ) (c : ℝ), ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧ φ (level (!s)) = l ∧ 0 < c ∧
      IsOuterEnd (β.bendBox G e) (fun t => G.lanePoint e u (φ t))
        (fun t => c • G.laneFraming e u (φ t)) (!s) false (1 / 2, y) (1, 0) := by
  refine ⟨fun t => β.along (a + (t - level (!s))), deriv bandDepth (1 / 2),
    β.contDiff_along.comp (by fun_prop), fun t => ?_, by simp [hl], deriv_bandDepth_pos _, ?_⟩
  · have h : HasDerivAt (fun t => β.along (a + (t - level (!s))))
        (deriv β.along (a + (t - level (!s))) * 1) t :=
      (β.contDiff_along.differentiable (by simp) _).hasDerivAt.comp t
        (((hasDerivAt_id' t).sub_const (level (!s))).const_add a)
    rw [h.deriv, mul_one]
    exact β.deriv_along_pos _
  · have hw := β.width_pos
    filter_upwards [Ioo_mem_nhds (neg_neg_of_pos hw) hw] with τ hτ
    have hτl : level false - outward false * τ = τ := by simp [level, outward]
    have ht := β.along_mem (a + (fromEnd (!s) τ - level (!s)))
    have hq : β.coords (1 / 2, y, τ) = (β.along (a + (fromEnd (!s) τ - level (!s))), u, 0) := by
      rw [hc τ (Ioo_subset_Icc_self hτ)]
      congr 3
      simp only [fromEnd]
      ring
    simp only [hτl, lanePoint, laneFraming, not_le.2 ht.1, ht.2, if_false, if_true]
    exact ⟨by rw [BendProfile.bendBox, Function.comp_apply, hq],
      by rw [β.fderiv_bendBox_depth, hq]⟩

/-- A lane meets the box of a vertex only up to the top of the box. -/
theorem lane_mem_stackBox (K : StackProfile) {v : V} {e : E} {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (h : G.lanePoint e u t ∈ K.stackBox G v '' Icc 0 1) :
    t ≤ endLength false (K.upright 1) ∨ endLength true (K.upright 1) ≤ t := by
  obtain ⟨x, hx, hxe⟩ := h
  have hdom := vertexCoreDom_subset (K.coords_mem x)
  have hy : (K.coords x).2.1 ≤ K.upright 1 :=
    (strictMono_of_deriv_pos K.deriv_upright_pos).monotone hx.2.2.2
  have hband : G.lanePoint e u t = G.bandMap e (t, u, 0) := by
    simp [lanePoint, not_le.2 ht.1, ht.2]
  have key : ∀ b y, y ∈ Ioo (0 : ℝ) 2 → t = endLength b y → y ≤ K.upright 1 := by
    intro b y hy' hb
    obtain ⟨-, hp⟩ := G.vertexMap_inj hdom (G.lanePlace_mem_vertexDom
      (x := outward b * (u / 4)) (d := G.endDart e b) (by
        cases b <;> simp only [outward, Bool.false_eq_true, if_false, if_true] <;>
          constructor <;> linarith [hu.1, hu.2])
      ⟨by linarith [hy'.1], hy'.2⟩)
      (hxe.trans (hb ▸ (G.lane_near e b hu hy').1))
    rw [hp] at hy
    exact hy
  rcases G.overlap e (t, u, 0) ⟨ht, hu, by norm_num⟩ v _ hdom (hband ▸ hxe.symm) with
    ⟨h1, -⟩ | ⟨h1, -⟩
  · left
    have h1' : t < 1 / 4 := h1
    have := key false (1 + 4 * t) ⟨by linarith [ht.1], by linarith⟩ (by simp [endLength])
    simp only [endLength, cond_false]
    linarith
  · right
    have h1' : 3 / 4 < t := h1
    have := key true (1 + 4 * (1 - t)) ⟨by linarith [ht.2], by linarith⟩ (by simp [endLength])
    simp only [endLength, cond_true]
    linarith

/-- The boxes of different vertices are disjoint boxes. -/
theorem isBoxes_stackBox (K : V → StackProfile) {ι : Type} {vt : ι → V} (hvt : Injective vt) :
    IsBoxes fun j => (K (vt j)).stackBox G (vt j) where
  contDiff _ := contDiffOn_univ.1 ((K _).isPositiveMap_stackBox G _).contDiffOn
  det_pos _ x := ((K _).isPositiveMap_stackBox G _).det_pos x (mem_univ x)
  injOn _ := ((K _).isPositiveMap_stackBox G _).injOn.mono (subset_univ _)
  disjoint i j h := by
    refine (G.vertexMap_disjoint (hvt.ne h)).mono ?_ ?_ <;>
    · rintro _ ⟨x, -, rfl⟩
      exact ⟨_, vertexCoreDom_subset ((K _).coords_mem x), rfl⟩

/-- The boxes of the vertices and the bent boxes of the edges are disjoint boxes, when the tops
of the former stay below the bottoms of the latter. -/
theorem isBoxes_stackBendBox (K : V → StackProfile) (Bd : E → BendProfile) {top : ℝ}
    (htop : top < 147 / 128) (hK : ∀ v, (K v).upright 1 = top) {ι ι' : Type} {vt : ι → V}
    (hvt : Injective vt) {et : ι' → E} (het : Injective et) :
    IsBoxes (Sum.elim (fun j => (K (vt j)).stackBox G (vt j))
      fun k => (Bd (et k)).bendBox G (et k)) := by
  have hS := G.isBoxes_stackBox K hvt
  have hB : ∀ k, IsPositiveMap ((Bd (et k)).bendBox G (et k)) univ := fun k =>
    (Bd _).isPositiveMap_bendBox G _
  have hmixed : ∀ j k, Disjoint ((K (vt j)).stackBox G (vt j) '' Icc 0 1)
      ((Bd (et k)).bendBox G (et k) '' Icc 0 1) := fun j k => by
    rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    obtain ⟨h1, h2⟩ := (Bd (et k)).coords_fst_mem hy
    have hq := bandCoreDom_subset ((Bd (et k)).coords_mem y)
    have hdom := vertexCoreDom_subset ((K (vt j)).coords_mem x)
    have hle : ((K (vt j)).coords x).2.1 ≤ top :=
      hK (vt j) ▸ (strictMono_of_deriv_pos (K (vt j)).deriv_upright_pos).monotone hx.2.2.2
    obtain ⟨v, p, hp, hpe, hp1, -, -⟩ : ∃ v p, p ∈ vertexDom ∧
        G.bandMap (et k) ((Bd (et k)).coords y) = G.vertexMap v p ∧ _ ∧ _ ∧ _ :=
      G.exists_vertexMap_eq hq
        ((G.overlap _ _ hq _ _ hdom hyx).imp And.left And.left)
    obtain ⟨-, rfl⟩ := G.vertexMap_inj hdom hp (hyx.symm.trans hpe)
    rw [hp1] at hle
    rcases min_choice ((Bd (et k)).coords y).1 (1 - ((Bd (et k)).coords y).1) with h | h <;>
      rw [h] at hle <;> linarith
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun i j h => ?_⟩
  · rcases j with j | k
    exacts [hS.contDiff j, contDiffOn_univ.1 (hB k).contDiffOn]
  · rcases j with j | k
    exacts [hS.det_pos j, fun x => (hB k).det_pos x (mem_univ x)]
  · rcases j with j | k
    exacts [hS.injOn j, (hB k).injOn.mono (subset_univ _)]
  · rcases i with i | i <;> rcases j with j | j <;> simp only [Sum.elim_inl, Sum.elim_inr]
    · exact hS.disjoint i j fun h' => h (h' ▸ rfl)
    · exact hmixed i j
    · exact (hmixed j i).symm
    · refine (G.bandMap_disjoint (het.ne fun h' => h (congrArg Sum.inr h'))).mono ?_ ?_ <;>
      · rintro _ ⟨x, -, rfl⟩
        exact ⟨_, bandCoreDom_subset ((Bd _).coords_mem x), rfl⟩

variable {C : Type w} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {ι ι' : Type} {κ : Type*} [Finite κ]

/-- **The short pieces of lanes are data outside all the boxes.** The pieces of lanes between
the tops of the boxes of the vertices and the bottoms of the bent boxes of the edges are data
outside both kinds of boxes when these carry exactly the points of their ends. -/
theorem exists_segmentOuter (K : V → StackProfile) {top : ℝ}
    (htop : top ∈ Ioo (1 : ℝ) (147 / 128)) (hK : ∀ v, (K v).upright 1 = top) {vt : ι → V}
    (hvt : Surjective vt) (Bd : E → BendProfile) {et : ι' → E} (het : Surjective et)
    (e : κ → E) (u : κ → ℝ) (hu : ∀ i, u i ∈ Ioo (-(3 / 4) : ℝ) (3 / 4))
    (hinj : Injective fun i => (e i, u i)) (y : κ → Bool → ℝ)
    (hy₀ : ∀ i, (Bd (e i)).row (y i false) ∈
        Icc (1 / 6 - (Bd (e i)).width) (1 / 6 + (Bd (e i)).width) ∧
      (Bd (e i)).across (1 / 6 - (Bd (e i)).row (y i false)) = u i)
    (hy₁ : ∀ i, (Bd (e i)).row (y i true) ∈
        Icc (5 / 6 - (Bd (e i)).width) (5 / 6 + (Bd (e i)).width) ∧
      (Bd (e i)).across ((Bd (e i)).row (y i true) - 5 / 6) = u i)
    (dir : κ → Bool) (col : κ → C) {B : ι → Boundary C} {A : ι' → Boundary C}
    (hB : ∀ j a, a ∈ (B j).pts ↔ ∃ i b, Γ.vert (G.endDart (e i) b) = vt j ∧
      a = ((1 / 2, (K (vt j)).rowAt (G.laneEndPlace (e i) (u i) b)), (1, 0), col i,
        !(b == dir i)))
    (hA : ∀ k a, a ∈ (A k).pts ↔ ∃ i b, e i = et k ∧
      a = ((1 / 2, y i b), (1, 0), col i, !(b == dir i))) :
    ∃ S₁ : Shape C,
      IsOuter (Sum.elim (fun j => (K (vt j)).stackBox G (vt j))
          fun k => (Bd (et k)).bendBox G (et k))
          (Sum.elim (fun _ => Boundary.empty) A) (Sum.elim B fun _ => Boundary.empty) S₁ ∧
        shapePoints S₁ ⊆ G.core ∧
        shapeFigure S₁ = ⨆ i, (curveFigureOn (Icc ((top - 1) / 4) (19 / 512))
            (G.lanePoint (e i) (u i)) (G.laneFraming (e i) (u i)) (outward (dir i)) (col i) ⊔
          curveFigureOn (Icc (493 / 512) (1 - (top - 1) / 4)) (G.lanePoint (e i) (u i))
            (G.laneFraming (e i) (u i)) (outward (dir i)) (col i)) := by
  have hu1 : ∀ i, u i ∈ Ioo (-1 : ℝ) 1 := fun i =>
    ⟨by linarith [(hu i).1], by linarith [(hu i).2]⟩
  have hband : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1,
      G.lanePoint (e i) (u i) t = G.bandMap (e i) (t, u i, 0) ∧
        G.laneFraming (e i) (u i) t = fderiv ℝ (G.bandMap (e i)) (t, u i, 0) (0, 0, 1) :=
    fun i t ht => by simp [lanePoint, laneFraming, not_le.2 ht.1, ht.2]
  -- a piece enters the bottom of the bent box of its edge vertically
  have hbend : ∀ i s k, e i = et k → ∃ (φ : ℝ → ℝ) (c : ℝ), ContDiff ℝ ∞ φ ∧
      (∀ t, 0 < deriv φ t) ∧ φ (level (!s)) = (bif s then 493 / 512 else 19 / 512) ∧ 0 < c ∧
      IsOuterEnd ((Bd (et k)).bendBox G (et k)) (fun t => G.lanePoint (e i) (u i) (φ t))
        (fun t => c • G.laneFraming (e i) (u i) (φ t)) (!s) false (1 / 2, y i s) (1, 0) :=
    fun i s k hk => hk ▸ G.exists_bendEnd (Bd (e i))
      (bif s then 5 / 6 else 1 / 6) s (y i s)
      (by cases s <;> simp only [cond_false, cond_true, BendProfile.along_start,
        BendProfile.along_stop]) (fun τ hτ => by
        cases s
        · rw [(Bd (e i)).coords_left (hy₀ i).1 hτ, (hy₀ i).2, bandDepth_half]
          simp [outward]
        · rw [(Bd (e i)).coords_right (hy₁ i).1 hτ, (hy₁ i).2, bandDepth_half]
          simp [outward, sub_eq_add_neg])
  set lim : κ × Bool → Bool → ℝ := fun i b =>
    bif i.2 then (bif b then 1 - (top - 1) / 4 else 493 / 512)
    else (bif b then 19 / 512 else (top - 1) / 4) with hlim
  have hstack : ∀ i s, lim (i, s) s = endLength s top := fun i s => by
    cases s <;> simp [hlim, endLength]
  have hends : ∀ i s, lim (i, s) (!s) = bif s then 493 / 512 else 19 / 512 := fun i s => by
    cases s <;> simp [hlim]
  obtain ⟨S₁, h1, h2, h3⟩ := G.exists_laneOuter
    (σ := Sum.elim (fun j => (K (vt j)).stackBox G (vt j))
      fun k => (Bd (et k)).bendBox G (et k))
    (A := Sum.elim (fun _ => (Boundary.empty : Boundary C)) A)
    (B := Sum.elim B fun _ => (Boundary.empty : Boundary C))
    (fun i : κ × Bool => e i.1) (fun i => u i.1) (fun i => hu i.1) (fun i => dir i.1)
    (fun i => col i.1) lim
    (fun i => by
      rcases i with ⟨i, _ | _⟩ <;> simp only [hlim, cond_false, cond_true] <;>
        refine ⟨?_, ?_, ?_⟩ <;> linarith [htop.1, htop.2])
    (fun i i' he hu' t ht ht' => by
      obtain ⟨i, s⟩ := i
      obtain ⟨i', s'⟩ := i'
      obtain rfl := hinj (Prod.ext he hu')
      cases s <;> cases s' <;> first
        | rfl
        | (exfalso
           simp only [hlim, cond_false, cond_true] at ht ht'
           linarith [ht.1, ht.2, ht'.1, ht'.2]))
    (fun i b => by
      obtain ⟨i, s⟩ := i
      obtain rfl | rfl : b = s ∨ b = !s := by cases b <;> cases s <;> simp
      · obtain ⟨j, hj⟩ := hvt (Γ.vert (G.endDart (e i) b))
        obtain ⟨φ, c, hφ, hφ', hφl, hc, ho⟩ := G.exists_stackEnd (K (vt j)) hj.symm (hu1 i)
        refine ⟨Sum.inl j, true, _, φ, c, ?_, hφ, hφ', by rw [hφl, hK, hstack], hc, ho⟩
        simp only [if_true, Sum.elim_inl, hB]
        exact ⟨i, b, hj.symm, by simp⟩
      · obtain ⟨k, hk⟩ := het (e i)
        obtain ⟨φ, c, hφ, hφ', hφl, hc, ho⟩ := hbend i s k hk.symm
        refine ⟨Sum.inr k, false, (1 / 2, y i s), φ, c, ?_, hφ, hφ',
          hφl.trans (hends i s).symm, hc, ho⟩
        simp only [Bool.false_eq_true, if_false, Sum.elim_inr, hA]
        exact ⟨i, s, hk.symm, by cases s <;> cases dir i <;> simp⟩)
    (fun j t a ha => by
      rcases j with j | k <;> cases t <;>
        simp only [Bool.false_eq_true, if_false, if_true, Sum.elim_inl, Sum.elim_inr] at ha
      · simp [Boundary.empty] at ha
      · obtain ⟨i, b, hv, rfl⟩ := (hB j a).1 ha
        obtain ⟨φ, c, -, -, hφl, -, ho⟩ := G.exists_stackEnd (K (vt j)) hv (hu1 i)
        exact ⟨(i, b), b, by simpa [hstack, hφl, hK] using ho.apply_level⟩
      · obtain ⟨i, s, hk, rfl⟩ := (hA k a).1 ha
        obtain ⟨φ, c, -, -, hφl, -, ho⟩ := hbend i s k hk
        exact ⟨(i, s), !s, by simpa [hends, hφl] using ho.apply_level⟩
      · simp [Boundary.empty] at ha)
    (fun i j t ht h => by
      obtain ⟨i, s⟩ := i
      have htI : t ∈ Ioo (0 : ℝ) 1 := by
        cases s <;> simp only [hlim, cond_false, cond_true] at ht <;>
          constructor <;> linarith [htop.1, htop.2, ht.1, ht.2]
      rcases j with j | k
      · have := G.lane_mem_stackBox (K (vt j)) (hu1 i) htI h
        simp only [hK, endLength, cond_false, cond_true] at this
        cases s <;> simp only [hlim, cond_false, cond_true] at ht ⊢ <;> rcases this with h' | h'
        · exact Or.inl (le_antisymm h' ht.1)
        · linarith [htop.2, ht.2]
        · linarith [htop.2, ht.1]
        · exact Or.inr (le_antisymm ht.2 h')
      · obtain ⟨x, hx, hxe⟩ := h
        change G.bandMap (et k) ((Bd (et k)).coords x) = G.lanePoint (e i) (u i) t at hxe
        rw [(hband i t htI).1] at hxe
        obtain ⟨-, hq⟩ := G.bandMap_inj (bandCoreDom_subset ((Bd (et k)).coords_mem x))
          (show ((t, u i, 0) : ℝ × ℝ × ℝ) ∈ bandDom from ⟨htI, hu1 i, by norm_num⟩) hxe
        have hm := (Bd (et k)).coords_fst_mem hx
        rw [hq] at hm
        cases s <;> simp only [hlim, cond_false, cond_true] at ht ⊢
        · exact Or.inr (le_antisymm ht.2 hm.1)
        · exact Or.inl (le_antisymm hm.2 ht.1))
  refine ⟨S₁, h1, h2, ?_⟩
  rw [h3, iSup_prod]
  exact iSup_congr fun i => by rw [iSup_bool_eq, sup_comm]; simp [hlim]

end ThickGraph

end LatticeConjectures.Skein
