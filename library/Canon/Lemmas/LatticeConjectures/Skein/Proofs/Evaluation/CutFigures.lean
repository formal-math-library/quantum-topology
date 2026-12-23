/-
The figure of a state cut at the middles of the edges.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.HalfEdges
import Canon.Lemmas.RibbonGraph.CurveCalculus

/-!
# States cut at the middles of the edges

The figure of a state is the figure of the layer of the half edges in the sheet `z = 0` together
with the straight middles of the edges, and the figure of several layers of half edges is the
union of theirs.

## Main definitions

* `LatticeConjectures.Skein.halfInterval`, `LatticeConjectures.Skein.endLength`: the lengths on an
  edge of the half at one of its ends.
* `LatticeConjectures.Skein.ThickGraph.layerFigure`: the figure of the half edges of one layer.
* `LatticeConjectures.Skein.ThickGraph.midFigure`: the figure of the middle of an edge in a layer.

## Main results

* `LatticeConjectures.Skein.ThickGraph.shapeFigure_halfShape`: the layers of half edges.
* `LatticeConjectures.Skein.ThickGraph.shapeFigure_stateShape`: a state cut at the middles.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB Set Function RibbonGraphB Filter
open scoped ContDiff Topology

noncomputable section

universe u v w

namespace LatticeConjectures.Skein

/-- A change of parameter with velocity of the right sign, and framings changed by positive
multiples, keep the figure of a curve. -/
theorem curveFigureOn_eq_of_change {C : Type w} [Category.{v} C] {I J : Set ℝ} {h : ℝ → ℝ}
    (hJ : h '' I = J) {γ Φ ν ν₀ : ℝ → ℝ × ℝ × ℝ} {σ σ' : ℝ} (X : C)
    (hd : ∀ s ∈ I, γ s = Φ (h s) ∧
      (∃ δ : ℝ, 0 < σ * δ * σ' ∧ deriv γ s = δ • deriv Φ (h s)) ∧
      ∃ b > (0 : ℝ), ν s = b • ν₀ (h s)) :
    curveFigureOn I γ ν σ X = curveFigureOn J Φ ν₀ σ' X := by
  subst hJ
  refine Prod.ext (Set.ext fun z => ?_) rfl
  constructor
  · rintro ⟨s, hs, x, hx, y, hy, e, rfl⟩
    obtain ⟨h1, ⟨δ, hδ, h2⟩, b, hb, h3⟩ := hd s hs
    have hσ' : σ' ≠ 0 := fun h0 => by simp [h0] at hδ
    have hpos : 0 < x * σ * δ / σ' := by
      rw [show x * σ * δ / σ' = x * (σ * δ * σ') / σ' ^ 2 by field_simp]
      positivity
    refine ⟨h s, mem_image_of_mem h hs, x * σ * δ / σ', hpos, y * b, mul_pos hy hb, e * δ, ?_⟩
    rw [h1, h2, h3, smul_smul, smul_smul, smul_smul, div_mul_cancel₀ _ hσ']
  · rintro ⟨_, ⟨s, hs, rfl⟩, x, hx, y, hy, e, rfl⟩
    obtain ⟨h1, ⟨δ, hδ, h2⟩, b, hb, h3⟩ := hd s hs
    have hσ : σ ≠ 0 := fun h0 => by simp [h0] at hδ
    have hδ0 : δ ≠ 0 := fun h0 => by simp [h0] at hδ
    have hpos : 0 < x * σ' / (σ * δ) := by
      rw [show x * σ' / (σ * δ) = x * (σ * δ * σ') / (σ * δ) ^ 2 by field_simp]
      positivity
    refine ⟨s, hs, x * σ' / (σ * δ), hpos, y / b, div_pos hy hb, e / δ, ?_⟩
    rw [h1, h2, h3, smul_smul, smul_smul, smul_smul, div_mul_cancel₀ _ hb.ne',
      div_mul_cancel₀ _ hδ0, show x * σ' / (σ * δ) * σ * δ = x * σ' by field_simp]

end LatticeConjectures.Skein

namespace LatticeConjectures.Skein

/-- The lengths on an edge that the half at one of its ends covers. -/
def halfInterval (head : Bool) : Set ℝ :=
  bif head then Icc (5 / 8) (17 / 16) else Icc (-(1 / 16)) (3 / 8)

/-- The length on an edge of the point at height `y` of the leg of one of its ends. -/
def endLength (head : Bool) (y : ℝ) : ℝ :=
  bif head then 1 - (y - 1) / 4 else (y - 1) / 4

/-- A half edge covers the lengths of its half. -/
theorem image_endLength (head : Bool) :
    (fun s => endLength head (halfHeight s)) '' Icc 0 1 = halfInterval head := by
  have h : halfHeight '' Icc 0 1 = Icc (3 / 4) (5 / 2) := by
    rw [contDiff_halfHeight.continuous.continuousOn.image_Icc_of_monotoneOn zero_le_one
      strictMonoOn_halfHeight.monotoneOn, halfHeight_ends.1, halfHeight_ends.2 1 (by norm_num)]
    norm_num
  rw [show (fun s => endLength head (halfHeight s)) = endLength head ∘ halfHeight from rfl,
    image_comp, h]
  ext T
  cases head <;> simp only [endLength, halfInterval, cond_true, cond_false, mem_image, mem_Icc]
  · refine ⟨?_, fun hT => ⟨4 * T + 1, ⟨by linarith, by linarith⟩, by ring⟩⟩
    rintro ⟨y, hy, rfl⟩
    constructor <;> linarith
  · refine ⟨?_, fun hT => ⟨4 * (1 - T) + 1, ⟨by linarith, by linarith⟩, by ring⟩⟩
    rintro ⟨y, hy, rfl⟩
    constructor <;> linarith

namespace ThickGraph

variable {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*}
  {Γ : CombinatorialMapB D V E F} (G : ThickGraph Γ)
  {C : Type w} [Category.{v} C]

/-- The figure of the half edges of one layer and its coupons. -/
def layerFigure (up : E → Bool) (probe : Bool) (col : E → C) (f : V → Arrow C) : Figure C :=
  (⨆ d, curveFigure (G.halfStrand d probe) (G.halfFraming d probe)
      (outward (bif probe then !G.away up d else G.away up d)) (col (Γ.edge d))) ⊔
    (∅, range fun v => (unitSquare.domRestrict fun q => G.vertexMap v (layerSquare probe q), f v))

/-- The figure of the middle of an edge in a layer. -/
def midFigure (up : E → Bool) (e : E) (probe : Bool) (X : C) : Figure C :=
  curveFigureOn (Icc (3 / 8) (5 / 8)) (fun T => G.bandMap e (T, 0, layerHeight probe))
    (fun T => fderiv ℝ (G.bandMap e) (T, 0, layerHeight probe) (0, 0, layerFraming probe))
    (outward (bif probe then !up e else up e)) X

variable {G}

/-- In the sheet of a state a star follows the middle lines of its edges. -/
theorem starMap_eq_core (hΓ : Γ.IsTrivalent) (d : D) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 3) :
    G.starMap (Γ.vert d) (legPosition Γ G.base d, y, 0) =
        G.corePoint (Γ.edge d) (endLength (G.isHead d) y) ∧
      ∀ c : ℝ, fderiv ℝ (G.starMap (Γ.vert d)) (legPosition Γ G.base d, y, 0) (0, 0, c) =
        c • G.coreFraming (Γ.edge d) (endLength (G.isHead d) y) := by
  have hc : ∀ c : ℝ, ((0 : ℝ), (0 : ℝ), c) = c • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := fun c => by simp
  rcases le_or_gt y 1 with h | h
  · have hv : ((legPosition Γ G.base d, y, 0) : ℝ × ℝ × ℝ) ∈ vertexDom :=
      G.legLine_mem_vertexDom ⟨by linarith [hy.1], by linarith⟩
    have hev : G.starMap (Γ.vert d) =ᶠ[𝓝 (legPosition Γ G.base d, y, 0)]
        G.vertexMap (Γ.vert d) :=
      eventually_of_mem (isOpen_vertexDom.mem_nhds hv) fun _ hp => starMap_of_mem hp
    have hd := G.endDart_isHead d
    refine ⟨?_, fun c => ?_⟩
    · rw [hev.self_of_nhds]
      cases hh : G.isHead d <;>
        simp only [hh, endDart, endLength, lanePoint, cond_true, cond_false] at hd ⊢
      · rw [if_pos (by linarith), hd]
        norm_num
        ring_nf
      · rw [if_neg (by linarith), if_neg (by linarith), hd]
        norm_num
        ring_nf
    · rw [hev.fderiv_eq, hc, map_smul]
      congr 1
      cases hh : G.isHead d <;>
        simp only [hh, endDart, endLength, laneFraming, cond_true, cond_false] at hd ⊢
      · rw [if_pos (by linarith), hd]
        norm_num
        ring_nf
      · rw [if_neg (by linarith), if_neg (by linarith), hd]
        norm_num
        ring_nf
  · have hp : ((legPosition Γ G.base d, y, 0) : ℝ × ℝ × ℝ) ∈
        starColumn (legPosition Γ G.base d) :=
      ⟨⟨by linarith, by linarith⟩, ⟨h, hy.2⟩, by norm_num⟩
    have hev := starMap_eventuallyEq (G := G) hΓ d hp
    have hT : endLength (G.isHead d) y ∈ Ioo (0 : ℝ) 1 := by
      cases G.isHead d <;> simp only [endLength, cond_true, cond_false] <;>
        constructor <;> linarith [hy.2]
    have hl : legBand (G.isHead d) (legPosition Γ G.base d) (legPosition Γ G.base d, y, 0) =
        (endLength (G.isHead d) y, 0, 0) := by
      cases G.isHead d <;> simp [legBand, endLength]
    obtain ⟨A, hA, -, hz⟩ := hasFDerivAt_legBand (G.isHead d) (legPosition Γ G.base d)
      (legPosition Γ G.base d, y, 0)
    have hb := ((G.bandMap_positive (Γ.edge d)).contDiffOn.contDiffAt (isOpen_bandDom.mem_nhds
      (legBand_mem (head := G.isHead d) hp).1)).differentiableAt (by simp)
    refine ⟨?_, fun c => ?_⟩
    · rw [hev.self_of_nhds, Function.comp_apply, hl]
      simp [lanePoint, not_le.2 hT.1, hT.2]
    · rw [hev.fderiv_eq, (hb.hasFDerivAt.comp _ hA).fderiv, ContinuousLinearMap.comp_apply, hz,
        hl, hc, map_smul]
      simp [laneFraming, not_le.2 hT.1, hT.2]

/-- A half edge of a state is the middle line of its edge on its half. -/
theorem curveFigure_half (hΓ : Γ.IsTrivalent) (up : E → Bool) (d : D) (X : C) :
    curveFigure (G.halfStrand d false) (G.halfFraming d false) (outward (G.away up d)) X =
      curveFigureOn (halfInterval (G.isHead d)) (G.corePoint (Γ.edge d))
        (G.coreFraming (Γ.edge d)) (outward (up (Γ.edge d))) X := by
  have hy : ∀ s, halfHeight s ∈ Ioo (0 : ℝ) 3 := fun s =>
    ⟨by linarith [(halfHeight_mem s).1], by linarith [(halfHeight_mem s).2]⟩
  have hfun : G.halfStrand d false =
      G.corePoint (Γ.edge d) ∘ fun s => endLength (G.isHead d) (halfHeight s) := funext fun s => by
    simpa [halfStrand, layerHeight] using (starMap_eq_core hΓ d (hy s)).1
  refine curveFigureOn_eq_of_change (image_endLength _) X fun s hs =>
    ⟨congrFun hfun s, ?_, 3 / 128, by norm_num, ?_⟩
  · obtain ⟨δ, hδ, hd⟩ := exists_hasDerivAt_halfHeight hs
    have hsum : HasDerivAt (fun s => endLength (G.isHead d) (halfHeight s))
        (-outward (G.isHead d) * (δ / 4)) s := by
      cases G.isHead d
      · simpa [endLength, outward] using (hd.sub_const 1).div_const 4
      · simpa [endLength, outward] using ((hd.sub_const 1).div_const 4).const_sub 1
    have hT : endLength (G.isHead d) (halfHeight s) ∈ Ioo (-(1 / 4) : ℝ) (5 / 4) := by
      obtain ⟨h1, h2⟩ := hy s
      cases G.isHead d <;> simp only [endLength, cond_true, cond_false] <;>
        constructor <;> linarith
    refine ⟨-outward (G.isHead d) * (δ / 4), ?_, ?_⟩
    · rw [away]
      cases G.isHead d <;> cases up (Γ.edge d) <;> simp [outward, hδ]
    · rw [hfun]
      exact (((G.contDiffAt_lane _ (u := 0) (by norm_num) hT).1.differentiableAt
        (by simp)).hasDerivAt.scomp s hsum).deriv
  · rw [halfFraming]
    simpa [layerHeight, layerFraming, outward] using (starMap_eq_core hΓ d (hy s)).2 (3 / 128)

variable [Fintype V] [MonoidalCategory C] [RightRigidCategory C]

/-- **The figure of several layers of half edges is the union of theirs.** -/
theorem shapeFigure_halfShape [Fintype D] {P : Type} [Fintype P] (ly : P → Bool)
    (col : P → E → C) (up : E → Bool) (hΓ : Γ.IsTrivalent)
    (φ : ∀ v p, G.halfBase ly col up p false v ⟶ G.halfBase ly col up p true v) :
    shapeFigure (G.halfShape ly col up hΓ φ) =
      ⨆ p, G.layerFigure up (ly p) (col p) fun v => Arrow.mk (φ v p) := by
  refine Prod.ext ?_ ?_
  · ext z
    simp only [shapeFigure, layerFigure, curveFigure, curveFigureOn, Prod.fst_iSup, Prod.fst_sup,
      iSup_eq_iUnion, sup_eq_union, union_empty, mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨r, s, hs, h⟩
      exact ⟨_, _, s, hs, h⟩
    · rintro ⟨p, d, s, hs, h⟩
      refine ⟨Fintype.equivFin (D × P) (d, p), s, hs, ?_⟩
      change ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ, z =
        (G.halfStrand _ _ s, (a * _) • deriv (G.halfStrand _ _) s,
          b • G.halfFraming _ _ s + c • deriv (G.halfStrand _ _) s, _)
      simpa [halfGraph, halfRibbonColour] using h
  · ext z
    simp only [shapeFigure, layerFigure, curveFigure, curveFigureOn, Prod.snd_iSup, Prod.snd_sup,
      iSup_eq_iUnion, sup_eq_union, iUnion_empty, empty_union, mem_iUnion, mem_range]
    have key : ∀ c, Arrow.mk ((G.halfShape ly col up hΓ φ).colouring.coupon c) =
        Arrow.mk (φ ((Fintype.equivFin (V × P)).symm c).1 ((Fintype.equivFin (V × P)).symm c).2) :=
      fun c => (Arrow.arrow_mk_eqToHom_comp _ _).trans (Arrow.arrow_mk_comp_eqToHom _ _)
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨_, _, Prod.ext rfl (key c).symm⟩
    · rintro ⟨p, v, rfl⟩
      refine ⟨Fintype.equivFin (V × P) (v, p), Prod.ext (funext fun q => ?_) ((key _).trans ?_)⟩
      · change G.vertexMap _ (layerSquare _ _) = G.vertexMap v (layerSquare (ly p) _)
        rw [Equiv.symm_apply_apply]
      · rw [Equiv.symm_apply_apply]

omit [Fintype V] [MonoidalCategory C] [RightRigidCategory C] in
variable (G) in
/-- The ribbon of an edge is two halves and the middle. -/
theorem curveFigure_edge (up : E → Bool) (e : E) (X : C) :
    curveFigure (fun s => G.corePoint e (edgeParam s))
      (fun s => G.coreFraming e (edgeParam s)) (outward (up e)) X =
        curveFigureOn (halfInterval false) (G.corePoint e) (G.coreFraming e) (outward (up e)) X ⊔
          G.midFigure up e false X ⊔
          curveFigureOn (halfInterval true) (G.corePoint e) (G.coreFraming e) (outward (up e))
            X := by
  have h1 : curveFigure (fun s => G.corePoint e (edgeParam s))
      (fun s => G.coreFraming e (edgeParam s)) (outward (up e)) X =
        curveFigureOn (Icc (-(1 / 16)) (17 / 16)) (G.corePoint e) (G.coreFraming e)
          (outward (up e)) X := by
    refine curveFigureOn_eq_of_change ?_ _ fun s hs =>
      ⟨rfl, ?_, 1, one_pos, (one_smul ℝ _).symm⟩
    · rw [show Icc (-(1 / 16) : ℝ) (17 / 16) = Icc (edgeParam 0) (edgeParam 1) by
        rw [edgeParam_zero_one.1, edgeParam_zero_one.2]]
      refine ContinuousOn.image_Icc_of_monotoneOn zero_le_one ?_
        strictMonoOn_edgeParam.monotoneOn
      have := contDiff_bend.continuous
      exact (by unfold edgeParam; fun_prop : Continuous edgeParam).continuousOn
    · obtain ⟨δ, hδ, hd⟩ := exists_hasDerivAt_edgeParam hs
      refine ⟨δ, ?_, ?_⟩
      · cases up e <;> simp [outward, hδ]
      · exact (((G.contDiffAt_lane _ (u := 0) (by norm_num) (edgeParam_mem s)).1.differentiableAt
          (by simp)).hasDerivAt.scomp s hd).deriv
  have h2 : curveFigureOn (Icc (3 / 8) (5 / 8)) (G.corePoint e) (G.coreFraming e)
      (outward (up e)) X = G.midFigure up e false X := by
    refine curveFigureOn_eq_of_change (image_id _) _ fun T hT => ?_
    have hev : G.corePoint e =ᶠ[𝓝 T] fun T => G.bandMap e (T, 0, layerHeight false) := by
      filter_upwards [Ioo_mem_nhds (show (0 : ℝ) < T by linarith [hT.1])
        (show T < 1 by linarith [hT.2])] with x hx
      simp [lanePoint, layerHeight, not_le.2 hx.1, hx.2]
    refine ⟨hev.self_of_nhds, ⟨1, by cases up e <;> simp [outward], ?_⟩, 128 / 3, by norm_num, ?_⟩
    · rw [one_smul, hev.deriv_eq, id]
    · rw [← map_smul]
      simp [laneFraming, layerHeight, layerFraming, outward,
        not_le.2 (show (0 : ℝ) < T by linarith [hT.1]), show T < 1 by linarith [hT.2]]
  rw [h1, ← h2, halfInterval, halfInterval, cond_true, cond_false, ← curveFigureOn_union,
    ← curveFigureOn_union, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num),
    Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]

/-- **A state is the half edges of its layer and the middles of its edges.** -/
theorem shapeFigure_stateShape [Fintype E] (hΓ : Γ.IsTrivalent) (up : E → Bool) (col : E → C)
    (φ : ∀ v, 𝟙_ C ⟶ G.coupColour up col v) :
    shapeFigure (G.stateShape hΓ up col φ) =
      G.layerFigure up false col (fun v => Arrow.mk (φ v)) ⊔
        ⨆ e, G.midFigure up e false (col e) := by
  have hedge := fun e => G.curveFigure_edge up e (col e)
  refine Prod.ext ?_ ?_
  · have hs : (shapeFigure (G.stateShape hΓ up col φ)).1 =
        (⨆ e, curveFigure (fun s => G.corePoint e (edgeParam s))
          (fun s => G.coreFraming e (edgeParam s)) (outward (up e)) (col e)).1 := by
      ext z
      simp only [shapeFigure, curveFigure, curveFigureOn, Prod.fst_iSup, iSup_eq_iUnion,
        mem_iUnion, mem_ofPred_eq]
      constructor
      · rintro ⟨r, s, h⟩
        exact ⟨_, s, h⟩
      · rintro ⟨e, s, h⟩
        refine ⟨Fintype.equivFin E e, s, ?_⟩
        change _ ∧ ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ, z =
          (G.corePoint _ _, (a * _) • deriv (fun s => G.corePoint _ (edgeParam s)) s,
            b • G.coreFraming _ _ + c • deriv (fun s => G.corePoint _ (edgeParam s)) s, _)
        simpa using h
    have hends : (⨆ e, curveFigure (fun s => G.corePoint e (edgeParam s))
        (fun s => G.coreFraming e (edgeParam s)) (outward (up e)) (col e)) =
          (⨆ d, curveFigure (G.halfStrand d false) (G.halfFraming d false)
            (outward (G.away up d)) (col (Γ.edge d))) ⊔
            ⨆ e, G.midFigure up e false (col e) := by
      refine le_antisymm (iSup_le fun e => ?_) (sup_le (iSup_le fun d => ?_) (iSup_le fun e => ?_))
      · rw [hedge]
        refine sup_le (sup_le (le_sup_of_le_left ?_) (le_sup_of_le_right ?_))
          (le_sup_of_le_left ?_)
        · refine le_iSup_of_le (G.endDart e false) (le_of_eq ?_)
          rw [curveFigure_half hΓ, isHead_endDart, edge_endDart]
        · exact le_iSup_of_le e le_rfl
        · refine le_iSup_of_le (G.endDart e true) (le_of_eq ?_)
          rw [curveFigure_half hΓ, isHead_endDart, edge_endDart]
      · refine le_iSup_of_le (Γ.edge d) ?_
        rw [hedge, curveFigure_half hΓ]
        cases G.isHead d
        · exact le_sup_of_le_left le_sup_left
        · exact le_sup_right
      · refine le_iSup_of_le e ?_
        rw [hedge]
        exact le_sup_of_le_left le_sup_right
    rw [hs, hends]
    simp [layerFigure]
  · ext z
    simp only [shapeFigure, layerFigure, midFigure, curveFigure, curveFigureOn, Prod.snd_iSup,
      Prod.snd_sup, iSup_eq_iUnion, sup_eq_union, iUnion_empty, empty_union, union_empty,
      mem_range]
    have key : ∀ c, Arrow.mk ((G.stateShape hΓ up col φ).colouring.coupon c) =
        Arrow.mk (φ ((Fintype.equivFin V).symm c)) := fun c =>
      Arrow.arrow_mk_comp_eqToHom _ _
    have hq : ∀ q, layerSquare false q = couponSquare q := fun q => by
      simp [layerSquare, couponSquare, layerHeight, outward]
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨_, Prod.ext (funext fun q => congrArg _ (hq _)) (key c).symm⟩
    · rintro ⟨v, rfl⟩
      refine ⟨Fintype.equivFin V v, Prod.ext (funext fun q => ?_) ((key _).trans ?_)⟩
      · change G.vertexMap _ (couponSquare _) = G.vertexMap v (layerSquare false _)
        rw [hq, Equiv.symm_apply_apply]
      · rw [Equiv.symm_apply_apply]

end ThickGraph

end LatticeConjectures.Skein
