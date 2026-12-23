/-
The metric of lengths on a covering of the smooth part of a cone manifold.
-/
import Canon.Lemmas.Hyperbolic.ConeModel
import Canon.Lemmas.Hyperbolic.DevelopedLength
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.MetricSpace.Completion

/-!
# Coverings with the lifted length metric

Let `π : E → Y` be a covering of an open subset of a metric space in which every point has a ball
isometric to a ball of hyperbolic space.  The distance of two points of `E` is the infimum of the
lengths in `Y` of the projections of the paths joining them.  Its completion adds the lifts of the
singular set.

## Main definitions

* `Hyperbolic.Branched.IsLiftCover`, `LiftedSpace`, a metric space with the topology of `E`.
* `Hyperbolic.Branched.LiftedSpace.proj`: the projection of the completion.
-/

open Set Metric Filter Topology unitInterval Hyperbolic.ConeModel
open scoped ENNReal NNReal

noncomputable section

namespace Hyperbolic.Branched

variable {E Y : Type*} [TopologicalSpace E] [MetricSpace Y] {π : E → Y}

/-- `π` covers an open set of points that are centres of hyperbolic balls, and `E` is path
connected. -/
structure IsLiftCover (π : E → Y) : Prop where
  isCoveringMapOn : IsCoveringMapOn π (range π)
  continuous : Continuous π
  isOpen_range : IsOpen (range π)
  smooth : ∀ p, HasSmoothChart Y (π p)
  joined : ∀ p q : E, Joined p q

/-- The infimum of the lengths of the projections of the paths from `p` to `q`. -/
def liftEDist (π : E → Y) (p q : E) : ℝ≥0∞ :=
  ⨅ c : Path p q, eVariationOn (fun t => π (c t)) univ

/-- The distance downstairs is at most the lifted distance. -/
theorem edist_le_liftEDist (p q : E) : edist (π p) (π q) ≤ liftEDist π p q := by
  refine le_iInf fun c => ?_
  have h := eVariationOn.edist_le (fun t => π (c t)) (mem_univ (0 : I)) (mem_univ (1 : I))
  rwa [c.source, c.target] at h

/-- The lifted distance of a point to itself vanishes. -/
theorem liftEDist_self (p : E) : liftEDist π p p = 0 := by
  refine le_antisymm (iInf_le_of_le (Path.refl p) (le_of_eq ?_)) zero_le
  exact eVariationOn.constant_on (by rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩; rfl)

/-- The lifted distance is symmetric. -/
theorem liftEDist_comm (p q : E) : liftEDist π p q = liftEDist π q p := by
  have key : ∀ a b : E, liftEDist π a b ≤ liftEDist π b a := fun a b => le_iInf fun c => by
    refine iInf_le_of_le c.symm (le_of_eq ?_)
    exact eVariationOn.comp_eq_of_antitoneOn (fun t => π (c t)) σ
      (fun x _ y _ hxy => symm_le_symm.2 hxy) |>.trans (by rw [image_univ_of_surjective
        (fun t => ⟨σ t, symm_symm t⟩)])
  exact le_antisymm (key p q) (key q p)

variable (h : IsLiftCover π)
include h

/-- The triangle inequality of the lifted distance. -/
theorem liftEDist_triangle (p q r : E) :
    liftEDist π p r ≤ liftEDist π p q + liftEDist π q r := by
  simp only [liftEDist, ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf fun b => le_iInf fun a => iInf_le_of_le (a.trans b) ?_
  have h' := Path.eVariationOn_trans_le (a.map h.continuous) (b.map h.continuous)
  rwa [← Path.map_trans] at h'

/-- All sheets over a small ball about a point of the range are carried isometrically onto it. -/
theorem exists_sheets {y₀ : Y} (hy₀ : y₀ ∈ range π) :
    ∃ ε > 0, (∀ p, π p = y₀ → ∃ U : Set E, IsOpen U ∧ p ∈ U ∧
    π '' U = ball (π p) ε ∧ InjOn π U ∧ π ⁻¹' ball (π p) ε ∩ {q | liftEDist π p q <
      ENNReal.ofReal ε} ⊆ U ∧ ∀ q ∈ U, ∀ q' ∈ U, dist (π q) (π p) + dist (π p) (π q') < ε →
        liftEDist π q q' = edist (π q) (π q')) ∧
    ∀ q, π q ∈ ball y₀ ε → ∃ p, π p = y₀ ∧ liftEDist π p q = edist y₀ (π q) := by
  obtain ⟨hdisc, V, hpV, hV, hπV, H, hH⟩ := h.isCoveringMapOn y₀ hy₀
  obtain ⟨ε₁, hε₁, f, hf, himg⟩ : HasSmoothChart Y y₀ := by
    obtain ⟨p, rfl⟩ := hy₀
    exact h.smooth p
  obtain ⟨ε₂, hε₂, hball⟩ := Metric.isOpen_iff.1 hV y₀ hpV
  set ε := min ε₁ ε₂ with hε
  have hε0 : 0 < ε := lt_min hε₁ hε₂
  suffices main : ∀ p (hp : π p = y₀), ∀ U : Set E, U = {q | ∃ hq : π q ∈ V,
      π q ∈ ball y₀ ε ∧ (H ⟨q, hq⟩).2 = (H ⟨p, show π p ∈ V from hp ▸ hpV⟩).2} →
      IsOpen U ∧ p ∈ U ∧
      π '' U = ball (π p) ε ∧ InjOn π U ∧ π ⁻¹' ball (π p) ε ∩ {q | liftEDist π p q <
        ENNReal.ofReal ε} ⊆ U ∧ ∀ q ∈ U, ∀ q' ∈ U, dist (π q) (π p) + dist (π p) (π q') < ε →
          liftEDist π q q' = edist (π q) (π q') by
    refine ⟨ε, hε0, fun p hp => ⟨_, main p hp _ rfl⟩, fun q hq => ?_⟩
    have hqV : π q ∈ V := hball (ball_subset_ball (min_le_right _ _) hq)
    set x := H.symm (⟨y₀, hpV⟩, (H ⟨q, hqV⟩).2) with hx
    have hπx : π x.1 = y₀ := by
      have := hH x
      rw [hx, Homeomorph.apply_symm_apply] at this
      exact this.symm
    obtain ⟨-, hpU, -, -, -, hiso⟩ := main x.1 hπx _ rfl
    refine ⟨x.1, hπx, ?_⟩
    rw [hiso x.1 hpU q ⟨hqV, hq, ?_⟩ (by rw [dist_self, zero_add, hπx, dist_comm]; exact hq), hπx]
    rw [show (⟨x.1, _⟩ : π ⁻¹' V) = x from rfl, hx, Homeomorph.apply_symm_apply]
  intro p hp W hW
  subst hp hW
  have hsub : ball (π p) ε ⊆ V := (ball_subset_ball (min_le_right _ _)).trans hball
  set i := (H ⟨p, hpV⟩).2 with hi
  let s : V → E := fun y => (H.symm (y, i)).1
  have hs : Continuous s :=
    continuous_subtype_val.comp (H.symm.continuous.comp (continuous_id.prodMk continuous_const))
  have hπs : ∀ y : V, π (s y) = y := fun y => by
    have := hH (H.symm (y, i))
    rw [Homeomorph.apply_symm_apply] at this
    exact this.symm
  have hback : ∀ q (hq : π q ∈ V), (H ⟨q, hq⟩).2 = i → s ⟨π q, hq⟩ = q := fun q hq e => by
    have he : H ⟨q, hq⟩ = (⟨π q, hq⟩, i) := Prod.ext (Subtype.ext (hH _)) e
    simp only [s, ← he, Homeomorph.symm_apply_apply]
  refine ⟨?_, ⟨hpV, mem_ball_self hε0, rfl⟩, ?_, ?_, ?_, ?_⟩
  · have hO : IsOpen {x : π ⁻¹' V | π x.1 ∈ ball (π p) ε ∧ (H x).2 = i} :=
      ((isOpen_ball.preimage (h.continuous.comp continuous_subtype_val)).inter
        ((isOpen_discrete {i}).preimage (continuous_snd.comp H.continuous)))
    convert hπV.isOpenMap_subtype_val _ hO using 1
    ext q
    exact ⟨fun ⟨hq, h1, h2⟩ => ⟨⟨q, hq⟩, ⟨h1, h2⟩, rfl⟩,
      fun ⟨⟨q', hq'⟩, h1, e⟩ => e ▸ ⟨hq', h1.1, h1.2⟩⟩
  · refine Subset.antisymm (image_subset_iff.2 fun q ⟨_, hq, _⟩ => hq) fun y hy => ?_
    have hy' : π (s ⟨y, hsub hy⟩) ∈ V := by rw [hπs]; exact hsub hy
    refine ⟨s ⟨y, hsub hy⟩, ⟨hy', by rw [hπs]; exact hy, ?_⟩, hπs _⟩
    rw [show (⟨s ⟨y, hsub hy⟩, hy'⟩ : π ⁻¹' V) = H.symm (⟨y, hsub hy⟩, i) from rfl,
      Homeomorph.apply_symm_apply]
  · rintro q ⟨hq, -, e⟩ q' ⟨hq', -, e'⟩ hqq'
    rw [← hback q hq e, ← hback q' hq' e']
    congr 1
    exact Subtype.ext hqq'
  · rintro q ⟨hq, hlt⟩
    obtain ⟨c, hc⟩ := iInf_lt_iff.1 (show liftEDist π p q < ENNReal.ofReal ε from hlt)
    have hin : ∀ t, π (c t) ∈ ball (π p) ε := fun t => by
      have h1 := eVariationOn.edist_le (fun t => π (c t)) (mem_univ (0 : I)) (mem_univ t)
      rw [c.source] at h1
      have h2 := h1.trans_lt hc
      rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff hε0, dist_comm] at h2
    let g : I → _ := fun t => (H ⟨c t, hsub (hin t)⟩).2
    have hg : Continuous g :=
      continuous_snd.comp (H.continuous.comp (c.continuous.subtype_mk _))
    have hconst := PreconnectedSpace.constant (inferInstance : PreconnectedSpace I) hg
      (x := 1) (y := 0)
    refine ⟨hsub hq, hq, ?_⟩
    simpa only [g, c.source, c.target] using hconst
  · rintro q ⟨hq, hqb, e⟩ q' ⟨hq', hqb', e'⟩ hlt
    refine le_antisymm ?_ (edist_le_liftEDist _ _)
    obtain ⟨-, -, a, -, ha⟩ := exists_path_eVariationOn_le (f (π q)) (f (π q'))
    have hb : ball (π p) ε ⊆ ball (π p) ε₁ := ball_subset_ball (min_le_left _ _)
    have hdf : dist (f (π q)) (f (π q')) = dist (π q) (π q') := hf _ (hb hqb) _ (hb hqb')
    have hlt' : dist (f (π p)) (f (π q)) + dist (f (π q)) (f (π q')) < ε₁ + dist (π p) (π q) := by
      rw [hf _ (mem_ball_self hε₁) _ (hb hqb), hdf]
      linarith [dist_triangle (π q) (π p) (π q'), min_le_left ε₁ ε₂]
    have hmem : ∀ t, a t ∈ ball (f (π p)) ε := fun t => by
      have h1 := eVariationOn.edist_le a (mem_univ (0 : I)) (mem_univ t)
      have h2 := eVariationOn.add_le_union a (s := Iic t) (t := Ici t)
        fun x hx y hy => le_trans hx hy
      rw [Iic_union_Ici] at h2
      have h3 := eVariationOn.edist_le a (s := Iic t) (show (0 : I) ∈ Iic t from nonneg') self_mem_Iic
      have h4 := eVariationOn.edist_le a (s := Ici t) self_mem_Ici (show (1 : I) ∈ Ici t from le_one')
      have h5 := ((add_le_add h3 h4).trans h2).trans ha
      rw [a.source, a.target, edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg
        dist_nonneg, ENNReal.ofReal_le_ofReal_iff dist_nonneg, hdf] at h5
      have e₁ := hf _ (mem_ball_self hε₁) _ (hb hqb)
      have e₂ := hf _ (mem_ball_self hε₁) _ (hb hqb')
      rw [mem_ball]
      rw [dist_comm (π q) (π p)] at hlt
      linarith [dist_triangle (a t) (f (π q)) (f (π p)), dist_triangle (a t) (f (π q')) (f (π p)),
        dist_comm (a t) (f (π q)), dist_comm (f (π p)) (f (π q)), dist_comm (f (π q')) (f (π p)),
        dist_triangle (π q) (π p) (π q'), dist_comm (π q) (π p)]
    choose y hy hfy using fun t => show a t ∈ f '' ball (π p) ε₁ from by
      rw [himg]; exact ball_subset_ball (min_le_left _ _) (hmem t)
    have hyε : ∀ t, y t ∈ ball (π p) ε := fun t => by
      have h1 := hmem t
      rw [← hfy t, mem_ball, hf _ (hy t) _ (mem_ball_self hε₁)] at h1
      exact h1
    have hyd : ∀ t t', edist (y t) (y t') = edist (a t) (a t') := fun t t' => by
      rw [edist_dist, edist_dist, ← hfy t, ← hfy t', hf _ (hy t) _ (hy t')]
    have hyc : Continuous y := continuous_iff_continuousAt.2 fun t =>
      tendsto_iff_edist_tendsto_0.2 <| by
        simp only [hyd]
        exact tendsto_iff_edist_tendsto_0.1 (a.continuous.tendsto t)
    have hy0 : y 0 = π q := edist_eq_zero.1 <| by
      rw [edist_dist, ← hf _ (hy 0) _ (hb hqb), hfy, a.source, dist_self, ENNReal.ofReal_zero]
    have hy1 : y 1 = π q' := edist_eq_zero.1 <| by
      rw [edist_dist, ← hf _ (hy 1) _ (hb hqb'), hfy, a.target, dist_self, ENNReal.ofReal_zero]
    let c : Path q q' :=
      { toFun := fun t => s ⟨y t, hsub (hyε t)⟩
        continuous_toFun := hs.comp (hyc.subtype_mk _)
        source' := by simp only [hy0]; exact hback q hq e
        target' := by simp only [hy1]; exact hback q' hq' e' }
    refine iInf_le_of_le c ?_
    simp only [show ∀ t, π (c t) = y t from fun t => hπs _]
    rw [show eVariationOn y univ = eVariationOn a univ by simp only [eVariationOn, hyd],
      edist_dist (π q), ← hdf, ← edist_dist]
    exact ha

/-- Near a point a sheet is carried isometrically onto a ball. -/
theorem exists_sheet (p : E) : ∃ ε > 0, ∃ U : Set E, IsOpen U ∧ p ∈ U ∧
    π '' U = ball (π p) ε ∧ InjOn π U ∧ π ⁻¹' ball (π p) ε ∩ {q | liftEDist π p q <
      ENNReal.ofReal ε} ⊆ U ∧ ∀ q ∈ U, ∀ q' ∈ U, dist (π q) (π p) + dist (π p) (π q') < ε →
        liftEDist π q q' = edist (π q) (π q') :=
  let ⟨ε, hε, hU, _⟩ := exists_sheets h (mem_range_self p)
  ⟨ε, hε, hU p rfl⟩

/-- Two points are at finite lifted distance. -/
theorem liftEDist_lt_top (p q : E) : liftEDist π p q < ⊤ := by
  have hloc : ∀ x, ∀ᶠ y in 𝓝 x, liftEDist π x y < ⊤ := fun x => by
    obtain ⟨ε, hε, U, hU, hxU, himg, -, -, hiso⟩ := exists_sheet h x
    filter_upwards [hU.mem_nhds hxU] with y hy
    have hy' : dist (π x) (π y) < ε := by
      rw [dist_comm]
      exact mem_ball.1 (himg ▸ mem_image_of_mem π hy)
    rw [hiso x hxU y hy (by rwa [dist_self, zero_add])]
    exact edist_lt_top _ _
  have hclopen : IsClopen {x | liftEDist π p x < ⊤} := by
    refine ⟨⟨isOpen_iff_mem_nhds.2 fun x hx => ?_⟩, isOpen_iff_mem_nhds.2 fun x hx => ?_⟩
    · filter_upwards [hloc x] with y hy hpy
      exact hx ((liftEDist_triangle h p y x).trans_lt
        (ENNReal.add_lt_top.2 ⟨hpy, by rwa [liftEDist_comm y x]⟩))
    · filter_upwards [hloc x] with y hy
      exact (liftEDist_triangle h p x y).trans_lt (ENNReal.add_lt_top.2 ⟨hx, hy⟩)
  obtain ⟨c⟩ := h.joined p q
  have := (hclopen.preimage c.continuous).eq_univ ⟨0, by
    show liftEDist π p (c 0) < ⊤
    rw [c.source, liftEDist_self]
    exact ENNReal.zero_lt_top⟩
  have h1 : (1 : I) ∈ c ⁻¹' {x | liftEDist π p x < ⊤} := this ▸ mem_univ _
  simpa using h1

/-- The lifted distance separates points. -/
theorem eq_of_liftEDist_eq_zero {p q : E} (h0 : liftEDist π p q = 0) : p = q := by
  obtain ⟨ε, hε, U, -, hpU, -, hinj, hsub, -⟩ := exists_sheet h p
  have hπ : π p = π q := edist_eq_zero.1 (nonpos_iff_eq_zero.1 (h0 ▸ edist_le_liftEDist p q))
  refine hinj hpU (hsub ⟨?_, ?_⟩) hπ
  · rw [mem_preimage, ← hπ]; exact mem_ball_self hε
  · show liftEDist π p q < _
    rw [h0]
    exact ENNReal.ofReal_pos.2 hε

/-- The neighbourhoods of the lifted distance are those of the space. -/
theorem mem_nhds_iff_liftEDist {p : E} {s : Set E} :
    s ∈ 𝓝 p ↔ ∃ δ > 0, {q | liftEDist π p q < ENNReal.ofReal δ} ⊆ s := by
  obtain ⟨ε, hε, U, hU, hpU, himg, hinj, hsub, hiso⟩ := exists_sheet h p
  constructor
  · intro hs
    obtain ⟨W, hWs, hWo, hpW⟩ := mem_nhds_iff.1 (inter_mem hs (hU.mem_nhds hpU))
    have hlh : IsOpen (π '' W) := by
      refine isOpen_iff_mem_nhds.2 ?_
      rintro _ ⟨w, hw, rfl⟩
      have hl : IsLocalHomeomorphOn π univ := fun x _ =>
        (h.isCoveringMapOn.isLocalHomeomorphOn x ⟨x, rfl⟩)
      rw [← hl.map_nhds_eq (mem_univ w)]
      exact image_mem_map (hWo.mem_nhds hw)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hlh _ (mem_image_of_mem π hpW)
    refine ⟨min δ ε, lt_min hδ hε, fun q hq => ?_⟩
    have hd := (edist_le_liftEDist p q).trans_lt hq
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (lt_min hδ hε), dist_comm] at hd
    obtain ⟨w, hw, hwq⟩ := hball (hd.trans_le (min_le_left _ _))
    have hqU : q ∈ U := hsub ⟨hd.trans_le (min_le_right _ _),
      lt_of_lt_of_le hq (ENNReal.ofReal_le_ofReal (min_le_right _ _))⟩
    exact (hinj (hWs hw).2 hqU hwq) ▸ (hWs hw).1
  · rintro ⟨δ, hδ, hδs⟩
    filter_upwards [hU.mem_nhds hpU,
      h.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds (π p) (lt_min hδ hε))]
      with q hqU hq
    rw [mem_preimage, mem_ball, dist_comm] at hq
    refine hδs (show liftEDist π p q < _ from ?_)
    rw [hiso p hpU q hqU (by rw [dist_self, zero_add]; exact hq.trans_le (min_le_right _ _)),
      edist_dist, ENNReal.ofReal_lt_ofReal_iff hδ]
    exact hq.trans_le (min_le_left _ _)

omit h

/-- The covering space with the lifted length metric. -/
def LiftedSpace (_h : IsLiftCover π) : Type _ := E

namespace LiftedSpace

variable {h : IsLiftCover π}

instance : TopologicalSpace (LiftedSpace h) := ‹TopologicalSpace E›

/-- The distance is the lifted distance. -/
@[reducible]
def metricAux (h : IsLiftCover π) : MetricSpace (LiftedSpace h) where
  dist p q := (liftEDist π p q).toReal
  dist_self p := (congrArg ENNReal.toReal (liftEDist_self (p : E))).trans ENNReal.toReal_zero
  dist_comm p q := congrArg ENNReal.toReal (liftEDist_comm (p : E) q)
  dist_triangle p q r := by
    rw [← ENNReal.toReal_add (liftEDist_lt_top h p q).ne (liftEDist_lt_top h q r).ne]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨(liftEDist_lt_top h p q).ne,
      (liftEDist_lt_top h q r).ne⟩) (liftEDist_triangle h p q r)
  eq_of_dist_eq_zero {p q} h0 := eq_of_liftEDist_eq_zero h
    (((ENNReal.toReal_eq_zero_iff _).1 h0).resolve_right (liftEDist_lt_top h p q).ne)

/-- The lifted distance gives the topology of the covering space. -/
theorem topology_eq (h : IsLiftCover π) :
    (inferInstance : TopologicalSpace (LiftedSpace h)) =
      (metricAux h).toUniformSpace.toTopologicalSpace := by
  refine TopologicalSpace.ext_nhds fun p => ?_
  ext s
  rw [show s ∈ @nhds (LiftedSpace h) (inferInstance : TopologicalSpace (LiftedSpace h)) p ↔ _
    from mem_nhds_iff_liftEDist (E := E) h]
  refine Iff.trans ?_ (@Metric.mem_nhds_iff (LiftedSpace h) (metricAux h).toPseudoMetricSpace
    p s).symm
  refine exists_congr fun δ => and_congr_right fun hδ => ?_
  refine Iff.of_eq (congrArg (· ⊆ s) ?_)
  ext q
  show liftEDist π p q < ENNReal.ofReal δ ↔ (liftEDist π q p).toReal < δ
  rw [liftEDist_comm q p, ENNReal.lt_ofReal_iff_toReal_lt (liftEDist_lt_top h p q).ne]

instance : MetricSpace (LiftedSpace h) := (metricAux h).replaceTopology (topology_eq h)

/-- The distance is the infimum of the lengths of the projections. -/
theorem edist_eq (p q : LiftedSpace h) : edist p q = liftEDist π p q := by
  rw [edist_dist]
  exact ENNReal.ofReal_toReal (liftEDist_lt_top h p q).ne

/-- The projection of the covering space. -/
def base (p : LiftedSpace h) : Y := π p

/-- The projection does not increase distances. -/
theorem lipschitz_base : LipschitzWith 1 (base : LiftedSpace h → Y) :=
  fun p q => by rw [ENNReal.coe_one, one_mul, edist_eq]; exact edist_le_liftEDist (p : E) q

/-- The projection of the completion. -/
def proj [CompleteSpace Y] : UniformSpace.Completion (LiftedSpace h) → Y :=
  UniformSpace.Completion.extension base

/-- The extension of the projection does not increase distances. -/
theorem lipschitz_proj_completion [CompleteSpace Y] :
    LipschitzWith 1 (proj : UniformSpace.Completion (LiftedSpace h) → Y) :=
  lipschitz_base.completion_extension

/-- The projection of the completion extends the projection. -/
theorem proj_coe [CompleteSpace Y] (p : LiftedSpace h) :
    proj (p : UniformSpace.Completion (LiftedSpace h)) = base p :=
  UniformSpace.Completion.extension_coe lipschitz_base.uniformContinuous p

end LiftedSpace

end Hyperbolic.Branched
