/-
Collapsing the torus and the neck of a model to the point of the connected sum.
-/
import Canon.Lemmas.FloerAnalysis.IND.Sections
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.NeckModel

/-!
# The collapse of the model onto the surface

The model maps continuously onto the surface: the side of the torus of `‖ζ‖ = 1` goes to the
centre, the annulus `1 ≤ ‖ζ‖ ≤ 2` is squashed radially and the rest is kept.  The map `Θ` of a
long neck keeps the points outside `‖ζ‖ ≤ 1`, so it commutes with the collapse: both composites
are continuous and agree on the tuples of distinct points, which are dense.

## Main definitions

* `FloerAnalysis.Stab.squashDisc`, `FloerAnalysis.Stab.modelCollapse`: the two maps.

## Main results

* `FloerAnalysis.Stab.IsNeckModel.map_modelCollapse`: `Θ` commutes with the collapse.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff NNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Stab

open _root_.FloerAnalysis _root_.FloerAnalysis.Stab
open FurtherProofs.RationalSurgery

/-- The factor by which a point of radius `s` is moved to the centre: `0` up to radius one and
`1` from radius two. -/
def squashFactor (s : ℝ) : ℝ := max 0 (min 1 (s - 1))

theorem squashFactor_mem (s : ℝ) : squashFactor s ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem squashFactor_of_le {s : ℝ} (h : s ≤ 1) : squashFactor s = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

theorem squashFactor_of_ge {s : ℝ} (h : 2 ≤ s) : squashFactor s = 1 := by
  rw [squashFactor, min_eq_left (by linarith), max_eq_right zero_le_one]

section Squash

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  (c c₀ : BoundaryCoordinates X 1)

open Classical in
/-- The surface with the disc of radius one of a coordinate squashed to its centre. -/
def squashDisc (x : X) : X :=
  if x ∈ (c₀.coord 0).source then
    (c₀.coord 0).symm ((squashFactor ‖c₀.coord 0 x‖ : ℂ) * c₀.coord 0 x)
  else x

open Classical in
/-- The model read on the surface, with the side of the torus of radius one at the centre. -/
def modelCollapse (z : ModelSurface c) : X :=
  if z ∈ (oldMap c).target then squashDisc c₀ ((oldMap c).symm z) else c₀.point 0

variable {c c₀}

omit [RiemannSurface X] in
/-- The disc of radius one goes to the centre. -/
theorem squashDisc_of_le {x : X} (hx : x ∈ (c₀.coord 0).source) (h : ‖c₀.coord 0 x‖ ≤ 1) :
    squashDisc c₀ x = c₀.point 0 := by
  rw [squashDisc, if_pos hx, squashFactor_of_le h, Complex.ofReal_zero, zero_mul,
    ← c₀.coord_point 0, (c₀.coord 0).left_inv (c₀.point_mem 0)]

omit [RiemannSurface X] in
/-- The points from radius two on are kept. -/
theorem squashDisc_of_ge {x : X} (h : x ∈ (c₀.coord 0).source → 2 ≤ ‖c₀.coord 0 x‖) :
    squashDisc c₀ x = x := by
  by_cases hx : x ∈ (c₀.coord 0).source
  · rw [squashDisc, if_pos hx, squashFactor_of_ge (h hx), Complex.ofReal_one, one_mul,
      (c₀.coord 0).left_inv hx]
  · rw [squashDisc, if_neg hx]

omit [RiemannSurface X] in
/-- Outside the closed disc of radius two a point has no other preimage. -/
theorem squashDisc_eq_iff {q : X} (hq : q ∉ (c₀.coord 0).symm '' closedBall 0 2) {x : X} :
    squashDisc c₀ x = q ↔ x = q := by
  have hfix : squashDisc c₀ q = q := squashDisc_of_ge fun hs => not_lt.1 fun hlt =>
    hq ⟨_, mem_closedBall_zero_iff.2 hlt.le, (c₀.coord 0).left_inv hs⟩
  refine ⟨fun h => ?_, fun h => h ▸ hfix⟩
  by_cases hfar : x ∈ (c₀.coord 0).source → 2 ≤ ‖c₀.coord 0 x‖
  · rwa [squashDisc_of_ge hfar] at h
  · push Not at hfar
    refine absurd ?_ hq
    rw [← h, squashDisc, if_pos hfar.1]
    refine ⟨_, mem_closedBall_zero_iff.2 ?_, rfl⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (squashFactor_mem _).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (squashFactor_mem _).2).trans hfar.2.le

/-- The squashing is continuous. -/
theorem continuous_squashDisc (ht : (c₀.coord 0).target = ball 0 4) :
    Continuous (squashDisc c₀) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ (c₀.coord 0).source
  · have hc : ContinuousOn (fun y => (c₀.coord 0).symm
        ((squashFactor ‖c₀.coord 0 y‖ : ℂ) * c₀.coord 0 y)) (c₀.coord 0).source := by
      refine (c₀.coord 0).continuousOn_symm.comp ?_ fun y hy => ?_
      · refine ContinuousOn.mul ?_ (c₀.coord 0).continuousOn
        exact (Complex.continuous_ofReal.comp
          (show Continuous squashFactor by unfold squashFactor; fun_prop)).comp_continuousOn
          (c₀.coord 0).continuousOn.norm
      · have h4 : ‖c₀.coord 0 y‖ < 4 := mem_ball_zero_iff.1 (ht ▸ (c₀.coord 0).map_source hy)
        rw [ht, mem_ball_zero_iff, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (squashFactor_mem _).1]
        exact (mul_le_of_le_one_left (norm_nonneg _) (squashFactor_mem _).2).trans_lt h4
    refine (hc.continuousAt ((c₀.coord 0).open_source.mem_nhds hx)).congr ?_
    filter_upwards [(c₀.coord 0).open_source.mem_nhds hx] with y hy
    rw [squashDisc, if_pos hy]
  · have hq : x ∉ (c₀.coord 0).symm '' closedBall 0 2 := fun ⟨v, hv, he⟩ => hx (he ▸
      (c₀.coord 0).map_target (ht ▸ closedBall_subset_ball (by norm_num) hv))
    refine continuousAt_id.congr ?_
    filter_upwards [(isClosed_disc ht (r := 2) (by norm_num)).isOpen_compl.mem_nhds hq] with y hy
    exact (squashDisc_of_ge fun hs => not_lt.1 fun hlt =>
      hy ⟨_, mem_closedBall_zero_iff.2 hlt.le, (c₀.coord 0).left_inv hs⟩).symm

/-- On a point of the old piece the collapse is the squashing. -/
theorem modelCollapse_oldMap {x : X} (hx : x ∈ (oldMap c).source) :
    modelCollapse c c₀ (oldMap c x) = squashDisc c₀ x := by
  rw [modelCollapse, if_pos ((oldMap c).map_source hx), (oldMap c).left_inv hx]

/-- The collapse of a point is the centre or comes from a point outside the disc of radius one. -/
theorem exists_of_modelCollapse_ne {z : ModelSurface c}
    (h : modelCollapse c c₀ z ≠ c₀.point 0) : ∃ x, x ∈ (oldMap c).source ∧
      (x ∈ (c₀.coord 0).source → 1 < ‖c₀.coord 0 x‖) ∧ oldMap c x = z := by
  by_cases hz : z ∈ (oldMap c).target
  · refine ⟨_, (oldMap c).map_target hz, fun hs => not_le.1 fun hle => h ?_,
      (oldMap c).right_inv hz⟩
    rw [modelCollapse, if_pos hz, squashDisc_of_le hs hle]
  · exact absurd (by rw [modelCollapse, if_neg hz]) h

variable {l : ℝ} (hsh : IsShrunkCoordinate c c₀ l) (hl : 4 * l ≤ 1)

include hsh hl

/-- A point outside the closed disc of radius one is in the old piece. -/
theorem mem_oldMap_source_of_one_lt {x : X}
    (h : x ∈ (c₀.coord 0).source → 1 < ‖c₀.coord 0 x‖) : x ∈ (oldMap c).source := by
  rw [oldMap_source]
  exact notMem_disc hsh.target (by norm_num) fun hs => by
    obtain ⟨hs₀, hlt⟩ := (hsh.mem_source x).1 hs
    linarith [h hs₀]

/-- It is outside the closed side of radius one. -/
theorem oldMap_notMem_closure_innerSide [CompactSpace X] {x : X}
    (h : x ∈ (c₀.coord 0).source → 1 < ‖c₀.coord 0 x‖) :
    oldMap c x ∉ closure (innerSide c c₀ 1) := by
  have hx := mem_oldMap_source_of_one_lt hsh hl h
  intro hcl
  rw [closure_eq_self_union_frontier] at hcl
  rcases hcl with hin | hfr
  · obtain ⟨hs, hlt⟩ := (hsh.oldMap_mem_innerSide_iff hl hx).1 hin
    linarith [h hs]
  · obtain ⟨y, ⟨hy, hs, h1⟩, he⟩ := hsh.frontier_innerSide hl (by norm_num) hfr
    obtain rfl := (oldMap c).injOn hy hx he
    exact (h hs).ne (mem_sphere_zero_iff_norm.1 h1).symm

/-- The collapse is continuous. -/
theorem continuous_modelCollapse : Continuous (modelCollapse c c₀) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z ∈ (oldMap c).target
  · refine ((continuous_squashDisc hsh.target₀).continuousAt.comp
      ((oldMap c).continuousAt_symm hz)).congr ?_
    filter_upwards [(oldMap c).open_target.mem_nhds hz] with y hy
    rw [modelCollapse, if_pos hy]
    rfl
  · have hnew : z ∈ (newMap c).target := (mem_oldMap_target_or c z).resolve_left hz
    refine (continuousAt_const (y := c₀.point 0)).congr ?_
    filter_upwards [(newMap c).open_target.mem_nhds hnew] with y hy
    by_contra hne
    obtain ⟨x, hx, hout, rfl⟩ := exists_of_modelCollapse_ne fun h => hne h.symm
    obtain ⟨hs, hlt⟩ := hsh.norm_lt_of_mem_newMap_target hx hy
    linarith [hout hs]

/-- Outside the closed disc of radius two the collapse has one preimage. -/
theorem modelCollapse_eq_iff {q : X} (hq : q ∉ (c₀.coord 0).symm '' closedBall 0 2)
    {z : ModelSurface c} : modelCollapse c c₀ z = q ↔ z = oldMap c q := by
  have hqo : q ∈ (c₀.coord 0).source → 1 < ‖c₀.coord 0 q‖ := fun hs => not_le.1 fun hle =>
    hq ⟨_, mem_closedBall_zero_iff.2 (by linarith), (c₀.coord 0).left_inv hs⟩
  constructor
  · intro h
    obtain ⟨x, hx, -, rfl⟩ := exists_of_modelCollapse_ne (z := z) fun he => by
      have := hqo ((h.symm.trans he) ▸ c₀.point_mem 0)
      rw [h.symm.trans he, c₀.coord_point 0, norm_zero] at this
      linarith
    rw [modelCollapse_oldMap hx, squashDisc_eq_iff hq] at h
    rw [h]
  · rintro rfl
    rw [modelCollapse_oldMap (mem_oldMap_source_of_one_lt hsh hl hqo),
      squashDisc_eq_iff hq]

end Squash

section Count

open Classical in
/-- Two multisets of one size are equal when they count all but one element equally often. -/
theorem multiset_eq_of_count_eq {α : Type*} {s t : Multiset α} (a : α)
    (hcard : Multiset.card s = Multiset.card t) (h : ∀ b ≠ a, s.count b = t.count b) : s = t := by
  have hf : s.filter (· ≠ a) = t.filter (· ≠ a) := Multiset.ext.2 fun b => by
    by_cases hb : b = a
    · simp [hb]
    · simp [hb, h b hb]
  refine Multiset.ext.2 fun b => ?_
  by_cases hb : b = a
  · subst hb
    have hs := congrArg Multiset.card (Multiset.filter_add_not (fun x => x = b) s)
    have ht := congrArg Multiset.card (Multiset.filter_add_not (fun x => x = b) t)
    have hc : ∀ u : Multiset α, Multiset.card (u.filter fun x => x = b) = u.count b := fun u => by
      rw [Multiset.count, Multiset.countP_eq_card_filter]
      simp only [eq_comm]
    simp only [Multiset.card_add, hc] at hs ht
    have := congrArg Multiset.card hf
    simp only [ne_eq] at this
    omega
  · exact h b hb

end Count

variable {D : PointedDiagram} {A : AnalyticData D} {J : MinusContinuation.DiagramPath D}
  {S : StabSetup D A J}
  {B : ℝ} {K : ℝ≥0} {χ : AngleTorus → ℝ}
  {O : Set (SymmetricProductSpace D.Surface D.d)} {t : ℝ}
  {c : BoundaryCoordinates D.Surface 1} {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}
  {β : ℂ → ℝ} {A' : AnalyticData (modelDiagram D c hc hdis)}
  {J' : MinusContinuation.DiagramPath (modelDiagram D c hc hdis)}
  {Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  (hM : IsNeckModel S B K χ O t c hc hdis β A' J' Θ)

include hM

/-- Four times the factor of the coordinate is at most one. -/
theorem IsNeckModel.four_mul_le_one : 4 * t ^ 20 ≤ 1 := by
  have h : t ^ 20 ≤ (1 / 2) ^ 20 := pow_le_pow_left₀ hM.pos.le hM.lt_half.le 20
  norm_num at h
  linarith

/-- **`Θ` commutes with the collapse.** -/
theorem IsNeckModel.map_modelCollapse
    {y : SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1)} (hy : y ∈ Θ.source) :
    SymmetricProductSpace.map (modelCollapse c S.coord) (Θ y) =
      SymmetricProductSpace.map (Sum.elim (squashDisc S.coord) fun _ => S.coord.point 0) y := by
  classical
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  have ht := S.target
  have hl := hM.four_mul_le_one
  set g := modelCollapse c S.coord with hg
  set h : D.Surface ⊕ AngleTorus → D.Surface :=
    Sum.elim (squashDisc S.coord) fun _ => S.coord.point 0 with hh
  have hgc : Continuous g := continuous_modelCollapse hM.shrunk hl
  have hhc : Continuous h := (continuous_squashDisc ht).sumElim continuous_const
  have hcont : ∀ {E : Type} [TopologicalSpace E] {f : E → D.Surface}, Continuous f →
      Continuous (SymmetricProductSpace.map f : SymmetricProductSpace E (D.d + 1) → _) :=
    fun hf => continuousOn_univ.1
      ((continuousOn_map isOpen_univ hf.continuousOn).mono fun _ _ _ _ => mem_univ _)
  -- tuples of distinct points
  have key : ∀ y ∈ Θ.source, (points y).Nodup → (points (Θ y)).Nodup →
      SymmetricProductSpace.map g (Θ y) = SymmetricProductSpace.map h y := by
    intro y hy hn hn'
    refine SymmetricProductSpace.ext
      (multiset_eq_of_count_eq (S.coord.point 0) (by rw [card_points, card_points]) fun b hb => ?_)
    rw [points_map, points_map, Multiset.count_map, Multiset.count_map]
    set C := (points y).filter fun e => b = h e with hC
    have hinl : ∀ e ∈ C, ∃ x, e = Sum.inl x ∧
        (x ∈ (S.coord.coord 0).source → 1 < ‖S.coord.coord 0 x‖) := by
      intro e he
      rcases e with x | e
      · refine ⟨x, rfl, fun hs => not_le.1 fun hle => hb ?_⟩
        rw [(Multiset.mem_filter.1 he).2]
        exact squashDisc_of_le hs hle
      · exact absurd (Multiset.mem_filter.1 he).2 hb
    suffices heq : (points (Θ y)).filter (fun z => b = g z) =
        C.map fun e => oldMap c (Sum.elim id (fun _ => S.coord.point 0) e) by
      rw [heq, Multiset.card_map]
    refine (Multiset.Nodup.ext (hn'.filter _) ((hn.filter _).map_on ?_)).2 fun z => ?_
    · intro e he e' he' hee
      obtain ⟨x, rfl, hx⟩ := hinl e he
      obtain ⟨x', rfl, hx'⟩ := hinl e' he'
      exact congrArg Sum.inl ((oldMap c).injOn (mem_oldMap_source_of_one_lt hM.shrunk hl hx)
        (mem_oldMap_source_of_one_lt hM.shrunk hl hx') hee)
    · rw [Multiset.mem_filter, Multiset.mem_map]
      constructor
      · rintro ⟨hz, hbz⟩
        obtain ⟨x, hx, hout, rfl⟩ := exists_of_modelCollapse_ne
          (show g z ≠ _ from hbz ▸ hb)
        refine ⟨Sum.inl x, Multiset.mem_filter.2 ⟨(hM.mem_points_iff y hy x hx
          (oldMap_notMem_closure_innerSide hM.shrunk hl hout)).1 hz, ?_⟩, rfl⟩
        rw [hbz]
        exact modelCollapse_oldMap hx
      · rintro ⟨e, he, rfl⟩
        obtain ⟨x, rfl, hout⟩ := hinl e he
        have hx := mem_oldMap_source_of_one_lt hM.shrunk hl hout
        refine ⟨(hM.mem_points_iff y hy x hx
          (oldMap_notMem_closure_innerSide hM.shrunk hl hout)).2 (Multiset.mem_filter.1 he).1, ?_⟩
        rw [(Multiset.mem_filter.1 he).2]
        exact (modelCollapse_oldMap hx).symm
  -- they are dense in the domain
  have hd1 : Dense {s : SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1) |
      (points s).Nodup} := by
    refine (mk_surjective.denseRange.dense_image SymmetricProductSpace.mk.continuous
      IND.dense_injective).mono ?_
    rintro _ ⟨p, hp, rfl⟩
    exact nodup_points_mk.2 hp
  have hd2 : Dense {s : SymmetricProductSpace (ModelSurface c) (D.d + 1) | (points s).Nodup} := by
    refine (mk_surjective.denseRange.dense_image SymmetricProductSpace.mk.continuous
      IND.dense_injective).mono ?_
    rintro _ ⟨p, hp, rfl⟩
    exact nodup_points_mk.2 hp
  by_contra hne
  set U := Θ.source ∩ {y | SymmetricProductSpace.map g (Θ y) ≠ SymmetricProductSpace.map h y}
    with hU
  have hUo : IsOpen U := by
    have := (((hcont hgc).comp_continuousOn Θ.continuousOn).prodMk
      (hcont hhc).continuousOn).isOpen_inter_preimage Θ.open_source
      isClosed_diagonal.isOpen_compl
    exact this
  obtain ⟨y₁, hy₁, hn₁⟩ := hd1.inter_open_nonempty U hUo ⟨y, hy, hne⟩
  have hVo : IsOpen (U ∩ {s | (points s).Nodup}) := hUo.inter isOpen_setOf_nodup
  obtain ⟨z, ⟨y₂, hy₂, rfl⟩, hn₂⟩ := hd2.inter_open_nonempty _
    (Θ.isOpen_image_of_subset_source hVo fun _ h => h.1.1) ⟨Θ y₁, y₁, ⟨hy₁, hn₁⟩, rfl⟩
  exact hy₂.1.2 (key y₂ hy₂.1.1 hy₂.2 hn₂)

end FurtherProofs.RationalSurgery.FloerAnalysis.Stab

end
