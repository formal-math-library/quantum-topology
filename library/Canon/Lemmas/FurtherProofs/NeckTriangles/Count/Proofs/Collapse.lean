/-
The multiplicities of the discs of a long neck at the old points.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.OuterDomain
import Canon.Lemmas.FurtherProofs.NeckTriangles.Count.Proofs.Tori

/-!
# Multiplicities of pairs at the old points

The map `Θ` of a long neck keeps the points outside `‖ζ‖ ≤ 1`, so it commutes with the collapse of
the model onto the surface.  A disc of the model that is a pair therefore winds about the old points
away from the neck as its first part does.

## Main results

* `FurtherProofs.NeckTriangles.map_modelCollapse_of_mem_points_iff`: the collapse.
* `FurtherProofs.NeckTriangles.IsNeckTriple.winding_eq`: the windings of a pair.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff NNReal

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab FurtherTheory.FloerNaturality

section Collapse

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  {c c₀ : BoundaryCoordinates X 1} {l : ℝ} {d : ℕ}
  {Θ : OpenPartialHomeomorph (SymmetricProductSpace (X ⊕ AngleTorus) (d + 1))
    (SymmetricProductSpace (ModelSurface c) (d + 1))}

/-- **A map that keeps the points outside `‖ζ‖ ≤ 1` commutes with the collapse.** -/
theorem map_modelCollapse_of_mem_points_iff [CompactSpace X] (hsh : IsShrunkCoordinate c c₀ l)
    (hl : 4 * l ≤ 1)
    (hpts : ∀ y ∈ Θ.source, ∀ q ∈ (oldMap c).source, oldMap c q ∉ closure (innerSide c c₀ 1) →
      (oldMap c q ∈ points (Θ y) ↔ Sum.inl q ∈ points y))
    {y : SymmetricProductSpace (X ⊕ AngleTorus) (d + 1)} (hy : y ∈ Θ.source) :
    SymmetricProductSpace.map (modelCollapse c c₀) (Θ y) =
      SymmetricProductSpace.map (Sum.elim (squashDisc c₀) fun _ => c₀.point 0) y := by
  classical
  set g := modelCollapse c c₀ with hg
  set h : X ⊕ AngleTorus → X := Sum.elim (squashDisc c₀) fun _ => c₀.point 0 with hh
  have hgc : Continuous g := continuous_modelCollapse hsh hl
  have hhc : Continuous h := (continuous_squashDisc hsh.target₀).sumElim continuous_const
  -- tuples of distinct points
  have key : ∀ y ∈ Θ.source, (points y).Nodup → (points (Θ y)).Nodup →
      SymmetricProductSpace.map g (Θ y) = SymmetricProductSpace.map h y := by
    intro y hy hn hn'
    refine SymmetricProductSpace.ext
      (multiset_eq_of_count_eq (c₀.point 0) (by rw [card_points, card_points]) fun b hb => ?_)
    rw [points_map, points_map, Multiset.count_map, Multiset.count_map]
    set C := (points y).filter fun e => b = h e with hC
    have hinl : ∀ e ∈ C, ∃ x, e = Sum.inl x ∧
        (x ∈ (c₀.coord 0).source → 1 < ‖c₀.coord 0 x‖) := by
      intro e he
      rcases e with x | e
      · refine ⟨x, rfl, fun hs => not_le.1 fun hle => hb ?_⟩
        rw [(Multiset.mem_filter.1 he).2]
        exact squashDisc_of_le hs hle
      · exact absurd (Multiset.mem_filter.1 he).2 hb
    suffices heq : (points (Θ y)).filter (fun z => b = g z) =
        C.map fun e => oldMap c (Sum.elim id (fun _ => c₀.point 0) e) by
      rw [heq, Multiset.card_map]
    refine (Multiset.Nodup.ext (hn'.filter _) ((hn.filter _).map_on ?_)).2 fun z => ?_
    · intro e he e' he' hee
      obtain ⟨x, rfl, hx⟩ := hinl e he
      obtain ⟨x', rfl, hx'⟩ := hinl e' he'
      exact congrArg Sum.inl ((oldMap c).injOn (mem_oldMap_source_of_one_lt hsh hl hx)
        (mem_oldMap_source_of_one_lt hsh hl hx') hee)
    · rw [Multiset.mem_filter, Multiset.mem_map]
      constructor
      · rintro ⟨hz, hbz⟩
        obtain ⟨x, hx, hout, rfl⟩ := exists_of_modelCollapse_ne
          (show g z ≠ _ from hbz ▸ hb)
        refine ⟨Sum.inl x, Multiset.mem_filter.2 ⟨(hpts y hy x hx
          (oldMap_notMem_closure_innerSide hsh hl hout)).1 hz, ?_⟩, rfl⟩
        rw [hbz]
        exact modelCollapse_oldMap hx
      · rintro ⟨e, he, rfl⟩
        obtain ⟨x, rfl, hout⟩ := hinl e he
        have hx := mem_oldMap_source_of_one_lt hsh hl hout
        refine ⟨(hpts y hy x hx
          (oldMap_notMem_closure_innerSide hsh hl hout)).2 (Multiset.mem_filter.1 he).1, ?_⟩
        rw [(Multiset.mem_filter.1 he).2]
        exact (modelCollapse_oldMap hx).symm
  -- they are dense in the domain
  have hd : ∀ (E : Type _) [TopologicalSpace E] [ChartedSpace ℂ E] [RiemannSurface E] [Nonempty E],
      Dense {s : SymmetricProductSpace E (d + 1) | (points s).Nodup} := fun E _ _ _ _ => by
    refine (mk_surjective.denseRange.dense_image SymmetricProductSpace.mk.continuous
      IND.dense_injective).mono ?_
    rintro _ ⟨p, hp, rfl⟩
    exact nodup_points_mk.2 hp
  by_contra hne
  set U := Θ.source ∩ {y | SymmetricProductSpace.map g (Θ y) ≠ SymmetricProductSpace.map h y}
  have hUo : IsOpen U :=
    (((collapseTuple hsh hl (d + 1)).continuous.comp_continuousOn Θ.continuousOn).prodMk
      (continuousOn_univ.1 ((continuousOn_map isOpen_univ hhc.continuousOn).mono
        fun _ _ _ _ => mem_univ _)).continuousOn).isOpen_inter_preimage Θ.open_source
      isClosed_diagonal.isOpen_compl
  obtain ⟨y₁, hy₁, hn₁⟩ := (hd (X ⊕ AngleTorus)).inter_open_nonempty U hUo ⟨y, hy, hne⟩
  have hVo : IsOpen (U ∩ {s | (points s).Nodup}) := hUo.inter isOpen_setOf_nodup
  obtain ⟨z, ⟨y₂, hy₂, rfl⟩, hn₂⟩ := (hd (ModelSurface c)).inter_open_nonempty _
    (Θ.isOpen_image_of_subset_source hVo fun _ h => h.1.1) ⟨Θ y₁, y₁, ⟨hy₁, hn₁⟩, rfl⟩
  exact hy₂.1.2 (key y₂ hy₂.1.1 hy₂.2 hn₂)

/-- **A disc of the model whose collapse is a disc of the surface**, squashed and with the centre
added, winds about the old points away from the neck as that disc does. -/
theorem winding_eq_of_map_modelCollapse [Nonempty X] (hsh : IsShrunkCoordinate c c₀ l)
    (hl : 4 * l ≤ 1)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace X d)}
    {u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c) (d + 1))}
    (hu : ∀ z, SymmetricProductSpace.map (modelCollapse c c₀) (u' z) =
      appendPoint (SymmetricProductSpace.map (squashDisc c₀) (u z), c₀.point 0)) {q : X}
    (hq : q ∉ (c₀.coord 0).symm '' closedBall 0 2)
    (hb : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → q ∉ points (u z))
    (hb' : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → oldMap c q ∉ points (u' z)) {n n' : ℤ}
    (hn : HasWindingAt q u n) (hn' : HasWindingAt (oldMap c q) u' n') : n' = n := by
  have hqo : q ∈ (oldMap c).source := mem_oldMap_source_of_one_lt hsh hl fun hs =>
    not_le.1 fun hle => hq ⟨_, mem_closedBall_zero_iff.2 (by linarith), (c₀.coord 0).left_inv hs⟩
  have hqp : q ≠ c₀.point 0 := fun h => hq ⟨0, mem_closedBall_self zero_le_two, by
    rw [h, ← c₀.coord_point 0, (c₀.coord 0).left_inv (c₀.point_mem 0)]⟩
  have hK := (isClosed_disc hsh.target₀ (r := 2) (by norm_num)).isOpen_compl
  let F' : C(SymmetricProductSpace X d, SymmetricProductSpace X (d + 1)) :=
    ⟨fun x => appendPoint (SymmetricProductSpace.map (squashDisc c₀) x, c₀.point 0),
      continuous_appendPoint.comp ((continuousOn_univ.1 ((continuousOn_map isOpen_univ
        (continuous_squashDisc hsh.target₀).continuousOn).mono fun _ _ _ _ => mem_univ _)).prodMk
        continuous_const)⟩
  have h₁ := hasWindingAt_comp (F := collapseTuple hsh hl (d + 1)) (f := modelCollapse c c₀)
    (R := 0) (fun s => by simp [collapseTuple_apply, points_map]) (Multiset.notMem_zero q)
    (fun a => modelCollapse_eq_iff hsh hl hq) (continuous_modelCollapse hsh hl).continuousAt (by
      filter_upwards [((oldMap c).isOpen_image_of_subset_source
        ((oldMap c).open_source.inter hK) inter_subset_left).mem_nhds ⟨q, ⟨hqo, hq⟩, rfl⟩]
        with a ⟨p, ⟨hp, hpK⟩, hpa⟩
      rw [← hpa, modelCollapse_oldMap hp, (squashDisc_eq_iff hpK).2 rfl, chartAt_oldMap c hqo,
        OpenPartialHomeomorph.trans_apply, (oldMap c).left_inv hp]) hb' hn'
  have h₂ := hasWindingAt_comp (F := F') (f := squashDisc c₀) (R := {c₀.point 0})
    (fun s => by simp [F', points_appendPoint, points_map]) (by simpa using hqp)
    (fun a => squashDisc_eq_iff hq) (continuous_squashDisc hsh.target₀).continuousAt (by
      filter_upwards [hK.mem_nhds hq] with a ha
      rw [(squashDisc_eq_iff ha).2 rfl]) hb hn
  have heq : (collapseTuple hsh hl (d + 1)).comp u' = F'.comp u := ContinuousMap.ext hu
  exact (heq ▸ h₁).unique h₂

end Collapse

variable {D : MultiDiagram 3} {Δ : MultiAnalyticData D} {J : Fin 3 → Fin 3 → D.PathOn}
  {K : D.FamilyOn} {V : ∀ i j, Set (D.Generator i j)} {T : MarkedCircles}
  {S : TripleSetup Δ J K V T} {B : ℝ} {C : ℝ≥0} {O : Set (SymmetricProductSpace D.Surface D.d)}
  {ρ t : ℝ} {χ : AngleTorus → ℝ} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)} {β : ℂ → ℝ}
  {Δ' : MultiAnalyticData (modelMultiDiagram D c hc hdis T.isTorusSystem)}
  {J' : Fin 3 → Fin 3 → (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn}
  {K' : (modelMultiDiagram D c hc hdis T.isTorusSystem).FamilyOn}
  {Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  (h : IsNeckTriple S B C O ρ t χ c hc hdis β Δ' J' K' Θ)
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  {e : C(closedBall (0 : ℂ) 1, AngleTorus)}
  {u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  (hu : IsPairDisc Θ u e u')
include h hu

/-- **A pair winds about the old points** away from the neck as its first part does. -/
theorem IsNeckTriple.winding_eq {q : D.Surface} (hq : q ∉ (S.coord.coord 0).symm '' closedBall 0 2)
    (hb : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → q ∉ points (u z)) {n n' : ℤ}
    (hn : HasWindingAt q u n) (hn' : HasWindingAt (oldMap c q) u' n') : n' = n := by
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  have hl := h.four_mul_le_one
  have hout : q ∈ (S.coord.coord 0).source → 1 < ‖S.coord.coord 0 q‖ := fun hs =>
    not_le.1 fun hle => hq ⟨_, mem_closedBall_zero_iff.2 (by linarith),
      (S.coord.coord 0).left_inv hs⟩
  refine winding_eq_of_map_modelCollapse h.shrunk hl (fun z => ?_) hq hb (fun z hz hmem => ?_) hn
    hn'
  · rw [hu.apply, map_modelCollapse_of_mem_points_iff h.shrunk hl h.mem_points_iff
      (hu.mem_source z)]
    refine SymmetricProductSpace.ext ?_
    rw [points_appendPoint, points_map, points_map, sumTuple, points_gluePoint, Multiset.map_cons,
      Multiset.map_map]
    rfl
  · rw [hu.apply, h.mem_points_iff _ (hu.mem_source z) q
      (mem_oldMap_source_of_one_lt h.shrunk hl hout)
      (oldMap_notMem_closure_innerSide h.shrunk hl hout), sumTuple, points_gluePoint,
      Multiset.mem_cons, Multiset.mem_map] at hmem
    obtain hmem | ⟨a, ha, haq⟩ := hmem
    · exact absurd hmem Sum.inl_ne_inr
    · exact hb z hz (Sum.inl_injective haq ▸ ha)

end FurtherProofs.NeckTriangles

end
