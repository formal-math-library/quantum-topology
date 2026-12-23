/-
The two parts of a domain on the surface of a stabilised triple.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Stabilisation.Jumps
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Stabilisation.PeriodicSplit
import Canon.Lemmas.FloerAnalysis.SURG.ClassEdges
import Canon.Lemmas.FurtherProofs.NeckTriangles.ModelCorners

/-!
# The parts of a domain

A function on the sewn surface that is locally constant off sets on the two sides of the neck is
constant at the neck.  So it is read off on the old surface and on the torus, by functions that are
constant on the two coordinate discs.  When the sets are the circles of a stabilised triple, the
ends of the edges of the function are those of the two functions.

## Main results

* `FurtherProofs.NeckTriangles.exists_parts`, `FurtherProofs.NeckTriangles.exists_domainParts`:
  the two functions.
* `FurtherProofs.NeckTriangles.hasEdgeEnds_parts`: the ends of their edges.
-/

open Set Metric Filter Topology Manifold3 FloerAnalysis FloerAnalysis.Stab
  HeegaardFloer SymmetricProductSpace
open FloerTheory.AbsoluteGrading
open Surgery

noncomputable section

namespace FurtherProofs.NeckTriangles

variable {D : MultiDiagram 3} {c : BoundaryCoordinates D.Surface 1}

/-- **The parts of a function** of the sewn surface that is locally constant off two sets. -/
theorem exists_parts (hc : (c.coord 0).target = ball 0 4) {A : Set D.Surface} {B : Set AngleTorus}
    (hA : Disjoint (c.coord 0).source A) (hB : Disjoint (torusCoordinates.coord 0).source B)
    {g : ModelSurface c → ℤ}
    (hg : ∀ q ∉ oldMap c '' A ∪ newMap c '' B, ∀ᶠ r in 𝓝 q, g r = g q) :
    ∃ (f : D.Surface → ℤ) (f₂ : AngleTorus → ℤ),
      (∀ p ∈ (c.coord 0).source, f p = f (c.point 0)) ∧ f₂ (torusCoordinates.point 0) =
        f (c.point 0) ∧
      (∀ p ∈ (oldMap c).source, g (oldMap c p) = f p) ∧
      (∀ y ∈ (newMap c).source, g (newMap c y) = f₂ y) ∧
      (∀ p ∉ A, ∀ᶠ q in 𝓝 p, f q = f p) ∧ ∀ y ∉ B, ∀ᶠ z in 𝓝 y, f₂ z = f₂ y := by
  classical
  have hAs : A ⊆ (oldMap c).source := fun p hp => by
    rw [oldMap_source]
    exact notMem_small_disc c (disjoint_right.1 hA hp)
  have hBs : B ⊆ (newMap c).source := fun y hy => by
    rw [newMap_source c hc]
    exact notMem_small_disc torusCoordinates (disjoint_right.1 hB hy)
  have hold : ∀ p ∈ (oldMap c).source, p ∉ A → oldMap c p ∉ oldMap c '' A ∪ newMap c '' B := by
    rintro p hp hpA (⟨p', hp', e⟩ | h)
    · exact hpA ((oldMap c).injOn (hAs hp') hp e ▸ hp')
    · exact oldMap_notMem_newMap_image c hp hB hc h
  have hnew : ∀ y ∈ (newMap c).source, y ∉ B → newMap c y ∉ oldMap c '' A ∪ newMap c '' B := by
    rintro y hy hyB (⟨p, hp, e⟩ | ⟨y', hy', e⟩)
    · exact disjoint_right.1 hA hp (coord_of_oldMap_eq_newMap c (hAs hp) hy e).1
    · exact hyB ((newMap c).injOn (hBs hy') hy e ▸ hy')
  -- the neck is connected
  have hN : IsPreconnected ((c.coord 0).source \ (c.coord 0).symm '' closedBall 0 (1 / 4)) :=
    isPreconnected_sdiff_disc (c.coord 0) hc (by norm_num) (by norm_num) (c.coord 0).open_source
      (isPreconnected_coord_source hc) subset_rfl
  have hNs : (c.coord 0).source \ (c.coord 0).symm '' closedBall 0 (1 / 4) ⊆ (oldMap c).source :=
    fun p hp => by
      rw [oldMap_source]
      exact hp.2
  have hconst : ∀ p ∈ (c.coord 0).source, p ∈ (oldMap c).source →
      ∀ p' ∈ (c.coord 0).source, p' ∈ (oldMap c).source → g (oldMap c p) = g (oldMap c p') := by
    intro p hp hps p' hp' hps'
    rw [oldMap_source] at hps hps'
    refine (hN.image _ ((oldMap c).continuousOn.mono hNs)).constant (f := g) (fun q hq => ?_)
      ⟨p, ⟨hp, hps⟩, rfl⟩ ⟨p', ⟨hp', hps'⟩, rfl⟩
    obtain ⟨r, hr, rfl⟩ := hq
    exact (continuousAt_const.congr ((hg _ (hold r (hNs hr) (disjoint_left.1 hA hr.1))).mono
      fun _ h => h.symm)).continuousWithinAt
  obtain ⟨n, hn⟩ : ∃ n, ∀ p ∈ (c.coord 0).source, p ∈ (oldMap c).source → g (oldMap c p) = n := by
    by_cases h : ∃ p ∈ (c.coord 0).source, p ∈ (oldMap c).source
    · obtain ⟨p, hp, hps⟩ := h
      exact ⟨_, fun p' hp' hps' => hconst p' hp' hps' p hp hps⟩
    · exact ⟨0, fun p hp hps => absurd ⟨p, hp, hps⟩ h⟩
  have hn' : ∀ y ∈ (torusCoordinates.coord 0).source, y ∈ (newMap c).source →
      g (newMap c y) = n := fun y hy hys => by
    have ht := newMap_mem_oldMap_target (D := D.pair 0 1 (by decide)) (C := c) hc hys hy
    have he := (oldMap c).right_inv ht
    rw [← he]
    exact hn _ (coord_of_oldMap_eq_newMap c ((oldMap c).map_target ht) hys he).1
      ((oldMap c).map_target ht)
  set f : D.Surface → ℤ := fun p => if p ∈ (c.coord 0).source then n else g (oldMap c p) with hf
  set f₂ : AngleTorus → ℤ :=
    fun y => if y ∈ (torusCoordinates.coord 0).source then n else g (newMap c y) with hf₂
  have e₁ : ∀ p ∈ (c.coord 0).source, f p = n := fun p hp => if_pos hp
  have e₂ : ∀ y ∈ (torusCoordinates.coord 0).source, f₂ y = n := fun y hy => if_pos hy
  have e₃ : ∀ p ∈ (oldMap c).source, g (oldMap c p) = f p := fun p hp => by
    by_cases h : p ∈ (c.coord 0).source
    exacts [(hn p h hp).trans (e₁ p h).symm, (if_neg h).symm]
  have e₄ : ∀ y ∈ (newMap c).source, g (newMap c y) = f₂ y := fun y hy => by
    by_cases h : y ∈ (torusCoordinates.coord 0).source
    exacts [(hn' y h hy).trans (e₂ y h).symm, (if_neg h).symm]
  refine ⟨f, f₂, fun p hp => (e₁ p hp).trans (e₁ _ (c.point_mem 0)).symm,
    (e₂ _ (torusCoordinates.point_mem 0)).trans (e₁ _ (c.point_mem 0)).symm, e₃, e₄,
    fun p hp => ?_, fun y hy => ?_⟩
  · by_cases h : p ∈ (c.coord 0).source
    · filter_upwards [(c.coord 0).open_source.mem_nhds h] with q hq
      rw [e₁ q hq, e₁ p h]
    · have hps : p ∈ (oldMap c).source := by
        rw [oldMap_source]
        exact notMem_small_disc c h
      filter_upwards [(oldMap c).open_source.mem_nhds hps,
        ((oldMap c).continuousAt hps).eventually (hg _ (hold p hps hp))] with q hq hq'
      rw [← e₃ q hq, ← e₃ p hps, hq']
  · by_cases h : y ∈ (torusCoordinates.coord 0).source
    · filter_upwards [(torusCoordinates.coord 0).open_source.mem_nhds h] with q hq
      rw [e₂ q hq, e₂ y h]
    · have hys : y ∈ (newMap c).source := by
        rw [newMap_source c hc]
        exact notMem_small_disc torusCoordinates h
      filter_upwards [(newMap c).open_source.mem_nhds hys,
        ((newMap c).continuousAt hys).eventually (hg _ (hnew y hys hy))] with q hq hq'
      rw [← e₄ q hq, ← e₄ y hys, hq']

variable (hc : (c.coord 0).target = ball 0 4)
  (hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w))
  {δ : Fin 3 → Circle → AngleTorus} (hδ : IsTorusSystem δ) {i : Fin 3}

/-- The circles of the stabilised triple. -/
theorem curve_modelMultiDiagram (i : Fin 3) :
    (∀ k, (modelMultiDiagram D c hc hdis hδ).curve i (Fin.castSucc k) = oldMap c ∘ D.curve i k) ∧
      (modelMultiDiagram D c hc hdis hδ).curve i (Fin.last D.d) = newMap c ∘ δ i :=
  ⟨fun k => Fin.snoc_castSucc (α := fun _ => Circle → ModelSurface c) (newMap c ∘ δ i)
      (fun k => oldMap c ∘ D.curve i k) k,
    Fin.snoc_last (α := fun _ => Circle → ModelSurface c) (newMap c ∘ δ i)
      fun k => oldMap c ∘ D.curve i k⟩

/-- The points of the circles of a family of the stabilised triple. -/
theorem circleSet_modelMultiDiagram (i : Fin 3) :
    (circleSet ((modelMultiDiagram D c hc hdis hδ).curve i) : Set (ModelSurface c)) =
      oldMap c '' circleSet (D.curve i) ∪ newMap c '' circleSet fun _ : Fin 1 => δ i := by
  rw [show circleSet (fun _ : Fin 1 => δ i) = range (δ i) from iUnion_const _]
  exact circleSet_modelCircles (D := D.pair 0 1 (by decide)) (D.curve i) (δ i)

include hdis hδ in
/-- The circles avoid the coordinate discs. -/
theorem disjoint_circleSet (i : Fin 3) : Disjoint (c.coord 0).source (circleSet (D.curve i)) ∧
    Disjoint (torusCoordinates.coord 0).source (circleSet fun _ : Fin 1 => δ i) := by
  refine ⟨disjoint_right.2 fun p hp => ?_, disjoint_right.2 fun p hp => ?_⟩ <;>
    obtain ⟨k, t, rfl⟩ := mem_iUnion.1 hp
  exacts [(curve_notMem_coord_source hdis).1 i k t, hδ.notMem i t]

/-- **The parts of a domain** on families of a stabilised triple. -/
theorem exists_domainParts (i j l : Fin 3) {g : ModelSurface c → ℤ}
    (hg : ∀ q ∉ (circleSet ((modelMultiDiagram D c hc hdis hδ).curve i) ∪
      circleSet ((modelMultiDiagram D c hc hdis hδ).curve j) ∪
      circleSet ((modelMultiDiagram D c hc hdis hδ).curve l) : Set (ModelSurface c)),
      ∀ᶠ r in 𝓝 q, g r = g q) :
    ∃ (f : D.Surface → ℤ) (f₂ : AngleTorus → ℤ),
      (∀ p ∈ (c.coord 0).source, f p = f (c.point 0)) ∧ f₂ (torusCoordinates.point 0) =
        f (c.point 0) ∧
      (∀ p ∈ (oldMap c).source, g (oldMap c p) = f p) ∧
      (∀ y ∈ (newMap c).source, g (newMap c y) = f₂ y) ∧
      (∀ p ∉ circleSet (D.curve i) ∪ circleSet (D.curve j) ∪ circleSet (D.curve l),
        ∀ᶠ q in 𝓝 p, f q = f p) ∧
      ∀ y ∉ (circleSet fun _ : Fin 1 => δ i) ∪ (circleSet fun _ : Fin 1 => δ j) ∪
        circleSet fun _ : Fin 1 => δ l, ∀ᶠ z in 𝓝 y, f₂ z = f₂ y := by
  have h := disjoint_circleSet hdis hδ
  refine exists_parts hc (((h i).1.union_right (h j).1).union_right (h l).1)
    (((h i).2.union_right (h j).2).union_right (h l).2) fun q hq => hg q fun hm => hq ?_
  simp only [circleSet_modelMultiDiagram, image_union] at hm ⊢
  rcases hm with (hm | hm) | hm <;> rcases hm with hm | hm <;> simp [hm]

/-- **The parts of a tuple** on the circles of one family of a stabilised triple. -/
theorem mk_curve_eq_gluePoint {s : Fin (D.d + 1) → ℝ} {x : SymmetricProductSpace D.Surface D.d}
    (hx : x ∈ torus (range ∘ D.curve i)) {e : AngleTorus}
    (h : mk (fun k => (modelMultiDiagram D c hc hdis hδ).curve i k (Circle.exp (s k))) =
      gluePoint (oldMap c) (x, newMap c e)) :
    mk (fun k => D.curve i k (Circle.exp (s k.castSucc))) = x ∧
      δ i (Circle.exp (s (Fin.last D.d))) = e := by
  set q : Fin D.d → D.Surface := fun k => D.curve i k (Circle.exp (s k.castSucc)) with hq
  set y := δ i (Circle.exp (s (Fin.last D.d))) with hy
  have hs : (fun k : Fin (D.d + 1) => ((modelMultiDiagram D c hc hdis hδ).curve i k
      (Circle.exp (s k)) : ModelSurface c)) =
      Fin.cons (newMap c y) (oldMap c ∘ q) ∘ finRotate _ := by
    refine Eq.trans (funext fun k => ?_)
      (Fin.snoc_eq_cons_rotate (v := oldMap c ∘ q) (a := newMap c y))
    refine Fin.lastCases ?_ (fun k => ?_) k
    · rw [(curve_modelMultiDiagram hc hdis hδ i).2, Fin.snoc_last]
      rfl
    · rw [(curve_modelMultiDiagram hc hdis hδ i).1, Fin.snoc_castSucc]
      rfl
  have h' : gluePoint (oldMap c) (mk q, newMap c y) = gluePoint (oldMap c) (x, newMap c e) := by
    rw [← h, gluePoint_mk]
    exact (mk_eq_mk_iff _ _).2 ⟨finRotate _, hs⟩
  have hold : ∀ {z}, z ∈ torus (range ∘ D.curve i) → ∀ p ∈ points z, p ∈ (oldMap c).source := by
    rintro _ ⟨q, hq, rfl⟩ p hp
    obtain ⟨k, rfl⟩ := mem_points_mk.1 hp
    rw [oldMap_source]
    exact notMem_small_disc c (disjoint_right.1 (disjoint_circleSet hdis hδ i).1
      (mem_iUnion.2 ⟨k, hq k⟩))
  have hys : y ∈ (newMap c).source := by
    rw [newMap_source c hc]
    exact notMem_small_disc torusCoordinates (hδ.notMem i _)
  have hnew : newMap c y ∉ (oldMap c).target := newMap_notMem_oldMap_target c hys (hδ.notMem i _)
  have hmem : newMap c y ∈ points (gluePoint (oldMap c) (x, newMap c e)) := by
    rw [← h', points_gluePoint]
    exact Multiset.mem_cons_self _ _
  have he : newMap c e = newMap c y := by
    rw [points_gluePoint] at hmem
    rcases Multiset.mem_cons.1 hmem with h | h
    · exact h.symm
    · obtain ⟨p, hp, e⟩ := Multiset.mem_map.1 h
      exact absurd (e ▸ (oldMap c).map_source (hold hx p hp)) hnew
  exact ⟨congrArg Prod.fst (injOn_gluePoint disjoint_compl_right (W := (oldMap c).targetᶜ)
    (x₁ := (mk q, newMap c y)) ⟨hold ⟨q, fun k => mem_range_self _, rfl⟩, hnew⟩
    (x₂ := (x, newMap c e)) ⟨hold hx, he ▸ hnew⟩ h'),
    (eq_of_newMap_eq (hδ.notMem i _) he).symm⟩

/-- **The ends of the edges** of a function on a family of a stabilised triple are those of its
parts. -/
theorem hasEdgeEnds_parts (j l : Fin 3) {g : ModelSurface c → ℤ} {f : D.Surface → ℤ}
    {f₂ : AngleTorus → ℤ} (hf : ∀ p ∈ (oldMap c).source, g (oldMap c p) = f p)
    (hf₂ : ∀ y ∈ (newMap c).source, g (newMap c y) = f₂ y)
    {x v : SymmetricProductSpace D.Surface D.d} (hx : x ∈ torus (range ∘ D.curve i))
    (hv : v ∈ torus (range ∘ D.curve i)) {e e' : AngleTorus} {s t : Fin (D.d + 1) → ℝ}
    (h : HasEdgeEnds g ((modelMultiDiagram D c hc hdis hδ).curve i)
      (circleSet ((modelMultiDiagram D c hc hdis hδ).curve j) ∪
        circleSet ((modelMultiDiagram D c hc hdis hδ).curve l))
      (gluePoint (oldMap c) (x, newMap c e)) (gluePoint (oldMap c) (v, newMap c e')) s t) :
    HasEdgeEnds f (D.curve i) (circleSet (D.curve j) ∪ circleSet (D.curve l)) x v
        (fun k => s k.castSucc) (fun k => t k.castSucc) ∧
      HasEdgeEnds f₂ (fun _ : Fin 1 => δ i)
        ((circleSet fun _ : Fin 1 => δ j) ∪ circleSet fun _ : Fin 1 => δ l) (mk fun _ => e)
        (mk fun _ => e') (fun _ => s (Fin.last D.d)) fun _ => t (Fin.last D.d) := by
  obtain ⟨hs, hs'⟩ := mk_curve_eq_gluePoint hc hdis hδ hx h.start
  obtain ⟨ht, ht'⟩ := mk_curve_eq_gluePoint hc hdis hδ hv h.finish
  have hd := disjoint_circleSet hdis hδ
  have hos : ∀ {p}, p ∉ (c.coord 0).source → p ∈ (oldMap c).source := fun hp => by
    rw [oldMap_source]
    exact notMem_small_disc c hp
  have hns : ∀ {y}, y ∉ (torusCoordinates.coord 0).source → y ∈ (newMap c).source := fun hy => by
    rw [newMap_source c hc]
    exact notMem_small_disc torusCoordinates hy
  have hold := fun k t => hos ((curve_notMem_coord_source hdis).1 i k t)
  have hnew := fun t => hns (hδ.notMem i t)
  -- points of the circles lie on others only on their own side
  have hO : ∀ {j p}, p ∈ (oldMap c).source →
      oldMap c p ∈ circleSet ((modelMultiDiagram D c hc hdis hδ).curve j) →
      p ∈ circleSet (D.curve j) := fun {j p} hp hm => by
    rcases (circleSet_modelMultiDiagram hc hdis hδ j).subset hm with ⟨q, hq, e⟩ | hm
    · exact (oldMap c).injOn (hos (disjoint_right.1 (hd j).1 hq)) hp e ▸ hq
    · exact absurd hm (oldMap_notMem_newMap_image c hp (hd j).2 hc)
  have hN : ∀ {j y}, y ∈ (newMap c).source →
      newMap c y ∈ circleSet ((modelMultiDiagram D c hc hdis hδ).curve j) →
      y ∈ circleSet fun _ : Fin 1 => δ j := fun {j y} hy hm => by
    rcases (circleSet_modelMultiDiagram hc hdis hδ j).subset hm with ⟨q, hq, e⟩ | ⟨q, hq, e⟩
    · exact absurd (coord_of_oldMap_eq_newMap c (hos (disjoint_right.1 (hd j).1 hq)) hy e).1
        (disjoint_right.1 (hd j).1 hq)
    · exact (newMap c).injOn (hns (disjoint_right.1 (hd j).2 hq)) hy e ▸ hq
  refine ⟨⟨hs, ht, fun k θ hθ => ?_⟩, ⟨congrArg mk (funext fun _ => hs'),
    congrArg mk (funext fun _ => ht'), fun k θ hθ => ?_⟩⟩
  · have hj := h.jump k.castSucc θ
    rw [(curve_modelMultiDiagram hc hdis hδ i).1] at hj
    filter_upwards [hj fun hm => hθ (hm.imp (hO (hold k _)) (hO (hold k _))),
      eventually_sidePoint_mem (oldMap c).open_source (hold k _)] with ε hε hm
    rwa [sidePoint_oldMap (D := D.pair 0 1 (by decide)) (hold k),
      sidePoint_oldMap (D := D.pair 0 1 (by decide)) (hold k), hf _ hm.1, hf _ hm.2] at hε
  · have hj := h.jump (Fin.last D.d) θ
    rw [(curve_modelMultiDiagram hc hdis hδ i).2] at hj
    filter_upwards [hj fun hm => hθ (hm.imp (hN (hnew _)) (hN (hnew _))),
      eventually_sidePoint_mem (newMap c).open_source (hnew _)] with ε hε hm
    rwa [sidePoint_newMap (D := D.pair 0 1 (by decide)) hc (hδ.notMem i),
      sidePoint_newMap (D := D.pair 0 1 (by decide)) hc (hδ.notMem i), hf₂ _ hm.1,
      hf₂ _ hm.2] at hε

end FurtherProofs.NeckTriangles

end
