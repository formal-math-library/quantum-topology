/-
The inner points of a tree of balls and tubes in the 3-sphere.
-/
import Canon.Lemmas.Checks.ShadowLink.DiagramSpace
import Canon.Lemmas.FurtherNotions.ShadowDrawing.Ends
import Canon.Lemmas.FurtherNotions.ShadowDrawing.Reflection

/-!
# Trees of balls and tubes

The balls of an embedded graph with the tubes along a maximal tree are a closed part of the
3-sphere.  Without its boundary it is open and connected, and so there is a reflection in the
boundary if this is bicollared.

## Main results

* `FurtherNotions.ShadowDrawing.isOpen_treePart_diff`,
  `FurtherNotions.ShadowDrawing.isPreconnected_treePart_diff`.
-/

noncomputable section

open Metric Set Topology

open FundamentalShadowLink

open scoped unitInterval

namespace FurtherNotions.ShadowDrawing

/-- The points inside a truncated tetrahedron in the 3-sphere form an open set. -/
theorem isOpen_image_block {b : C(Block, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hb : Function.Injective b) : IsOpen (b '' {p | ∀ k, 0 < p.1 k ∧ p.1 k < 2 / 3}) := by
  let e : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun _ => b ⟨fun _ => 1 / 4, by norm_num, by simp⟩
  have h := isOpen_image finrank_euclideanSpace_fin isOpen_core
    ((continuousOn_extend continuous_blockCoord injective_blockCoord b.continuous e).mono
      core_subset) ((injOn_extend injective_blockCoord hb e).mono core_subset)
  convert h using 1
  ext s
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, blockCoord_mem_core_iff.2 hp, injective_blockCoord.extend_apply _ _ _⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨p, rfl⟩ := core_subset hy
    exact ⟨p, blockCoord_mem_core_iff.1 hy, (injective_blockCoord.extend_apply _ _ _).symm⟩

/-- The points near the triangle where a tube starts at a truncated tetrahedron. -/
theorem exists_isOpen_end {b : C(Block, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hb : Function.Injective b)
    {t : C(stdSimplex ℝ (Fin 3) × I, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (ht : Function.Injective t) {π : Equiv.Perm (Fin 4)}
    (h0 : ∀ w, t (w, 0) = b (permBlock π (slab 1 w)))
    (hbt : ∀ w k p, t (w, k) = b p → k = 0 ∨ k = 1) :
    ∃ W, IsOpen W ∧ (∀ w k, (∀ j, 0 < w.1 j) → k < 1 → t (w, k) ∈ W) ∧
      W ⊆ b '' {p | (∀ k, 0 < p.1 k) ∧ ∀ k, p.1 k = 2 / 3 → k = π 0} ∪
        t '' {x | ∀ j, 0 < x.1.1 j} := by
  obtain ⟨f, hf, hf', h1, h2⟩ := exists_cross hb ht h0 hbt
  refine ⟨f '' nhd, isOpen_image finrank_euclideanSpace_fin isOpen_nhd hf hf', ?_, ?_⟩
  · intro w k hw hk
    have h3 := prismCoord_mem_nhd_iff.2 ⟨hw, hk⟩
    exact ⟨_, h3, h2 _ h3⟩
  · rintro _ ⟨y, hy, rfl⟩
    rcases le_total (y 0) 0 with h | h
    · obtain ⟨p, hp, hp'⟩ := exists_blockCoord_eq π hy h
      refine Or.inl ⟨p, ⟨fun c => ?_, fun c hc => ?_⟩, (h1 y hy h p hp).symm⟩ <;>
        obtain ⟨c, rfl⟩ := π.surjective c
      · exact (hp' c).2.1
      · rw [((hp' c).2.2 hc).1]
    · obtain ⟨w, k, -, rfl⟩ := exists_prismCoord_eq hy h
      exact Or.inr ⟨(w, k), (prismCoord_mem_nhd_iff.1 hy).1, (h2 _ hy).symm⟩

variable {g : ℕ} {D : FundamentalShadowLink g} (G : Checks.ShadowLinkGraph D)

/-- At the end of a tube the faces of the ball continue the wall of the tube. -/
theorem exists_eq_zero_iff {e : D.ShadowEdge} {z : closedBall (0 : ℂ) 1} {t : I}
    {x : Fin g × Block} (h : G.tube (e, z, t) = G.ball x) :
    (∃ k, x.2.1 k = 0) ↔ ‖(z : ℂ)‖ = 1 := by
  rw [← G.disc.apply_symm_apply z, G.tube_eq_ball_iff] at h
  rw [G.norm_eq_one_iff]
  rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact exists_permBlock_slab_eq_zero_iff

/-- The points of the balls on the boundary. -/
theorem ball_mem_treeBoundary_iff {x : Fin g × Block} : G.ball x ∈ G.treeBoundary ↔
    (∃ k, x.2.1 k = 0) ∨ ∃ i, (x.1, i) ∉ G.tree ∧ x.2.1 i = 2 / 3 := by
  constructor
  · rintro (⟨y, hy, h⟩ | ⟨y, ⟨-, hz⟩, h⟩)
    · rwa [G.injective_ball h] at hy
    · exact Or.inl ((exists_eq_zero_iff G h).2 hz)
  · exact fun h => Or.inl ⟨x, h, rfl⟩

/-- A triangle at the end of a tube belongs to its edge. -/
theorem mem_tree_of_tube_eq {e : D.ShadowEdge} {z : closedBall (0 : ℂ) 1} {t : I}
    {x : Fin g × Block} (h : G.tube (e, z, t) = G.ball x) {i : Fin 4} (hi : x.2.1 i = 2 / 3) :
    (x.1, i) ∈ G.tree ↔ e.1 ∈ G.tree := by
  rw [← G.disc.apply_symm_apply z, G.tube_eq_ball_iff] at h
  rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · replace hi : (permBlock (G.start e) (slab 1 _)).1 i = 2 / 3 := hi
    obtain rfl := eq_of_permBlock_slab (by rw [hi]; norm_num)
    rw [G.start_zero]
  · replace hi : (permBlock (G.stop e) (slab 1 _)).1 i = 2 / 3 := hi
    obtain rfl := eq_of_permBlock_slab (by rw [hi]; norm_num)
    rw [G.stop_zero]
    exact ⟨fun h => D.partner_partner e.1 ▸ G.partner_mem _ h, G.partner_mem _⟩

/-- The points of the tubes along the tree on the boundary. -/
theorem tube_mem_treeBoundary_iff {e : D.ShadowEdge} (he : e.1 ∈ G.tree) {z : closedBall (0 : ℂ) 1}
    {t : I} : G.tube (e, z, t) ∈ G.treeBoundary ↔ ‖(z : ℂ)‖ = 1 := by
  constructor
  · rintro (⟨x, hx, h⟩ | ⟨y, ⟨-, hz⟩, h⟩)
    · exact hx.elim (exists_eq_zero_iff G h.symm).1 fun ⟨i, hi, hp⟩ =>
        (hi ((mem_tree_of_tube_eq G h.symm hp).2 he)).elim
    · rwa [G.injective_tube h] at hz
  · exact fun h => Or.inr ⟨_, ⟨he, h⟩, rfl⟩

/-- The points inside `treePart`. -/
theorem mem_treePart_diff_iff {s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    s ∈ G.treePart \ G.treeBoundary ↔
      (∃ x, (∀ k, 0 < x.2.1 k) ∧ (∀ i, x.2.1 i = 2 / 3 → (x.1, i) ∈ G.tree) ∧ G.ball x = s) ∨
        ∃ x, x.1.1 ∈ G.tree ∧ ‖(x.2.1 : ℂ)‖ < 1 ∧ G.tube x = s := by
  constructor
  · rintro ⟨⟨x, rfl⟩ | ⟨⟨e, z, t⟩, he, rfl⟩, hs⟩
    · rw [ball_mem_treeBoundary_iff] at hs
      push Not at hs
      exact Or.inl ⟨x, fun k => lt_of_le_of_ne (x.2.2.1 k).1 (hs.1 k).symm,
        fun i hi => by_contra fun h => hs.2 i h hi, rfl⟩
    · rw [tube_mem_treeBoundary_iff G he] at hs
      exact Or.inr ⟨_, he, lt_of_le_of_ne (mem_closedBall_zero_iff.1 z.2) hs, rfl⟩
  · rintro (⟨x, h1, h2, rfl⟩ | ⟨⟨e, z, t⟩, he, hz, rfl⟩)
    · refine ⟨Or.inl ⟨x, rfl⟩, fun h => ?_⟩
      rcases (ball_mem_treeBoundary_iff G).1 h with ⟨k, hk⟩ | ⟨i, hi, hi'⟩
      exacts [(h1 k).ne' hk, hi (h2 i hi')]
    · exact ⟨Or.inr ⟨_, he, rfl⟩, fun h => hz.ne ((tube_mem_treeBoundary_iff G he).1 h)⟩

/-- A triangle is the end of a tube. -/
theorem exists_tube_eq {x : Fin g × Block} {i : Fin 4} (hx : x.2.1 i = 2 / 3) :
    ∃ e z t, G.tube (e, z, t) = G.ball x := by
  obtain ⟨v, p⟩ := x
  rcases Handles.mem_firstEnds_or (D := D) (v, i) with h | h
  · obtain ⟨w, rfl⟩ := exists_permBlock_slab_one_eq (π := G.start ⟨(v, i), h⟩) (p := p)
      ((congrArg p.1 (G.start_zero _)).trans hx)
    exact ⟨⟨(v, i), h⟩, G.disc w, 0, G.tube_zero _ w⟩
  · have h1 : D.partner (D.partner (v, i)) = (v, i) := D.partner_partner _
    obtain ⟨w, rfl⟩ := exists_permBlock_slab_one_eq (π := G.stop ⟨D.partner (v, i), h⟩) (p := p)
      ((congrArg p.1 ((G.stop_zero _).trans (by rw [h1]))).trans hx)
    refine ⟨⟨D.partner (v, i), h⟩, G.disc w, 1, (G.tube_one _ w).trans ?_⟩
    simp only [h1]

/-- A ball of the graph. -/
def ballAt (v : Fin g) : C(Block, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  G.ball.comp ⟨fun p => (v, p), by fun_prop⟩

theorem injective_ballAt (v : Fin g) : Function.Injective (ballAt G v) := fun _ _ h =>
  (Prod.mk.inj (G.injective_ball h)).2

/-- A tube of the graph. -/
def tubeAt (e : D.ShadowEdge) :
    C(stdSimplex ℝ (Fin 3) × I, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  G.tube.comp ⟨fun x => (e, G.disc x.1, x.2), by fun_prop⟩

theorem injective_tubeAt (e : D.ShadowEdge) : Function.Injective (tubeAt G e) := fun _ _ h => by
  obtain ⟨h1, h2⟩ := Prod.mk.inj (Prod.mk.inj (G.injective_tube h)).2
  exact Prod.ext (G.disc.injective h1) h2

/-- The points inside a disc. -/
theorem norm_disc_lt_one_iff {w : stdSimplex ℝ (Fin 3)} :
    ‖(G.disc w : ℂ)‖ < 1 ↔ ∀ j, 0 < w.1 j := by
  rw [(mem_closedBall_zero_iff.1 (G.disc w).2).lt_iff_ne, ne_eq, G.norm_disc_eq_one_iff, not_exists]
  exact forall_congr' fun j => (w.2.1 j).lt_iff_ne'.symm

/-- A neighbourhood of a point inside a tube. -/
theorem exists_isOpen_tube (e : D.ShadowEdge) {z : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ < 1)
    (t : I) : ∃ W, IsOpen W ∧ G.tube (e, z, t) ∈ W ∧
      W ⊆ G.ball '' {x | (∀ k, 0 < x.2.1 k) ∧
          ∀ k, x.2.1 k = 2 / 3 → (x.1, k) = e.1 ∨ (x.1, k) = D.partner e.1} ∪
        G.tube '' {x | x.1 = e ∧ ‖(x.2.1 : ℂ)‖ < 1} := by
  obtain ⟨w, rfl⟩ := G.disc.surjective z
  have key : ∀ (v : Fin g) (π : Equiv.Perm (Fin 4)) (f : C(I, I)), Function.Injective f →
      (v, π 0) = e.1 ∨ (v, π 0) = D.partner e.1 → (∀ k, f k = 0 ∨ f k = 1 → k = 0 ∨ k = 1) →
      (∀ w, G.tube (e, G.disc w, f 0) = G.ball (v, permBlock π (slab 1 w))) → ∀ k < 1,
        ∃ W, IsOpen W ∧ G.tube (e, G.disc w, f k) ∈ W ∧
          W ⊆ G.ball '' {x | (∀ k, 0 < x.2.1 k) ∧
              ∀ k, x.2.1 k = 2 / 3 → (x.1, k) = e.1 ∨ (x.1, k) = D.partner e.1} ∪
            G.tube '' {x | x.1 = e ∧ ‖(x.2.1 : ℂ)‖ < 1} := by
    intro v π f hf hv hf' h0 k hk
    obtain ⟨W, hW, h1, h2⟩ := exists_isOpen_end (injective_ballAt G v)
      (t := (tubeAt G e).comp ⟨fun x => (x.1, f x.2), by fun_prop⟩)
      ((injective_tubeAt G e).comp fun x y h => Prod.ext (Prod.mk.inj h).1
        (hf (Prod.mk.inj h).2)) h0 fun w k p h => hf' k (G.eq_of_tube_eq_ball _ _ _ _ h)
    refine ⟨W, hW, h1 w k ((norm_disc_lt_one_iff G).1 hz) hk, h2.trans ?_⟩
    rintro _ (⟨p, ⟨hp, hp'⟩, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact Or.inl ⟨(v, p), ⟨hp, fun i hi => hp' i hi ▸ hv⟩, rfl⟩
    · exact Or.inr ⟨_, ⟨rfl, (norm_disc_lt_one_iff G).2 hx⟩, rfl⟩
  rcases eq_or_ne t 1 with rfl | ht
  · have h := key (D.partner e.1).1 (G.stop e) ⟨unitInterval.symm, by fun_prop⟩
      unitInterval.symm_bijective.injective (Or.inr (by rw [G.stop_zero]))
      (fun k h => (h.imp unitInterval.symm_eq_zero.1 unitInterval.symm_eq_one.1).symm)
      (fun w => (congrArg (fun t => G.tube (e, G.disc w, t)) unitInterval.symm_zero).trans
        (G.tube_one e w)) 0 zero_lt_one
    exact unitInterval.symm_zero ▸ h
  · exact key e.1.1 (G.start e) (.id _) Function.injective_id (Or.inl (by rw [G.start_zero]))
      (fun _ => id) (G.tube_zero e) t (lt_of_le_of_ne unitInterval.le_one' ht)

/-- A neighbourhood of the points of a tube along the tree. -/
theorem treePart_diff_mem_nhds {e : D.ShadowEdge} (he : e.1 ∈ G.tree) {z : closedBall (0 : ℂ) 1}
    (hz : ‖(z : ℂ)‖ < 1) (t : I) : G.treePart \ G.treeBoundary ∈ 𝓝 (G.tube (e, z, t)) := by
  obtain ⟨W, hW, h1, h2⟩ := exists_isOpen_tube G e hz t
  refine Filter.mem_of_superset (hW.mem_nhds h1) (h2.trans ?_)
  rintro _ (⟨x, ⟨hx, hx'⟩, rfl⟩ | ⟨⟨e', z, t⟩, ⟨rfl, hz⟩, rfl⟩)
  · exact (mem_treePart_diff_iff G).2 (Or.inl ⟨x, hx, fun i hi => (hx' i hi).elim
      (fun h => h ▸ he) fun h => h ▸ G.partner_mem _ he, rfl⟩)
  · exact (mem_treePart_diff_iff G).2 (Or.inr ⟨_, he, hz, rfl⟩)

/-- **The tree without its boundary is open.** -/
theorem isOpen_treePart_diff : IsOpen (G.treePart \ G.treeBoundary) := by
  refine isOpen_iff_mem_nhds.2 fun s hs => ?_
  rcases (mem_treePart_diff_iff G).1 hs with ⟨x, h1, h2, rfl⟩ | ⟨⟨e, z, t⟩, he, hz, rfl⟩
  · by_cases h : ∃ i, x.2.1 i = 2 / 3
    · obtain ⟨i, hi⟩ := h
      obtain ⟨e, z, t, h⟩ := exists_tube_eq G hi
      rw [← h]
      refine treePart_diff_mem_nhds G ((mem_tree_of_tube_eq G h hi).1 (h2 i hi))
        (lt_of_le_of_ne (mem_closedBall_zero_iff.1 z.2) fun hz => ?_) t
      obtain ⟨k, hk⟩ := (exists_eq_zero_iff G h).2 hz
      exact (h1 k).ne' hk
    · push Not at h
      refine Filter.mem_of_superset ((isOpen_image_block (injective_ballAt G x.1)).mem_nhds
        ⟨x.2, fun k => ⟨h1 k, lt_of_le_of_ne (x.2.2.1 k).2 (h k)⟩, rfl⟩) ?_
      rintro _ ⟨p, hp, rfl⟩
      exact (mem_treePart_diff_iff G).2 (Or.inl ⟨(x.1, p), fun k => (hp k).1,
        fun i hi => ((hp i).2.ne hi).elim, rfl⟩)
  · exact treePart_diff_mem_nhds G he hz t

/-- The points inside `treePart` of a ball or of a tube. -/
def piece : Fin g ⊕ {e : D.ShadowEdge // e.1 ∈ G.tree} →
    Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  Sum.elim (fun v => ballAt G v '' {p | ∀ k, 0 < p.1 k ∧ (p.1 k = 2 / 3 → (v, k) ∈ G.tree)})
    fun e => tubeAt G e.1 '' {w | ∀ j, 0 < w.1 j} ×ˢ univ

theorem isPreconnected_piece (i : Fin g ⊕ {e : D.ShadowEdge // e.1 ∈ G.tree}) :
    IsPreconnected (piece G i) := by
  rcases i with v | e
  · refine IsPreconnected.image ?_ _ (ballAt G v).continuous.continuousOn
    refine IsInducing.subtypeVal.isPreconnected_image.1 (Convex.isPreconnected ?_)
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ r s hr hs hrs
    refine ⟨⟨r • p.1 + s • q.1, fun k => ⟨?_, ?_⟩, ?_⟩, fun k => ⟨?_, fun h => ?_⟩, rfl⟩
    · exact convex_Ici (0 : ℝ) (p.2.1 k).1 (q.2.1 k).1 hr hs hrs
    · exact convex_Iic (2 / 3 : ℝ) (p.2.1 k).2 (q.2.1 k).2 hr hs hrs
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [p.2.2, q.2.2, mul_one, mul_one, hrs]
    · exact convex_Ioi (0 : ℝ) (hp k).1 (hq k).1 hr hs hrs
    · by_contra hk
      exact (convex_Iio (2 / 3 : ℝ) (lt_of_le_of_ne (p.2.1 k).2 fun h => hk ((hp k).2 h))
        (lt_of_le_of_ne (q.2.1 k).2 fun h => hk ((hq k).2 h)) hr hs hrs).ne h
  · refine IsPreconnected.image ?_ _ (tubeAt G e.1).continuous.continuousOn
    refine IsPreconnected.prod ?_ isPreconnected_univ
    refine IsInducing.subtypeVal.isPreconnected_image.1 (Convex.isPreconnected ?_)
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ r s hr hs hrs
    exact ⟨⟨_, convex_stdSimplex ℝ (Fin 3) p.2 q.2 hr hs hrs⟩,
      fun j => convex_Ioi (0 : ℝ) (hp j) (hq j) hr hs hrs, rfl⟩

/-- The pieces of a tube and of the balls at its ends meet. -/
theorem piece_inter_piece_nonempty {e : D.ShadowEdge} (he : e.1 ∈ G.tree) {v : Fin g}
    (hv : v = e.1.1 ∨ v = (D.partner e.1).1) :
    (piece G (.inl v) ∩ piece G (.inr ⟨e, he⟩)).Nonempty := by
  let w : stdSimplex ℝ (Fin 3) := ⟨fun _ => 1 / 3, fun _ => by norm_num, by simp⟩
  have hw : ∀ j, 0 < w.1 j := fun _ => by norm_num
  have key : ∀ (π : Equiv.Perm (Fin 4)) (t : I), (v, π 0) ∈ G.tree →
      G.tube (e, G.disc w, t) = G.ball (v, permBlock π (slab 1 w)) →
      (piece G (.inl v) ∩ piece G (.inr ⟨e, he⟩)).Nonempty := by
    intro π t hv h
    refine ⟨_, ⟨permBlock π (slab 1 w), fun k => ⟨?_, fun hk => ?_⟩, rfl⟩, (w, t), ⟨hw, trivial⟩, h⟩
    · refine lt_of_le_of_ne ((permBlock π (slab 1 w)).2.1 k).1 fun hk => ?_
      obtain ⟨j, hj⟩ := exists_permBlock_slab_eq_zero_iff.1 ⟨k, hk.symm⟩
      exact (hw j).ne' hj
    · have h1 : k = π 0 := eq_of_permBlock_slab (t := 1) (w := w) (by rw [hk]; norm_num)
      rwa [h1]
  rcases hv with rfl | rfl
  · exact key (G.start e) 0 (by rwa [G.start_zero]) (G.tube_zero e w)
  · exact key (G.stop e) 1 (by rw [G.stop_zero]; exact G.partner_mem _ he) (G.tube_one e w)

/-- **It is connected.** -/
theorem isPreconnected_treePart_diff : IsPreconnected (G.treePart \ G.treeBoundary) := by
  have h : G.treePart \ G.treeBoundary = ⋃ i, piece G i := by
    ext s
    rw [mem_treePart_diff_iff, mem_iUnion, Sum.exists]
    refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · rintro ⟨x, h1, h2, rfl⟩
      exact ⟨x.1, x.2, fun k => ⟨h1 k, h2 k⟩, rfl⟩
    · rintro ⟨v, p, hp, rfl⟩
      exact ⟨(v, p), fun k => (hp k).1, fun k => (hp k).2, rfl⟩
    · rintro ⟨⟨e, z, t⟩, he, hz, rfl⟩
      obtain ⟨w, rfl⟩ := G.disc.surjective z
      exact ⟨⟨e, he⟩, (w, t), ⟨(norm_disc_lt_one_iff G).1 hz, trivial⟩, rfl⟩
    · rintro ⟨e, ⟨w, t⟩, ⟨hw, -⟩, rfl⟩
      exact ⟨_, e.2, (norm_disc_lt_one_iff G).2 hw, rfl⟩
  rw [h]
  refine IsPreconnected.iUnion_of_reflTransGen (isPreconnected_piece G) ?_
  have h1 : ∀ e : {e : D.ShadowEdge // e.1 ∈ G.tree}, ∀ v, v = e.1.1.1 ∨ v = (D.partner e.1.1).1 →
      Relation.ReflTransGen (fun i j => (piece G i ∩ piece G j).Nonempty) (.inl v) (.inr e) ∧
        Relation.ReflTransGen (fun i j => (piece G i ∩ piece G j).Nonempty) (.inr e) (.inl v) :=
    fun e v hv => ⟨.single (piece_inter_piece_nonempty G e.2 hv),
      .single (inter_comm _ _ ▸ piece_inter_piece_nonempty G e.2 hv)⟩
  have h2 : ∀ v w, Relation.ReflTransGen (fun i j => (piece G i ∩ piece G j).Nonempty)
      (.inl v) (.inl w) := fun v w => (G.connected v w).lift' _ fun x y ⟨i, hi, hy⟩ => by
    rcases Handles.mem_firstEnds_or (D := D) (x, i) with h | h
    · exact (h1 ⟨⟨(x, i), h⟩, hi⟩ x (Or.inl rfl)).1.trans (h1 _ y (Or.inr hy.symm)).2
    · refine (h1 ⟨⟨D.partner (x, i), h⟩, G.partner_mem _ hi⟩ x (Or.inr ?_)).1.trans
        (h1 _ y (Or.inl hy.symm)).2
      rw [D.partner_partner]
  rintro (v | e) (w | e')
  · exact h2 v w
  · exact (h2 v _).trans (h1 e' _ (Or.inl rfl)).1
  · exact (h1 e _ (Or.inl rfl)).2.trans (h2 _ w)
  · exact (h1 e _ (Or.inl rfl)).2.trans ((h2 _ _).trans (h1 e' _ (Or.inl rfl)).1)

/-- **The reflection of an embedded graph.**  If the boundary of the balls with the tubes along the
tree is bicollared, a reflection in it exchanges them with the rest of the 3-sphere. -/
theorem exists_treeReflection
    {c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hc : IsOpenEmbedding c) (hB : (range fun s => c (s, 0)) = G.treeBoundary) :
    ∃ ρ : C(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (∀ s, ρ (ρ s) = s) ∧ (∀ s, s ∈ G.treePart ∨ ρ s ∈ G.treePart) ∧
        ∀ s ∈ G.treePart, ∀ s' ∈ G.treePart, ρ s = s' ↔ s = s' ∧ s ∈ G.treeBoundary := by
  refine exists_reflection hc hB ?_ (isCompact_iff_compactSpace.2 inferInstance).isClosed
    (isOpen_treePart_diff G) (isPreconnected_treePart_diff G) ?_
  · exact union_subset_union (image_subset_range _ _) (image_mono fun _ h => h.1)
  · let p : Block := ⟨fun _ => 1 / 4, by norm_num, by simp⟩
    refine ⟨_, (mem_treePart_diff_iff G).2 (Or.inl ⟨(⟨0, D.pos⟩, p), fun k => ?_, fun k hk => ?_,
      rfl⟩)⟩
    · exact show (0 : ℝ) < 1 / 4 by norm_num
    · exact absurd (show (1 / 4 : ℝ) = 2 / 3 from hk) (by norm_num)

end FurtherNotions.ShadowDrawing
