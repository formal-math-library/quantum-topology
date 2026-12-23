import Canon.Lemmas.FurtherNotions.PlaneDrawing.GridModel
import Canon.Lemmas.FurtherNotions.PlaneDrawing.Rotation

/-!
# A multigraph drawn in the plane is planar

A finite multigraph that is drawn in the plane without crossing edges is planar in the combinatorial
sense of `Graph.IsPlanar`. The curves of the drawing need only be continuous. A vertex with the
first thirds of the curves that leave it is a compact connected set, and so is the middle third of a
curve; a fine enough grid separates these sets, and the multigraph arises from the grid by deleting
and contracting edges.

## Main results

* `FurtherNotions.isPlanar_of_arcs`: the multigraph is planar.
-/

namespace FurtherNotions

open Filter Set

variable {α β : Type*} {G : Graph α β} {point : α → ℂ} {arc : β → ℝ → ℂ}

/-- A multigraph drawn in the first quadrant of the plane is planar. -/
theorem isPlanar_of_arcs_of_nonneg (hV : G.vertexSet.Finite) (hE : G.edgeSet.Finite)
    (hpoint : InjOn point G.vertexSet)
    (harc : ∀ e ∈ G.edgeSet, ContinuousOn (arc e) (Icc 0 1))
    (hends : ∀ e ∈ G.edgeSet, ∃ x y, G.IsLink e x y ∧ arc e 0 = point x ∧ arc e 1 = point y)
    (hinj : ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      arc e s = arc f t → e = f ∧ s = t)
    (hoff : ∀ e ∈ G.edgeSet, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ x ∈ G.vertexSet, arc e s ≠ point x)
    (hQV : ∀ x ∈ G.vertexSet, 0 ≤ (point x).re ∧ 0 ≤ (point x).im)
    (hQE : ∀ e ∈ G.edgeSet, ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (arc e t).re ∧ 0 ≤ (arc e t).im) :
    G.IsPlanar := by
  classical
  have hfin : Finite ↥G.edgeSet := hE.to_subtype
  choose x y hlink h0 h1 using fun e : ↥G.edgeSet => hends e.1 e.2
  have hx : ∀ e, x e ∈ G.vertexSet := fun e => (hlink e).left_mem
  have hy : ∀ e, y e ∈ G.vertexSet := fun e => (hlink e).right_mem
  -- the vertex `v` with the first thirds of the curves that leave it
  let near : ↥G.edgeSet → α → Set ℂ := fun e v =>
    (if x e = v then arc e.1 '' Icc 0 (1 / 3) else ∅) ∪
      (if y e = v then arc e.1 '' Icc (2 / 3) 1 else ∅)
  let C : α → Set ℂ := fun v => {point v} ∪ ⋃ e, near e v
  -- the middle third of the curve of an edge
  let M : ↥G.edgeSet → Set ℂ := fun e => arc e.1 '' Icc (1 / 3) (2 / 3)
  have hcont : ∀ e : ↥G.edgeSet, ∀ a b : ℝ, 0 ≤ a → b ≤ 1 → ContinuousOn (arc e.1) (Icc a b) :=
    fun e a b ha hb => (harc e.1 e.2).mono (Icc_subset_Icc ha hb)
  have memC : ∀ v z, z ∈ C v → z = point v ∨ ∃ e : ↥G.edgeSet, ∃ t : ℝ, z = arc e.1 t ∧
      (x e = v ∧ t ∈ Icc (0 : ℝ) (1 / 3) ∨ y e = v ∧ t ∈ Icc (2 / 3 : ℝ) 1) := by
    rintro v z (hz | hz)
    · exact Or.inl hz
    · obtain ⟨e, hz | hz⟩ := mem_iUnion.1 hz
      · by_cases hv : x e = v
        · rw [if_pos hv] at hz
          obtain ⟨t, ht, rfl⟩ := hz
          exact Or.inr ⟨e, t, rfl, Or.inl ⟨hv, ht⟩⟩
        · rw [if_neg hv] at hz
          exact absurd hz (notMem_empty z)
      · by_cases hv : y e = v
        · rw [if_pos hv] at hz
          obtain ⟨t, ht, rfl⟩ := hz
          exact Or.inr ⟨e, t, rfl, Or.inr ⟨hv, ht⟩⟩
        · rw [if_neg hv] at hz
          exact absurd hz (notMem_empty z)
  have hCx : ∀ e, arc e.1 '' Icc 0 (1 / 3) ⊆ C (x e) := fun e z hz =>
    Or.inr (mem_iUnion.2 ⟨e, Or.inl (by rw [if_pos rfl]; exact hz)⟩)
  have hCy : ∀ e, arc e.1 '' Icc (2 / 3) 1 ⊆ C (y e) := fun e z hz =>
    Or.inr (mem_iUnion.2 ⟨e, Or.inr (by rw [if_pos rfl]; exact hz)⟩)
  have hCcomp : ∀ v, IsCompact (C v) := by
    refine fun v => isCompact_singleton.union (isCompact_iUnion fun e => IsCompact.union ?_ ?_)
    · split_ifs
      · exact isCompact_Icc.image_of_continuousOn (hcont e _ _ le_rfl (by norm_num))
      · exact isCompact_empty
    · split_ifs
      · exact isCompact_Icc.image_of_continuousOn (hcont e _ _ (by norm_num) le_rfl)
      · exact isCompact_empty
  have hMcomp : ∀ e, IsCompact (M e) := fun e =>
    isCompact_Icc.image_of_continuousOn (hcont e _ _ (by norm_num) (by norm_num))
  have hMconn : ∀ e, IsPreconnected (M e) := fun e =>
    isPreconnected_Icc.image _ (hcont e _ _ (by norm_num) (by norm_num))
  have hCconn : ∀ v, IsPreconnected (C v) := by
    intro v
    refine isPreconnected_of_forall (point v) fun z hz => ?_
    rcases memC v z hz with rfl | ⟨e, t, rfl, ⟨rfl, ht⟩ | ⟨rfl, ht⟩⟩
    · exact ⟨{point v}, fun _ h => Or.inl h, rfl, rfl, isPreconnected_singleton⟩
    · exact ⟨_, hCx e, ⟨0, ⟨le_rfl, by norm_num⟩, h0 e⟩, ⟨t, ht, rfl⟩,
        isPreconnected_Icc.image _ (hcont e _ _ le_rfl (by norm_num))⟩
    · exact ⟨_, hCy e, ⟨1, ⟨by norm_num, le_rfl⟩, h1 e⟩, ⟨t, ht, rfl⟩,
        isPreconnected_Icc.image _ (hcont e _ _ (by norm_num) le_rfl)⟩
  -- a point of the curve of an edge in the set of a vertex lies close to an end of the curve
  have key : ∀ v ∈ G.vertexSet, ∀ e : ↥G.edgeSet, ∀ t ∈ Icc (0 : ℝ) 1, arc e.1 t ∈ C v →
      x e = v ∧ t ∈ Icc (0 : ℝ) (1 / 3) ∨ y e = v ∧ t ∈ Icc (2 / 3 : ℝ) 1 := by
    intro v hv e t ht htv
    by_cases ht' : t ∈ Ioo (0 : ℝ) 1
    · rcases memC v _ htv with h2 | ⟨f, s, h2, h3⟩
      · exact absurd h2 (hoff e.1 e.2 t ht' v hv)
      · have hs : s ∈ Icc (0 : ℝ) 1 := by
          rcases h3 with h3 | h3
          · exact ⟨h3.2.1, h3.2.2.trans (by norm_num)⟩
          · exact ⟨le_trans (by norm_num) h3.2.1, h3.2.2⟩
        obtain ⟨h4, rfl⟩ := hinj e.1 e.2 f.1 f.2 t ht' s hs h2
        rwa [← Subtype.ext h4] at h3
    · have hend : ∀ w ∈ G.vertexSet, point w ∈ C v → w = v := by
        intro w hw hwv
        rcases memC v _ hwv with h2 | ⟨f, s, h2, h3⟩
        · exact hpoint hw hv h2
        · by_cases hs : s ∈ Ioo (0 : ℝ) 1
          · exact absurd h2.symm (hoff f.1 f.2 s hs w hw)
          · rcases h3 with ⟨rfl, h3⟩ | ⟨rfl, h3⟩
            · have hs0 : s = 0 := by
                by_contra hs0
                exact hs ⟨lt_of_le_of_ne h3.1 (Ne.symm hs0), lt_of_le_of_lt h3.2 (by norm_num)⟩
              rw [hs0, h0] at h2
              exact hpoint hw hv h2
            · have hs1 : s = 1 := by
                by_contra hs1
                exact hs ⟨lt_of_lt_of_le (by norm_num) h3.1, lt_of_le_of_ne h3.2 hs1⟩
              rw [hs1, h1] at h2
              exact hpoint hw hv h2
      by_cases ht0 : t = 0
      · rw [ht0, h0] at htv
        exact Or.inl ⟨hend _ (hx e) htv, ht.1, by rw [ht0]; norm_num⟩
      · have ht1 : t = 1 := by
          by_contra ht1
          exact ht' ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
        rw [ht1, h1] at htv
        exact Or.inr ⟨hend _ (hy e) htv, by rw [ht1]; norm_num, ht.2⟩
  have hCC : ∀ v ∈ G.vertexSet, ∀ w ∈ G.vertexSet, v ≠ w → Disjoint (C v) (C w) := by
    intro v hv w hw hvw
    rw [Set.disjoint_left]
    intro z hzv hzw
    rcases memC v z hzv with rfl | ⟨e, t, rfl, ht⟩
    · rcases memC w _ hzw with h2 | ⟨f, s, h2, h3⟩
      · exact hvw (hpoint hv hw h2)
      · have hs : s ∈ Icc (0 : ℝ) 1 := by
          rcases h3 with h3 | h3
          · exact ⟨h3.2.1, h3.2.2.trans (by norm_num)⟩
          · exact ⟨le_trans (by norm_num) h3.2.1, h3.2.2⟩
        rw [h2] at hzv
        rcases key v hv f s hs hzv with h4 | h4 <;> rcases h3 with h3 | h3
        · exact hvw (h4.1.symm.trans h3.1)
        · have := h4.2.2
          have := h3.2.1
          linarith
        · have := h4.2.1
          have := h3.2.2
          linarith
        · exact hvw (h4.1.symm.trans h3.1)
    · have ht' : t ∈ Icc (0 : ℝ) 1 := by
        rcases ht with h3 | h3
        · exact ⟨h3.2.1, h3.2.2.trans (by norm_num)⟩
        · exact ⟨le_trans (by norm_num) h3.2.1, h3.2.2⟩
      rcases key w hw e t ht' hzw with h4 | h4 <;> rcases ht with h3 | h3
      · exact hvw (h3.1.symm.trans h4.1)
      · have := h4.2.2
        have := h3.2.1
        linarith
      · have := h4.2.1
        have := h3.2.2
        linarith
      · exact hvw (h3.1.symm.trans h4.1)
  have hMM : ∀ e f, e ≠ f → Disjoint (M e) (M f) := by
    intro e f hef
    rw [Set.disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ ⟨s, hs, hst⟩
    exact hef (Subtype.ext (hinj e.1 e.2 f.1 f.2 t
      ⟨lt_of_lt_of_le (by norm_num) ht.1, lt_of_le_of_lt ht.2 (by norm_num)⟩ s
      ⟨le_trans (by norm_num) hs.1, hs.2.trans (by norm_num)⟩ hst.symm).1)
  have hMC : ∀ e, ∀ v ∈ G.vertexSet, v ≠ x e → v ≠ y e → Disjoint (M e) (C v) := by
    intro e v hv hvx hvy
    rw [Set.disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ htv
    rcases key v hv e t ⟨le_trans (by norm_num) ht.1, ht.2.trans (by norm_num)⟩ htv with h2 | h2
    · exact hvx h2.1.symm
    · exact hvy h2.1.symm
  -- all sets lie in the first quadrant
  have hM0 : ∀ e, ∀ z ∈ M e, 0 ≤ z.re ∧ 0 ≤ z.im := by
    rintro e _ ⟨t, ht, rfl⟩
    exact hQE e.1 e.2 t ⟨le_trans (by norm_num) ht.1, ht.2.trans (by norm_num)⟩
  have hC0 : ∀ v ∈ G.vertexSet, ∀ z ∈ C v, 0 ≤ z.re ∧ 0 ≤ z.im := by
    intro v hv z hz
    rcases memC v z hz with rfl | ⟨e, t, rfl, h3⟩
    · exact hQV v hv
    · refine hQE e.1 e.2 t ?_
      rcases h3 with h3 | h3
      · exact ⟨h3.2.1, h3.2.2.trans (by norm_num)⟩
      · exact ⟨le_trans (by norm_num) h3.2.1, h3.2.2⟩
  -- a scale at which the grid separates the sets
  obtain ⟨r, hr0, hrC, hrM, hrMC⟩ : ∃ r : ℝ, 0 ≤ r ∧
      (∀ v ∈ G.vertexSet, ∀ w ∈ G.vertexSet, v ≠ w →
        Disjoint (gridNear r (C v)) (gridNear r (C w))) ∧
      (∀ e f, e ≠ f → Disjoint (gridNear r (M e)) (gridNear r (M f))) ∧
      ∀ e, ∀ v ∈ G.vertexSet, v ≠ x e → v ≠ y e →
        Disjoint (gridNear r (M e)) (gridNear r (C v)) := by
    have e1 : ∀ᶠ r : ℝ in atTop, ∀ v ∈ G.vertexSet, ∀ w ∈ G.vertexSet, v ≠ w →
        Disjoint (gridNear r (C v)) (gridNear r (C w)) :=
      (eventually_all_finite hV).2 fun v hv => (eventually_all_finite hV).2 fun w hw => by
        by_cases hvw : v = w
        · exact Eventually.of_forall fun _ h => absurd hvw h
        · exact (eventually_disjoint_gridNear (hCcomp v) (hCcomp w) (hCC v hv w hw hvw)).mono
            fun _ h _ => h
    have e2 : ∀ᶠ r : ℝ in atTop, ∀ e f, e ≠ f → Disjoint (gridNear r (M e)) (gridNear r (M f)) :=
      eventually_all.2 fun e => eventually_all.2 fun f => by
        by_cases hef : e = f
        · exact Eventually.of_forall fun _ h => absurd hef h
        · exact (eventually_disjoint_gridNear (hMcomp e) (hMcomp f) (hMM e f hef)).mono
            fun _ h _ => h
    have e3 : ∀ᶠ r : ℝ in atTop, ∀ e, ∀ v ∈ G.vertexSet, v ≠ x e → v ≠ y e →
        Disjoint (gridNear r (M e)) (gridNear r (C v)) :=
      eventually_all.2 fun e => (eventually_all_finite hV).2 fun v hv => by
        by_cases h2 : v = x e
        · exact Eventually.of_forall fun _ h => absurd h2 h
        · by_cases h3 : v = y e
          · exact Eventually.of_forall fun _ _ h => absurd h3 h
          · exact (eventually_disjoint_gridNear (hMcomp e) (hCcomp v) (hMC e v hv h2 h3)).mono
              fun _ h _ _ => h
    exact ((eventually_ge_atTop 0).and (e1.and (e2.and e3))).exists
  have hmid : ∀ e, ∀ t ∈ Icc (1 / 3 : ℝ) (2 / 3), ∀ v ∈ G.vertexSet, arc e.1 t ∈ C v →
      (gridNear r (M e) ∩ gridNear r (C v)).Nonempty := fun e t ht v hv htv =>
    ⟨gridFloor r (arc e.1 t), gridFloor_mem_gridNear hr0 ⟨t, ht, rfl⟩ (hC0 v hv _ htv),
      gridFloor_mem_gridNear hr0 htv (hC0 v hv _ htv)⟩
  have hw := hasPlaneWords_of_gridSets x y G.vertexSet hx hy (fun v => gridNear r (C v))
    (fun e => gridNear r (M e)) (fun v _ => finite_gridNear hr0 (hCcomp v).isBounded)
    (fun e => finite_gridNear hr0 (hMcomp e).isBounded)
    (fun v hv a ha b hb => reflTransGen_gridNear hr0 (hCconn v) (hC0 v hv) ha hb)
    (fun e a ha b hb => reflTransGen_gridNear hr0 (hMconn e) (hM0 e) ha hb) hrC hrM hrMC
    (fun e => hmid e (1 / 3) ⟨le_rfl, by norm_num⟩ _ (hx e)
      (hCx e ⟨1 / 3, ⟨by norm_num, le_rfl⟩, rfl⟩))
    (fun e => hmid e (2 / 3) ⟨by norm_num, le_rfl⟩ _ (hy e)
      (hCy e ⟨2 / 3, ⟨le_rfl, by norm_num⟩, rfl⟩))
  exact isPlanar_of_hasPlaneWords hV hE hlink hw

/-- **A multigraph drawn in the plane is planar.** The edges are drawn as continuous curves on
`[0, 1]` between the points of their ends; a point of a curve other than its ends is passed once, by
one edge alone, and is not a vertex. -/
theorem isPlanar_of_arcs (hV : G.vertexSet.Finite) (hE : G.edgeSet.Finite)
    (hpoint : InjOn point G.vertexSet)
    (harc : ∀ e ∈ G.edgeSet, ContinuousOn (arc e) (Icc 0 1))
    (hends : ∀ e ∈ G.edgeSet, ∃ x y, G.IsLink e x y ∧ arc e 0 = point x ∧ arc e 1 = point y)
    (hinj : ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      arc e s = arc f t → e = f ∧ s = t)
    (hoff : ∀ e ∈ G.edgeSet, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ x ∈ G.vertexSet, arc e s ≠ point x) :
    G.IsPlanar := by
  have hK : IsCompact (point '' G.vertexSet ∪ ⋃ e ∈ G.edgeSet, arc e '' Icc 0 1) :=
    (hV.image _).isCompact.union
      (hE.isCompact_biUnion fun e he => isCompact_Icc.image_of_continuousOn (harc e he))
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  have key : ∀ z : ℂ, ‖z‖ ≤ R → 0 ≤ (z + (R + R * Complex.I)).re ∧
      0 ≤ (z + (R + R * Complex.I)).im := by
    intro z hz
    have h1 := (Complex.abs_re_le_norm z).trans hz
    have h2 := (Complex.abs_im_le_norm z).trans hz
    rw [abs_le] at h1 h2
    constructor
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
        Complex.I_im]
      linarith
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.ofReal_re,
        Complex.I_im]
      linarith
  refine isPlanar_of_arcs_of_nonneg (point := fun x => point x + (R + R * Complex.I))
    (arc := fun e t => arc e t + (R + R * Complex.I)) hV hE
    (fun x hx y hy h => hpoint hx hy (add_right_cancel h))
    (fun e he => (harc e he).add continuousOn_const) (fun e he => ?_)
    (fun e he f hf s hs t ht h => hinj e he f hf s hs t ht (add_right_cancel h))
    (fun e he s hs x hx h => hoff e he s hs x hx (add_right_cancel h))
    (fun x hx => key _ (hR _ (Or.inl ⟨x, hx, rfl⟩)))
    (fun e he t ht => key _ (hR _ (Or.inr (mem_iUnion₂.2 ⟨e, he, t, ht, rfl⟩))))
  obtain ⟨x, y, h, h0, h1⟩ := hends e he
  exact ⟨x, y, h, by rw [h0], by rw [h1]⟩

end FurtherNotions
