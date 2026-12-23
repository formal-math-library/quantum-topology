/-
Which ribbon graphs are graphs of squares and bands.
-/
import Canon.Lemmas.Links2.Proofs.BandGraph.SmoothSquares

/-!
# Ribbon graphs and graphs of squares and bands

A ribbon graph, `Published2.BandGraph`, is a topological notion: its discs and bands are images of
squares and rectangles under continuous maps, and any number of ends of bands can be at a disc.  A
band graph of the proofs, `Canon.Skein.BandModel.IsBandGraph`, lies in an oriented surface, its
squares and bands are smooth and preserve the orientation, and the bands leave the squares through
the middles of the four sides.  Apart from this the two notions agree:

* a ribbon graph is the one of a band graph exactly if its pieces are smooth and there is at most
  one end of a band inside every side of a square;
* squares and bands are a band graph exactly if they form ribbon graphs of smooth pieces in which
  the bands begin and end as straight strips.

The number of ends does make a difference: a star with more than four rays is a ribbon graph, but it
is not the one of a band graph.

## Main definitions and results

* `Published2.Links.BandGraph.isSmooth_iff`: the ribbon graphs of band graphs.
* `Published2.Links.BandGraph.isBandGraph_iff`: the squares and bands that are a band graph.
* `Published2.Links.BandGraph.not_isSmooth_star`: a ribbon graph that is not one of a band graph.
-/

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.BandGraph

open Canon.Skein.BandModel _root_.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : Canon.ManifoldOrientation I F} {V A : Type*} {G : BandData F}

/-- A positive patch in coordinates that are turned, stretched and moved. -/
theorem patch_comp_affine {f : Plane → F} {s t : Set Plane} (hf : IsPositivePatch o t f)
    (ht : IsOpen t) (hs : IsOpen s) (k : Fin 4) {a b : ℝ} (hab : 0 < a * b) (q : Plane)
    (hmaps : ∀ p ∈ s, quarterTurn k (scale a b p + q) ∈ t) :
    IsPositivePatch o s fun p => f (quarterTurn k (scale a b p + q)) := by
  have ha : a ≠ 0 := fun h => hab.ne' (by simp [h])
  have hb : b ≠ 0 := fun h => hab.ne' (by simp [h])
  have hd (p : Plane) : HasFDerivAt (fun p => quarterTurn k (scale a b p + q))
      ((turn k).toContinuousLinearEquiv.toContinuousLinearMap.comp (scale a b)) p :=
    (turn k).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp p
      ((scale a b).hasFDerivAt.add_const q)
  refine patch_comp hf ht hs ?_ hmaps ?_ fun p _ => ?_
  · exact ((turn k).toContinuousLinearEquiv.contDiff.comp
      ((scale a b).contDiff.add contDiff_const)).contDiffOn
  · intro p _ p' _ h
    have h' := add_right_cancel ((turn k).injective h)
    rw [scale_apply, scale_apply] at h'
    have h0 := congrArg (fun p : Plane => p 0) h'
    have h1 := congrArg (fun p : Plane => p 1) h'
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    ext i; fin_cases i
    exacts [mul_left_cancel₀ ha h0, mul_left_cancel₀ hb h1]
  · rw [(hd p).fderiv]
    have h1 : ((turn k).toContinuousLinearEquiv.toContinuousLinearMap.comp (scale a b)).det =
        LinearMap.det (turn k).toLinearMap * (scale a b).det := LinearMap.det_comp _ _
    rw [h1, det_turn, one_mul, det_eq]
    simpa [scale_apply] using hab

/-- A map that is a positive patch near every point. -/
theorem patch_of_local {f : Plane → F} {s : Set Plane} (hf : InjOn f s)
    (h : ∀ p ∈ s, ∃ t, IsOpen t ∧ p ∈ t ∧ ∃ g, IsPositivePatch o t g ∧ ∀ q ∈ t, f q = g q) :
    IsPositivePatch o s f where
  smooth p hp := by
    obtain ⟨t, ht, hpt, g, hg, hfg⟩ := h p hp
    exact ((hg.smooth.contMDiffAt (ht.mem_nhds hpt)).congr_of_eventuallyEq
      (eventually_of_mem (ht.mem_nhds hpt) hfg)).contMDiffWithinAt
  injOn := hf
  mapsTo p hp := by
    obtain ⟨t, ht, hpt, g, hg, hfg⟩ := h p hp
    rw [hfg p hpt]
    exact hg.mapsTo hpt
  positive p hp := by
    obtain ⟨t, ht, hpt, g, hg, hfg⟩ := h p hp
    exact (hg.positive p hpt).congr (eventually_of_mem (ht.mem_nhds hpt) hfg)

/-- A map in stretched coordinates is a positive patch near a set. -/
theorem isPatchNear_scale {f : Plane → F} {t : Set Plane} (hf : IsPositivePatch o t f)
    (ht : IsOpen t) {a b : ℝ} (hab : 0 < a * b) {s : Set (ℝ × ℝ)}
    (hs : ∀ p ∈ s, pt (a * p.1, b * p.2) ∈ t) :
    IsPatchNear o s fun p => f (pt (a * p.1, b * p.2)) := by
  have key (p : Plane) : quarterTurn 0 (scale a b p + 0) = pt (a * p 0, b * p 1) := by
    simp [quarterTurn, scale_apply]
  have hc : Continuous fun p : Plane => quarterTurn 0 (scale a b p + 0) := by
    simp only [key]
    fun_prop
  exact ⟨_, _, ht.preimage hc, patch_comp_affine hf ht (ht.preimage hc) 0 hab 0 fun p hp => hp,
    fun p hp => ⟨(congrArg (· ∈ t) (key (pt p))).mpr (hs p hp), congrArg f (key (pt p))⟩⟩

/-- A map that is a positive patch near a set in stretched coordinates. -/
theorem patch_of_isPatchNear {f : Plane → F} {a b : ℝ} (hab : 0 < a * b) {s : Set (ℝ × ℝ)}
    (h : IsPatchNear o s fun p => f (pt (a * p.1, b * p.2))) {t : Set Plane} (ht : IsOpen t)
    (hts : ∀ p ∈ t, ∃ q ∈ s, pt (a * q.1, b * q.2) = p) :
    ∃ g, IsPositivePatch o t g ∧ ∀ p ∈ t, f p = g p := by
  have ha : a ≠ 0 := fun h => hab.ne' (by simp [h])
  have hb : b ≠ 0 := fun h => hab.ne' (by simp [h])
  obtain ⟨U, g, hU, hg, hUg⟩ := h
  have key (q : ℝ × ℝ) : quarterTurn 0 (scale a⁻¹ b⁻¹ (pt (a * q.1, b * q.2)) + 0) = pt q := by
    simp [quarterTurn, scale_apply, ha, hb]
  refine ⟨_, patch_comp_affine hg hU ht 0 (a := a⁻¹) (b := b⁻¹) ?_ 0 fun p hp => ?_, fun p hp => ?_⟩
  · rw [← mul_inv]
    exact inv_pos.2 hab
  · obtain ⟨q, hq, rfl⟩ := hts p hp
    rw [key]
    exact (hUg q hq).1
  · obtain ⟨q, hq, rfl⟩ := hts p hp
    rw [key]
    exact (hUg q hq).2.symm

/-- **The ribbon graphs of band graphs.** A ribbon graph `B` in an oriented surface is the ribbon
graph of squares and bands in the sense of the proofs, up to the numbering of the vertices and edges
and the parametrisations of the discs, exactly if it is smooth. -/
theorem isSmooth_iff [T2Space F] {B : Published2.BandGraph V A F} : IsSmooth o B ↔
    ∃ (G : BandData F) (h : IsBandGraph o G) (c : ℝ) (hc : c ∈ Ioo (0 : ℝ) 1)
      (a : Fin G.numVertices ≃ V) (b : Fin G.numEdges ≃ A),
      (∀ v, (ofSquares h hc).disc v '' closedBall 0 1 = B.disc (a v) '' closedBall 0 1) ∧
      (∀ e, EqOn ((ofSquares h hc).band e) (B.band (b e)) (Icc 0 1 ×ˢ Icc (-1) 1)) ∧
      ∀ e i, a ((ofSquares h hc).ends e i) = B.ends (b e) i := by
  have himage (f : Plane → F) : (fun p => f (pt p)) '' closedBall 0 1 = f '' vertexSquare := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact mem_image_of_mem f (mem_vertexSquare_iff.2 hp)
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p 0, p 1), mem_closedBall_iff.2 hp, congrArg f (pt_coordinates p)⟩
  constructor
  · intro hB
    obtain ⟨G, a, b, c, h, hc, h1, h2, h3⟩ := exists_isBandGraph hB
    exact ⟨G, h, c, hc, a, b, fun v => (himage _).trans (h1 v), fun e p hp => h2 e _ hp.1 _ hp.2,
      fun e => Bool.forall_bool.2 (h3 e)⟩
  · rintro ⟨G, h, c, hc, a, b, h1, h2, h3⟩
    refine ⟨fun v => (ofSquares h hc).disc (a.symm v), fun e => endSide G (b.symm e),
      fun v => ⟨?_, ?_⟩, fun e => ?_, fun e i s hs => ?_, fun e i e' i' hv hs => ?_⟩
    · exact ⟨vertexBox, _, isOpen_vertexBox, h.disc_patch _, fun p hp => ⟨mem_vertexBox hp, rfl⟩⟩
    · rw [h1, a.apply_symm_apply]
    · have hl := h.one_le_length (b.symm e)
      obtain ⟨U, g, hU, hg, hUg⟩ := isPatchNear_scale (h.band_patch (b.symm e)) (isOpen_bandBox _)
        (mul_pos (by linarith) hc.1) fun _ => mem_bandBox hl hc
      refine ⟨U, g, hU, hg, fun p hp => ⟨(hUg p hp).1, (hUg p hp).2.trans ?_⟩⟩
      have h4 := h2 (b.symm e) hp
      rwa [b.apply_symm_apply] at h4
    · have hs' := abs_mul_lt hc hs
      refine ⟨_, abs_lt.1 (abs_width_lt h i hs'), ?_⟩
      have h4 := h2 (b.symm e) (x := (if i then 1 else 0, s)) ⟨by cases i <;> simp, hs⟩
      have h5 := h3 (b.symm e) i
      rw [b.apply_symm_apply] at h4 h5
      rw [← h4, ← h5]
      dsimp only
      rw [a.symm_apply_apply]
      refine Eq.trans ?_ (band_end h (b.symm e) i hs')
      cases i <;> simp [ofSquares]
    · have h4 := h3 (b.symm e) i
      have h5 := h3 (b.symm e') i'
      rw [b.apply_symm_apply] at h4 h5
      obtain ⟨h6, h7⟩ := endSide_injective h (a.injective (h4.trans (hv.trans h5.symm))) hs
      exact ⟨b.symm.injective h6, h7⟩

/-- Vertical strips in the plane at a distance. -/
theorem strip_injective {n : ℕ} {e e' : Fin n} {x x' : ℝ} (hx : |x| ≤ 1) (hx' : |x'| ≤ 1)
    (h : 4 * (e : ℝ) + x = 4 * e' + x') : e = e' ∧ x = x' := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  obtain ⟨h3, h4⟩ := abs_le.1 hx'
  have h5 : (e : ℝ) < e' + 1 := by linarith
  have h6 : (e' : ℝ) < e + 1 := by linarith
  norm_cast at h5 h6
  obtain rfl : e = e' := Fin.ext (by omega)
  exact ⟨rfl, add_left_cancel h⟩

/-- The star in the plane with a square in the middle and `n` bands that go from it to `n` further
squares. -/
def star (n : ℕ) : Published2.BandGraph (Option (Fin n)) (Fin n) Plane where
  finite_vertices := inferInstance
  finite_edges := inferInstance
  ends e b := if b then some e else none
  disc v p := pt (v.elim (2 * n - 1 + (2 * n + 1) * p.1, p.2 - 1) fun e => (4 * e + p.1, p.2 + 2))
  band e p := pt (4 * e + p.2, p.1)
  continuousOn_disc v := by cases v <;> exact Continuous.continuousOn (by simp; fun_prop)
  continuousOn_band e := by fun_prop
  disc_injective v v' p hp p' hp' h := by
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
      at hp hp'
    have h1 := abs_le.1 hp.2
    have h2 := abs_le.1 hp'.2
    have h3 := pt_injective h
    rcases v with _ | e <;> rcases v' with _ | e' <;>
      simp only [Option.elim_none, Option.elim_some, Prod.mk.injEq] at h3
    · have hn : (2 * n + 1 : ℝ) ≠ 0 := by positivity
      exact ⟨rfl, Prod.ext (mul_left_cancel₀ hn (add_left_cancel h3.1)) (by linarith)⟩
    · linarith
    · linarith
    · obtain ⟨rfl, h4⟩ := strip_injective hp.1 hp'.1 h3.1
      exact ⟨rfl, Prod.ext h4 (by linarith)⟩
  band_injective e e' p hp p' hp' h := by
    have h3 := pt_injective h
    simp only [Prod.mk.injEq] at h3
    obtain ⟨rfl, h4⟩ := strip_injective (abs_le.2 hp.2) (abs_le.2 hp'.2) h3.1
    exact ⟨rfl, Prod.ext h3.2 h4⟩
  band_end_mem e b s hs := by
    cases b
    · have he : (e : ℝ) + 1 ≤ n := by exact_mod_cast e.2
      have he0 : (0 : ℝ) ≤ e := by positivity
      have hn : (0 : ℝ) < 2 * n + 1 := by positivity
      refine ⟨((4 * e + s - (2 * n - 1)) / (2 * n + 1), 1), ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_div,
          abs_of_pos hn, div_le_one hn, abs_le]
        exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, by simp⟩
      · simp
        field_simp
        ring
    · refine ⟨(s, -1), ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
        exact ⟨abs_le.2 hs, by simp⟩
      · simp
        norm_num
  attach e v p hp q hq h := by
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
      at hq
    have h1 := abs_le.1 hq.2
    have h3 := pt_injective h
    rcases v with _ | e' <;> simp only [Option.elim_none, Option.elim_some, Prod.mk.injEq] at h3
    · have h4 : q.2 = 1 := by linarith [hp.1.1]
      exact ⟨.inl (by linarith [hp.1.1]), by simp [Prod.norm_def, h4, hq.1]⟩
    · have h4 : q.2 = -1 := by linarith [hp.1.2]
      exact ⟨.inr (by linarith [hp.1.2]), by simp [Prod.norm_def, h4, hq.1]⟩

/-- **A ribbon graph that is not one of a band graph.** More than four ends of bands are at the
square in the middle of the star, so that two of them would be on one side. -/
theorem not_isSmooth_star {n : ℕ} (hn : 4 < n) (o : Canon.ManifoldOrientation (𝓡 2) Plane) :
    ¬ IsSmooth o (star n) := by
  rintro ⟨-, k, -, -, -, hk⟩
  have h := Fintype.card_le_of_injective (fun e : Fin n => k e false) fun e e' h =>
    (hk e false e' false rfl h).1
  simp at h
  omega

/-- The points of a larger square. -/
theorem exists_eq_pt_square {r : ℝ} (hr : 0 < r) {p : Plane} (hp : ∀ i, |p i| ≤ r) :
    ∃ q ∈ closedBall (0 : ℝ × ℝ) 1, pt (r * q.1, r * q.2) = p := by
  refine ⟨(p 0 / r, p 1 / r), ?_, ?_⟩
  · rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_div, abs_div, abs_of_pos hr]
    exact ⟨(div_le_one hr).2 (hp 0), (div_le_one hr).2 (hp 1)⟩
  · ext i
    fin_cases i
    exacts [mul_div_cancel₀ _ hr.ne', mul_div_cancel₀ _ hr.ne']

/-- **The squares and bands that are a band graph.** Data of squares and bands are a band graph in
the sense of the proofs exactly if the squares of every half width `r < 3` are a ribbon graph
without edges, the squares of half width `1` with the bands of every half width `c < 1` are a ribbon
graph with the given ends, all pieces are positive patches, and the bands begin and end as straight
strips in the coordinates of the squares. -/
theorem isBandGraph_iff [T2Space F] : IsBandGraph o G ↔
    (0 < G.width ∧ G.width ≤ 1 / 2 ∧ ∀ e, 1 ≤ G.length e) ∧
    (∀ r ∈ Ioo (0 : ℝ) 3, ∃ B : Published2.BandGraph (Fin G.numVertices) Empty F, ∀ v,
      IsPatchNear o (closedBall 0 1) (B.disc v) ∧
        ∀ p, B.disc v p = G.disc v (pt (r * p.1, r * p.2))) ∧
    (∀ c ∈ Ioo (0 : ℝ) 1, ∃ B : Published2.BandGraph (Fin G.numVertices) (Fin G.numEdges) F,
      (∀ v p, B.disc v p = G.disc v (pt p)) ∧ ∀ e,
        IsPatchNear o (Icc 0 1 ×ˢ Icc (-1) 1) (B.band e) ∧
        (∀ p, B.band e p = G.band e (pt (G.length e * p.1, c * p.2))) ∧
        B.ends e false = G.src e ∧ B.ends e true = G.tgt e) ∧
    ∀ e, ∀ p ∈ bandBox (G.length e),
      (p 0 < 1 / 2 → G.band e p = G.disc (G.src e) (outPort (G.srcSide e) G.width p)) ∧
        (G.length e - 1 / 2 < p 0 →
          G.band e p = G.disc (G.tgt e) (inPort (G.tgtSide e) G.width (G.length e) p)) := by
  refine ⟨fun h => ⟨⟨h.width_pos, h.width_le, h.one_le_length⟩, fun r hr => ?_, fun c hc => ?_,
    fun e p hp => ⟨h.band_start e p hp, h.band_end e p hp⟩⟩, ?_⟩
  · have hbox {p : ℝ × ℝ} (hp : p ∈ closedBall (0 : ℝ × ℝ) 1) :
        pt (r * p.1, r * p.2) ∈ vertexBox := by
      rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff] at hp
      refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
      · show |r * p.1| < 3
        rw [abs_mul, abs_of_pos hr.1]
        exact (mul_le_of_le_one_right hr.1.le hp.1).trans_lt hr.2
      · show |r * p.2| < 3
        rw [abs_mul, abs_of_pos hr.1]
        exact (mul_le_of_le_one_right hr.1.le hp.2).trans_lt hr.2
    exact ⟨{
      finite_vertices := inferInstance
      finite_edges := inferInstance
      ends := Empty.elim
      disc := fun v p => G.disc v (pt (r * p.1, r * p.2))
      band := Empty.elim
      continuousOn_disc := fun v => (h.disc_patch v).smooth.continuousOn.comp (by fun_prop)
        fun _ => hbox
      continuousOn_band := fun e => e.elim
      disc_injective := fun v v' p hp p' hp' he => by
        obtain rfl : v = v' := by_contra fun hv => disjoint_left.1 (h.disc_disjoint hv)
          ⟨_, hbox hp, rfl⟩ ⟨_, hbox hp', he.symm⟩
        have h1 := pt_injective ((h.disc_patch v).injOn (hbox hp) (hbox hp') he)
        simp only [Prod.mk.injEq] at h1
        exact ⟨rfl, Prod.ext (mul_left_cancel₀ hr.1.ne' h1.1) (mul_left_cancel₀ hr.1.ne' h1.2)⟩
      band_injective := fun e => e.elim
      band_end_mem := fun e => e.elim
      attach := fun e => e.elim }, fun v => ⟨isPatchNear_scale (h.disc_patch v) isOpen_vertexBox
        (mul_pos hr.1 hr.1) fun _ => hbox, fun _ => rfl⟩⟩
  · have hl := h.one_le_length
    exact ⟨ofSquares h hc, fun _ _ => rfl, fun e => ⟨isPatchNear_scale (h.band_patch e)
      (isOpen_bandBox _) (mul_pos (by linarith [hl e]) hc.1) fun _ => mem_bandBox (hl e) hc,
      fun _ => rfl, rfl, rfl⟩⟩
  rintro ⟨⟨hw, hw', hl⟩, hr, hc, hends⟩
  -- the squares
  have hdisc {v v' : Fin G.numVertices} {p p' : Plane} (hp : p ∈ vertexBox) (hp' : p' ∈ vertexBox)
      (h : G.disc v p = G.disc v' p') : v = v' ∧ p = p' := by
    obtain ⟨r, hr0, hr1, hr2, hr3⟩ : ∃ r, 0 < r ∧ r < 3 ∧ (∀ i, |p i| ≤ r) ∧ ∀ i, |p' i| ≤ r := by
      refine ⟨max 1 (max (max |p 0| |p 1|) (max |p' 0| |p' 1|)), lt_max_of_lt_left one_pos,
        max_lt (by norm_num) (max_lt (max_lt (hp 0) (hp 1)) (max_lt (hp' 0) (hp' 1))),
        Fin.forall_fin_two.2 ?_, Fin.forall_fin_two.2 ?_⟩ <;> simp
    obtain ⟨B, hB⟩ := hr r ⟨hr0, hr1⟩
    obtain ⟨q, hq, rfl⟩ := exists_eq_pt_square hr0 hr2
    obtain ⟨q', hq', rfl⟩ := exists_eq_pt_square hr0 hr3
    obtain ⟨h3, rfl⟩ := B.disc_injective v v' q hq q' hq' (by rw [(hB v).2, (hB v').2, h])
    exact ⟨h3, rfl⟩
  have hdp (v : Fin G.numVertices) : IsPositivePatch o vertexBox (G.disc v) := by
    refine patch_of_local (fun p hp p' hp' h => (hdisc hp hp' h).2) fun p hp => ?_
    obtain ⟨r, hr0, hr1, hr2⟩ : ∃ r, 0 < r ∧ r < 3 ∧ ∀ i, |p i| < r := by
      obtain ⟨r, h1, h2⟩ := exists_between (max_lt (hp 0) (hp 1))
      exact ⟨r, (abs_nonneg _).trans_lt ((le_max_left _ _).trans_lt h1), h2, Fin.forall_fin_two.2
        ⟨(le_max_left _ _).trans_lt h1, (le_max_right _ _).trans_lt h1⟩⟩
    obtain ⟨B, hB⟩ := hr r ⟨hr0, hr1⟩
    have hB' : (B.disc v) = fun p => G.disc v (pt (r * p.1, r * p.2)) := funext (hB v).2
    have ht : IsOpen {p : Plane | ∀ i, |p i| < r} := by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
    exact ⟨_, ht, hr2, patch_of_isPatchNear (mul_pos hr0 hr0) (hB' ▸ (hB v).1) ht
      fun p hp => exists_eq_pt_square hr0 fun i => (hp i).le⟩
  -- the bands near their ends
  let P (e : Fin G.numEdges) (b : Bool) (x t : ℝ) : Plane :=
    !₂[if b then G.length e - x else x, if b then -t else t]
  have hP (e : Fin G.numEdges) (b : Bool) {x t : ℝ} (hx : |x| < 1 / 2) (ht : |t| < 1) :
      P e b x t ∈ bandBox (G.length e) ∧ G.band e (P e b x t) =
        G.disc (endVertex G e b) (quarterTurn (endSide G e b) !₂[1 + x, G.width * t]) := by
    have hl := hl e
    obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
    have hm : P e b x t ∈ bandBox (G.length e) := by
      refine ⟨?_, ?_, ?_⟩ <;> cases b <;> simp [P, ht] <;> linarith
    refine ⟨hm, ?_⟩
    cases b
    · exact ((hends e _ hm).1 (by simpa [P] using hx2)).trans
        (by simp [P, outPort, endVertex, endSide])
    · exact ((hends e _ hm).2 (by simpa [P] using hx2)).trans
        (by simp [P, inPort, endVertex, endSide])
  have hport (k : Fin 4) {x t : ℝ} (hx : |x| < 1 / 2) (ht : |t| < 1) :
      quarterTurn k !₂[1 + x, G.width * t] ∈ vertexBox := by
    refine (forall_abs_quarterTurn (P := (· < 3)) k _).2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · obtain ⟨h1, h2⟩ := abs_lt.1 hx
      exact abs_lt.2 ⟨by simp; linarith, by simp; linarith⟩
    · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, abs_mul, abs_of_pos hw]
      nlinarith [abs_nonneg t]
  -- the bands between their ends
  have hmid {e e' : Fin G.numEdges} {p p' : Plane} (hp : p 0 ∈ Icc 0 (G.length e) ∧ |p 1| < 1)
      (hp' : p' 0 ∈ Icc 0 (G.length e') ∧ |p' 1| < 1) (h : G.band e p = G.band e' p') :
      e = e' ∧ p = p' := by
    obtain ⟨c, hc', h1, h2⟩ : ∃ c ∈ Ioo (0 : ℝ) 1, |p 1| ≤ c ∧ |p' 1| ≤ c :=
      ⟨max (max |p 1| |p' 1|) (1 / 2), ⟨lt_max_of_lt_right (by norm_num),
        max_lt (max_lt hp.2 hp'.2) (by norm_num)⟩, by simp, by simp⟩
    obtain ⟨B, -, hB⟩ := hc _ hc'
    obtain ⟨q, hq, rfl⟩ := exists_eq_pt (hl e) hc' ⟨hp.1, h1⟩
    obtain ⟨q', hq', rfl⟩ := exists_eq_pt (hl e') hc' ⟨hp'.1, h2⟩
    obtain ⟨rfl, rfl⟩ := B.band_injective e e' q hq q' hq' (by rw [(hB e).2.1, (hB e').2.1, h])
    exact ⟨rfl, rfl⟩
  have hout {e : Fin G.numEdges} {p : Plane} (hp : p ∈ bandBox (G.length e))
      (h : p 0 ∉ Icc 0 (G.length e)) : ∃ b x t, x ∈ Ioo (-(1 / 2)) 0 ∧ |t| < 1 ∧ p = P e b x t := by
    obtain ⟨h1, h2, h3⟩ := hp
    rcases lt_or_ge (p 0) 0 with h0 | h0
    · exact ⟨false, p 0, p 1, ⟨h1, h0⟩, h3, (pt_coordinates p).symm⟩
    · have h4 : G.length e < p 0 := lt_of_not_ge fun h' => h ⟨h0, h'⟩
      refine ⟨true, G.length e - p 0, -p 1, ⟨by linarith, by linarith⟩, by rwa [abs_neg], ?_⟩
      ext i; fin_cases i <;> simp [P]
  have hmo {e e' : Fin G.numEdges} {p : Plane} (hp : p 0 ∈ Icc 0 (G.length e) ∧ |p 1| < 1)
      {b : Bool} {x t : ℝ} (hx : x ∈ Ioo (-(1 / 2)) 0) (ht : |t| < 1) :
      G.band e p ≠ G.band e' (P e' b x t) := by
    intro h
    have hx' : |x| < 1 / 2 := abs_lt.2 ⟨hx.1, by linarith [hx.2]⟩
    rw [(hP e' b hx' ht).2] at h
    obtain ⟨c, hc', h1⟩ : ∃ c ∈ Ioo (0 : ℝ) 1, |p 1| ≤ c :=
      ⟨max |p 1| (1 / 2), ⟨lt_max_of_lt_right (by norm_num), max_lt hp.2 (by norm_num)⟩, by simp⟩
    obtain ⟨B, hBd, hB⟩ := hc _ hc'
    obtain ⟨q, hq, rfl⟩ := exists_eq_pt (hl e) hc' ⟨hp.1, h1⟩
    set y := quarterTurn (endSide G e' b) !₂[1 + x, G.width * t] with hy
    have hy1 : ∀ i, |y i| < 1 := by
      refine (forall_abs_quarterTurn (P := (· < 1)) _ _).2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
      · exact abs_lt.2 ⟨by simp; linarith [hx.1], by simpa using hx.2⟩
      · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, abs_mul, abs_of_pos hw]
        nlinarith [abs_nonneg t]
    have h2 := (B.attach e (endVertex G e' b) q hq (y 0, y 1)
      (mem_closedBall_iff.2 fun i => (hy1 i).le) (by rw [(hB e).2.1, hBd, pt_coordinates, h])).2
    rw [Prod.norm_def] at h2
    exact (max_lt (hy1 0) (hy1 1)).ne h2
  have hband {e e' : Fin G.numEdges} {p p' : Plane} (hp : p ∈ bandBox (G.length e))
      (hp' : p' ∈ bandBox (G.length e')) (h : G.band e p = G.band e' p') : e = e' ∧ p = p' := by
    by_cases h0 : p 0 ∈ Icc 0 (G.length e) <;> by_cases h0' : p' 0 ∈ Icc 0 (G.length e')
    · exact hmid ⟨h0, hp.2.2⟩ ⟨h0', hp'.2.2⟩ h
    · obtain ⟨b, x, t, hx, ht, rfl⟩ := hout hp' h0'
      exact absurd h (hmo ⟨h0, hp.2.2⟩ hx ht)
    · obtain ⟨b, x, t, hx, ht, rfl⟩ := hout hp h0
      exact absurd h.symm (hmo ⟨h0', hp'.2.2⟩ hx ht)
    · obtain ⟨b, x, t, hx, ht, rfl⟩ := hout hp h0
      obtain ⟨b', x', t', hx', ht', rfl⟩ := hout hp' h0'
      have habs {x : ℝ} (hx : x ∈ Ioo (-(1 / 2) : ℝ) 0) : |x| < 1 / 2 :=
        abs_lt.2 ⟨hx.1, by linarith [hx.2]⟩
      have hsec {x t : ℝ} (hx : x ∈ Ioo (-(1 / 2) : ℝ) 0) (ht : |t| < 1) :
          !₂[1 + x, G.width * t] ∈ sector 0 := by
        refine ⟨?_, by simpa using hx.2⟩
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, abs_mul,
          abs_of_pos hw]
        nlinarith [abs_nonneg t, hx.1]
      rw [(hP e b (habs hx) ht).2, (hP e' b' (habs hx') ht').2] at h
      obtain ⟨hv, h⟩ := hdisc (hport _ (habs hx) ht) (hport _ (habs hx') ht') h
      have hs : endSide G e b = endSide G e' b' := by_contra fun hne =>
        disjoint_left.1 (disjoint_sector hne) (mem_image_of_mem _ (hsec hx ht))
          ⟨_, hsec hx' ht', h.symm⟩
      rw [hs] at h
      have h1 := (turn _).injective h
      have h2 := congrArg (fun p : Plane => p 0) h1
      have h3 := congrArg (fun p : Plane => p 1) h1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        add_right_inj] at h2 h3
      obtain rfl := h2
      obtain rfl := mul_left_cancel₀ hw.ne' h3
      -- the middles of the two ends
      have h0 : |(0 : ℝ)| < 1 / 2 := by simp
      have h0' : |(0 : ℝ)| < 1 := by simp
      have hm (e : Fin G.numEdges) (b : Bool) :
          P e b 0 0 0 ∈ Icc 0 (G.length e) ∧ |P e b 0 0 1| < 1 := by
        have hl := hl e
        cases b <;> simp [P] <;> linarith
      obtain ⟨rfl, h4⟩ := hmid (hm e b) (hm e' b')
        (by rw [(hP e b h0 h0').2, (hP e' b' h0 h0').2, hv, hs])
      have h5 := congrArg (fun p : Plane => p 0) h4
      have hl := hl e
      obtain rfl : b = b' := by
        cases b <;> cases b' <;> simp [P] at h5 ⊢ <;> linarith
      exact ⟨rfl, rfl⟩
  refine ⟨hw, hw', hl, hdp, fun v v' hv => disjoint_left.2 ?_, fun e => patch_of_local
    (fun p hp p' hp' h => (hband hp hp' h).2) fun p hp => ?_, fun e e' he => disjoint_left.2 ?_,
    fun e p hp => (hends e p hp).1, fun e p hp => (hends e p hp).2, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩ ⟨p', hp', h⟩
    exact hv (hdisc hp hp' h.symm).1
  · have hl := hl e
    rcases lt_or_ge (p 0) (1 / 2) with h0 | h0
    · have ht : IsOpen (bandBox (G.length e) ∩ {q | q 0 < 1 / 2}) :=
        (isOpen_bandBox _).inter (isOpen_lt (by fun_prop) continuous_const)
      have key (q : Plane) : quarterTurn (G.srcSide e) (scale 1 G.width q + e₀) =
          outPort (G.srcSide e) G.width q := by
        congr 1
        ext i; fin_cases i <;> simp [scale_apply, add_comm]
      refine ⟨_, ht, ⟨hp, h0⟩, _, patch_comp_affine (hdp (G.src e)) isOpen_vertexBox ht
        (G.srcSide e) (a := 1) (b := G.width) (by simpa) e₀ fun q hq => ?_, fun q hq => ?_⟩
      · rw [key]
        exact hport _ (abs_lt.2 ⟨hq.1.1, hq.2⟩) hq.1.2.2
      · rw [key]
        exact (hends e q hq.1).1 hq.2
    rcases lt_or_ge (G.length e - 1 / 2) (p 0) with h1 | h1
    · have ht : IsOpen (bandBox (G.length e) ∩ {q | G.length e - 1 / 2 < q 0}) :=
        (isOpen_bandBox _).inter (isOpen_lt continuous_const (by fun_prop))
      have key (q : Plane) : quarterTurn (G.tgtSide e)
          (scale (-1) (-G.width) q + (1 + G.length e) • e₀) =
          inPort (G.tgtSide e) G.width (G.length e) q := by
        rw [inPort]
        congr 1
        ext i; fin_cases i
        · simp [scale_apply]
          ring
        · simp [scale_apply]
      refine ⟨_, ht, ⟨hp, h1⟩, _, patch_comp_affine (hdp (G.tgt e)) isOpen_vertexBox ht
        (G.tgtSide e) (a := -1) (b := -G.width) (by simpa) ((1 + G.length e) • e₀)
        fun q hq => ?_, fun q hq => ?_⟩
      · rw [key, inPort, ← mul_neg]
        exact hport _ (abs_lt.2 ⟨by linarith [hq.1.2.1], by linarith [hq.2.out]⟩)
          ((abs_neg _).trans_lt hq.1.2.2)
      · rw [key]
        exact (hends e q hq.1).2 hq.2
    · obtain ⟨c, hpc, hc1⟩ := exists_between hp.2.2
      have hc0 : 0 < c := (abs_nonneg _).trans_lt hpc
      obtain ⟨B, -, hB⟩ := hc c ⟨hc0, hc1⟩
      have hB' : B.band e = fun p => G.band e (pt (G.length e * p.1, c * p.2)) := funext (hB e).2.1
      have ht : IsOpen ((fun q : Plane => q 0) ⁻¹' Ioo 0 (G.length e) ∩ {q | |q 1| < c}) :=
        (isOpen_Ioo.preimage (by fun_prop)).inter (isOpen_lt (by fun_prop) continuous_const)
      exact ⟨_, ht, ⟨⟨by linarith, by linarith⟩, hpc⟩, patch_of_isPatchNear
        (mul_pos (by linarith) hc0) (hB' ▸ (hB e).1) ht fun q hq =>
          exists_eq_pt hl ⟨hc0, hc1⟩ ⟨⟨hq.1.1.le, hq.1.2.le⟩, hq.2.le⟩⟩
  · rintro _ ⟨p, hp, rfl⟩ ⟨p', hp', h⟩
    exact he (hband hp hp' h.symm).1
  · rintro e v p hp ⟨q, hq, hqp⟩
    have hq' : q ∈ vertexBox := fun i => (hq i).trans_lt (by norm_num)
    have hl := hl e
    rcases le_or_gt (p 0) 0 with h0 | h0
    · refine .inl ⟨h0, (hdisc hq' ?_ (hqp.trans ((hends e p hp).1 (by linarith)))).1⟩
      exact hport _ (abs_lt.2 ⟨hp.1, by linarith⟩) hp.2.2
    rcases le_or_gt (G.length e) (p 0) with h1 | h1
    · refine .inr ⟨h1, (hdisc hq' ?_ (hqp.trans ((hends e p hp).2 (by linarith)))).1⟩
      rw [inPort, ← mul_neg]
      exact hport _ (abs_lt.2 ⟨by linarith [hp.2.1], by linarith⟩) ((abs_neg _).trans_lt hp.2.2)
    · obtain ⟨c, hpc, hc1⟩ := exists_between hp.2.2
      have hc0 : 0 < c := (abs_nonneg _).trans_lt hpc
      obtain ⟨B, hBd, hB⟩ := hc c ⟨hc0, hc1⟩
      obtain ⟨x, hx, rfl⟩ := exists_eq_pt hl ⟨hc0, hc1⟩ ⟨⟨h0.le, h1.le⟩, hpc.le⟩
      have h2 : B.band e x = B.disc v (q 0, q 1) := by rw [(hB e).2.1, hBd, pt_coordinates, hqp]
      simp only [Matrix.cons_val_zero] at h0 h1
      rcases (B.attach e v x hx _ (mem_closedBall_iff.2 hq) h2).1 with h | h <;> rw [h] at h0 h1 <;>
        linarith

end Published2.Links.BandGraph
