/-
Flat bands over the states of a coloured graph, with given collars at its coloured points.
-/
import Canon.Lemmas.FurtherTheory.ColouredRelExists.CellCurves
import Canon.Lemmas.FurtherTheory.ColouredRelExists.CollaredBands
import Canon.Lemmas.FurtherTheory.ColouredRelExists.RectChart
import Canon.Lemmas.FurtherTheory.ColouredRelExists.Tips
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.SideOfLine

/-!
# Flat bands over the states of a coloured graph

A banded graph lies in the region `ρ ≥ 0` of a surface and meets its boundary in its univalent ends.
Every choice of diagrams on its edges has a state which near those ends runs along given collars of
the boundary, and this state is the set of the middle lines of bands in the region.

## Main definitions and results

* `FurtherTheorems.GraphLikeBasis.IsGraphRegion`: the region of a graph.
* `FurtherTheorems.GraphLikeBasis.IsGraphRegion.exists_isTangleState`: the state with its bands.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter Skein FurtherTheory.ColouredRelExists

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {nV nE : ℕ}

/-- The graph `G` lies in the **region** `ρ ≥ 0`, which has smooth boundary, and meets the boundary
exactly in its univalent ends. -/
structure IsGraphRegion (G : StripGraph F nV nE) (ρ : F → ℝ) : Prop where
  /-- The function is smooth. -/
  contMDiff : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ
  /-- Its zeros are regular. -/
  regular : ∀ x, ρ x = 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x ≠ 0
  /-- The graph is inside away from the univalent ends. -/
  pos_or : ∀ x ∈ G.pointSurface, 0 < ρ x ∨ ∃ h ∈ G.pointEnds, ∃ t ∈ Icc (-1 : ℝ) 1,
    G.strip h.1 (if h.2 then 1 else 0, t) = x
  /-- The univalent ends are on the boundary. -/
  eq_zero : ∀ h ∈ G.pointEnds, ∀ t ∈ Icc (-1 : ℝ) 1, ρ (G.strip h.1 (if h.2 then 1 else 0, t)) = 0

/-- The rectangle `S` **runs into the region** `ρ ≥ 0`: it is embedded, and it starts on the
frontier and goes on inside. -/
structure RunsInto (ρ : F → ℝ) (S : ℝ × ℝ → F) : Prop where
  /-- The rectangle is smooth. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ S bandRect
  /-- The rectangle is immersed. -/
  immersed : ∀ q ∈ bandRect,
    Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) S bandRect q)
  /-- The rectangle is embedded. -/
  injOn : InjOn S bandRect
  /-- The rectangle starts on the frontier. -/
  eq_zero : ∀ t ∈ Icc (-1 : ℝ) 1, ρ (S (0, t)) = 0
  /-- The rectangle goes on inside. -/
  pos : ∀ q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, 0 < ρ (S q)

variable [T2Space F]

/-- **Coordinates at an end of a rectangle which runs into a region.**  The left half plane is both
the rectangle and the inside of the region. -/
theorem RunsInto.exists_sideChart {ρ : F → ℝ} {S : ℝ × ℝ → F} (hS : RunsInto ρ S)
    (hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ) (hd : ∀ x, ρ x = 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x ≠ 0)
    {y₀ : ℝ} (hy : y₀ ∈ Ioo (-1 : ℝ) 1) {P : F → Prop} (hP : ∀ᶠ x in 𝓝 (S (0, y₀)), P x) :
    ∃ E : OpenPartialHomeomorph F ℂ, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ E E.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ E.symm E.target ∧ (0 : ℂ) ∈ E.target ∧ E.symm 0 = S (0, y₀) ∧
      ∀ z ∈ E.target, (E.symm z ∈ S '' (Ioo 0 1 ×ˢ Ioo (-1) 1) ↔ z.re < 0) ∧
        (0 < ρ (E.symm z) ↔ z.re < 0) ∧ P (E.symm z) ∧
        (z.re ≤ 0 → (-z.re, y₀ + z.im) ∈ bandRect ∧ E.symm z = S (-z.re, y₀ + z.im)) := by
  obtain ⟨E, hE, hE', hE0, hEp, hEs⟩ := exists_rectChart hS.contMDiffOn hS.injOn hy
    (hS.immersed _ ⟨left_mem_Icc.2 zero_le_one, Ioo_subset_Icc_self hy⟩)
  have h1 := eventually_pos_symm_iff hρ hE hE' hE0
    (hd _ (by rw [hEp]; exact hS.eq_zero _ (Ioo_subset_Icc_self hy))) (fun z hz hre => by
      obtain ⟨h2, h3⟩ := (hEs z hz).2.2 hre.le
      rw [h3, hre, neg_zero]
      exact hS.eq_zero _ h2.2) (fun z hz hre => by
      obtain ⟨q, hq, he⟩ := (hEs z hz).1.2 hre
      rw [← he]
      exact hS.pos q hq)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1
    (h1.and ((E.continuousAt_symm hE0).eventually (hEp.symm ▸ hP)))
  refine ⟨(E.symm.restrOpen (ball (0 : ℂ) r) isOpen_ball).symm, hE.mono fun x hx => hx.1,
    hE'.mono fun z hz => hz.1, ⟨hE0, mem_ball_self hr⟩, hEp, fun z hz => ?_⟩
  exact ⟨(hEs z hz.1).1, (hsub hz.2).1, (hsub hz.2).2, (hEs z hz.1).2.2⟩

variable {G : StripGraph F nV nE} {ρ : F → ℝ}

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- The open strips are inside the region. -/
theorem IsGraphRegion.pos_of_mem (hρ : IsGraphRegion G ρ) {e : Fin nE} {q : ℝ × ℝ}
    (hq : q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) : 0 < ρ (G.strip e q) := by
  have hq' : q ∈ bandRect := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hq
  refine (hρ.pos_or _ (Or.inr (mem_iUnion.2 ⟨e, mem_image_of_mem _ hq'⟩))).resolve_right ?_
  rintro ⟨⟨e', b⟩, -, t, ht, he⟩
  have h1 := (G.strip_injective _ _ _ ⟨by cases b <;> simp, ht⟩ _ hq' he).2
  have h2 := hq.1
  rw [← h1] at h2
  cases b <;> simp at h2

/-- Near an inner point of a univalent end the strip is the inside of the region. -/
theorem IsGraphRegion.eventually_mem_strip_iff (hρ : IsGraphRegion G ρ) {h : Fin nE × Bool}
    (hh : h ∈ G.pointEnds) {y₀ : ℝ} (hy : y₀ ∈ Ioo (-1 : ℝ) 1) :
    ∀ᶠ x in 𝓝 (G.strip h.1 (if h.2 then 1 else 0, y₀)),
      x ∈ G.strip h.1 '' (Ioo 0 1 ×ˢ Ioo (-1) 1) ↔ 0 < ρ x := by
  have h0 : ∀ t, endStrip G h.1 h.2 (0, t) = G.strip h.1 (if h.2 then 1 else 0, t) := fun t => by
    rw [endStrip, endCoord_zero]
  obtain ⟨E, -, -, hE0, hEp, hEs⟩ := RunsInto.exists_sideChart (ρ := ρ) (S := endStrip G h.1 h.2)
    ⟨contMDiffOn_endStrip G h.1 h.2, fun q hq => injective_mfderivWithin_endStrip G h.1 h.2 hq,
      fun q hq q' hq' he => by
        rw [← endCoord_endCoord h.2 q, (endStrip_injective G hq hq' he).2, endCoord_endCoord],
      fun t ht => by rw [h0]; exact hρ.eq_zero h hh t ht,
      fun q hq => hρ.pos_of_mem (endCoord_mem_open h.2 hq)⟩
    hρ.contMDiff hρ.regular hy (P := fun _ => True) (Eventually.of_forall fun _ => trivial)
  have himg : endStrip G h.1 h.2 '' (Ioo 0 1 ×ˢ Ioo (-1) 1) =
      G.strip h.1 '' (Ioo 0 1 ×ˢ Ioo (-1) 1) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨q, hq, rfl⟩
      exact mem_image_of_mem _ (endCoord_mem_open h.2 hq)
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨endCoord h.2 q, endCoord_mem_open h.2 hq, by rw [endStrip, endCoord_endCoord]⟩
  rw [← h0, ← hEp]
  filter_upwards [E.open_source.mem_nhds (E.map_target hE0)] with x hx
  have h1 := hEs (E x) (E.map_source hx)
  rw [E.left_inv hx, himg] at h1
  exact h1.1.trans h1.2.1.symm

variable {colour : Fin nE → ℕ}

/-- **The states of a graph in a region have flat bands.** -/
theorem IsGraphRegion.exists_isTangleState (hρ : IsGraphRegion G ρ)
    (o : Manifold.Orientation (𝓡 2) F)
    (heven : ∀ v, (G.halfEdges v).card ≠ 1 → Even (∑ h ∈ G.halfEdges v, colour h.1))
    (hadm : ∀ v, (G.halfEdges v).card ≠ 1 → ∀ h ∈ G.halfEdges v,
      2 * colour h.1 ≤ ∑ h' ∈ G.halfEdges v, colour h'.1)
    (D : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e)) {k : ℕ} {K : Fin k → ℝ × ℝ → F}
    (hKs : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (K i) bandRect)
    (hKd : ∀ i, ∀ q ∈ bandRect,
      Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (K i) bandRect q))
    (hKi : ∀ i j, ∀ q ∈ bandRect, ∀ q' ∈ bandRect, K i q = K j q' → i = j ∧ q = q')
    (hKo : ∀ i, ∀ q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1,
      stdPlane.PreservesAt o (fun p => K i (p.1, -p.2)) q)
    (hKρ : ∀ i, ∀ q ∈ bandRect, 0 < q.1 → 0 < ρ (K i q))
    (hKend : ∀ i, ∃ h ∈ G.pointEnds, ∃ (l : Fin (colour h.1)) (σ : ℝ), |σ| = 1 / (2 * colour h.1) ∧
      ∀ t ∈ Icc (-1 : ℝ) 1,
        K i (0, t) = G.strip h.1 (if h.2 then 1 else 0, cableCentre _ l + σ * t))
    (hend : ∀ h ∈ G.pointEnds, ∀ l, ∃ i, K i (0, 0) = G.endPoint colour h.1 h.2 l) :
    ∃ C, G.IsTangleState colour D C ∧ HasCollaredBands {x | 0 ≤ ρ x} C K := by
  classical
  choose h hh l σ hσ hK0 using hKend
  have hσI : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, |σ i * t| ≤ 1 / (2 * colour (h i).1) := fun i t ht => by
    rw [← hσ i, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ht)
  have h00 : ∀ i, K i (0, 0) = G.endPoint colour (h i).1 (h i).2 (l i) := fun i => by
    rw [hK0 i 0 (by norm_num), mul_zero, add_zero]
    rfl
  have hρ0 : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ρ (K i (0, t)) = 0 := fun i t ht => by
    rw [hK0 i t ht]
    exact hρ.eq_zero _ (hh i) _ (Ioo_subset_Icc_self (centre_add_mem _ (hσI i t ht)))
  have hsub : Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ⊆ bandRect :=
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  -- coordinates at the ends
  choose E hEs hEs' hE0 hEp hEz using fun i => RunsInto.exists_sideChart (ρ := ρ) (S := K i)
    ⟨hKs i, hKd i, fun q hq q' hq' he => (hKi i i q hq q' hq' he).2, hρ0 i,
      fun q hq => hKρ i q (hsub hq) hq.1.1⟩ hρ.contMDiff hρ.regular (y₀ := 0) (by norm_num)
    (P := fun x => x ∈ G.strip (h i).1 '' (Ioo 0 1 ×ˢ Ioo (-1) 1) ↔ 0 < ρ x)
    (by rw [h00]; exact hρ.eventually_mem_strip_iff (hh i) (cableCentre_mem_Ioo _))
  choose j hj using hend
  let E₀ : (Σ h : Fin nE × Bool, Fin (colour h.1)) → OpenPartialHomeomorph F ℂ := fun x =>
    if hx : x.1 ∈ G.pointEnds then E (j x.1 hx x.2) else
      (exists_tipChart G x.1.1 x.1.2 (cableCentre_mem_Ioo x.2)).choose
  have hE₀ : ∀ x (hx : x.1 ∈ G.pointEnds), E₀ x = E (j x.1 hx x.2) := fun x hx => dif_pos hx
  have hS : ∀ x : Σ h : Fin nE × Bool, Fin (colour h.1),
      G.ends x.1.1 x.1.2 ∉ {v | (G.halfEdges v).card ≠ 1} → x.1 ∈ G.pointEnds := fun x hx =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, not_not.1 hx⟩
  have hS' : ∀ x ∈ G.pointEnds, G.ends x.1 x.2 ∉ {v | (G.halfEdges v).card ≠ 1} := fun x hx hv =>
    hv (Finset.mem_filter.1 hx).2
  obtain ⟨C, hCc, hCsub, hCend, hCstrip, hCdisc, hCarc, hCaxis⟩ :=
    exists_cellCurves G {v | (G.halfEdges v).card ≠ 1} hadm heven D (E₀ := E₀) fun x hx => by
      have hx' := hS x hx
      rw [hE₀ x hx']
      refine ⟨hEs _, hEs' _, hE0 _, (hEp _).trans (hj x.1 hx' x.2), fun z hz => ?_⟩
      have h1 := congrArg Prod.fst
        ((G.endPoint_eq_iff colour).1 ((h00 _).symm.trans (hj x.1 hx' x.2))).1
      have h2 := hEz _ z hz
      rw [show (h (j x.1 hx' x.2)).1 = x.1.1 from h1] at h2
      exact h2.2.2.1.trans h2.2.1
  refine ⟨C, ⟨hCsub, hCend, hCstrip, hCdisc⟩, ?_⟩
  have hbd : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, K i (0, t) ∈ C → t = 0 := fun i t ht hC => by
    rw [hK0 i t ht] at hC
    obtain ⟨l', hl'⟩ := (hCend (h i).1 (h i).2).subset
      ⟨hC, _, Ioo_subset_Icc_self (centre_add_mem _ (hσI i t ht)), rfl⟩
    have h1 := congrArg Prod.snd (G.strip_injective _ _ _
      ⟨by cases (h i).2 <;> simp, Ioo_subset_Icc_self (cableCentre_mem_Ioo l')⟩ _
      ⟨by cases (h i).2 <;> simp, Ioo_subset_Icc_self (centre_add_mem _ (hσI i t ht))⟩ hl').2
    have h2 := (centre_add_inj (x := σ i * t) (x' := 0) (hσI i t ht) (by simp) (k := l i) (k' := l')
      (by rw [add_zero]; exact h1.symm)).2
    refine (mul_eq_zero.1 h2).resolve_left fun h0 => ?_
    have h3 := hσ i
    rw [h0, abs_zero] at h3
    have h4 : (0 : ℝ) < colour (h i).1 := by exact_mod_cast (l i).pos
    exact (one_div_pos.2 (mul_pos two_pos h4)).ne h3
  -- the points of the curves which are no ends are inside
  have hin : ∀ y ∈ C, (∀ i, y ≠ K i (0, 0)) → 0 < ρ y := fun y hy hne => by
    refine (hρ.pos_or y (hCsub hy)).resolve_right ?_
    rintro ⟨h', hh', t, ht, rfl⟩
    obtain ⟨l', hl'⟩ := (hCend h'.1 h'.2).subset ⟨hy, t, ht, rfl⟩
    exact hne (j h' hh' l') (hl'.symm.trans (hj h' hh' l').symm)
  have hEK : ∀ i (hx : h i ∈ G.pointEnds), j (h i) hx (l i) = i := fun i hx =>
    (hKi _ _ (0, 0) (by simp [bandRect]) (0, 0) (by simp [bandRect])
      ((hj _ hx _).trans (h00 i).symm)).1
  have hsys : IsArcSystem C E :=
    { isCompact := hCc
      contMDiffOn := hEs
      contMDiffOn_symm := hEs'
      zero_mem := hE0
      injective := fun i i' he => (hKi _ _ (0, 0) (by simp [bandRect]) (0, 0) (by simp [bandRect])
        ((hEp i).symm.trans (he.trans (hEp i')))).1
      axis := fun i => by
        have h1 := hCaxis ⟨h i, l i⟩ (hS' _ (hh i))
        rwa [hE₀ ⟨h i, l i⟩ (hh i), hEK i (hh i)] at h1
      arc := fun y hy hne => (hCarc y hy fun x hx he => hne (j x.1 (hS x hx) x.2)
        (he.trans ((hj _ _ _).symm.trans (hEp _).symm))).1 }
  have hint : ∀ x, x ∈ interior {x | 0 ≤ ρ x} ↔ 0 < ρ x := fun x =>
    mem_interior_iff_pos hρ.contMDiff hρ.regular
  refine IsEndCollars.exists_bands (o := o) (E := E) ⟨hKs, hKd, hKi, hKo, fun i s hs hst => ?_, hbd,
    fun i q hq => ?_⟩ hsys fun y hy hne => (hint y).2 (hin y hy hne)
  · have h1 := (hEz i _ hst).2.2.2 (by simpa using hs)
    simp only [Complex.ofReal_re, neg_neg, Complex.ofReal_im, add_zero] at h1
    exact ⟨h1.1.1.2, h1.2⟩
  · rw [hint]
    rcases hq.1.1.eq_or_lt with h1 | h1
    · have h2 : ρ (K i q) = 0 := by
        rw [show q = (0, q.2) from Prod.ext h1.symm rfl]
        exact hρ0 i _ hq.2
      exact ⟨h2.ge, by rw [h2, ← h1]⟩
    · have h2 := hKρ i q hq h1
      exact ⟨h2.le, iff_of_true h2 h1⟩

end FurtherTheorems.GraphLikeBasis
