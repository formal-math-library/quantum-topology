/-
The Euler characteristic of the cobordism of a flat piece.
-/
import Canon.FoamCategories.Lasagna.MovieMap
import Canon.Lemmas.FloerLinks.MovieDegree.DiagramLift
import Canon.Lemmas.FloerLinks.MovieDegree.PathWalls

/-!
# The Euler characteristic of a flat event

The cobordism of a flat event is the piece inside the cylinder over the disc and walls over the
lifted segments outside.  So its Euler characteristic is that of the piece, plus the ends of outer
segments off the disc, less the outer segments and less those that touch the disc inside.

## Main definitions

* `FoamCat.outerEdges`, `FoamCat.endKnots`, `FoamCat.touchedEdges`: the counted sets.

## Main results

* `FoamCat.lift_mem_surface`: the walls over outer segments.
* `FoamCat.hasFiniteEuler_flat_surface`: the formula.
-/

open GlFoam Knot Set Function Topology AlgebraicTopology HandleCalculus
open scoped Manifold ContDiff

noncomputable section

namespace FoamCat

open Classical in
/-- The segments that are not in the disc. -/
def outerEdges (D : DrawnDiagram) (U : Set (ℝ × ℝ)) : Finset (Fin D.numEdges) :=
  Finset.univ.filter fun e => ¬InDisc D U e

open Classical in
/-- The ends of outer segments that lie off the disc. -/
def endKnots (D : DrawnDiagram) (U : Set (ℝ × ℝ)) : Finset (ℝ × ℝ) :=
  ((outerEdges D U).image D.tail ∪ (outerEdges D U).image D.head).filter (· ∉ U)

open Classical in
/-- The outer segments that touch the disc strictly between their ends. -/
def touchedEdges (D : DrawnDiagram) (U : Set (ℝ × ℝ)) : Finset (Fin D.numEdges) :=
  (outerEdges D U).filter fun e => ∃ s ∈ Ioo (0 : ℝ) 1, segmentPoint D e s ∈ U

/-- Paths whose knots are ends, determined by the planar points under them, and marks: the knots
off a set are as many as those planar points and marks. -/
theorem card_wallKnots {Z : Type} {n : ℕ} {γ : Fin n → ℝ → Z} {p : Fin n → ℝ → ℝ × ℝ}
    {c : Fin n → ℝ} {U : Set (ℝ × ℝ)} {π : Z → ℝ × ℝ} (hc : ∀ i, c i ∈ Ioo (0 : ℝ) 1)
    (hπ : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, π (γ i s) = p i s)
    (hends : ∀ i j s s', (s = 0 ∨ s = 1) → (s' = 0 ∨ s' = 1) → p i s = p j s' → γ i s = γ j s')
    (hinj : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, γ i s = γ j s' →
      (i = j ∧ s = s') ∨ (s = 0 ∨ s = 1) ∧ (s' = 0 ∨ s' = 1)) [DecidableEq (ℝ × ℝ)]
    [DecidablePred fun q : ℝ × ℝ => q ∉ U] [DecidablePred fun i : Fin n => p i (c i) ∉ U] :
    (wallKnots γ c {z | π z ∈ U}).card =
      (((Finset.univ.image fun i => p i 0) ∪
          Finset.univ.image fun i => p i 1).filter (· ∉ U)).card +
        (Finset.univ.filter fun i => p i (c i) ∉ U).card := by
  classical
  set A : Finset Z := ((Finset.univ.image fun i => γ i 0) ∪ Finset.univ.image fun i => γ i 1).filter
    fun z => π z ∉ U with hA
  set B : Finset Z := (Finset.univ.filter fun i => p i (c i) ∉ U).image fun i => γ i (c i) with hB
  have h01 : ∀ i : Fin n, c i ∈ Icc (0 : ℝ) 1 := fun i => Ioo_subset_Icc_self (hc i)
  have hsplit : wallKnots γ c {z | π z ∈ U} = A ∪ B := by
    ext z
    simp only [wallKnots, hA, hB, Finset.mem_filter, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and, mem_ofPred_eq]
    constructor
    · rintro ⟨(h | ⟨i, rfl⟩) | h, hz⟩
      · exact Or.inl ⟨Or.inl h, hz⟩
      · exact Or.inr ⟨i, by rwa [hπ i _ (h01 i)] at hz, rfl⟩
      · exact Or.inl ⟨Or.inr h, hz⟩
    · rintro (⟨h | h, hz⟩ | ⟨i, hi, rfl⟩)
      · exact ⟨Or.inl (Or.inl h), hz⟩
      · exact ⟨Or.inr h, hz⟩
      · exact ⟨Or.inl (Or.inr ⟨i, rfl⟩), by rwa [hπ i _ (h01 i)]⟩
  have hends' : ∀ z ∈ A, ∃ i, ∃ s, (s = 0 ∨ s = 1) ∧ γ i s = z := by
    intro z hz
    simp only [hA, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and] at hz
    rcases hz.1 with ⟨i, h⟩ | ⟨i, h⟩
    exacts [⟨i, 0, Or.inl rfl, h⟩, ⟨i, 1, Or.inr rfl, h⟩]
  have hI : ∀ s : ℝ, s = 0 ∨ s = 1 → s ∈ Icc (0 : ℝ) 1 := by
    rintro s (rfl | rfl) <;> simp
  have hdisj : Disjoint A B := by
    refine Finset.disjoint_left.2 fun z hz hz' => ?_
    obtain ⟨i, s, hs, rfl⟩ := hends' z hz
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hz'
    rcases hinj j i _ (h01 j) s (hI s hs) hj with ⟨-, h⟩ | ⟨h, -⟩
    · rcases hs with rfl | rfl <;> linarith [(hc j).1, (hc j).2]
    · rcases h with h | h <;> linarith [(hc j).1, (hc j).2]
  have hBcard : B.card = (Finset.univ.filter fun i => p i (c i) ∉ U).card := by
    rw [hB, Finset.card_image_of_injective]
    intro i j h
    rcases hinj i j _ (h01 i) _ (h01 j) h with ⟨h', -⟩ | ⟨h', -⟩
    · exact h'
    · rcases h' with h' | h' <;> linarith [(hc i).1, (hc i).2]
  rw [hsplit, Finset.card_union_of_disjoint hdisj, hBcard]
  congr 1
  have himg : A.image π =
      ((Finset.univ.image fun i => p i 0) ∪ Finset.univ.image fun i => p i 1).filter (· ∉ U) := by
    ext q
    simp only [hA, Finset.mem_image, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨z, ⟨⟨i, rfl⟩ | ⟨i, rfl⟩, hz⟩, rfl⟩
      exacts [⟨Or.inl ⟨i, (hπ i 0 (hI 0 (Or.inl rfl))).symm⟩, hz⟩,
        ⟨Or.inr ⟨i, (hπ i 1 (hI 1 (Or.inr rfl))).symm⟩, hz⟩]
    · rintro ⟨⟨i, rfl⟩ | ⟨i, rfl⟩, hq⟩
      · exact ⟨γ i 0, ⟨Or.inl ⟨i, rfl⟩, by rwa [hπ i 0 (hI 0 (Or.inl rfl))]⟩,
          hπ i 0 (hI 0 (Or.inl rfl))⟩
      · exact ⟨γ i 1, ⟨Or.inr ⟨i, rfl⟩, by rwa [hπ i 1 (hI 1 (Or.inr rfl))]⟩,
          hπ i 1 (hI 1 (Or.inr rfl))⟩
  rw [← himg, Finset.card_image_of_injOn]
  intro z hz z' hz' h
  obtain ⟨i, s, hs, rfl⟩ := hends' z hz
  obtain ⟨j, s', hs', rfl⟩ := hends' z' hz'
  rw [hπ i s (hI s hs), hπ j s' (hI s' hs')] at h
  exact hends i j s s' hs hs' h

/-- The point of space at height `z₀` over a point of the plane. -/
def liftAt (z₀ : ℝ) (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[q.1, q.2, z₀]

/-- The lifted point lies over the point, at the height. -/
theorem liftAt_spec (z₀ : ℝ) (q : ℝ × ℝ) : planeProj (liftAt z₀ q) = q ∧ liftAt z₀ q 2 = z₀ := by
  simp [liftAt, planeProj]

/-- A point of space is given by its projection and its height. -/
theorem eq_liftAt (x : EuclideanSpace ℝ (Fin 3)) : x = liftAt (x 2) (planeProj x) := by
  ext i
  fin_cases i <;> simp [liftAt, planeProj]

/-- The lift of a segment outside the disc lies in the surface of a flat piece at every time. -/
theorem lift_mem_surface (X : DrawnLink) {m : ℕ}
    {L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (E : LinkCobordism X.link L') {U : Set (ℝ × ℝ)} (hU : StrictConvex ℝ U)
    (hout : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∉ X.chart '' U →
      ((x, t) ∈ E.carrier ↔ x ∈ X.link.carrier))
    {g : Fin X.diagram.numEdges}
    (hg : segment ℝ (X.diagram.tail g) (X.diagram.head g) ∩ interior U = ∅)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγc : ContinuousOn γ (Icc 0 1))
    (hγ : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ X.link.carrier ∧
      planeProj (γ s) = X.chart (segmentPoint X.diagram g s))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (γ s, t) ∈ E.surface := by
  have hout' : ∀ s' ∈ Icc (0 : ℝ) 1, segmentPoint X.diagram g s' ∉ U → (γ s', t) ∈ E.surface :=
    fun s' hs' h => ⟨(hout t ht _ (by
      rintro ⟨q, hq, hqe⟩
      rw [(hγ s' hs').2] at hqe
      exact h (X.chart.injective hqe ▸ hq))).2 (hγ s' hs').1, ht⟩
  by_cases h : segmentPoint X.diagram g s ∈ U
  swap
  · exact hout' s hs h
  have hcl : IsClosed E.surface := E.isCompact'.isClosed
  have hsub : (fun s' => (γ s', t)) '' (Icc (0 : ℝ) 1 \ {s}) ⊆ E.surface := by
    rintro _ ⟨s', hs', rfl⟩
    exact hout' s' hs'.1 fun hU' => hs'.2 (touch_unique hU hg hs'.1 hs hU' h)
  refine hcl.closure_subset_iff.2 hsub
    (ContinuousWithinAt.mem_closure_image (s := Icc (0 : ℝ) 1 \ {s}) ?_ ?_)
  · exact (hγc.prodMk continuousOn_const s hs).mono sdiff_subset
  · rw [mem_closure_iff_nhdsWithin_neBot]
    rcases hs.1.eq_or_lt with h0 | h0
    · refine (left_nhdsWithin_Ioo_neBot (a := s) (b := 1) ?_).mono (nhdsWithin_mono _ ?_)
      · exact h0.symm.trans_lt zero_lt_one
      · exact fun x hx => ⟨⟨h0.le.trans hx.1.le, hx.2.le⟩, hx.1.ne'⟩
    · refine (right_nhdsWithin_Ioo_neBot (a := 0) (b := s) h0).mono (nhdsWithin_mono _ ?_)
      exact fun x hx => ⟨⟨hx.1.le, hx.2.le.trans hs.2⟩, hx.2.ne⟩

/-- **The Euler characteristic of the cobordism of a flat piece.** -/
theorem hasFiniteEuler_flat_surface (X : DrawnLink) {m : ℕ}
    {L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (E : LinkCobordism X.link L') {U : Set (ℝ × ℝ)} {T : Set ((ℝ × ℝ) × ℝ)} {z₀ : ℝ}
    {H : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hU : StrictConvex ℝ U)
    (hfit : ∀ e, InDisc X.diagram U e ∨
      segment ℝ (X.diagram.tail e) (X.diagram.head e) ∩ interior U = ∅)
    (hT : IsCompact T) (hTU : T ⊆ U ×ˢ Icc (0 : ℝ) 1)
    (hH : Continuous fun p : ℝ × (ℝ × ℝ) => H p.1 p.2)
    (hHout : ∀ t ∈ Icc (0 : ℝ) 1, EqOn (H t) X.chart (interior U)ᶜ)
    (hout : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∉ X.chart '' U →
      ((x, t) ∈ E.carrier ↔ x ∈ X.link.carrier))
    (hin : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∈ X.chart '' U →
      ((x, t) ∈ E.carrier ↔ x 2 = z₀ ∧ ∃ q ∈ U, H t q = planeProj x ∧ (q, t) ∈ T))
    {a : ℤ} (fT : HasFiniteEuler T a) :
    HasFiniteEuler E.surface (a + (endKnots X.diagram U).card - (outerEdges X.diagram U).card -
      (touchedEdges X.diagram U).card) := by
  classical
  set D := X.diagram with hD
  obtain ⟨γ, hγc, hγ, hγcov, hγend, hγinj⟩ := exists_lift X.draws
  set O := outerEdges D U with hO
  let e : Fin O.card ≃ O := O.equivFin.symm
  -- marks
  let c : Fin O.card → ℝ := fun i =>
    if h : ∃ s ∈ Ioo (0 : ℝ) 1, segmentPoint D (e i) s ∈ U then h.choose else 1 / 2
  have hc : ∀ i, c i ∈ Ioo (0 : ℝ) 1 := fun i => by
    simp only [c]
    split_ifs with h
    · exact h.choose_spec.1
    · norm_num
  have hmark : ∀ i, (segmentPoint D (e i) (c i) ∈ U ↔ (e i : Fin D.numEdges) ∈ touchedEdges D U) :=
    fun i => by
      simp only [touchedEdges, Finset.mem_filter]
      refine ⟨fun h => ⟨(e i).2, c i, hc i, h⟩, fun ⟨_, h⟩ => ?_⟩
      simp only [c, dif_pos h]
      exact h.choose_spec.2
  have houter : ∀ i : Fin O.card, ¬InDisc D U (e i) := fun i => (Finset.mem_filter.1 (e i).2).2
  have hfit' : ∀ i : Fin O.card,
      segment ℝ (D.tail (e i : Fin D.numEdges)) (D.head (e i : Fin D.numEdges)) ∩ interior U = ∅ :=
    fun i => (hfit _).resolve_left (houter i)
  let π : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ := fun x => X.chart.symm (planeProj x)
  have hπc : Continuous π := X.chart.symm.continuous.comp (by unfold planeProj; fun_prop)
  have hπγ : ∀ g, ∀ s ∈ Icc (0 : ℝ) 1, π (γ g s) = segmentPoint D g s := fun g s hs => by
    show X.chart.symm (planeProj (γ g s)) = _
    rw [(hγ g s hs).2, Homeomorph.symm_apply_apply]
  have hmemU : ∀ x, π x ∈ U ↔ planeProj x ∈ X.chart '' U := fun x => by
    rw [X.chart.image_eq_preimage_symm]
    rfl
  -- the part over the disc
  let B : Set (EuclideanSpace ℝ (Fin 3) × ℝ) := E.surface ∩ {z | π z.1 ∈ U}
  let F : (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ := fun w => (liftAt z₀ (H w.2 w.1), w.2)
  have hFc : Continuous F := by
    refine Continuous.prodMk ?_ continuous_snd
    have : Continuous fun w : (ℝ × ℝ) × ℝ => H w.2 w.1 :=
      hH.comp (continuous_snd.prodMk continuous_fst)
    unfold liftAt
    fun_prop
  have hFin : ∀ w ∈ T, π (F w).1 ∈ U := by
    rintro ⟨q, t⟩ hw
    rw [hmemU, (liftAt_spec _ _).1]
    by_contra hn
    refine hn ⟨q, (hTU hw).1, ?_⟩
    have hq' : X.chart.symm (H t q) ∉ interior U := fun h =>
      hn ⟨_, interior_subset h, X.chart.apply_symm_apply _⟩
    have h := hHout t (hTU hw).2 hq'
    rw [Homeomorph.apply_symm_apply] at h
    have : X.chart.symm (H t q) = q := (H t).injective h
    exact (congrArg X.chart this).symm.trans (X.chart.apply_symm_apply _)
  have hBimg : B = F '' T := by
    ext ⟨x, t⟩
    constructor
    · rintro ⟨⟨hx, ht⟩, hxU⟩
      obtain ⟨hx2, q, -, hq, hqT⟩ := (hin t ht x ((hmemU x).1 hxU)).1 hx
      exact ⟨(q, t), hqT, Prod.ext (by rw [eq_liftAt x, hx2, ← hq]) rfl⟩
    · rintro ⟨⟨q, t'⟩, hw, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      have hU' := hFin _ hw
      refine ⟨⟨(hin _ (hTU hw).2 _ ((hmemU _).1 hU')).2 ⟨(liftAt_spec _ _).2, q,
          (hTU hw).1, ?_, hw⟩,
        (hTU hw).2⟩, hU'⟩
      exact ((liftAt_spec _ _).1).symm
  have hFinj : InjOn F T := by
    rintro ⟨q, t⟩ _ ⟨q', t'⟩ _ h
    obtain ⟨h1, rfl⟩ := Prod.mk.inj h
    have h2 := congrArg planeProj h1
    rw [(liftAt_spec _ _).1, (liftAt_spec _ _).1] at h2
    exact Prod.ext ((H t).injective h2) rfl
  have hBc : IsCompact B := hBimg ▸ hT.image hFc
  have fB : HasFiniteEuler B a := by
    have : CompactSpace T := isCompact_iff_compactSpace.1 hT
    let g : T → B := fun w => ⟨F w, hBimg ▸ ⟨w, w.2, rfl⟩⟩
    have hg : Bijective g := ⟨fun w w' h => Subtype.ext
      (hFinj w.2 w'.2 (congrArg Subtype.val h)), fun z => by
        obtain ⟨w, hw, he⟩ := (hBimg ▸ z.2 : (z : _ × ℝ) ∈ F '' T)
        exact ⟨⟨w, hw⟩, Subtype.ext he⟩⟩
    exact fT.of_homeomorph ((hFc.comp continuous_subtype_val).subtype_mk _
      |>.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hg)).symm
  -- walls lie in the surface
  have hwall : ∀ i : Fin O.card, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      (γ (e i) s, t) ∈ E.surface :=
    fun i s hs t ht => lift_mem_surface X E hU hout (hfit' i) (hγc _) (hγ _) hs ht
  -- the whole surface
  have hX : E.surface = B ∪ ⋃ i : Fin O.card, (γ (e i) '' Icc 0 1) ×ˢ Icc (0 : ℝ) 1 := by
    refine Subset.antisymm (fun z hz => ?_) (union_subset inter_subset_left
      (iUnion_subset fun i => ?_))
    · by_cases hzU : π z.1 ∈ U
      · exact Or.inl ⟨hz, hzU⟩
      · obtain ⟨g, s, hs, hgs⟩ := hγcov z.1
          ((hout z.2 hz.2 z.1 fun h => hzU ((hmemU _).2 h)).1 (by simpa using hz.1))
        have hg : g ∈ O := Finset.mem_filter.2 ⟨Finset.mem_univ _, fun hd => hzU (by
          rw [← hgs, hπγ g s hs]
          exact hU.convex.segment_subset hd.1 hd.2 (segmentPoint_mem D g hs))⟩
        refine Or.inr (mem_iUnion.2 ⟨e.symm ⟨g, hg⟩, ?_, hz.2⟩)
        rw [Equiv.apply_symm_apply]
        exact ⟨s, hs, hgs⟩
    · rintro ⟨x, t⟩ ⟨⟨s, hs, rfl⟩, ht⟩
      exact hwall i s hs t ht
  have key := hasFiniteEuler_of_walls (γ := fun i => γ (e i)) (c := c) (Q := {x | π x ∈ U}) hBc hc
    (fun i => hγc (e i)) (fun i s hs t ht => ⟨fun h => h.2, fun h => ⟨hwall i s hs t ht, h⟩⟩)
    (fun i s hs h => by
      replace h : π (γ (e i) s) ∈ U := h
      rw [hπγ _ s hs] at h
      rcases hs.1.eq_or_lt with h0 | h0
      · exact Or.inl h0.symm
      rcases hs.2.eq_or_lt with h1 | h1
      · exact Or.inr (Or.inr h1)
      refine Or.inr (Or.inl (touch_unique hU (hfit' i) hs (Ioo_subset_Icc_self (hc i)) h ?_))
      exact (hmark i).2 (Finset.mem_filter.2 ⟨(e i).2, s, ⟨h0, h1⟩, h⟩))
    (fun i j s hs s' hs' h => (hγinj _ _ s hs s' hs' h).imp
      (fun h' => ⟨e.injective (Subtype.ext h'.1), h'.2⟩) id)
    hX fB
  have hcard := card_wallKnots (γ := fun i => γ (e i)) (p := fun i => segmentPoint D (e i))
    (c := c) (U := U) (π := π) hc (fun i s hs => hπγ _ s hs)
    (fun i j s s' hs hs' h => hγend _ _ s s' hs hs' h)
    (fun i j s hs s' hs' h => (hγinj _ _ s hs s' hs' h).imp
      (fun h' => ⟨e.injective (Subtype.ext h'.1), h'.2⟩) id)
  have hends : (((Finset.univ.image fun i => segmentPoint D (e i) 0) ∪
      Finset.univ.image fun i => segmentPoint D (e i) 1).filter (· ∉ U)) = endKnots D U := by
    ext q
    simp only [endKnots, segmentPoint, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one,
      Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      ← hO]
    refine and_congr_left fun _ => or_congr ?_ ?_ <;>
      exact ⟨fun ⟨i, h⟩ => ⟨_, (e i).2, h⟩, fun ⟨g, hg, h⟩ =>
        ⟨e.symm ⟨g, hg⟩, by rw [Equiv.apply_symm_apply]; exact h⟩⟩
  have htouch : (Finset.univ.filter fun i => segmentPoint D (e i) (c i) ∉ U).card +
      (touchedEdges D U).card = O.card := by
    have : (Finset.univ.filter fun i => segmentPoint D (e i) (c i) ∈ U).card =
        (touchedEdges D U).card := by
      refine Finset.card_bij (fun i _ => (e i : Fin D.numEdges))
        (fun i hi => (hmark i).1 (Finset.mem_filter.1 hi).2)
        (fun i _ j _ h => e.injective (Subtype.ext h)) fun g hg => ?_
      refine ⟨e.symm ⟨g, (Finset.mem_filter.1 hg).1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
        by rw [Equiv.apply_symm_apply]⟩
      rw [hmark, Equiv.apply_symm_apply]
      exact hg
    rw [← this, add_comm, Finset.card_filter_add_card_filter_not, Finset.card_univ,
      Fintype.card_fin]
  rw [hcard, hends] at key
  convert key using 1
  push_cast
  omega

end FoamCat
