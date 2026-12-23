/-
The arcs of a diagram between its crossings.
-/
import Canon.Lemmas.FloerLinks.TraceMatching.Corners

/-!
# Free arcs of a diagram

The free points of a diagram are those where no two segments cross.  When the crossings are drawn
apart, a connected piece of free points holds the end half of at most one crossing segment, and
what is constant along runs of plain segments is constant on it.

## Main definitions

* `FloerLinks.TraceMatching.freeSupport`: the free points.

## Main results

* `FloerLinks.TraceMatching.apply_eq_of_joinedIn`: functions constant along runs.
* `FloerLinks.TraceMatching.eq_of_joinedIn_tail`: one crossing segment starts off a free arc.
-/

noncomputable section

open Set GlFoam FoamCat

namespace FloerLinks.TraceMatching

variable {D : DrawnDiagram}

/-- The points of a diagram at which no two segments cross. -/
def freeSupport (D : DrawnDiagram) : Set (ℝ × ℝ) :=
  {p | p ∈ diagramSupport D ∧ ∀ c, ¬ Placement.IsCrossPoint D c p}

/-- Two plain segments at one point are one segment or follow each other. -/
theorem eq_or_follow_of_isPlain {g h : Fin D.numEdges} (hg : D.IsPlain g) {z : ℝ × ℝ}
    (hzg : z ∈ segment ℝ (D.tail g) (D.head g)) (hzh : z ∈ segment ℝ (D.tail h) (D.head h)) :
    g = h ∨ (z = D.head g ∧ D.tail h = D.head g) ∨ (z = D.tail g ∧ D.tail g = D.head h) := by
  by_cases hgh : g = h
  · exact .inl hgh
  obtain ⟨hg', hh'⟩ := D.meet g h hgh
    (fun c => ⟨fun e => (hg c).1 e.1, fun e => (hg c).2 e.2⟩) ⟨hzg, hzh⟩
  rcases hg' with e | e <;> rcases hh' with e' | e'
  · obtain ⟨q, hq, -⟩ := D.existsUnique_prev g
    exact absurd ((D.existsUnique_next q).unique hq.symm ((e'.symm.trans e).trans hq.symm)) hgh
  · exact .inr (.inr ⟨e, e.symm.trans e'⟩)
  · exact .inr (.inl ⟨e, e'.symm.trans e⟩)
  · obtain ⟨q, hq, -⟩ := D.existsUnique_next g
    exact absurd ((D.existsUnique_prev q).unique hq.symm ((e'.symm.trans e).trans hq.symm)) hgh

/-- The parameter of the crossing point on every segment of a crossing. -/
theorem exists_crossParam (hD : CrossingsApart D) : ∃ t : Fin D.numEdges → ℝ,
    ∀ c f, (f = D.overEdge c ∨ f = D.underEdge c) → t f ∈ Ioo (0 : ℝ) 1 ∧
      Placement.IsCrossPoint D c (AffineMap.lineMap (D.tail f) (D.head f) (t f)) := by
  have key : ∀ f, ∃ t : ℝ, ∀ c, (f = D.overEdge c ∨ f = D.underEdge c) → t ∈ Ioo (0 : ℝ) 1 ∧
      Placement.IsCrossPoint D c (AffineMap.lineMap (D.tail f) (D.head f) t) := by
    intro f
    by_cases h : ∃ c, f = D.overEdge c ∨ f = D.underEdge c
    swap
    · exact ⟨0, fun c hc => (h ⟨c, hc⟩).elim⟩
    obtain ⟨c, hf⟩ := h
    obtain ⟨p, hp, h₁, h₂, h₃, h₄⟩ := Placement.exists_crossPoint c
    have hpf : p ∈ segment ℝ (D.tail f) (D.head f) ∧ p ≠ D.tail f ∧ p ≠ D.head f := by
      rcases hf with rfl | rfl
      exacts [⟨hp.1, h₁, h₂⟩, ⟨hp.2, h₃, h₄⟩]
    rw [segment_eq_image_lineMap] at hpf
    obtain ⟨⟨s, hs, rfl⟩, hne₀, hne₁⟩ := hpf
    refine ⟨s, fun c' hc' => ?_⟩
    obtain rfl := crossing_eq_of_mem hD hf hc' (left_mem_segment ℝ _ _) (left_mem_segment ℝ _ _)
    refine ⟨⟨lt_of_le_of_ne hs.1 fun e => hne₀ ?_, lt_of_le_of_ne hs.2 fun e => hne₁ ?_⟩, hp⟩
    · rw [← e, AffineMap.lineMap_apply_zero]
    · rw [e, AffineMap.lineMap_apply_one]
  exact (Classical.skolem.1 key).imp fun _ h c f => h f c

/-- A segment is plain or belongs to a crossing. -/
theorem exists_crossing_of_not_isPlain {f : Fin D.numEdges} (h : ¬ D.IsPlain f) :
    ∃ c, f = D.overEdge c ∨ f = D.underEdge c := by
  simp only [DrawnDiagram.IsPlain, not_forall, not_and_or, not_not] at h
  exact h.imp fun c hc => hc.imp Eq.symm Eq.symm

/-- **What is constant along runs of plain segments is constant on free arcs.** -/
theorem apply_eq_of_joinedIn {α : Type*} (hD : CrossingsApart D) (col : Fin D.numEdges → α)
    (hcol : ∀ e e', D.IsPlain e → D.IsPlain e' → D.tail e' = D.head e → col e = col e')
    {e e' : Fin D.numEdges} (he : D.IsPlain e) (he' : D.IsPlain e') {x y : ℝ × ℝ}
    (hx : x ∈ segment ℝ (D.tail e) (D.head e)) (hy : y ∈ segment ℝ (D.tail e') (D.head e'))
    (hxy : JoinedIn (freeSupport D) x y) : col e = col e' := by
  classical
  obtain ⟨t, ht⟩ := exists_crossParam hD
  let L : Fin D.numEdges → ℝ → ℝ × ℝ := fun f => AffineMap.lineMap (D.tail f) (D.head f)
  -- a plain segment with the halves next to it
  let K : Fin D.numEdges → Set (ℝ × ℝ) := fun g => segment ℝ (D.tail g) (D.head g) ∪
    ((⋃ f ∈ {f | ¬ D.IsPlain f ∧ D.tail f = D.head g}, L f '' Icc 0 (t f)) ∪
      ⋃ f ∈ {f | ¬ D.IsPlain f ∧ D.head f = D.tail g}, L f '' Icc (t f) 1)
  have hclosed : ∀ g, IsClosed (K g) := fun g => by
    have hL : ∀ f a b, IsClosed (L f '' Icc a b) := fun f a b =>
      (isCompact_Icc.image AffineMap.lineMap_continuous).isClosed
    refine IsClosed.union ?_ (((toFinite _).isClosed_biUnion fun f _ => hL f _ _).union
      ((toFinite _).isClosed_biUnion fun f _ => hL f _ _))
    rw [segment_eq_image_lineMap]
    exact hL g 0 1
  have hcover : ∀ z ∈ freeSupport D, ∃ g, D.IsPlain g ∧ z ∈ K g := by
    rintro z ⟨hz, -⟩
    obtain ⟨f, hf⟩ := mem_iUnion.1 hz
    by_cases hp : D.IsPlain f
    · exact ⟨f, hp, .inl hf⟩
    rw [segment_eq_image_lineMap] at hf
    obtain ⟨s, hs, rfl⟩ := hf
    rcases le_total s (t f) with h | h
    · obtain ⟨g, hg, -⟩ := D.existsUnique_prev f
      exact ⟨g, (hD g f hg.symm).resolve_right hp,
        .inr (.inl (mem_biUnion (show f ∈ {f | _} from ⟨hp, hg.symm⟩) ⟨s, ⟨hs.1, h⟩, rfl⟩))⟩
    · obtain ⟨g, hg, -⟩ := D.existsUnique_next f
      exact ⟨g, (hD f g hg).resolve_left hp,
        .inr (.inr (mem_biUnion (show f ∈ {f | _} from ⟨hp, hg.symm⟩) ⟨s, ⟨h, hs.2⟩, rfl⟩))⟩
  -- a free point off the plain segments lies inside one half of one crossing segment
  have hpart : ∀ g z, D.IsPlain g → z ∈ freeSupport D → z ∈ K g →
      z ∈ segment ℝ (D.tail g) (D.head g) ∨ ∃ f s, ¬ D.IsPlain f ∧ L f s = z ∧ s ∈ Ioo (0 : ℝ) 1 ∧
        (s < t f ∧ D.tail f = D.head g ∨ t f < s ∧ D.head f = D.tail g) := by
    intro g z hg hz hzK
    rcases hzK with h | h | h
    · exact .inl h
    all_goals
      obtain ⟨f, ⟨hf, hfg⟩, s, hs, rfl⟩ := mem_iUnion₂.1 h
      obtain ⟨c, hc⟩ := exists_crossing_of_not_isPlain hf
      have hst : s ≠ t f := fun e => hz.2 c (by
        show Placement.IsCrossPoint D c (L f s)
        rw [e]
        exact (ht c f hc).2)
      have htI := (ht c f hc).1
    · rcases hs.1.lt_or_eq with hs₀ | rfl
      · exact .inr ⟨f, s, hf, rfl, ⟨hs₀, hs.2.trans_lt htI.2⟩,
          .inl ⟨lt_of_le_of_ne hs.2 hst, hfg⟩⟩
      · exact .inl (by simp [L, hfg, right_mem_segment])
    · rcases hs.2.lt_or_eq with hs₁ | rfl
      · exact .inr ⟨f, s, hf, rfl, ⟨htI.1.trans_le hs.1, hs₁⟩,
          .inr ⟨lt_of_le_of_ne hs.1 (Ne.symm hst), hfg⟩⟩
      · exact .inl (by simp [L, hfg, left_mem_segment])
  have hLmem : ∀ f s, s ∈ Ioo (0 : ℝ) 1 → L f s ∈ segment ℝ (D.tail f) (D.head f) ∧
      L f s ≠ D.tail f ∧ L f s ≠ D.head f := fun f s hs => by
    refine ⟨?_, fun h => hs.1.ne' ?_, fun h => hs.2.ne ?_⟩
    · rw [segment_eq_image_lineMap]
      exact ⟨s, Ioo_subset_Icc_self hs, rfl⟩
    · exact AffineMap.lineMap_injective ℝ (D.tail_ne_head f)
        (h.trans (AffineMap.lineMap_apply_zero _ _).symm)
    · exact AffineMap.lineMap_injective ℝ (D.tail_ne_head f)
        (h.trans (AffineMap.lineMap_apply_one _ _).symm)
  have hmeet : ∀ g h z, D.IsPlain g → D.IsPlain h → z ∈ freeSupport D → z ∈ K g → z ∈ K h →
      col g = col h := by
    intro g h z hg hh hz hzg hzh
    rcases hpart g z hg hz hzg with zg | ⟨f, s, hf, hfz, hs, hside⟩ <;>
      rcases hpart h z hh hz hzh with zh | ⟨f', s', hf', hfz', hs', hside'⟩
    · rcases eq_or_follow_of_isPlain hg zg zh with rfl | ⟨-, e⟩ | ⟨-, e⟩
      exacts [rfl, hcol g h hg hh e, (hcol h g hh hg e).symm]
    · obtain ⟨m, n₀, n₁⟩ := hLmem f' s' hs'
      rcases mem_ends_of_isPlain hg hf' zg (hfz' ▸ m) with e | e
      exacts [(n₀ (hfz'.trans e)).elim, (n₁ (hfz'.trans e)).elim]
    · obtain ⟨m, n₀, n₁⟩ := hLmem f s hs
      rcases mem_ends_of_isPlain hh hf zh (hfz ▸ m) with e | e
      exacts [(n₀ (hfz.trans e)).elim, (n₁ (hfz.trans e)).elim]
    obtain ⟨c, hc⟩ := exists_crossing_of_not_isPlain hf
    obtain ⟨c', hc'⟩ := exists_crossing_of_not_isPlain hf'
    obtain rfl := crossing_eq_of_mem hD hc hc' (hfz ▸ (hLmem f s hs).1) (hfz' ▸ (hLmem f' s' hs').1)
    have hff : f = f' := by
      have m := hfz ▸ (hLmem f s hs).1
      have m' := hfz' ▸ (hLmem f' s' hs').1
      rcases hc with rfl | rfl <;> rcases hc' with rfl | rfl
      exacts [rfl, (hz.2 c ⟨m, m'⟩).elim, (hz.2 c ⟨m', m⟩).elim, rfl]
    subst hff
    obtain rfl : s = s' :=
      AffineMap.lineMap_injective ℝ (D.tail_ne_head f) (hfz.trans hfz'.symm)
    rcases hside with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases hside' with ⟨h₁', h₂'⟩ | ⟨h₁', h₂'⟩
    · rw [(D.existsUnique_prev f).unique h₂.symm h₂'.symm]
    · exact absurd h₁ h₁'.not_gt
    · exact absurd h₁' h₁.not_gt
    · rw [(D.existsUnique_next f).unique h₂.symm h₂'.symm]
  set A : Set (ℝ × ℝ) := ⋃ g ∈ {g | D.IsPlain g ∧ col g = col e}, K g
  set B : Set (ℝ × ℝ) := ⋃ g ∈ {g | D.IsPlain g ∧ col g ≠ col e}, K g
  obtain ⟨γ, hγ⟩ := hxy
  by_contra hne
  have hsub : range γ ⊆ A ∪ B := by
    rintro _ ⟨s, rfl⟩
    obtain ⟨g, hg, hzg⟩ := hcover _ (hγ s)
    by_cases hc : col g = col e
    exacts [.inl (mem_biUnion (show g ∈ {g | _} from ⟨hg, hc⟩) hzg),
      .inr (mem_biUnion (show g ∈ {g | _} from ⟨hg, hc⟩) hzg)]
  obtain ⟨z, ⟨s, rfl⟩, hzA, hzB⟩ := isPreconnected_closed_iff.1
    (isPreconnected_range γ.continuous) A B
    ((toFinite _).isClosed_biUnion fun g _ => hclosed g)
    ((toFinite _).isClosed_biUnion fun g _ => hclosed g) hsub
    ⟨x, ⟨0, γ.source⟩, mem_biUnion (show e ∈ {g | _} from ⟨he, rfl⟩) (.inl hx)⟩
    ⟨y, ⟨1, γ.target⟩, mem_biUnion (show e' ∈ {g | _} from ⟨he', Ne.symm hne⟩) (.inl hy)⟩
  obtain ⟨g, ⟨hg, hga⟩, hzg⟩ := mem_iUnion₂.1 hzA
  obtain ⟨g', ⟨hg', hga'⟩, hzg'⟩ := mem_iUnion₂.1 hzB
  exact hga' ((hmeet g g' _ hg hg' (hγ s) hzg hzg').symm.trans hga)

/-- **One crossing segment starts off a free arc.** -/
theorem eq_of_joinedIn_tail (hD : CrossingsApart D) {f f' : Fin D.numEdges}
    (hf : ¬ D.IsPlain f) (hf' : ¬ D.IsPlain f')
    (h : JoinedIn (freeSupport D) (D.tail f) (D.tail f')) : f = f' := by
  obtain ⟨g, hg, -⟩ := D.existsUnique_prev f
  obtain ⟨g', hg', -⟩ := D.existsUnique_prev f'
  have hgp := (hD g f hg.symm).resolve_right hf
  have hgp' := (hD g' f' hg'.symm).resolve_right hf'
  -- the plain segments from which `f` is the next crossing segment
  let reach : Fin D.numEdges → Prop := fun a =>
    Relation.ReflTransGen (fun a b => D.IsPlain a ∧ D.tail b = D.head a) a f
  have hkey := apply_eq_of_joinedIn hD reach (fun a b ha _ hab => propext
      ⟨fun hr => by
        rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨c, ⟨-, hc⟩, hc'⟩
        · exact (hf ha).elim
        · rwa [(D.existsUnique_next a).unique hab hc],
      fun hr => hr.head ⟨ha, hab⟩⟩) hgp hgp'
    (hg ▸ right_mem_segment ℝ _ _) (hg' ▸ right_mem_segment ℝ _ _) h
  have hr : reach g' := hkey ▸ Relation.ReflTransGen.single ⟨hgp, hg.symm⟩
  rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨c, ⟨-, hc⟩, hc'⟩
  · exact (hf hgp').elim
  obtain rfl := (D.existsUnique_next g').unique hc hg'.symm
  rcases Relation.ReflTransGen.cases_head hc' with rfl | ⟨d, ⟨hd, -⟩, -⟩
  exacts [rfl, (hf' hd).elim]

end FloerLinks.TraceMatching
