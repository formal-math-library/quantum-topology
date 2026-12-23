/-
The degree of a foam that is trivial outside a disc.
-/
import Canon.Lemmas.FloerLinks.MovieDegree.FlatEuler
import Canon.Lemmas.FloerLinks.MovieDegree.WallThickness

/-!
# The degree of a foam that is trivial outside a disc

Such a foam between webs with thick segments that are off the disc and apart from one another has
as degree `1 - N` times the Euler characteristic of its thin part: the thick walls and the upright
bindings at their ends cancel.

## Main results

* `FoamCat.hasFiniteEuler_segmentWalls`: walls over segments attached to a compact set.
* `FoamCat.WallsOutside.degree_eq`: the degree.
-/

open GlFoam hiding Space
open GlFoam.Triangulation Set AlgebraicTopology HandleCalculus FloerLinks.Trace

noncomputable section

namespace FoamCat

open Classical in
/-- The ends off the disc of some segments of a web. -/
def segmentEnds (Γ : PlaneWeb) (A : Finset (Fin Γ.numEdges)) (U : Set (ℝ × ℝ)) :
    Finset (ℝ × ℝ) :=
  (A.image Γ.tail ∪ A.image Γ.head).filter (· ∉ U)

open Classical in
/-- The segments among some that meet the disc between their ends. -/
def segmentTouches (Γ : PlaneWeb) (A : Finset (Fin Γ.numEdges)) (U : Set (ℝ × ℝ)) :
    Finset (Fin Γ.numEdges) :=
  A.filter fun e => ∃ s ∈ Ioo (0 : ℝ) 1, AffineMap.lineMap (Γ.tail e) (Γ.head e) s ∈ U

/-- **Walls over segments of a web** attached to a compact set over the disc: the Euler
characteristic grows by the ends off the disc and falls by one for each segment and each
contact. -/
theorem hasFiniteEuler_segmentWalls (Γ : PlaneWeb) (A : Finset (Fin Γ.numEdges))
    {U : Set (ℝ × ℝ)} (hU : StrictConvex ℝ U)
    (hout : ∀ e ∈ A, segment ℝ (Γ.tail e) (Γ.head e) ∩ interior U = ∅) {B : Set Space}
    (hB : IsCompact B) (hBU : B ⊆ U ×ˢ Icc (0 : ℝ) 1)
    (hover : ∀ e ∈ A, ∀ p ∈ segment ℝ (Γ.tail e) (Γ.head e), p ∈ U →
      ∀ z ∈ Icc (0 : ℝ) 1, (p, z) ∈ B)
    {a : ℤ} (fB : HasFiniteEuler B a) :
    HasFiniteEuler ↥(B ∪ ⋃ e ∈ A, segment ℝ (Γ.tail e) (Γ.head e) ×ˢ Icc (0 : ℝ) 1)
      (a + (segmentEnds Γ A U).card - A.card - (segmentTouches Γ A U).card) := by
  classical
  let e : Fin A.card ≃ A := A.equivFin.symm
  let γ : Fin A.card → ℝ → ℝ × ℝ := fun i => AffineMap.lineMap (Γ.tail (e i)) (Γ.head (e i))
  let c : Fin A.card → ℝ := fun i =>
    if h : ∃ s ∈ Ioo (0 : ℝ) 1, γ i s ∈ U then h.choose else 1 / 2
  have hc : ∀ i, c i ∈ Ioo (0 : ℝ) 1 := fun i => by
    simp only [c]
    split_ifs with h
    · exact h.choose_spec.1
    · norm_num
  have hmark : ∀ i, γ i (c i) ∈ U ↔ (e i : Fin Γ.numEdges) ∈ segmentTouches Γ A U := fun i => by
    simp only [segmentTouches, Finset.mem_filter]
    refine ⟨fun h => ⟨(e i).2, c i, hc i, h⟩, fun ⟨_, h⟩ => ?_⟩
    simp only [c, dif_pos (show ∃ s ∈ Ioo (0 : ℝ) 1, γ i s ∈ U from h)]
    exact (show ∃ s ∈ Ioo (0 : ℝ) 1, γ i s ∈ U from h).choose_spec.2
  have hmem : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1,
      γ i s ∈ segment ℝ (Γ.tail (e i)) (Γ.head (e i)) := fun i s hs => by
    rw [segment_eq_image_lineMap]
    exact ⟨s, hs, rfl⟩
  have hinjl : ∀ i, Function.Injective (γ i) := fun i =>
    AffineMap.lineMap_injective ℝ (Γ.tail_ne_head _)
  have honce : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, γ i s ∈ U → γ i s' ∈ U → s = s' := by
    intro i s hs s' hs' h h'
    by_contra hne
    refine (eq_empty_iff_forall_notMem.1 (hout _ (e i).2)) (γ i ((s + s') / 2))
      ⟨hmem i _ ⟨div_nonneg (add_nonneg hs.1 hs'.1) zero_le_two, by linarith [hs.2, hs'.2]⟩,
        hU.openSegment_subset h h' (fun e0 => hne (hinjl i e0)) ?_⟩
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    simp only [γ, AffineMap.lineMap_apply_module]
    module
  have hinj : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, γ i s = γ j s' →
      (i = j ∧ s = s') ∨ (s = 0 ∨ s = 1) ∧ (s' = 0 ∨ s' = 1) := by
    intro i j s hs s' hs' he
    rcases eq_or_ne i j with rfl | hne
    · exact Or.inl ⟨rfl, hinjl i he⟩
    obtain ⟨h1, h2⟩ := Γ.meet (e i) (e j) (fun h => hne (e.injective (Subtype.ext h)))
      ⟨hmem i s hs, he ▸ hmem j s' hs'⟩
    have key : ∀ k r, γ k r ∈ ({Γ.tail (e k), Γ.head (e k)} : Set (ℝ × ℝ)) → r = 0 ∨ r = 1 := by
      rintro k r (hr | hr)
      · exact Or.inl (hinjl k (hr.trans (AffineMap.lineMap_apply_zero _ _).symm))
      · exact Or.inr (hinjl k (hr.trans (AffineMap.lineMap_apply_one _ _).symm))
    exact Or.inr ⟨key i s h1, key j s' (he ▸ h2)⟩
  have hX : (B ∪ ⋃ g ∈ A, segment ℝ (Γ.tail g) (Γ.head g) ×ˢ Icc (0 : ℝ) 1) =
      B ∪ ⋃ i, (γ i '' Icc 0 1) ×ˢ Icc (0 : ℝ) 1 := by
    congr 1
    ext x
    simp only [mem_iUnion, γ, ← segment_eq_image_lineMap]
    exact ⟨fun ⟨g, hg, hx⟩ => ⟨e.symm ⟨g, hg⟩, by rwa [Equiv.apply_symm_apply]⟩,
      fun ⟨i, hx⟩ => ⟨_, (e i).2, hx⟩⟩
  have key := hasFiniteEuler_of_walls (γ := γ) (c := c) (Q := U) hB hc
    (fun i => (AffineMap.lineMap_continuous).continuousOn)
    (fun i s hs t ht => ⟨fun h => (hBU h).1,
      fun h => hover _ (e i).2 _ (hmem i s hs) h t ht⟩)
    (fun i s hs h => by
      rcases hs.1.eq_or_lt with h0 | h0
      · exact Or.inl h0.symm
      rcases hs.2.eq_or_lt with h1 | h1
      · exact Or.inr (Or.inr h1)
      exact Or.inr (Or.inl (honce i s hs _ (Ioo_subset_Icc_self (hc i)) h
        ((hmark i).2 (Finset.mem_filter.2 ⟨(e i).2, s, ⟨h0, h1⟩, h⟩)))))
    hinj hX fB
  have hcard : (wallKnots γ c U).card =
      (((Finset.univ.image fun i => γ i 0) ∪ Finset.univ.image fun i => γ i 1).filter
        (· ∉ U)).card + (Finset.univ.filter fun i => γ i (c i) ∉ U).card := by
    have := card_wallKnots (γ := γ) (p := γ) (c := c) (U := U) (π := id) hc
      (fun _ _ _ => rfl) (fun _ _ _ _ _ _ h => h) hinj
    simpa using this
  have hends : (((Finset.univ.image fun i => γ i 0) ∪ Finset.univ.image fun i => γ i 1).filter
      (· ∉ U)) = segmentEnds Γ A U := by
    ext q
    simp only [segmentEnds, γ, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one,
      Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    refine and_congr_left fun _ => or_congr ?_ ?_ <;>
      exact ⟨fun ⟨i, h⟩ => ⟨_, (e i).2, h⟩, fun ⟨g, hg, h⟩ =>
        ⟨e.symm ⟨g, hg⟩, by rw [Equiv.apply_symm_apply]; exact h⟩⟩
  have htouch : (Finset.univ.filter fun i => γ i (c i) ∉ U).card +
      (segmentTouches Γ A U).card = A.card := by
    have : (Finset.univ.filter fun i => γ i (c i) ∈ U).card = (segmentTouches Γ A U).card := by
      refine Finset.card_bij (fun i _ => (e i : Fin Γ.numEdges))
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

variable {Γ Γ' : PlaneWeb} {U : Set (ℝ × ℝ)} {W : FoamBetween Γ Γ'}

/-- The thick segments of a web: off the disc, apart from one another, with thin segments at both
their ends. -/
structure HasSeparateThick (Γ : PlaneWeb) (U : Set (ℝ × ℝ)) : Prop where
  /-- A thick segment is off the disc. -/
  off : ∀ e, Γ.thickness e = 2 → segment ℝ (Γ.tail e) (Γ.head e) ∩ U = ∅
  /-- Two thick segments have no common point. -/
  disjoint : ∀ e e', Γ.thickness e = 2 → Γ.thickness e' = 2 → e ≠ e' →
    Disjoint ({Γ.tail e, Γ.head e} : Set (ℝ × ℝ)) {Γ.tail e', Γ.head e'}
  /-- A thin segment ends at each end of a thick one. -/
  thin : ∀ e, Γ.thickness e = 2 → ∀ p ∈ ({Γ.tail e, Γ.head e} : Set (ℝ × ℝ)),
    ∃ e', Γ.thickness e' = 1 ∧ (Γ.tail e' = p ∨ Γ.head e' = p)

open Classical in
/-- The thin segments that are not in the disc. -/
def thinOuter (Γ : PlaneWeb) (U : Set (ℝ × ℝ)) : Finset (Fin Γ.numEdges) :=
  Finset.univ.filter fun e => Γ.thickness e = 1 ∧ ¬(Γ.tail e ∈ U ∧ Γ.head e ∈ U)

/-- **The degree of a foam trivial outside a disc** is `1 - N` times the Euler characteristic of
its thin part. -/
theorem WallsOutside.degree_eq (h : WallsOutside U W) (hs : HasSeparateThick Γ U) (N : ℕ)
    {T : Set Space}
    (hT : T = ⋃ t, ⋃ (_ : ∀ i, (W.vertex t i).1 ∈ U), convexHull ℝ (range (W.vertex t)))
    (hover : ∀ e ∈ thinOuter Γ U, ∀ p ∈ segment ℝ (Γ.tail e) (Γ.head e), p ∈ U →
      ∀ z ∈ Icc (0 : ℝ) 1, (p, z) ∈ T)
    {a : ℤ} (fT : HasFiniteEuler T a) :
    W.toFoam.degree N = (1 - (N : ℤ)) * (a + (segmentEnds Γ (thinOuter Γ U) U).card -
      (thinOuter Γ U).card - (segmentTouches Γ (thinOuter Γ U) U).card) := by
  classical
  have hTc : IsCompact T := hT ▸ isCompact_iUnion fun t => isCompact_iUnion fun _ =>
    (finite_range _).isCompact_convexHull ℝ
  have hTU : T ⊆ U ×ˢ Icc (0 : ℝ) 1 := hT ▸ iUnion₂_subset fun t ht => by
    refine convexHull_min ?_ (h.strictConvex.convex.prod (convex_Icc 0 1))
    rintro _ ⟨i, rfl⟩
    exact ⟨ht i, W.mem_slab _ (Finset.mem_image.2 ⟨(t, i), Finset.mem_univ _, rfl⟩)⟩
  have f₁ := hasFiniteEuler_segmentWalls Γ (thinOuter Γ U) h.strictConvex
    (fun e he => (h.fits e).resolve_left (Finset.mem_filter.1 he).2.2) hTc hTU hover fT
  have hX₁ : thicknessSet W.toFoam 1 =
      T ∪ ⋃ e ∈ thinOuter Γ U, segment ℝ (Γ.tail e) (Γ.head e) ×ˢ Icc (0 : ℝ) 1 := by
    rw [h.thicknessSet_one, ← hT]
    simp [webWalls, thinOuter]
  set A₂ := Finset.univ.filter fun e => Γ.thickness e = 2 with hA₂
  have hthick : ∀ e ∈ A₂, Γ.thickness e = 2 := fun e he => (Finset.mem_filter.1 he).2
  have houter : ∀ e, Γ.thickness e = 2 → ¬(Γ.tail e ∈ U ∧ Γ.head e ∈ U) := fun e he hin =>
    eq_empty_iff_forall_notMem.1 (hs.off e he) _ ⟨left_mem_segment ℝ _ _, hin.1⟩
  have fE : HasFiniteEuler ↥(∅ : Set Space) 0 :=
    ⟨0, isHomologyFinite_of_isEmpty, eulerCharacteristic_of_isEmpty⟩
  have f₂ := hasFiniteEuler_segmentWalls Γ A₂ (U := ∅) strictConvex_empty (fun _ _ => by simp)
    isCompact_empty (empty_subset _) (fun _ _ _ _ h => h.elim) fE
  have hX₂ : thicknessSet W.toFoam 2 =
      ∅ ∪ ⋃ e ∈ A₂, segment ℝ (Γ.tail e) (Γ.head e) ×ˢ Icc (0 : ℝ) 1 := by
    rw [h.thicknessSet_two, empty_union]
    ext x
    simp only [webWalls, mem_iUnion, hA₂, Finset.mem_filter, Finset.mem_univ, true_and,
      exists_prop]
    exact exists_congr fun e => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, houter e h.1⟩, h.2⟩⟩
  set P := A₂.image Γ.tail ∪ A₂.image Γ.head with hP
  have hPcard : P.card = 2 * A₂.card := by
    have hmeet : ∀ e ∈ A₂, ∀ e' ∈ A₂, ∀ p, p = Γ.tail e ∨ p = Γ.head e →
        p = Γ.tail e' ∨ p = Γ.head e' → e = e' := fun e he e' he' p hp hp' => by
      by_contra hne
      exact Set.disjoint_left.1 (hs.disjoint e e' (hthick e he) (hthick e' he') hne) hp hp'
    rw [hP, Finset.card_union_of_disjoint, Finset.card_image_of_injOn, Finset.card_image_of_injOn]
    · exact le_antisymm (le_rfl.trans_eq (two_mul _).symm) ((two_mul _).trans_le le_rfl)
    · exact fun e he e' he' hq => hmeet e he e' he' _ (Or.inr rfl) (Or.inr hq)
    · exact fun e he e' he' hq => hmeet e he e' he' _ (Or.inl rfl) (Or.inl hq)
    · refine Finset.disjoint_left.2 fun p hp hp' => ?_
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨e', he', hq⟩ := Finset.mem_image.1 hp'
      obtain rfl := hmeet e he e' he' _ (Or.inl rfl) (Or.inr hq.symm)
      exact Γ.tail_ne_head e hq.symm
  have h12 : thicknessSet W.toFoam 1 ∩ thicknessSet W.toFoam 2 =
      (P : Set (ℝ × ℝ)) ×ˢ Icc (0 : ℝ) 1 := by
    rw [hX₁, hX₂, empty_union]
    refine Subset.antisymm ?_ ?_
    · rintro ⟨p, z⟩ ⟨hp₁, hp₂⟩
      obtain ⟨e, he, hpe, hz⟩ := mem_iUnion₂.1 hp₂
      refine ⟨?_, hz⟩
      rcases hp₁ with hp₁ | hp₁
      · exact absurd ⟨hpe, (hTU hp₁).1⟩ (eq_empty_iff_forall_notMem.1 (hs.off e (hthick e he)) p)
      obtain ⟨e', he', hpe', -⟩ := mem_iUnion₂.1 hp₁
      have hne : e ≠ e' := fun e0 => by
        have := (Finset.mem_filter.1 he').2.1
        rw [← e0, hthick e he] at this
        omega
      rcases (Γ.meet e e' hne ⟨hpe, hpe'⟩).1 with q | q
      · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨e, he, q.symm⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨e, he, q.symm⟩)
    · rintro ⟨p, z⟩ ⟨hp, hz⟩
      obtain ⟨e, he, hpe⟩ : ∃ e ∈ A₂, p ∈ ({Γ.tail e, Γ.head e} : Set (ℝ × ℝ)) := by
        rcases Finset.mem_union.1 hp with hp | hp <;> obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hp
        exacts [⟨e, he, Or.inl rfl⟩, ⟨e, he, Or.inr rfl⟩]
      have hseg : p ∈ segment ℝ (Γ.tail e) (Γ.head e) := by
        rcases hpe with rfl | rfl
        exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
      have hpU : p ∉ U := fun hU =>
        eq_empty_iff_forall_notMem.1 (hs.off e (hthick e he)) p ⟨hseg, hU⟩
      obtain ⟨e', he', hend⟩ := hs.thin e (hthick e he) p hpe
      refine ⟨Or.inr (mem_iUnion₂.2 ⟨e', Finset.mem_filter.2 ⟨Finset.mem_univ _, he', ?_⟩, ?_, hz⟩),
        mem_iUnion₂.2 ⟨e, he, hseg, hz⟩⟩
      · rcases hend with rfl | rfl
        exacts [fun hin => hpU hin.1, fun hin => hpU hin.2]
      · rcases hend with rfl | rfl
        exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
  have key := degree_eq_of_two h.thickness_cases (IsSpatial.of_isEmbedded W.embedded) N h12
    (f₁.of_homeomorph (Homeomorph.setCongr hX₁)) (f₂.of_homeomorph (Homeomorph.setCongr hX₂))
  have hends : segmentEnds Γ A₂ ∅ = P := by
    simp [segmentEnds, hP]
  have htouch : segmentTouches Γ A₂ ∅ = ∅ := by
    simp [segmentTouches]
  rw [key, hends, htouch, hPcard]
  push_cast
  simp only [Finset.card_empty, Nat.cast_zero]
  ring

end FoamCat
