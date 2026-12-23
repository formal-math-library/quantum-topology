/-
The lattice of a web word is the quotient by the rows of its marked web.
-/
import Canon.Lemmas.FoamCategories.SymModel.LayerGroups
import Mathlib.Data.List.GetD

/-!
# The kernel of evaluation on the colourings of a web

The paths of the colouring model that start at disjoint sets are the colourings of the marked web
of the word.  So, with independent pigments and source labels that fit them, the polynomial
functions on these paths are the polynomials in the variables of the web modulo its rows.

* `FoamCat.SymModel.pathEval`: the evaluation of the variables of a web on its paths.
* `FoamCat.SymModel.range_pathEval`: its values are the polynomial functions.
* `FoamCat.SymModel.pathEval_eq_zero_iff`: its kernel is the ideal of the rows.
-/

noncomputable section

namespace FoamCat.SymModel

open PresentedBicategory MvPolynomial

variable {n : ℕ} {w : List WebStep} {l l' : List ℕ}

/-- The region and the place of a segment. -/
def segmentPlace : WordSegment n w l l' → ℕ × ℕ :=
  Sum.elim (Sum.elim (fun i => (w.length, i)) fun i => (0, i)) fun x => (x.1, x.2)

/-- The sets that a path gives the segments. -/
def pathColouring (s : List (List (Finset (Fin n)))) (g : WordSegment n w l l') :
    Finset (Fin n) :=
  (s.getD (segmentPlace g).1 []).getD (segmentPlace g).2 ∅

/-- The groups of segments with sets of the same union, group by group. -/
theorem forall₂_sameUnion_iff {S α : Type*} [DecidableEq α] (c : S → Finset α)
    {X Y : List (List S)} (hlen : X.length = Y.length) :
    (∀ p ∈ X.zip Y, SameUnion (p.1.map c) (p.2.map c)) ↔
      List.Forall₂ SameUnion (X.map (List.map c)) (Y.map (List.map c)) := by
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_iff_zip]
  exact ⟨fun H => ⟨hlen, fun hab => H _ hab⟩, fun H p hp => H.2 hp⟩

/-- The marks copy the region next to them. -/
theorem forall_mem_zip_singletons_iff {S α : Type*} [DecidableEq α] (c : S → Finset α)
    {X Y : List S} (hlen : X.length = Y.length) :
    (∀ p ∈ (singletons X).zip (singletons Y), SameUnion (p.1.map c) (p.2.map c)) ↔
      X.map c = Y.map c := by
  rw [forall₂_sameUnion_iff c (by simpa [singletons] using hlen), map_singletons, map_singletons]
  exact ⟨eq_of_forall₂_singletons, fun e => e ▸ forall₂_singletons_self _⟩

/-- A split needs the place it divides. -/
theorem lt_length_of_splitLabels {a : ℕ} : ∀ {p : ℕ} {L L' : List ℕ},
    WebStep.splitLabels a p L = some L' → p < L'.length
  | 0, c :: r, L', h => by
    simp only [WebStep.splitLabels] at h
    split_ifs at h
    cases h
    simp
  | p + 1, b :: r, L', h => by
    simp only [WebStep.splitLabels, Option.map_eq_some_iff] at h
    obtain ⟨r', hr, rfl⟩ := h
    simpa using lt_length_of_splitLabels hr
  | 0, [], _, h => by simp [WebStep.splitLabels] at h
  | _ + 1, [], _, h => by simp [WebStep.splitLabels] at h

/-- The segments of a region have its rank. -/
theorem segmentRank_of_mem_regionSegments {r : Fin (w.length + 1)} {g : WordSegment n w l l'}
    (hg : g ∈ regionSegments n w l l' r) : segmentRank n w l l' g = r + 1 := by
  obtain ⟨q, -, rfl⟩ := List.mem_map.1 hg
  rfl

/-- A region has as many segments as labels. -/
theorem length_regionSegments (r : Fin (w.length + 1)) :
    (regionSegments n w l l' r).length = (regionLabels n w l r).length := by
  simp [regionSegments]

variable (h : wordAct (webAct n) w (some l) = some l')
include h

/-- The layers of a word keep the number of their groups. -/
theorem length_layer_groups (i : Fin w.length) :
    (stepOuts w[i] (regionSegments n w l l' i.castSucc)).length =
      (stepIns w[i] (regionSegments n w l l' i.succ)).length := by
  simpa using congrArg List.length (map_sum_layer h i)

/-- Every vertex of the web of a word has a segment leaving it. -/
theorem fst_ne_nil_of_mem_wordVertices : ∀ p ∈ wordVertices n w l l', p.1 ≠ [] := by
  intro p hp
  have hsingle : ∀ {L : List (WordSegment n w l l')} {q : List (WordSegment n w l l')},
      q ∈ singletons L → q ≠ [] := fun hq => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hq
    simp
  simp only [wordVertices, List.mem_append, List.mem_flatMap] at hp
  rcases hp with (hp | ⟨i, -, hp⟩) | hp
  · exact hsingle (List.of_mem_zip (a := p.1) (b := p.2) hp).1
  · have h₁ := (List.of_mem_zip (a := p.1) (b := p.2) hp).1
    have ha := apply_regionLabels h i
    cases hs : w[i] with
    | merge q =>
      rw [hs] at h₁
      exact hsingle h₁
    | split q a =>
      rw [hs] at h₁
      have hq : q < (regionSegments n w l l' i.castSucc).length := by
        rw [length_regionSegments]
        rw [show w[(i : ℕ)] = WebStep.split q a from hs] at ha
        exact lt_length_of_splitLabels (show WebStep.splitLabels a q _ = _ from ha)
      simp only [stepOuts, pairAt, List.mem_append, List.mem_cons] at h₁
      rcases h₁ with h₁ | h₁ | h₁
      · exact hsingle h₁
      · rw [h₁]
        exact List.ne_nil_of_length_pos (by simp only [List.length_take, List.length_drop]; omega)
      · exact hsingle h₁
  · exact hsingle (List.of_mem_zip (a := p.1) (b := p.2) hp).1

/-- Disjoint sources stay disjoint: if the vertices above the region `r`
keep the unions, the sets of the region are disjoint. -/
theorem pairwise_disjoint_regionSegments {c : WordSegment n w l l' → Finset (Fin n)}
    (hsrc : ((sourceSegments n w l l').map c).Pairwise Disjoint) (r : Fin (w.length + 1)) :
    (∀ p ∈ wordVertices n w l l', (∀ g ∈ p.1, (r : ℕ) < segmentRank n w l l' g) →
      SameUnion (p.1.map c) (p.2.map c)) →
      ((regionSegments n w l l' r).map c).Pairwise Disjoint := by
  induction r using Fin.reverseInduction with
  | last =>
    intro H
    rw [(forall_mem_zip_singletons_iff c ?_).1 fun p hp => H p ?_ ?_]
    · exact hsrc
    · simpa [singletons] using congrArg List.length
        (map_sum_sourceMarks (M := n) (w := w) (l := l) (l' := l'))
    · simp only [wordVertices, List.mem_append]
      exact Or.inr hp
    · intro g hg
      have := List.mem_flatten.2 ⟨_, (List.of_mem_zip (a := p.1) (b := p.2) hp).1, hg⟩
      rw [flatten_singletons] at this
      rw [segmentRank_of_mem_regionSegments this]
      exact Nat.lt_succ_self _
  | cast i ih =>
    intro H
    have hY : ((regionSegments n w l l' i.succ).map c).Pairwise Disjoint := by
      refine ih fun p hp hr => H p hp fun g hg => ?_
      have := hr g hg
      simp only [Fin.val_succ, Fin.val_castSucc] at this ⊢
      omega
    have hlayer := (forall₂_sameUnion_iff c (length_layer_groups h i)).1 fun p hp => H p
      (by
        simp only [wordVertices, List.mem_append, List.mem_flatMap]
        exact Or.inl (Or.inr ⟨i, List.mem_finRange i, hp⟩))
      (fun g hg => by
        have := List.mem_flatten.2 ⟨_, (List.of_mem_zip (a := p.1) (b := p.2) hp).1, hg⟩
        rw [flatten_stepOuts] at this
        rw [segmentRank_of_mem_regionSegments this]
        exact Nat.lt_succ_self _)
    rw [map_stepOuts, map_stepIns] at hlayer
    have := pairwise_disjoint_flatten hlayer (by rwa [flatten_stepIns])
    rwa [flatten_stepOuts] at this

/-- The sets entering a vertex are disjoint when the sources are and the vertices above it keep
the unions. -/
theorem pairwise_disjoint_ins {c : WordSegment n w l l' → Finset (Fin n)}
    (hsrc : ((sourceSegments n w l l').map c).Pairwise Disjoint)
    {q : List (WordSegment n w l l') × List (WordSegment n w l l')}
    (hq : q ∈ wordVertices n w l l')
    (H : ∀ p ∈ wordVertices n w l l',
      (∀ g ∈ p.1, ∀ g' ∈ q.1, segmentRank n w l l' g' < segmentRank n w l l' g) →
        SameUnion (p.1.map c) (p.2.map c)) :
    (q.2.map c).Pairwise Disjoint := by
  have hsing : ∀ {L : List (WordSegment n w l l')} {q : List (WordSegment n w l l')},
      q ∈ singletons L → (q.map c).Pairwise Disjoint := fun hq => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hq
    simp
  simp only [wordVertices, List.mem_append, List.mem_flatMap] at hq
  rcases hq with (hq | ⟨i, -, hq⟩) | hq
  · exact hsing (List.of_mem_zip (a := q.1) (b := q.2) hq).2
  · obtain ⟨h₁, h₂⟩ := List.of_mem_zip (a := q.1) (b := q.2) hq
    have hreg := pairwise_disjoint_regionSegments h hsrc i.succ fun p hp hr =>
      H p hp fun g hg g' hg' => by
        have hm := List.mem_flatten.2 ⟨_, h₁, hg'⟩
        rw [flatten_stepOuts] at hm
        rw [segmentRank_of_mem_regionSegments hm]
        simpa using hr g hg
    refine hreg.sublist (List.Sublist.map c ?_)
    rw [← flatten_stepIns w[i] (regionSegments n w l l' i.succ)]
    exact List.sublist_flatten_of_mem h₂
  · exact hsing (List.of_mem_zip (a := q.1) (b := q.2) hq).2

/-- The regions of a disjointly started path are disjoint colourings of their labels. -/
theorem disjointOk_getD {s : List (List (Finset (Fin n)))}
    (hs : s ∈ disjointStates (some l) w) (r : Fin (w.length + 1)) :
    disjointOk (some (regionLabels n w l r)) (s.getD r []) := by
  obtain ⟨c, c', hc, hp⟩ := hs
  obtain ⟨-, hlast, -, hstep⟩ := (isPath_iff_getD []).1 hp
  rw [← wordAct_drop_eq_some h r]
  induction r using Fin.reverseInduction with
  | last =>
    rw [Fin.val_last, List.drop_length, hlast]
    exact hc
  | cast i ih =>
    rw [Fin.val_castSucc, List.drop_eq_getElem_cons i.isLt]
    exact stepsAllowed_disjointOk _ _ _ _ (Fin.val_succ i ▸ ih) (hstep i)

/-- A path gives the sets of a region. -/
theorem map_pathColouring_regionSegments {s : List (List (Finset (Fin n)))}
    (hs : s ∈ disjointStates (some l) w) (r : Fin (w.length + 1)) :
    (regionSegments n w l l' r).map (pathColouring s) = s.getD r [] := by
  obtain ⟨⟨_, e, hc⟩, -⟩ := disjointOk_getD h hs r
  cases e
  have hlen : (s.getD r []).length = (regionLabels n w l r).length := by
    simpa using congrArg List.length hc
  refine List.ext_getElem (by rw [List.length_map, length_regionSegments, hlen]) fun i hi hi' => ?_
  simp only [regionSegments, List.getElem_map, List.getElem_finRange, pathColouring, segmentPlace,
    Sum.elim_inr, Fin.val_cast]
  exact List.getD_eq_getElem _ _ hi'

/-- A path gives the sets of the source. -/
theorem map_pathColouring_sourceSegments {s : List (List (Finset (Fin n)))}
    (hs : s ∈ disjointStates (some l) w) :
    (sourceSegments n w l l').map (pathColouring s) = s.getD w.length [] := by
  obtain ⟨⟨_, e, hc⟩, -⟩ := disjointOk_getD h hs (Fin.last w.length)
  cases e
  simp only [Fin.val_last, regionLabels_length, Colours] at hc
  have hlen : (s.getD w.length []).length = l.length := by simpa using congrArg List.length hc
  refine List.ext_getElem (by rw [hlen]; simp [sourceSegments]) fun i hi hi' => ?_
  simp only [sourceSegments, List.getElem_map, List.getElem_finRange, pathColouring, segmentPlace,
    Sum.elim_inl, Fin.val_cast]
  exact List.getD_eq_getElem _ _ hi'

/-- A path gives the sets of the target. -/
theorem map_pathColouring_targetSegments {s : List (List (Finset (Fin n)))}
    (hs : s ∈ disjointStates (some l) w) :
    (targetSegments n w l l').map (pathColouring s) = s.getD 0 [] := by
  obtain ⟨⟨_, e, hc⟩, -⟩ := disjointOk_getD h hs 0
  cases e
  simp only [Fin.val_zero, regionLabels_zero h, Colours] at hc
  have hlen : (s.getD 0 []).length = l'.length := by simpa using congrArg List.length hc
  refine List.ext_getElem (by rw [hlen]; simp [targetSegments]) fun i hi hi' => ?_
  simp only [targetSegments, List.getElem_map, List.getElem_finRange, pathColouring, segmentPlace,
    Sum.elim_inl, Sum.elim_inr, Fin.val_cast]
  exact List.getD_eq_getElem _ _ hi'

/-- A path gives every segment a set of the size of its label. -/
theorem card_pathColouring {s : List (List (Finset (Fin n)))}
    (hs : s ∈ disjointStates (some l) w) (g : WordSegment n w l l') :
    (pathColouring s g).card = segmentLabel n w l l' g := by
  have key : ∀ (L : List (WordSegment n w l l')) (r : Fin (w.length + 1)),
      L.map (pathColouring s) = s.getD r [] →
      L.map (segmentLabel n w l l') = regionLabels n w l r →
      ∀ g ∈ L, (pathColouring s g).card = segmentLabel n w l l' g := fun L r h₁ h₂ => by
    obtain ⟨⟨_, e, hc⟩, -⟩ := disjointOk_getD h hs r
    cases e
    refine List.map_inj_left.1 ?_
    rw [h₂, ← hc, ← h₁, List.map_map]
    rfl
  rcases g with (i | i) | ⟨r, q⟩
  · exact key _ (Fin.last w.length) (map_pathColouring_sourceSegments h hs)
      (map_sourceSegments.trans regionLabels_length.symm) _
      (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩)
  · exact key _ 0 (map_pathColouring_targetSegments h hs)
      (map_targetSegments.trans (regionLabels_zero h).symm) _
      (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩)
  · exact key _ r (map_pathColouring_regionSegments h hs r) (map_regionSegments r) _
      (List.mem_map.2 ⟨q, List.mem_finRange q, rfl⟩)

/-- **A path colours the web of its word.** -/
theorem isColouredAt_pathColouring {s : List (List (Finset (Fin n)))}
    (hs : s ∈ disjointStates (some l) w) (v : Fin (wordWeb h).numVertices) :
    (wordWeb h).IsColouredAt (pathColouring s) v := by
  refine ⟨fun g _ => card_pathColouring h hs g, ?_⟩
  have hall : ∀ p ∈ wordVertices n w l l',
      SameUnion (p.1.map (pathColouring s)) (p.2.map (pathColouring s)) := by
    intro p hp
    simp only [wordVertices, List.mem_append, List.mem_flatMap] at hp
    rcases hp with (hp | ⟨i, -, hp⟩) | hp
    · refine (forall_mem_zip_singletons_iff _ ?_).2 ?_ p hp
      · simpa [singletons] using congrArg List.length (map_sum_targetMarks h)
      · rw [map_pathColouring_targetSegments h hs, map_pathColouring_regionSegments h hs]
        rfl
    · refine (forall₂_sameUnion_iff _ (length_layer_groups h i)).2 ?_ p hp
      rw [map_stepOuts, map_stepIns, map_pathColouring_regionSegments h hs,
        map_pathColouring_regionSegments h hs]
      have hok := disjointOk_getD h hs i.succ
      have hok' := disjointOk_getD h hs i.castSucc
      obtain ⟨_, _, -, hp'⟩ := hs
      refine (mem_webSucc_iff_groups hok.2 ?_).1 (((isPath_iff_getD []).1 hp').2.2.2 i)
      obtain ⟨⟨_, e, hc⟩, -⟩ := hok
      cases e
      obtain ⟨⟨_, e, hc'⟩, -⟩ := hok'
      cases e
      rw [hc, hc']
      exact apply_regionLabels h i
    · refine (forall_mem_zip_singletons_iff _ ?_).2 ?_ p hp
      · simpa [singletons] using congrArg List.length
          (map_sum_sourceMarks (M := n) (w := w) (l := l) (l' := l'))
      · rw [map_pathColouring_sourceSegments h hs, map_pathColouring_regionSegments h hs]
        rfl
  exact hall _ (List.getElem_mem v.isLt)

omit h in
/-- The list of regions of a colouring. -/
def regionList (c : WordSegment n w l l' → Finset (Fin n)) : List (List (Finset (Fin n))) :=
  List.ofFn fun r : Fin (w.length + 1) => (regionSegments n w l l' r).map c

/-- **A colouring of the web is a path.** -/
theorem regionList_mem_disjointStates {c : WordSegment n w l l' → Finset (Fin n)}
    (hsrc : ((sourceSegments n w l l').map c).Pairwise Disjoint)
    (hcard : ∀ g, (c g).card = segmentLabel n w l l' g)
    (hc : ∀ p ∈ wordVertices n w l l', SameUnion (p.1.map c) (p.2.map c)) :
    regionList c ∈ disjointStates (some l) w ∧ pathColouring (regionList c) = c := by
  have hget : ∀ r : Fin (w.length + 1),
      (regionList c).getD r [] = (regionSegments n w l l' r).map c := fun r => by
    rw [List.getD_eq_getElem _ _ (show (r : ℕ) < (regionList c).length by simp [regionList]; omega)]
    exact List.getElem_ofFn _
  have hdis := fun r => pairwise_disjoint_regionSegments h hsrc r fun p hp _ => hc p hp
  have hcol : ∀ r, ((regionSegments n w l l' r).map c).map Finset.card =
      regionLabels n w l r := fun r => by
    rw [List.map_map, ← map_regionSegments r]
    exact List.map_congr_left fun g _ => hcard g
  have hmem : regionList c ∈ disjointStates (some l) w := by
    refine ⟨(regionList c).getD w.length [], (regionList c).getD 0 [], ?_,
      (isPath_iff_getD []).2 ⟨by simp [regionList], rfl, rfl, fun i => ?_⟩⟩
    · rw [show w.length = ((Fin.last w.length : Fin (w.length + 1)) : ℕ) from rfl, hget]
      exact ⟨⟨l, rfl, (hcol _).trans regionLabels_length⟩, hdis _⟩
    · show (regionList c).getD ((i.castSucc : Fin (w.length + 1)) : ℕ) [] ∈
        webSucc w[i] ((regionList c).getD ((i.succ : Fin (w.length + 1)) : ℕ) [])
      rw [hget, hget]
      rw [mem_webSucc_iff_groups (hdis _) (by rw [hcol, hcol]; exact apply_regionLabels h i),
        ← map_stepOuts, ← map_stepIns]
      refine (forall₂_sameUnion_iff c (length_layer_groups h i)).1 fun p hp => hc p ?_
      simp only [wordVertices, List.mem_append, List.mem_flatMap]
      exact Or.inl (Or.inr ⟨i, List.mem_finRange i, hp⟩)
  refine ⟨hmem, ?_⟩
  have hreg : ∀ r, ∀ g ∈ regionSegments n w l l' r, pathColouring (regionList c) g = c g :=
    fun r => List.map_inj_left.1 ((map_pathColouring_regionSegments h hmem r).trans (hget r))
  funext g
  rcases g with (i | i) | ⟨r, q⟩
  · refine List.map_inj_left.1 ((map_pathColouring_sourceSegments h hmem).trans
      ((hget (Fin.last w.length)).trans ?_)) _ (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩)
    refine (forall_mem_zip_singletons_iff c ?_).1 fun p hp => hc p ?_
    · simpa [singletons] using congrArg List.length
        (map_sum_sourceMarks (M := n) (w := w) (l := l) (l' := l'))
    · simp only [wordVertices, List.mem_append]
      exact Or.inr hp
  · refine List.map_inj_left.1 ((map_pathColouring_targetSegments h hmem).trans
      ((hget 0).trans ?_)) _ (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩)
    refine ((forall_mem_zip_singletons_iff c ?_).1 fun p hp => hc p ?_).symm
    · simpa [singletons] using congrArg List.length (map_sum_targetMarks h)
    · simp only [wordVertices, List.mem_append]
      exact Or.inl (Or.inl hp)
  · exact hreg r _ (List.mem_map.2 ⟨q, List.mem_finRange q, rfl⟩)

/-- The sources of the web of a word are the marks at its source. -/
theorem isSource_wordWeb_iff (g : WordSegment n w l l') :
    (wordWeb h).IsSource g ↔ g ∈ sourceSegments n w l l' := by
  have e : (wordWeb h).IsSource g ↔
      g ∉ ((wordVertices n w l l').map Prod.fst).flatten := by
    constructor
    · intro hg hm
      obtain ⟨L, hL, hgL⟩ := List.mem_flatten.1 hm
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hL
      obtain ⟨v, rfl⟩ := List.get_of_mem hp
      exact hg v hgL
    · exact fun hg v hv => hg (List.mem_flatten.2
        ⟨_, List.mem_map.2 ⟨_, List.getElem_mem v.isLt, rfl⟩, hv⟩)
  rw [e, flatten_fst_wordVertices h]
  rcases g with (i | i) | ⟨r, q⟩ <;>
    simp [sourceSegments, targetSegments, regionSegments]

variable {k : Type} [Field k] {K : Type*} [Field K] [Algebra k K] (x : Fin n → K)

/-- The evaluation of the variables of the web of a word on its disjointly started paths. -/
def pathEval : MvPolynomial (wordWeb h).Var k →ₐ[k] disjointStates (n := n) (some l) w → K :=
  aeval fun v => (disjointStates (some l) w).domRestrict
    (pathVar x ((segmentPlace v.1).1, (segmentPlace v.1).2, (v.2 : ℕ)))

/-- The evaluation on a path is that at its colouring. -/
theorem pathEval_apply (f : MvPolynomial (wordWeb h).Var k) (s : disjointStates (some l) w) :
    pathEval h x f s = aeval ((wordWeb h).colourPoint x (pathColouring s.1)) f :=
  (comp_aeval_apply _ (Pi.evalAlgHom k (fun _ : disjointStates (some l) w => K) s) f :)

/-- **The values are the polynomial functions.** -/
theorem range_pathEval :
    (pathEval (k := k) h x).range = pathPolynomials k x (disjointStates (some l) w) := by
  refine le_antisymm ?_ (Algebra.adjoin_le ?_)
  · rintro _ ⟨f, rfl⟩
    induction f using MvPolynomial.induction_on with
    | C a =>
      show pathEval h x (C a) ∈ _
      rw [← algebraMap_eq, AlgHom.commutes]
      exact Subalgebra.algebraMap_mem _ a
    | add p q hp hq => exact (map_add (pathEval h x) p q).symm ▸ add_mem hp hq
    | mul_X p v hp =>
      show pathEval h x (p * X v) ∈ _
      rw [map_mul]
      refine mul_mem hp ?_
      rw [pathEval, aeval_X]
      exact pathVar_mem_pathPolynomials _ _
  · rintro _ ⟨⟨r, p, j⟩, rfl⟩
    by_cases hr : r < w.length + 1
    · by_cases hp : p < (regionLabels n w l r).length
      · by_cases hj : j < (regionLabels n w l r)[p]
        · exact ⟨X ⟨Sum.inr ⟨⟨r, hr⟩, ⟨p, hp⟩⟩, ⟨j, hj⟩⟩, aeval_X _ _⟩
        · refine ⟨0, (map_zero _).trans (funext fun s => (elemOn_eq_zero _ _ ?_).symm)⟩
          have := card_pathColouring h s.2 (Sum.inr ⟨⟨r, hr⟩, ⟨p, hp⟩⟩)
          simp only [pathColouring, segmentPlace, segmentLabel, Sum.elim_inr,
            Fin.getElem_fin] at this
          simp only at this ⊢
          omega
      · refine ⟨0, (map_zero _).trans (funext fun s => (elemOn_eq_zero _ _ ?_).symm)⟩
        obtain ⟨⟨_, e, hc⟩, -⟩ := disjointOk_getD h s.2 ⟨r, hr⟩
        cases e
        show ((s.1.getD r []).getD p ∅).card < j + 1
        rw [List.getD_eq_default _ _ (by
          have := congrArg List.length hc
          simp only [List.length_map] at this
          omega)]
        simp
    · refine ⟨0, (map_zero _).trans (funext fun s => (elemOn_eq_zero _ _ ?_).symm)⟩
      obtain ⟨_, _, -, hp⟩ := s.2
      rw [List.getD_eq_default (l := s.1) _ (by rw [hp.length_eq]; omega)]
      simp

/-- **The kernel is the ideal of the rows.** -/
theorem pathEval_eq_zero_iff [CharZero k] {x : Fin n → K} (hx : AlgebraicIndependent k x)
    (hl : l.sum ≤ n) {f : MvPolynomial (wordWeb h).Var k} :
    pathEval h x f = 0 ↔ f ∈ Ideal.span (Set.range ((wordWeb h).rowRight k)) := by
  have hhead : ∀ v : Fin (wordWeb h).numVertices, (wordWeb h).outs v ≠ [] := fun v =>
    fst_ne_nil_of_mem_wordVertices h _ (List.getElem_mem v.isLt)
  let d : Fin (wordWeb h).numVertices → ℕ := fun v =>
    segmentRank n w l l' (((wordWeb h).outs v).head (hhead v))
  have hout : ∀ v, ∀ g ∈ (wordWeb h).outs v, segmentRank n w l l' g = d v := fun v g hg => by
    obtain ⟨e, he, -⟩ := wordVertices_rank _ (List.getElem_mem v.isLt)
    exact (he g hg).trans (he _ (List.head_mem (hhead v))).symm
  have hin : ∀ v, ∀ g ∈ (wordWeb h).ins v, d v < segmentRank n w l l' g := fun v g hg => by
    obtain ⟨e, he, hlt⟩ := wordVertices_rank _ (List.getElem_mem v.isLt)
    exact (he _ (List.head_mem (hhead v))).trans_lt (hlt g hg)
  obtain ⟨c₁, ⟨⟨_, e, hc₁⟩, hd₁⟩, -⟩ := exists_disjointOk hl
  cases e
  let c₀ : WordSegment n w l l' → Finset (Fin n) := fun g => c₁.getD (segmentPlace g).2 ∅
  have hlen : c₁.length = l.length := by simpa using congrArg List.length hc₁
  have hc₀ : (sourceSegments n w l l').map c₀ = c₁ :=
    List.ext_getElem (by simp [sourceSegments, hlen]) fun i hi hi' => by
      simp only [sourceSegments, List.getElem_map, List.getElem_finRange, c₀, segmentPlace,
        Sum.elim_inl, Fin.val_cast]
      exact List.getD_eq_getElem _ _ hi'
  have hsrcP : ∀ {c : WordSegment n w l l' → Finset (Fin n)},
      (∀ g, (wordWeb h).IsSource g → c g = c₀ g) →
        ((sourceSegments n w l l').map c).Pairwise Disjoint := fun hb => by
    have e := (List.map_congr_left (l := sourceSegments n w l l')
      fun g hg => hb g ((isSource_wordWeb_iff h g).2 hg)).trans hc₀
    exact (congrArg (List.Pairwise Disjoint) e).mpr hd₁
  refine ⟨fun hf => ?_, fun hf => funext fun s => ?_⟩
  · refine ((wordWeb h).mem_span_rowRight_iff (ρ := segmentRank n w l l') (d := d) (c₀ := c₀)
      hx hout hin (fun g hg => ?_) ?_ ?_).2 fun c hb hc => ?_
    · refine (List.map_inj_left (f := Finset.card ∘ c₀) (g := segmentLabel n w l l')).1 ?_ g
        ((isSource_wordWeb_iff h g).1 hg)
      rw [← List.map_map, hc₀, hc₁]
      exact map_sourceSegments.symm
    · intro a ha b hb hab
      replace ha := (isSource_wordWeb_iff h a).1 ha
      replace hb := (isSource_wordWeb_iff h b).1 hb
      have := hsrcP (c := c₀) fun _ _ => rfl
      rw [List.pairwise_map] at this
      exact this.forall ha hb hab
    · intro c v hb hv
      refine pairwise_disjoint_ins h (hsrcP hb) (List.getElem_mem v.isLt) fun p hp hr => ?_
      obtain ⟨u, rfl⟩ := List.get_of_mem hp
      exact (hv u (hr _ (List.head_mem (hhead u)) _ (List.head_mem (hhead v)))).2
    · have hcard : ∀ g, (c g).card = segmentLabel n w l l' g := fun g => by
        by_cases hg : g ∈ sourceSegments n w l l'
        · rw [hb g ((isSource_wordWeb_iff h g).2 hg)]
          refine (List.map_inj_left (f := Finset.card ∘ c₀) (g := segmentLabel n w l l')).1
            ?_ g hg
          rw [← List.map_map, hc₀, hc₁]
          exact map_sourceSegments.symm
        · obtain ⟨u, hu⟩ := (wordWeb h).exists_mem_outs (mt (isSource_wordWeb_iff h g).1 hg)
          exact (hc u).1 g hu
      obtain ⟨hs, he⟩ := regionList_mem_disjointStates h (hsrcP hb) hcard fun p hp => by
        obtain ⟨u, rfl⟩ := List.get_of_mem hp
        exact (hc u).2
      have := pathEval_apply h x f ⟨_, hs⟩
      rw [hf, he] at this
      exact this.symm
  · rw [pathEval_apply, Pi.zero_apply]
    have hcol := isColouredAt_pathColouring h s.2
    induction hf using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨r, rfl⟩ := hg
      refine (wordWeb h).aeval_colourPoint_rowRight _ hcol (card_pathColouring h s.2)
        (fun v => ?_) r
      refine pairwise_disjoint_ins h ?_ (List.getElem_mem v.isLt) fun p hp _ => ?_
      · rw [map_pathColouring_sourceSegments h s.2]
        exact (disjointOk_getD h s.2 (Fin.last w.length)).2
      · obtain ⟨u, rfl⟩ := List.get_of_mem hp
        exact (hcol u).2
    | zero => exact map_zero _
    | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | smul a b _ hb => rw [smul_eq_mul, map_mul, hb, mul_zero]

end FoamCat.SymModel

end
