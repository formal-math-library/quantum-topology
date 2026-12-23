/-
The marked web and the matrix factorization of a word of trivalent vertices.
-/
import Canon.Lemmas.FoamCategories.Comparison.MarkedWebRows
import Canon.Lemmas.FoamCategories.FoamCalculus.Words

/-!
# The factorization of a web word

A word of vertices from the labels `l` to the labels `l'` cuts the plane into regions, counted
from the left as in the paths of the colouring model.  The segments of its marked web are the
places of the regions, with one mark between the first region and the target and one between the
last region and the source, so that the two ends are the boundary.  All these webs have one
potential, their rows are exact, and in characteristic zero a label above `N` in one region makes
the factorization contractible.

## Main definitions

* `FoamCat.regionLabels`: the labels of the regions of a word.
* `FoamCat.wordWeb`: the marked web of a word.
* `FoamCat.endPotential`: the power sums of the target minus those of the source.
* `FoamCat.wordStabilisation`: its factorization over the ring of the two ends.

## Main results

* `FoamCat.sum_rowLeft_mul_rowRight_wordWeb`: the potential.
* `FoamCat.isExact_rowRight_wordWeb`: exactness.
* `FoamCat.subsingleton_homology_wordStabilisation`: a label above `N` kills the homology.
-/

open PresentedBicategory MvPolynomial

noncomputable section

namespace FoamCat

variable {α β : Type*}

/-- Each element of a list by itself. -/
def singletons (l : List α) : List (List α) :=
  l.map fun a => [a]

/-- Each element by itself except the pair at the place `p`. -/
def pairAt (p : ℕ) (l : List α) : List (List α) :=
  singletons (l.take p) ++ (l.drop p).take 2 :: singletons (l.drop (p + 2))

/-- The groups of the edges that leave the vertices of a layer. -/
def stepOuts : WebStep → List α → List (List α)
  | .merge _, l => singletons l
  | .split p _, l => pairAt p l

/-- The groups of the edges that enter the vertices of a layer. -/
def stepIns : WebStep → List α → List (List α)
  | .merge p, l => pairAt p l
  | .split _ _, l => singletons l

/-- Singletons flatten to the list. -/
theorem flatten_singletons (l : List α) : (singletons l).flatten = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simpa [singletons] using ih

/-- The groups around a pair flatten to the list. -/
theorem flatten_pairAt (p : ℕ) (l : List α) : (pairAt p l).flatten = l := by
  rw [pairAt, List.flatten_append, List.flatten_cons, flatten_singletons, flatten_singletons,
    ← List.append_assoc, ← List.drop_drop, List.append_assoc, List.take_append_drop,
    List.take_append_drop]

/-- The groups leaving a layer flatten to the list. -/
theorem flatten_stepOuts : ∀ (s : WebStep) (l : List α), (stepOuts s l).flatten = l
  | .merge _, l => flatten_singletons l
  | .split p _, l => flatten_pairAt p l

/-- The groups entering a layer flatten to the list. -/
theorem flatten_stepIns : ∀ (s : WebStep) (l : List α), (stepIns s l).flatten = l
  | .merge p, l => flatten_pairAt p l
  | .split _ _, l => flatten_singletons l

/-- A list of lists of groups flattens group by group. -/
theorem flatten_flatMap (L : List α) (f : α → List (List β)) :
    (L.flatMap f).flatten = L.flatMap fun a => (f a).flatten := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [ih]

/-- Singletons commute with maps. -/
theorem map_singletons (f : α → β) (l : List α) :
    (singletons l).map (List.map f) = singletons (l.map f) := by
  simp [singletons]

/-- The groups around a pair commute with maps. -/
theorem map_pairAt (f : α → β) (p : ℕ) (l : List α) :
    (pairAt p l).map (List.map f) = pairAt p (l.map f) := by
  simp [pairAt, map_singletons, List.map_take, List.map_drop]

/-- The groups leaving a layer commute with maps. -/
theorem map_stepOuts (f : α → β) :
    ∀ (s : WebStep) (l : List α), (stepOuts s l).map (List.map f) = stepOuts s (l.map f)
  | .merge _, l => map_singletons f l
  | .split p _, l => map_pairAt f p l

/-- The groups entering a layer commute with maps. -/
theorem map_stepIns (f : α → β) :
    ∀ (s : WebStep) (l : List α), (stepIns s l).map (List.map f) = stepIns s (l.map f)
  | .merge p, l => map_pairAt f p l
  | .split _ _, l => map_singletons f l

/-- The sums of singletons. -/
theorem map_sum_singletons (l : List ℕ) : (singletons l).map List.sum = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simpa [singletons] using ih

/-- A merge adds the pair at its place. -/
theorem map_sum_pairAt_of_merge {M : ℕ} : ∀ {p : ℕ} {l l' : List ℕ},
    WebStep.mergeLabels M p l = some l' → (pairAt p l).map List.sum = l'
  | 0, a :: b :: r, l', h => by
    simp only [WebStep.mergeLabels] at h
    split_ifs at h
    cases h
    simpa [pairAt, singletons] using map_sum_singletons r
  | p + 1, a :: r, l', h => by
    simp only [WebStep.mergeLabels, Option.map_eq_some_iff] at h
    obtain ⟨r', hr, rfl⟩ := h
    simpa [pairAt, singletons] using map_sum_pairAt_of_merge hr
  | 0, [], l', h => by simp [WebStep.mergeLabels] at h
  | 0, [_], l', h => by simp [WebStep.mergeLabels] at h
  | _ + 1, [], l', h => by simp [WebStep.mergeLabels] at h

/-- A split divides the label at its place. -/
theorem map_sum_pairAt_of_split {a : ℕ} : ∀ {p : ℕ} {l l' : List ℕ},
    WebStep.splitLabels a p l = some l' → (pairAt p l').map List.sum = l
  | 0, c :: r, l', h => by
    simp only [WebStep.splitLabels] at h
    split_ifs at h with hc
    cases h
    simp only [pairAt, singletons, List.take_zero, List.map_nil, List.nil_append, List.drop_zero,
      List.map_cons, List.take_succ_cons, List.drop_succ_cons]
    refine congrArg₂ List.cons (by simp; omega) ?_
    simpa [singletons] using map_sum_singletons r
  | p + 1, b :: r, l', h => by
    simp only [WebStep.splitLabels, Option.map_eq_some_iff] at h
    obtain ⟨r', hr, rfl⟩ := h
    simpa [pairAt, singletons] using map_sum_pairAt_of_split hr
  | 0, [], l', h => by simp [WebStep.splitLabels] at h
  | _ + 1, [], l', h => by simp [WebStep.splitLabels] at h

/-- **At every vertex of a layer the labels are balanced.** -/
theorem map_sum_stepOuts {M : ℕ} {s : WebStep} {l l' : List ℕ} (h : s.apply M l = some l') :
    (stepOuts s l').map List.sum = (stepIns s l).map List.sum := by
  cases s with
  | merge p => exact (map_sum_singletons l').trans (map_sum_pairAt_of_merge h).symm
  | split p a => exact (map_sum_pairAt_of_split h).trans (map_sum_singletons l).symm

/-- A merge needs two labels at its place. -/
theorem lt_length_of_mergeLabels {M : ℕ} : ∀ {p : ℕ} {l l' : List ℕ},
    WebStep.mergeLabels M p l = some l' → p + 1 < l.length
  | 0, _ :: _ :: _, _, _ => by simp
  | p + 1, a :: r, l', h => by
    simp only [WebStep.mergeLabels, Option.map_eq_some_iff] at h
    obtain ⟨r', hr, -⟩ := h
    simpa using lt_length_of_mergeLabels hr
  | 0, [], l', h => by simp [WebStep.mergeLabels] at h
  | 0, [_], l', h => by simp [WebStep.mergeLabels] at h
  | _ + 1, [], l', h => by simp [WebStep.mergeLabels] at h

/-- A split leaves a label at its place. -/
theorem lt_length_of_splitLabels {a : ℕ} : ∀ {p : ℕ} {l l' : List ℕ},
    WebStep.splitLabels a p l = some l' → p < l'.length
  | 0, c :: r, l', h => by
    simp only [WebStep.splitLabels] at h
    split_ifs at h
    cases h
    simp
  | p + 1, b :: r, l', h => by
    simp only [WebStep.splitLabels, Option.map_eq_some_iff] at h
    obtain ⟨r', hr, rfl⟩ := h
    simpa using lt_length_of_splitLabels hr
  | 0, [], l', h => by simp [WebStep.splitLabels] at h
  | _ + 1, [], l', h => by simp [WebStep.splitLabels] at h

/-- The labels of the `r`-th region of a word out of `l`, counted from the left. -/
def regionLabels (M : ℕ) (w : List WebStep) (l : List ℕ) (r : ℕ) : List ℕ :=
  (wordAct (webAct M) (w.drop r) (some l)).getD []

variable {M : ℕ} {w : List WebStep} {l l' : List ℕ}

/-- The first region has the labels of the target. -/
theorem regionLabels_zero (h : wordAct (webAct M) w (some l) = some l') :
    regionLabels M w l 0 = l' := by
  simp [regionLabels, h]

/-- The last region has the labels of the source. -/
theorem regionLabels_length : regionLabels M w l w.length = l := by
  simp [regionLabels]

/-- The regions of a word with labels have labels. -/
theorem wordAct_drop_eq_some (h : wordAct (webAct M) w (some l) = some l') (r : ℕ) :
    wordAct (webAct M) (w.drop r) (some l) = some (regionLabels M w l r) := by
  rw [regionLabels]
  cases e : wordAct (webAct M) (w.drop r) (some l) with
  | some x => rfl
  | none =>
    rw [← List.take_append_drop r w, PresentedBicategory.wordAct_append, e,
      wordAct_webAct_none] at h
    cases h

/-- Neighbouring regions differ by their vertex. -/
theorem apply_regionLabels (h : wordAct (webAct M) w (some l) = some l') (i : Fin w.length) :
    (w[(i : ℕ)]).apply M (regionLabels M w l (i + 1)) = some (regionLabels M w l i) := by
  have h₁ := wordAct_drop_eq_some h i
  rw [List.drop_eq_getElem_cons i.isLt] at h₁
  rw [← h₁]
  show _ = webAct M (w[(i : ℕ)]) (wordAct (webAct M) (w.drop (i + 1)) (some l))
  rw [wordAct_drop_eq_some h (i + 1)]
  rfl

/-- The colours of the boundary of a word: the source, then the target. -/
def endColour (l l' : List ℕ) : Fin l.length ⊕ Fin l'.length → ℕ :=
  Sum.elim (fun i => l[i]) fun i => l'[i]

/-- The places of the regions of a word. -/
abbrev RegionPlace (M : ℕ) (w : List WebStep) (l : List ℕ) : Type :=
  Σ r : Fin (w.length + 1), Fin (regionLabels M w l r).length

variable (M w l l')

/-- The segments of the web of a word. -/
abbrev WordSegment : Type :=
  (Fin l.length ⊕ Fin l'.length) ⊕ RegionPlace M w l

/-- The colour of a segment of the web of a word. -/
def segmentLabel : WordSegment M w l l' → ℕ :=
  Sum.elim (endColour l l') fun x => (regionLabels M w l x.1)[x.2]

/-- The segments of a region. -/
def regionSegments (r : Fin (w.length + 1)) : List (WordSegment M w l l') :=
  (List.finRange _).map fun p => Sum.inr ⟨r, p⟩

/-- The segments of the source. -/
def sourceSegments : List (WordSegment M w l l') :=
  (List.finRange l.length).map fun i => Sum.inl (Sum.inl i)

/-- The segments of the target. -/
def targetSegments : List (WordSegment M w l l') :=
  (List.finRange l'.length).map fun i => Sum.inl (Sum.inr i)

/-- The vertices of the web of a word, as the segments leaving and entering each: the marks at
the target, the vertices layer by layer, the marks at the source. -/
def wordVertices : List (List (WordSegment M w l l') × List (WordSegment M w l l')) :=
  (singletons (targetSegments M w l l')).zip (singletons (regionSegments M w l l' 0)) ++
    (List.finRange w.length).flatMap (fun i =>
      (stepOuts w[i] (regionSegments M w l l' i.castSucc)).zip
      (stepIns w[i] (regionSegments M w l l' i.succ))) ++
    (singletons (regionSegments M w l l' (Fin.last w.length))).zip
      (singletons (sourceSegments M w l l'))

/-- The rank of a segment: its distance from the target. -/
def segmentRank : WordSegment M w l l' → ℕ :=
  Sum.elim (Sum.elim (fun _ => w.length + 2) fun _ => 0) fun x => x.1 + 1

variable {M w l l'}

/-- The colours of the segments of a region. -/
theorem map_regionSegments (r : Fin (w.length + 1)) :
    (regionSegments M w l l' r).map (segmentLabel M w l l') = regionLabels M w l r := by
  rw [regionSegments, List.map_map]
  exact List.ext_getElem (by simp) fun i _ _ => by simp [segmentLabel, endColour]

/-- The colours of the segments of the source. -/
theorem map_sourceSegments :
    (sourceSegments M w l l').map (segmentLabel M w l l') = l := by
  rw [sourceSegments, List.map_map]
  exact List.ext_getElem (by simp) fun i _ _ => by simp [segmentLabel, endColour]

/-- The colours of the segments of the target. -/
theorem map_targetSegments :
    (targetSegments M w l l').map (segmentLabel M w l l') = l' := by
  rw [targetSegments, List.map_map]
  exact List.ext_getElem (by simp) fun i _ _ => by simp [segmentLabel, endColour]

/-- Lists with equal images have equal images along their pairs. -/
theorem eq_of_mem_zip {γ : Type*} {f : α → γ} {g : β → γ} :
    ∀ {X : List α} {Y : List β}, X.map f = Y.map g → ∀ p ∈ X.zip Y, f p.1 = g p.2
  | [], _, _, p, hp => by simp at hp
  | _ :: _, [], _, p, hp => by simp at hp
  | a :: X, b :: Y, h, p, hp => by
    simp only [List.map_cons, List.cons.injEq] at h
    rcases List.mem_cons.1 hp with rfl | hp
    · exact h.1
    · exact eq_of_mem_zip h.2 p hp

variable (h : wordAct (webAct M) w (some l) = some l')
include h

/-- The groups of a layer have the same sums. -/
theorem map_sum_layer (i : Fin w.length) :
    (stepOuts w[i] (regionSegments M w l l' i.castSucc)).map
        (fun x => (x.map (segmentLabel M w l l')).sum) =
      (stepIns w[i] (regionSegments M w l l' i.succ)).map
        (fun x => (x.map (segmentLabel M w l l')).sum) := by
  have e : (fun x : List (WordSegment M w l l') => (x.map (segmentLabel M w l l')).sum) =
      List.sum ∘ List.map (segmentLabel M w l l') := rfl
  rw [e, ← List.map_map, ← List.map_map, map_stepOuts, map_stepIns, map_regionSegments,
    map_regionSegments]
  exact map_sum_stepOuts (apply_regionLabels h i)

/-- The target and the first region have the same sums. -/
theorem map_sum_targetMarks :
    (singletons (targetSegments M w l l')).map (fun x => (x.map (segmentLabel M w l l')).sum) =
      (singletons (regionSegments M w l l' 0)).map
        (fun x => (x.map (segmentLabel M w l l')).sum) := by
  have e : (fun x : List (WordSegment M w l l') => (x.map (segmentLabel M w l l')).sum) =
      List.sum ∘ List.map (segmentLabel M w l l') := rfl
  rw [e, ← List.map_map, ← List.map_map, map_singletons, map_singletons, map_targetSegments,
    map_regionSegments]
  exact congrArg (fun x => (singletons x).map List.sum) (regionLabels_zero h).symm

omit h in
/-- The last region and the source have the same sums. -/
theorem map_sum_sourceMarks :
    (singletons (regionSegments M w l l' (Fin.last w.length))).map
        (fun x => (x.map (segmentLabel M w l l')).sum) =
      (singletons (sourceSegments M w l l')).map
        (fun x => (x.map (segmentLabel M w l l')).sum) := by
  have e : (fun x : List (WordSegment M w l l') => (x.map (segmentLabel M w l l')).sum) =
      List.sum ∘ List.map (segmentLabel M w l l') := rfl
  rw [e, ← List.map_map, ← List.map_map, map_singletons, map_singletons, map_sourceSegments,
    map_regionSegments]
  exact congrArg (fun x => (singletons x).map List.sum) regionLabels_length

/-- The vertices are balanced. -/
theorem wordVertices_balanced : ∀ p ∈ wordVertices M w l l',
    (p.1.map (segmentLabel M w l l')).sum = (p.2.map (segmentLabel M w l l')).sum := by
  intro p hp
  simp only [wordVertices, List.mem_append, List.mem_flatMap] at hp
  rcases hp with (hp | ⟨i, -, hp⟩) | hp
  · exact eq_of_mem_zip (map_sum_targetMarks h) p hp
  · exact eq_of_mem_zip (map_sum_layer h i) p hp
  · exact eq_of_mem_zip map_sum_sourceMarks p hp

/-- No vertex is empty on either side. -/
theorem wordVertices_ne_nil : ∀ p ∈ wordVertices M w l l', p.1 ≠ [] ∧ p.2 ≠ [] := by
  have hpair : ∀ {γ : Type} {q : ℕ} {X : List γ}, q < X.length → ∀ g ∈ pairAt q X, g ≠ [] := by
    intro γ q X hq g hg
    simp only [pairAt, singletons, List.mem_append, List.mem_map, List.mem_cons] at hg
    rcases hg with ⟨a, -, rfl⟩ | rfl | ⟨a, -, rfl⟩
    · exact List.cons_ne_nil a []
    · rw [List.drop_eq_getElem_cons hq, List.take_succ_cons]
      exact List.cons_ne_nil _ _
    · exact List.cons_ne_nil a []
  have hone : ∀ {γ : Type} {X : List γ}, ∀ g ∈ singletons X, g ≠ [] := by
    intro γ X g hg
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hg
    exact List.cons_ne_nil a []
  rintro ⟨g, g'⟩ hp
  simp only [wordVertices, List.mem_append, List.mem_flatMap] at hp
  rcases hp with (hp | ⟨i, -, hp⟩) | hp
  · exact ⟨hone _ (List.of_mem_zip hp).1, hone _ (List.of_mem_zip hp).2⟩
  · obtain ⟨ho, hi⟩ := List.of_mem_zip hp
    have hlen : ∀ r : Fin (w.length + 1), (regionSegments M w l l' r).length =
        (regionLabels M w l r).length := fun r => by simp [regionSegments]
    have ha := apply_regionLabels h i
    simp only [Fin.getElem_fin] at ho hi
    generalize w[(i : ℕ)] = st at ho hi ha
    cases st with
    | merge q =>
      refine ⟨hone _ ho, hpair ?_ _ hi⟩
      rw [hlen]
      exact (Nat.lt_succ_self q).trans (lt_length_of_mergeLabels ha)
    | split q a =>
      refine ⟨hpair ?_ _ ho, hone _ hi⟩
      rw [hlen]
      exact lt_length_of_splitLabels ha
  · exact ⟨hone _ (List.of_mem_zip hp).1, hone _ (List.of_mem_zip hp).2⟩

/-- The segments leaving the vertices: the target and all the regions. -/
theorem flatten_fst_wordVertices :
    ((wordVertices M w l l').map Prod.fst).flatten =
      targetSegments M w l l' ++ (List.finRange (w.length + 1)).flatMap
        (regionSegments M w l l') := by
  have hlen : ∀ i : Fin w.length,
      ((stepOuts w[i] (regionSegments M w l l' i.castSucc)).zip
        (stepIns w[i] (regionSegments M w l l' i.succ))).map Prod.fst =
      stepOuts w[i] (regionSegments M w l l' i.castSucc) := fun i =>
    List.map_fst_zip (le_of_eq (by simpa using congrArg List.length (map_sum_layer h i)))
  rw [wordVertices, List.map_append, List.map_append, List.map_flatMap,
    List.map_fst_zip (le_of_eq (by simpa using congrArg List.length (map_sum_targetMarks h))),
    List.map_fst_zip (le_of_eq (by
      simpa using congrArg List.length (map_sum_sourceMarks (M := M) (w := w) (l' := l')))),
    List.flatten_append, List.flatten_append, flatten_singletons, flatten_singletons,
    flatten_flatMap, List.flatMap_congr (fun i _ =>
      (congrArg List.flatten (hlen i)).trans (flatten_stepOuts _ _))]
  simp [List.finRange_succ_last, List.flatMap_map]

/-- The segments entering the vertices: all the regions and the source. -/
theorem flatten_snd_wordVertices :
    ((wordVertices M w l l').map Prod.snd).flatten =
      (List.finRange (w.length + 1)).flatMap (regionSegments M w l l') ++
        sourceSegments M w l l' := by
  have hlen : ∀ i : Fin w.length,
      ((stepOuts w[i] (regionSegments M w l l' i.castSucc)).zip
        (stepIns w[i] (regionSegments M w l l' i.succ))).map Prod.snd =
      stepIns w[i] (regionSegments M w l l' i.succ) := fun i =>
    List.map_snd_zip (ge_of_eq (by simpa using congrArg List.length (map_sum_layer h i)))
  rw [wordVertices, List.map_append, List.map_append, List.map_flatMap,
    List.map_snd_zip (ge_of_eq (by simpa using congrArg List.length (map_sum_targetMarks h))),
    List.map_snd_zip (ge_of_eq (by
      simpa using congrArg List.length (map_sum_sourceMarks (M := M) (w := w) (l' := l')))),
    List.flatten_append, List.flatten_append, flatten_singletons, flatten_singletons,
    flatten_flatMap, List.flatMap_congr (fun i _ =>
      (congrArg List.flatten (hlen i)).trans (flatten_stepIns _ _))]
  simp [List.finRange_succ, List.flatMap_map]

omit h in
/-- The segments of all the regions are different. -/
theorem nodup_regions : ((List.finRange (w.length + 1)).flatMap
    (regionSegments M w l l')).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun r _ => (List.nodup_finRange _).map fun p q e => ?_, ?_⟩
  · simpa using e
  · refine (List.nodup_finRange _).imp fun {r r'} hne s hs hs' => hne ?_
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hs
    obtain ⟨p', -, e⟩ := List.mem_map.1 hs'
    exact (congrArg Sigma.fst (Sum.inr.inj e)).symm

/-- No segment leaves twice. -/
theorem nodup_fst_wordVertices : ((wordVertices M w l l').map Prod.fst).flatten.Nodup := by
  rw [flatten_fst_wordVertices h]
  refine List.nodup_append.2 ⟨(List.nodup_finRange _).map fun p q e => ?_, nodup_regions,
    fun s hs t ht e => ?_⟩
  · simpa using e
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hs
    obtain ⟨r, -, ht⟩ := List.mem_flatMap.1 (e ▸ ht)
    obtain ⟨p, -, he⟩ := List.mem_map.1 ht
    cases he

/-- No segment enters twice. -/
theorem nodup_snd_wordVertices : ((wordVertices M w l l').map Prod.snd).flatten.Nodup := by
  rw [flatten_snd_wordVertices h]
  refine List.nodup_append.2 ⟨nodup_regions, (List.nodup_finRange _).map fun p q e => ?_,
    fun s hs t ht e => ?_⟩
  · simpa using e
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 ht
    obtain ⟨r, -, hs⟩ := List.mem_flatMap.1 (e ▸ hs)
    obtain ⟨p, -, he⟩ := List.mem_map.1 hs
    cases he

omit h in
/-- The segments entering a vertex are one step further from the target. -/
theorem wordVertices_rank : ∀ p ∈ wordVertices M w l l',
    ∃ d, (∀ s ∈ p.1, segmentRank M w l l' s = d) ∧ ∀ t ∈ p.2, d < segmentRank M w l l' t := by
  intro p hp
  have hz : ∀ {X Y : List (List (WordSegment M w l l'))} {L L' : List (WordSegment M w l l')},
      p ∈ X.zip Y → X.flatten = L → Y.flatten = L' →
        (∀ s ∈ p.1, s ∈ L) ∧ ∀ t ∈ p.2, t ∈ L' := fun hm hX hY => by
    obtain ⟨h₁, h₂⟩ := List.of_mem_zip (a := p.1) (b := p.2) hm
    exact ⟨fun s hs => hX ▸ List.mem_flatten.2 ⟨_, h₁, hs⟩,
      fun t ht => hY ▸ List.mem_flatten.2 ⟨_, h₂, ht⟩⟩
  have hreg : ∀ (r : Fin (w.length + 1)), ∀ s ∈ regionSegments M w l l' r,
      segmentRank M w l l' s = r + 1 := fun r s hs => by
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hs
    rfl
  simp only [wordVertices, List.mem_append, List.mem_flatMap] at hp
  rcases hp with (hp | ⟨i, -, hp⟩) | hp
  · obtain ⟨h₁, h₂⟩ := hz hp (flatten_singletons _) (flatten_singletons _)
    refine ⟨0, fun s hs => ?_, fun t ht => by rw [hreg _ _ (h₂ t ht)]; omega⟩
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 (h₁ s hs)
    rfl
  · obtain ⟨h₁, h₂⟩ := hz hp (flatten_stepOuts _ _) (flatten_stepIns _ _)
    refine ⟨i + 1, fun s hs => hreg _ _ (h₁ s hs), fun t ht => ?_⟩
    rw [hreg _ _ (h₂ t ht), Fin.val_succ]
    omega
  · obtain ⟨h₁, h₂⟩ := hz hp (flatten_singletons _) (flatten_singletons _)
    refine ⟨w.length + 1, fun s hs => hreg _ _ (h₁ s hs), fun t ht => ?_⟩
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 (h₂ t ht)
    show w.length + 1 < w.length + 2
    omega

/-- Every segment inside leaves a vertex and enters one. -/
theorem mem_flatten_regions (x : RegionPlace M w l) :
    Sum.inr x ∈ ((wordVertices M w l l').map Prod.fst).flatten ∧
      Sum.inr x ∈ ((wordVertices M w l l').map Prod.snd).flatten := by
  have hx : Sum.inr x ∈ (List.finRange (w.length + 1)).flatMap (regionSegments M w l l') :=
    List.mem_flatMap.2 ⟨x.1, List.mem_finRange _, List.mem_map.2 ⟨x.2, List.mem_finRange _, rfl⟩⟩
  rw [flatten_fst_wordVertices h, flatten_snd_wordVertices h]
  exact ⟨List.mem_append_right _ hx, List.mem_append_left _ hx⟩

/-- An end leaves a vertex exactly if it does not enter one. -/
theorem mem_flatten_ends (b : Fin l.length ⊕ Fin l'.length) :
    Sum.inl b ∈ ((wordVertices M w l l').map Prod.fst).flatten ↔
      Sum.inl b ∉ ((wordVertices M w l l').map Prod.snd).flatten := by
  rw [flatten_fst_wordVertices h, flatten_snd_wordVertices h]
  rcases b with i | i <;>
    simp [targetSegments, sourceSegments, regionSegments]

/-- **The marked web of a word**: the places of its regions, its vertices, and one mark at every
end. -/
def wordWeb : MarkedWeb (Fin l.length ⊕ Fin l'.length) (endColour l l') where
  Inner := RegionPlace M w l
  colInner x := (regionLabels M w l x.1)[x.2]
  numVertices := (wordVertices M w l l').length
  outs v := (wordVertices M w l l')[(v : ℕ)].1
  ins v := (wordVertices M w l l')[(v : ℕ)].2
  outs_ne_nil v := (wordVertices_ne_nil h _ (List.getElem_mem _)).1
  ins_ne_nil v := (wordVertices_ne_nil h _ (List.getElem_mem _)).2
  balanced v := wordVertices_balanced h _ (List.getElem_mem _)
  outs_nodup := by
    rw [List.ofFn_getElem_eq_map]
    exact nodup_fst_wordVertices h
  ins_nodup := by
    rw [List.ofFn_getElem_eq_map]
    exact nodup_snd_wordVertices h
  inner_mem x := by
    rw [List.ofFn_getElem_eq_map, List.ofFn_getElem_eq_map]
    exact mem_flatten_regions h x
  boundary_mem b := by
    rw [List.ofFn_getElem_eq_map, List.ofFn_getElem_eq_map]
    exact mem_flatten_ends h b

variable {K : Type} [Field K] [CharZero K]

omit h in
/-- The power sums of the target minus those of the source. -/
def endPotential (K : Type*) [CommRing K] (l l' : List ℕ) (N : ℕ) :
    MvPolynomial (Σ b, Fin (endColour l l' b)) K :=
  ∑ i, boundaryPower K (endColour l l') N (Sum.inr i) -
    ∑ i, boundaryPower K (endColour l l') N (Sum.inl i)

/-- **The potential of the web of a word** depends only on the two ends. -/
theorem sum_rowLeft_mul_rowRight_wordWeb (N : ℕ) :
    ∑ r, (wordWeb h).rowLeft K N r * (wordWeb h).rowRight K r =
      (wordWeb h).boundaryInclusion K (endPotential K l l' N) := by
  rw [MarkedWeb.sum_rowLeft_mul_rowRight_eq_flatten]
  have ho : (List.ofFn (wordWeb h).outs).flatten =
      targetSegments M w l l' ++ (List.finRange (w.length + 1)).flatMap
        (regionSegments M w l l') :=
    (congrArg List.flatten (List.ofFn_getElem_eq_map (wordVertices M w l l') Prod.fst)).trans
      (flatten_fst_wordVertices h)
  have hi : (List.ofFn (wordWeb h).ins).flatten =
      (List.finRange (w.length + 1)).flatMap (regionSegments M w l l') ++
        sourceSegments M w l l' :=
    (congrArg List.flatten (List.ofFn_getElem_eq_map (wordVertices M w l l') Prod.snd)).trans
      (flatten_snd_wordVertices h)
  have key : ∀ T R S : List ((Fin l.length ⊕ Fin l'.length) ⊕ (wordWeb h).Inner),
      ((T ++ R).map ((wordWeb h).segmentPower K N)).sum -
        ((R ++ S).map ((wordWeb h).segmentPower K N)).sum =
      (T.map ((wordWeb h).segmentPower K N)).sum - (S.map ((wordWeb h).segmentPower K N)).sum :=
    fun T R S => by simp only [List.map_append, List.sum_append]; ring
  rw [ho, hi]
  refine (key _ _ _).trans ?_
  simp only [endPotential, map_sub, Fin.sum_univ_def, map_list_sum, List.map_map,
    Function.comp_def, MarkedWeb.boundaryInclusion_boundaryPower]
  exact congrArg₂ (· - ·) (congrArg List.sum List.map_map) (congrArg List.sum List.map_map)

/-- **The rows of the web of a word are exact.** -/
theorem isExact_rowRight_wordWeb : Koszul.IsExact ((wordWeb h).rowRight K) := by
  refine (wordWeb h).isExact_of_rank (RingHom.id _) (segmentRank M w l l')
    (fun v s hs t ht => ?_) (fun v s hs t ht => ?_) (fun _ _ _ => Polynomial.map_id) fun s => ?_
  · obtain ⟨d, hd, -⟩ := wordVertices_rank _ (List.getElem_mem v.isLt)
    exact (hd s hs).trans (hd t ht).symm
  · obtain ⟨d, hd, hlt⟩ := wordVertices_rank _ (List.getElem_mem v.isLt)
    exact (hd s hs).symm ▸ hlt t ht
  · rw [Polynomial.map_id]
    exact (wordWeb h).segmentPoly_mem_coeffSub s fun v hv => hv

/-- The factorization of a word over the ring of its two ends. -/
def wordStabilisation (K : Type) [Field K] [CharZero K] (N : ℕ) :
    Koszul.Stabilisation (endPotential K l l' N) :=
  (wordWeb h).stabilisation N (endPotential K l l' N) (isExact_rowRight_wordWeb h)
    (sum_rowLeft_mul_rowRight_wordWeb h N)

/-- A label above `N` in a region gives a vertex of more than `N` strands. -/
theorem exists_lt_size_wordWeb {N : ℕ} (r : Fin (w.length + 1))
    (p : Fin (regionLabels M w l r).length) (hp : N < (regionLabels M w l r)[p]) :
    ∃ v, N < (wordWeb h).size v := by
  obtain ⟨L, hL, hs⟩ := List.mem_flatten.1 ((wordWeb h).inner_mem ⟨r, p⟩).1
  obtain ⟨v, rfl⟩ := List.mem_ofFn.1 hL
  exact ⟨v, lt_of_lt_of_le hp (List.single_le_sum (fun _ _ => Nat.zero_le _) _
    (List.mem_map.2 ⟨_, hs, rfl⟩))⟩

/-- **A label above `N` kills the homology.** -/
theorem subsingleton_homology_wordStabilisation {N : ℕ}
    (J : Ideal (MvPolynomial (Σ b, Fin (endColour l l' b)) K)) (r : Fin (w.length + 1))
    (p : Fin (regionLabels M w l r).length) (hp : N < (regionLabels M w l r)[p]) :
    Subsingleton ((wordStabilisation h K N).homology J) :=
  let ⟨v, hv⟩ := exists_lt_size_wordWeb h r p hp
  (wordWeb h).subsingleton_homology_of_size (isExact_rowRight_wordWeb h)
    (sum_rowLeft_mul_rowRight_wordWeb h N) J v hv

end FoamCat

end
