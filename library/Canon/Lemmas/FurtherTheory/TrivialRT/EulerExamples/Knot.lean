import Canon.Lemmas.DefectTQFT.Bord.IsoComp
import Canon.Lemmas.DefectTQFT.Bord.MapLaws
import Canon.Lemmas.DefectTQFT.Bord.StarEdge
import Canon.Lemmas.DefectTQFT.TrivialRT.BareCircle
import Canon.Lemmas.FurtherTheory.DefectMap.Relabel
import Canon.Lemmas.FurtherTheory.TrivialRT.EulerExamples.LineRegion

/-!
# A closed line in the three-sphere

The edges of a triangle in the boundary of a simplex of dimension four, as a line without sheets.

## Main definitions

* `FurtherTheory.EulerExamples.knotBordism l`: the three-sphere with this line.

## Main results

* `FurtherTheory.EulerExamples.value_knot`: its value is the dimension of the space of the line.
-/

open Finset DefectTQFT DefectTQFT.StratifiedComplex

noncomputable section

namespace FurtherTheory.EulerExamples

/-- One kind of line and one of region. -/
def PlainLabel : Fin 4 → Type 1
  | 0 => PEmpty.{2}
  | 1 => PUnit.{2}
  | 2 => PEmpty.{2}
  | 3 => PUnit.{2}

instance decEqPlainLabel (i : Fin 4) : DecidableEq (PlainLabel i) :=
  match i with
  | 0 => inferInstanceAs (DecidableEq PEmpty.{2})
  | 1 => inferInstanceAs (DecidableEq PUnit.{2})
  | 2 => inferInstanceAs (DecidableEq PEmpty.{2})
  | 3 => inferInstanceAs (DecidableEq PUnit.{2})

/-- The circle around the line. -/
abbrev plainCircle : StratifiedComplex PlainLabel 2 :=
  circleSphere (L := PlainLabel) (n := 0) (fun i => i.elim0) fun _ => PUnit.unit

/-- A line has the region around it. -/
def plainAdjacency : ∀ i : Fin 3, PlainLabel i.castSucc → ℤˣ → Class PlainLabel (i + 1)
  | 0, x, _ => x.elim
  | 1, _, ε => if ε = 1 then .mk plainCircle else .mk plainCircle.reverse
  | 2, x, _ => x.elim

/-- The region. -/
abbrev room : Σ i, PlainLabel i := ⟨3, PUnit.unit⟩

/-- The line. -/
abbrev thread : Σ i, PlainLabel i := ⟨1, PUnit.unit⟩

/-- The signs of the circle. -/
def circleSign (u : Finset ℕ) : ℤˣ :=
  if u.card = 2 ∧ u = {0, 2} then -1 else 1

/-- Two complexes with few vertices that correspond under a renaming are equivalent. -/
theorem equivalent_of_table {n c : ℕ} {L : Fin (n + 1) → Type 1} {P R : StratifiedComplex L c}
    (f : ℕ → ℕ) (U V : Finset ℕ) (hU : P.vertices ⊆ U) (hV : R.vertices ⊆ V)
    (hf : ∀ a ∈ U, ∀ b ∈ U, f a = f b → a = b)
    (h1 : ∀ u ∈ U.powerset, (P.label u).isSome → R.label (u.image f) = P.label u)
    (h2 : ∀ t ∈ V.powerset, (R.label t).isSome →
      ∃ u ∈ U.powerset, (P.label u).isSome ∧ u.image f = t)
    (gP gR : Finset ℕ → ℤˣ) (hgP : ∀ u, P.IsTop u → P.orient u = gP u)
    (hgR : ∀ u, R.IsTop u → R.orient u = gR u)
    (h3 : ∀ u ∈ U.powerset, (P.label u).any (fun x => u.card + c == x.1 + 1) →
      gR (u.image f) = gP u * relabelSign f u) :
    Equivalent P R := by
  have hP : ∀ u ∈ P.faces, u ∈ U.powerset := fun u hu =>
    mem_powerset.2 fun v hv => hU (mem_vertices_of_mem hu hv)
  have hinj : Set.InjOn f P.vertices := fun a ha b hb => hf a (hU ha) b (hU hb)
  have h : R = P.map f := by
    refine eq_map hinj (fun u hu => h1 u (hP u hu) hu)
      (fun t ht => ?_) fun u hu => ?_
    · obtain ⟨u, -, hu, e⟩ := h2 t (mem_powerset.2 fun v hv => hV (mem_vertices_of_mem ht hv)) ht
      exact ⟨u, hu, e⟩
    · have hu' := hu.mem_faces
      obtain ⟨x, hx, hc⟩ := id hu
      have hR : R.IsTop (u.image f) := by
        refine ⟨x, (h1 u (hP u hu') hu').trans hx, ?_⟩
        rwa [card_image_of_injOn (hinj.mono (coe_subset_vertices hu'))]
      rw [hgR _ hR, hgP _ hu, h3 u (hP u hu') (by simp [hx, hc])]
  obtain ⟨e, -⟩ := exists_iso_map P hinj
  exact h ▸ ⟨e⟩

theorem vertices_joinSphere {L : Fin 4 → Type 1} {c : ℕ} {x : Σ i, L i} {o : ℤˣ}
    {S : StratifiedComplex L (x.1 + 1)} {v : ℕ}
    (hv : v ∈ (joinSphere c x o S).vertices) :
    (v % 2 = 0 ∧ v / 2 < x.1 + 1 - c + 1) ∨ (v % 2 = 1 ∧ v / 2 ∈ S.vertices) := by
  have h : (joinLabel c x S {v}).isSome := hv
  simp only [joinLabel] at h
  split_ifs at h with h₁ h₂
  · simp at h
  all_goals simp only [not_or, not_not] at h₁
  all_goals rcases Nat.mod_two_eq_zero_or_one v with hm | hm
  all_goals simp [oddPart, evenPart, filter_singleton, hm] at h h₁ h₂ ⊢
  all_goals first
    | exact Nat.lt_succ_iff.1 (mem_range.1 (h₁.1.1 (mem_singleton_self _)))
    | exact h

theorem vertices_circle {v : ℕ} (hv : v ∈ plainCircle.vertices) : v < 3 := by
  by_contra h
  have h' : (circleLabel (L := PlainLabel) (n := 0) (fun i => i.elim0) (fun _ => PUnit.unit)
      {v}).isSome := hv
  obtain ⟨i, hi, e | e⟩ := (isSome_circleLabel _ _ _).1 h'
  · exact h (by rw [singleton_injective e]; exact hi)
  · have := congrArg Finset.card e
    rw [card_singleton, card_pair] at this
    · omega
    · change i ≠ (i + 1) % 3
      change i < 3 at hi
      omega

theorem vertices_joinCircle {c : ℕ} (hc : 1 ≤ c) {v : ℕ}
    (hv : v ∈ (joinSphere c thread 1 plainCircle).vertices) : v ∈ range 6 := by
  rw [mem_range]
  rcases vertices_joinSphere hv with ⟨h, h'⟩ | ⟨h, h'⟩
  · have : v / 2 < 1 + 1 - c + 1 := h'
    omega
  · have := vertices_circle h'
    omega

theorem orient_circle {u : Finset ℕ} (hu : plainCircle.IsTop u) :
    plainCircle.orient u = circleSign u := by
  have hsub : u ⊆ range 3 := fun v hv => mem_range.2
    (vertices_circle (mem_vertices_of_mem hu.mem_faces hv))
  obtain ⟨x, hx, hc⟩ := id hu
  change circleLabel _ _ u = some x at hx
  refine (if_pos hu).trans ?_
  have hval : ∀ u ∈ (range 3).powerset,
      ((circleLabel (L := PlainLabel) (n := 0) (fun i => i.elim0) (fun _ => PUnit.unit) u).any
        fun x => u.card + 2 == x.1 + 1) →
      (if u = {0, circleSize 0 - 1} then -1 else if u.card = 1 then
        circleVertexSign (L := PlainLabel) (n := 0) (fun i => i.elim0) (u.sup id) else 1) =
        circleSign u := by decide
  exact hval u (mem_powerset.2 hsub) (by simp [hx, hc])

/-- The formula for the sign of a top simplex of a join with the circle. -/
def joinSign (m : ℕ) (o : ℤˣ) (u : Finset ℕ) : ℤˣ :=
  o * (-1) ^ ((range m \ evenPart u).sum id) *
    (if oddPart u = ∅ then 1 else -(circleSign (oddPart u))) *
    shuffleSign ((oddPart u).image (2 * · + 1)) ((evenPart u).image (2 * ·))

theorem orient_joinSphere_circle {c : ℕ} (hc : c ≤ 2) (o : ℤˣ) {u : Finset ℕ}
    (hu : (joinSphere c thread o plainCircle).IsTop u) :
    (joinSphere c thread o plainCircle).orient u = joinSign (1 + 1 - c + 1) o u := by
  refine (if_pos hu).trans ?_
  change _ * (if oddPart u = ∅ then 1 else -(plainCircle.orient (oddPart u))) * _ = _
  unfold joinSign
  by_cases h : oddPart u = ∅
  · simp [h]
  · have hu' := hu
    obtain ⟨x, hx, hx'⟩ := hu'
    have hlab : joinLabel c thread plainCircle u = some x := hx
    simp only [joinLabel] at hlab
    split_ifs at hlab with h1
    have htop : plainCircle.IsTop (oddPart u) := by
      refine ⟨x, hlab, ?_⟩
      have hle := plainCircle.card_le hlab
      simp only [not_or, not_not] at h1
      have he := card_lt_card h1.2.1
      have h2 : u.card ≤ (evenPart u).card + (oddPart u).card :=
        (card_le_card (subset_of_parts subset_rfl subset_rfl)).trans
          ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
      rw [card_range] at he
      change (evenPart u).card < 1 + 1 - c + 1 at he
      omega
    rw [orient_circle htop]
    rfl

theorem orient_link {P : StratifiedComplex PlainLabel 1} {g : Finset ℕ → ℤˣ}
    (hg : ∀ u, P.IsTop u → P.orient u = g u) {v : ℕ} {u : Finset ℕ} (hu : (P.link v).IsTop u) :
    (P.link v).orient u = g (insert v u) * shuffleSign u {v} := by
  refine (if_pos hu).trans ?_
  obtain ⟨x, hx, hc⟩ := hu
  simp only [link] at hx
  split_ifs at hx with h
  rw [hg]
  exact ⟨x, hx, by rw [card_insert_of_notMem fun hv => h (.inl hv)]; omega⟩

theorem vertices_link {n c : ℕ} {L : Fin (n + 1) → Type 1} {P : StratifiedComplex L c} {v w : ℕ}
    (hw : w ∈ (P.link v).vertices) : w ∈ P.vertices := by
  have h : ((P.link v).label {w}).isSome := hw
  simp only [link] at h
  split_ifs at h
  · simp at h
  · exact mem_vertices_of_mem (mem_faces.2 h) (by simp)

/-- The labels of the knot. -/
def plainKnotLabel (s : Finset ℕ) : Option (Σ i, PlainLabel i) :=
  if s ⊆ range 5 ∧ s.Nonempty ∧ s.card ≤ 4 then
    some (if s ⊆ range 3 ∧ s.card ≤ 2 then thread else room)
  else none

/-- The signs: the facets as boundary of the simplex, the edges running around. -/
def knotSign (s : Finset ℕ) : ℤˣ :=
  if s.card = 4 then (-1) ^ (range 5 \ s).sum id else if s = {0, 2} then -1 else 1

/-- The edges of the triangle `012` as a knot in the boundary of the simplex `01234`. -/
def plainKnot : StratifiedComplex PlainLabel 0 where
  label := plainKnotLabel
  label_empty := if_neg fun h => by simpa using h.2.1
  finite_faces := (range 5).powerset.finite_toSet.subset fun s hs => by
    simp only [Set.mem_ofPred_eq, plainKnotLabel] at hs
    by_cases h : s ⊆ range 5 ∧ s.Nonempty ∧ s.card ≤ 4
    · exact mem_powerset.2 h.1
    · simp [if_neg h] at hs
  isSome_of_subset s t hs hts ht := by
    simp only [plainKnotLabel] at hs ⊢
    by_cases h : s ⊆ range 5 ∧ s.Nonempty ∧ s.card ≤ 4
    · rw [if_pos ⟨hts.trans h.1, ht, (card_le_card hts).trans h.2.2⟩]
      rfl
    · simp [if_neg h] at hs
  card_le s x hx := by
    simp only [plainKnotLabel] at hx
    split_ifs at hx with h h1
    · obtain rfl := Option.some_inj.1 hx
      change s.card + 0 ≤ 1 + 1
      omega
    · obtain rfl := Option.some_inj.1 hx
      change s.card + 0 ≤ 3 + 1
      omega
  orient := StratifiedComplex.topOrient plainKnotLabel 0 knotSign
  orient_eq_one := StratifiedComplex.topOrient_eq_one _ _ _

/-- The signs of the boundary of a tetrahedron. -/
def tetraSign (o : ℤˣ) (u : Finset ℕ) : ℤˣ :=
  o * (-1) ^ ((range 4 \ evenPart u).sum id) * (if oddPart u = ∅ then 1 else -1) *
    shuffleSign ((oddPart u).image (2 * · + 1)) ((evenPart u).image (2 * ·))

/-- The vertices of the link of a vertex off the knot, doubled. -/
def roomRenaming (v w : ℕ) : ℕ := if w < v then 2 * w else 2 * (w - 1)

/-- The vertices of the cut link of a vertex of the knot for those of the threaded sphere. -/
def threadRenaming (v w : ℕ) : ℕ :=
  if w = (v + 1) % 3 then 0 else if w = (v + 2) % 3 then 2
  else if w = 8 then 1 else if w = 3 then 5 else 3

/-- The signs of the link of a vertex of the knot, its edge between the neighbours cut at `8`. -/
def cutSign (v : ℕ) (u : Finset ℕ) : ℤˣ :=
  let p := (v + 1) % 3
  let q := (v + 2) % 3
  if 8 ∈ u then
    knotSign (insert v (starParent p q 8 u)) * shuffleSign (starParent p q 8 u) {v} *
      relabelSign (starRenaming p q 8 u) u
  else knotSign (insert v u) * shuffleSign u {v}

theorem orient_link_knot {v : ℕ} {u : Finset ℕ} (hu : (plainKnot.link v).IsTop u) :
    (plainKnot.link v).orient u = knotSign (insert v u) * shuffleSign u {v} := by
  refine (if_pos hu).trans ?_
  obtain ⟨x, hx, hc⟩ := hu
  simp only [link] at hx
  split_ifs at hx with h
  congr 1
  exact if_pos ⟨x, hx, by rw [card_insert_of_notMem fun hv => h (.inl hv)]; omega⟩

theorem vertices_knot {v : ℕ} (hv : v ∈ plainKnot.vertices) : v ∈ range 5 := by
  have h : (plainKnotLabel {v}).isSome := hv
  simp only [plainKnotLabel] at h
  split_ifs at h with h'
  all_goals first
    | exact singleton_subset_iff.1 h'.1
    | simp at h

theorem vertices_link_knot {v w : ℕ} (hw : w ∈ (plainKnot.link v).vertices) :
    w ∈ (range 5).erase v := by
  refine mem_erase.2 ⟨fun e => ?_, vertices_knot (vertices_link hw)⟩
  subst e
  have h : ((plainKnot.link w).label {w}).isSome := hw
  simp [link] at h

theorem isModelledAt_offKnot {v : ℕ} (hv : v ∈ ({3, 4} : Finset ℕ)) :
    IsModelledAt plainAdjacency plainKnot v := by
  let o : ℤˣ := if v = 3 then -1 else 1
  refine ⟨room, o, ?_, by decide, Or.inl ⟨rfl, fun h => absurd h (by decide), ?_⟩⟩
  · change plainKnotLabel {v} = _
    fin_cases hv <;> decide
  let J := joinSphere (0 + 1) room o (StratifiedComplex.empty PlainLabel 4)
  have hJ : ∀ {w}, w ∈ J.vertices → w ∈ ({0, 2, 4, 6} : Finset ℕ) := fun {w} hw => by
    rcases vertices_joinSphere hw with ⟨h, h'⟩ | ⟨-, h'⟩
    · have : w / 2 < 4 := h'
      simp only [mem_insert, mem_singleton]
      omega
    · simp [vertices, mem_faces, StratifiedComplex.empty] at h'
  refine equivalent_of_table (roomRenaming v) ((range 5).erase v) {0, 2, 4, 6}
    (fun w hw => vertices_link_knot hw) (fun w hw => hJ hw) ?_ ?_ ?_
    (fun u => knotSign (insert v u) * shuffleSign u {v}) (tetraSign o)
    (fun u hu => orient_link_knot hu) (fun u hu => if_pos hu) ?_
  all_goals fin_cases hv <;> decide +kernel

theorem isModelledAt_onKnot {v : ℕ} (hv : v ∈ ({0, 1, 2} : Finset ℕ)) :
    IsModelledAt plainAdjacency plainKnot v := by
  refine ⟨thread, 1, ?_, by decide, Or.inr ⟨1, PUnit.unit, 1, plainCircle, rfl, rfl,
    fun h => absurd h (by decide), fun _ => rfl, fun h => absurd h (by decide), ?_⟩⟩
  · change plainKnotLabel {v} = _
    fin_cases hv <;> decide
  let p := (v + 1) % 3
  let q := (v + 2) % 3
  let K := plainKnot.link v
  have hpq : p ≠ q := by simp only [p, q]; omega
  have hw : (8 : ℕ) ∉ K.vertices := fun h =>
    absurd (mem_erase.1 (vertices_link_knot h)).2 (by decide)
  have hedge : ({p, q} : Finset ℕ) ∈ K.faces := by
    refine mem_faces.2 (show ((plainKnot.link v).label {p, q}).isSome from ?_)
    fin_cases hv <;> decide
  refine equivalence_equivalent.trans ⟨isoStarEdge hpq hw hedge⟩ ?_
  have hsub : ∀ {w}, w ∈ (K.starEdge p q 8).vertices → w ∈ insert 8 ((range 5).erase v) :=
    fun {w} hv => by
    have h := mem_vertexFinset.2 hv
    rw [vertexFinset_starEdge hpq hw hedge, mem_insert, mem_vertexFinset] at h
    exact mem_insert.2 (h.imp id vertices_link_knot)
  refine equivalent_of_table (threadRenaming v) (insert 8 ((range 5).erase v)) (range 6)
    (fun w hw => hsub hw) (fun w hw => vertices_joinCircle le_rfl hw) ?_ ?_ ?_
    (cutSign v) (joinSign 2 1) (fun u hu => ?_)
    (fun u hu => orient_joinSphere_circle one_le_two 1 hu) ?_
  case refine_4 =>
    obtain ⟨x, hx, hc⟩ := id hu
    have hx' := hx
    rw [label_starEdge, starLabel] at hx'
    split_ifs at hx' with hpq'
    have hxK : K.label (starParent p q 8 u) = some x := hx'
    have hu' : u ⊆ insert 8 ((range 5).erase v) :=
      fun w hw => hsub (mem_vertices_of_mem hu.mem_faces hw)
    have hcard : ∀ u ∈ (insert 8 ((range 5).erase v)).powerset, ¬ ({p, q} : Finset ℕ) ⊆ u →
        ((K.starEdge p q 8).label u).any (fun x => u.card + 1 == x.1 + 1) →
        (K.label (starParent p q 8 u)).any
          (fun x => (starParent p q 8 u).card + 1 == x.1 + 1) := by
      fin_cases hv <;> decide +kernel
    have htop : K.IsTop (starParent p q 8 u) := by
      refine ⟨x, hxK, ?_⟩
      have := hcard u (mem_powerset.2 hu') hpq' (by rw [hx]; simp [hc])
      rw [hxK] at this
      simpa using this
    by_cases h8 : 8 ∈ u
    · rw [orient_starEdge_of_mem hu h8, orient_link_knot htop]
      exact (if_pos h8).symm
    · rw [orient_starEdge_of_notMem hu h8]
      rw [starParent_of_notMem h8] at htop
      exact (orient_link_knot htop).trans (if_neg h8).symm
  all_goals fin_cases hv <;> decide +kernel

theorem isModelled_plainKnot : ∀ v ∈ plainKnot.vertices, IsModelledAt plainAdjacency plainKnot v :=
  fun v hv => by
  have h := mem_range.1 (vertices_knot hv)
  interval_cases v
  all_goals first
    | exact isModelledAt_onKnot (by decide)
    | exact isModelledAt_offKnot (by decide)

variable {k : Type} [Field k]

/-- The plain labels as labels of the theory: the line has the label `l`. -/
def realise (l : LineMultimodule k) : ∀ i, PlainLabel i → (eulerRTData k).Label i
  | 0, x => x.elim
  | 1, _ => l
  | 2, x => x.elim
  | 3, _ => ULift.up l.bulk

theorem realise_circle {l : LineMultimodule k} (hl : l.size = 0) :
    plainCircle.mapLabel (realise l) = l.lineSphere (P := PEmpty.{2}) := by
  have key {n : ℕ} (hn : n = 0) (a : Fin n → (eulerRTData k).Label 2 × ℤˣ)
      {b b' : ℕ → (eulerRTData k).Label 3} (hb : b' = b) (a' : Fin 0 → _) :
      circleSphere (n := 0) a' b' = circleSphere a b := by
    subst hn hb
    exact congrArg (circleSphere · b') (funext fun i => i.elim0)
  refine (circleSphere_mapLabel _ _ _).trans (key hl _ (funext fun i => ?_) _)
  exact congrArg ULift.up (Eq.symm (dif_neg (c := i < l.size) (by omega)))

theorem class_reverse_lineSphere {l : LineMultimodule k} (hl : l.size = 0) :
    Class.mk (l.lineSphere (P := PEmpty.{2})).reverse = Class.mk l.lineSphere := by
  have h := (realise_circle hl).symm.trans (circleSphere_mapLabel (realise l) _ _)
  exact (congrArg (fun K => Class.mk (StratifiedComplex.reverse K)) h).trans
    ((class_reverse_bareCircle _ _).trans (congrArg Class.mk h.symm))

theorem realise_adjacency {l : LineMultimodule k} (hl : l.size = 0) (i : Fin 3)
    (y : PlainLabel i.castSucc) (ε : ℤˣ) (S : StratifiedComplex PlainLabel (i + 1))
    (h : Class.mk S = plainAdjacency i y ε) :
    Class.mk (S.mapLabel (realise l)) = (eulerRTData k).adjacency i (realise l _ y) ε := by
  match i, y, S, h with
  | 0, y, _, _ => exact y.elim
  | 2, y, _, _ => exact y.elim
  | 1, y, S, h =>
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact (class_mk_eq_mk_iff.2 ((class_mk_eq_mk_iff.1 h).mapLabel _)).trans
        ((congrArg Class.mk (realise_circle hl)).trans (class_reverse_lineSphere hl).symm)
    · refine (class_mk_eq_mk_iff.2 ((class_mk_eq_mk_iff.1 h).mapLabel _)).trans ?_
      change Class.mk (plainCircle.reverse.mapLabel (realise l)) =
        Class.mk (l.lineSphere (P := PEmpty.{2}))
      rw [mapLabel_reverse, realise_circle hl]
      exact class_reverse_lineSphere hl

/-- The edges of the triangle `012` as a line with the label `l` in the boundary of the simplex
`01234`. -/
def knot (l : LineMultimodule k) : StratifiedComplex (eulerRTData k).Label 0 :=
  plainKnot.mapLabel (realise l)

/-- The three-sphere with this line, as a bordism. -/
def knotBordism {l : LineMultimodule k} (hl : l.size = 0) :
    DefectBordism (DefectObj.empty (eulerRTData k)) (DefectObj.empty (eulerRTData k)) where
  complex := knot l
  inMap := id
  outMap := id
  injOn_in := Set.injOn_id _
  injOn_out := Set.injOn_id _
  label_in s hs := absurd hs Bool.false_ne_true
  label_out s hs := absurd hs Bool.false_ne_true
  disjoint_ends := Set.disjoint_left.2 fun _ ⟨_, h, _⟩ => absurd h Bool.false_ne_true
  isModelled v hv _ _ := by
    refine (isModelled_plainKnot v ?_).mapLabel (realise l) (realise_adjacency hl)
    change {v} ∈ (plainKnot.mapLabel (realise l)).faces at hv
    rwa [faces_mapLabel] at hv
  cone_in v hv := absurd hv Bool.false_ne_true
  cone_out v hv := absurd hv Bool.false_ne_true

variable {l : LineMultimodule k}

theorem label_knot (hb : l.bulk = 1) (s : Finset ℕ) :
    (knot l).label s = if s ⊆ range 5 ∧ s.Nonempty ∧ s.card ≤ 4 then
      some (if s ⊆ range 3 ∧ s.card ≤ 2 then ⟨1, l⟩ else ⟨3, EulerRT.plainRegion k⟩) else none := by
  change Option.map _ (plainKnotLabel s) = _
  unfold plainKnotLabel EulerRT.plainRegion
  rw [← hb]
  split_ifs <;> rfl

theorem isLined_knot (hb : l.bulk = 1) : EulerRT.IsLined l (knot l) := fun s x hx => by
  rw [label_knot hb] at hx
  split_ifs at hx
  · exact .inr (Option.some_inj.1 hx).symm
  · exact .inl (Option.some_inj.1 hx).symm

theorem cell_subset (e : LineCell (knot l)) : e.cell ⊆ range 3 := by
  obtain ⟨y, hy, h⟩ := Option.map_eq_some_iff.1 e.label_eq
  change plainKnotLabel e.cell = some y at hy
  simp only [plainKnotLabel] at hy
  split_ifs at hy with _ h'
  · exact h'.1
  · exact absurd (congrArg Sigma.fst (Option.some_inj.1 hy ▸ h)) (by simp)

variable (l) in
/-- The edge of the line opposite to a vertex. -/
def side (i : Fin 3) : LineCell (knot l) :=
  .mk ((range 3).erase i) l (congrArg (Option.map _) (show plainKnotLabel _ = some thread by
    revert i; decide)) (by revert i; decide)

open Ribbonisation

/-- A colouring that is constant on the edges is constant. -/
theorem colouring_eq {a b : EndColouring (DefectObj.empty (eulerRTData k)).complex}
    (c : Colouring (knot l) id id a b) (hc : ∀ e, (c.1.2 e 0 : ℕ) = c.1.2 e 1) (e s) :
    (c.1.2 e s : ℕ) = c.1.2 (side l 2) 0 := by
  have h (e e') (v : ℕ) (hv : v ∈ e.cell) (hv' : v ∈ e'.cell) : (c.1.2 e 0 : ℕ) = c.1.2 e' 0 := by
    obtain ⟨i, hi⟩ := EulerRT.exists_vertex_of_mem e hv
    obtain ⟨j, hj⟩ := EulerRT.exists_vertex_of_mem e' hv'
    have := c.2.2.2.2 e e' i j (hi.trans hj.symm)
    have := hc e
    have := hc e'
    fin_cases i <;> fin_cases j <;> simp_all
  have hv : vertex e 0 ∈ e.cell := orderEmbOfFin_mem _ _ _
  have h₁ : (c.1.2 e s : ℕ) = c.1.2 e 0 := by
    have := hc e
    fin_cases s
    · rfl
    · exact this.symm
  refine h₁.trans ?_
  by_cases h2 : vertex e 0 = 2
  · have hs (i : Fin 3) (v) (h : v ∈ (range 3).erase i) : v ∈ (side l i).cell := h
    exact (h e (side l 0) 2 (h2 ▸ hv) (hs _ _ (by decide))).trans
      (h _ _ 1 (hs _ _ (by decide)) (hs _ _ (by decide)))
  · refine h e (side l 2) _ hv ?_
    exact mem_erase.2 ⟨h2, cell_subset e hv⟩

open Classical in
/-- The value of this bordism is the dimension of the space of the line. -/
theorem value_knot (hl : l.size = 0) (hb : l.bulk = 1)
    {μ ν : EndFraming (DefectObj.empty (eulerRTData k)).complex}
    (d : Framing (knotBordism hl).complex (knotBordism hl).inMap (knotBordism hl).outMap μ ν)
    (f : EndColouring (DefectObj.empty (eulerRTData k)).complex → k) (a) (b) :
    value d f b = l.rank * f a := by
  have hK := isLined_knot hb
  have := hK.isEmpty_surfaceCell
  have hS : IsEmpty (SurfaceCell (DefectObj.empty (eulerRTData k)).complex) :=
    ⟨fun t => nomatch t.label_eq⟩
  have hL : IsEmpty (LineCell (DefectObj.empty (eulerRTData k)).complex) :=
    ⟨fun t => nomatch t.label_eq⟩
  have := finite_endColouring (DefectObj.empty (eulerRTData k)).complex
  let _ := Fintype.ofFinite (EndColouring (DefectObj.empty (eulerRTData k)).complex)
  refine (Finset.sum_eq_single a (fun a' _ h => absurd (Subsingleton.elim a' a) h)
    fun h => absurd (Finset.mem_univ a) h).trans (congrArg (· * f a) ?_)
  have hr (s : {p : Finset ℕ × kˣ // (knot l).label p.1 = some (regionLabel p.2)}) : s.1.2 = 1 := by
    rcases hK _ _ s.2 with h | h
    · exact ULift.up_injective (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
    · exact absurd (congrArg Sigma.fst h) (by simp [regionLabel])
  have : Finite (LineCell (knot l)) := EulerRT.finite_lineCell _
  have : Fintype (Colouring (knot l) id id a b) := Fintype.ofFinite _
  have hl' (e : LineCell (knot l)) : e.label.size = 0 :=
    (congrArg LineMultimodule.size (hK.label_eq e)).trans hl
  have hg (c : Colouring (knot l) id id a b) : ∏ᶠ e : LineCell (knot l), e.label.coord (c.1.2 e 1)
      (e.label.rotation (d.1 e).2 (d.2.1 e) ((List.ofFn fun i => e.label.act i
        ((e.label.sheet i).surface.copairingVec (c.1.1 ⟨((d.1 e).1.number.symm i).1, e.cell,
          ((d.1 e).1.number.symm i).2, e.card_eq⟩))).prod (e.label.vec (c.1.2 e 0)))) =
        if ∀ e, (c.1.2 e 0 : ℕ) = c.1.2 e 1 then 1 else 0 := by
    have h (e) := EulerRT.coord_rotation_of_size_eq_zero (hl' e) (d.1 e).2 (d.2.1 e) (fun i =>
      e.label.act i ((e.label.sheet i).surface.copairingVec (c.1.1 ⟨((d.1 e).1.number.symm i).1,
        e.cell, ((d.1 e).1.number.symm i).2, e.card_eq⟩))) (c.1.2 e 1) (c.1.2 e 0)
    split_ifs with hc
    · exact finprod_eq_one_of_forall_eq_one fun e => (h e).trans (if_pos (Fin.ext (hc e).symm))
    · obtain ⟨e, he⟩ := not_forall.1 hc
      exact finprod_eq_zero _ e ((h e).trans (if_neg fun h => he (congrArg Fin.val h.symm)))
        (Set.toFinite _)
  have hcard : Fintype.card {c : Colouring (knot l) id id a b //
      ∀ e, (c.1.2 e 0 : ℕ) = c.1.2 e 1} = l.rank := by
    have hlr (e : LineCell (knot l)) : l.rank = e.label.rank := by rw [hK.label_eq e]
    refine (Fintype.card_congr (.ofBijective (fun c => c.1.1.2 (side l 2) 0) ⟨fun c c' h => ?_,
      fun i => ⟨⟨⟨(fun q => isEmptyElim q.1, fun e _ => i.cast (hlr e)), isEmptyElim,
        fun _ _ p => isEmptyElim p, fun _ _ p => isEmptyElim p, fun _ _ _ _ _ => rfl⟩,
          fun _ => rfl⟩, rfl⟩⟩)).trans (Fintype.card_fin _)
    refine Subtype.ext (Subtype.ext (Prod.ext (funext fun q => (IsEmpty.false q.1).elim)
      (funext fun e => funext fun s => Fin.ext ?_)))
    exact (colouring_eq c.1 c.2 e s).trans ((congrArg Fin.val h).trans
      (colouring_eq c'.1 c'.2 e s).symm)
  have : IsEmpty (SurfaceCell (knotBordism hl).complex) := hK.isEmpty_surfaceCell
  refine (congrArg₂ (· * ·) (finprod_eq_one_of_forall_eq_one fun s => ?_)
    (finsum_congr fun c => (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·)
      (finprod_of_isEmpty _) (finprod_eq_one_of_forall_eq_one fun q =>
        (IsEmpty.false q.1.1.1).elim)) (finprod_eq_one_of_forall_eq_one fun q =>
          (IsEmpty.false q.1.1).elim)) (hg c)))).trans ?_
  · exact (congrArg (fun u : kˣ => ((u ^ _ : kˣ) : k)) (hr s)).trans (by
      rw [one_zpow, Units.val_one])
  · simp only [one_mul]
    rw [finsum_eq_sum_of_fintype, Finset.sum_boole, ← hcard, Fintype.card_subtype]

end FurtherTheory.EulerExamples
