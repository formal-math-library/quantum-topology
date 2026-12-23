import Canon.Lemmas.FurtherTheory.TrivialRT.EulerExamples.AlgebraSphere
import Canon.Lemmas.FurtherTheory.TrivialRT.EulerExamples.Book
import Mathlib.LinearAlgebra.Trace

/-!
# A disc that ends on a line in the three-sphere

The triangle `012` in the boundary of a simplex of dimension four, as a surface, and the line around
it, which carries a module over the algebra of the surface.

## Main definitions

* `FurtherTheory.EulerExamples.moduleLine`: a module as the label of a line.
* `FurtherTheory.EulerExamples.membraneBordism`: the three-sphere with this disc.

## Main results

* `FurtherTheory.EulerExamples.value_membrane`: its value is the square of the weight of the region
  times the trace of the square of the insertion.
* `FurtherTheory.EulerExamples.exists_membrane`: the same for every line at which one positive sheet
  ends.
-/

open Finset DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.Ribbonisation

noncomputable section

namespace FurtherTheory.EulerExamples

namespace Membrane

/-! ### The disc -/

/-- One kind of line, of surface and of region. -/
def Label : Fin 4 → Type 1
  | 0 => PEmpty.{2}
  | 1 => PUnit.{2}
  | 2 => PUnit.{2}
  | 3 => PUnit.{2}

instance (i : Fin 4) : DecidableEq (Label i) :=
  match i with
  | 0 => inferInstanceAs (DecidableEq PEmpty.{2})
  | 1 => inferInstanceAs (DecidableEq PUnit.{2})
  | 2 => inferInstanceAs (DecidableEq PUnit.{2})
  | 3 => inferInstanceAs (DecidableEq PUnit.{2})

/-- The circle around the line along the positive loop, which meets the surface once. -/
abbrev loop : StratifiedComplex Label 2 :=
  circleSphere (L := Label) (n := 1) (fun _ => (PUnit.unit, 1)) fun _ => PUnit.unit

/-- The sphere around the line, which runs against this loop. -/
abbrev circle : StratifiedComplex Label 2 :=
  circleSphere (L := Label) (n := 1) (fun _ => (PUnit.unit, -1)) fun _ => PUnit.unit

/-- The two points around the surface. -/
abbrev points : StratifiedComplex Label 3 := twoPointSphere (L := Label) PUnit.unit PUnit.unit

/-- The spheres around a line and a surface. -/
def adjacency : ∀ i : Fin 3, Label i.castSucc → ℤˣ → Class Label (i + 1)
  | 0, x, _ => x.elim
  | 1, _, ε => if ε = 1 then .mk circle else .mk circle.reverse
  | 2, _, ε => if ε = 1 then .mk points else .mk points.reverse

/-- The region. -/
abbrev room : Σ i, Label i := ⟨3, PUnit.unit⟩

/-- The surface. -/
abbrev skin : Σ i, Label i := ⟨2, PUnit.unit⟩

/-- The line. -/
abbrev rim : Σ i, Label i := ⟨1, PUnit.unit⟩

/-- The labels of the disc. -/
def label (s : Finset ℕ) : Option (Σ i, Label i) :=
  if s ⊆ range 5 ∧ s.Nonempty ∧ s.card ≤ 4 then
    some (if s = range 3 then skin else if s ⊆ range 3 then rim else room)
  else none

/-- The signs: the facets as boundary of the simplex, the edges of the line running around, and the
triangle so that its sheet at the line is positive. -/
def sign (s : Finset ℕ) : ℤˣ :=
  if s.card = 4 then (-1) ^ (range 5 \ s).sum id else if s = {0, 2} then -1 else 1

/-- The triangle `012` in the boundary of the simplex `01234`. -/
def plain : StratifiedComplex Label 0 where
  label := label
  label_empty := if_neg fun h => by simpa using h.2.1
  finite_faces := (range 5).powerset.finite_toSet.subset fun s hs => by
    simp only [Set.mem_ofPred_eq, label] at hs
    by_cases h : s ⊆ range 5 ∧ s.Nonempty ∧ s.card ≤ 4
    · exact mem_powerset.2 h.1
    · simp [if_neg h] at hs
  isSome_of_subset s t hs hts ht := by
    simp only [label] at hs ⊢
    by_cases h : s ⊆ range 5 ∧ s.Nonempty ∧ s.card ≤ 4
    · rw [if_pos ⟨hts.trans h.1, ht, (card_le_card hts).trans h.2.2⟩]
      rfl
    · simp [if_neg h] at hs
  card_le s x hx := by
    simp only [label] at hx
    split_ifs at hx with h h1 h2
    · obtain rfl := Option.some_inj.1 hx
      exact (congrArg (· + 0) ((congrArg Finset.card h1).trans (card_range 3))).le
    · obtain rfl := Option.some_inj.1 hx
      have := card_lt_card (h2.ssubset_of_ne h1)
      rw [card_range] at this
      change s.card + 0 ≤ 1 + 1
      omega
    · obtain rfl := Option.some_inj.1 hx
      change s.card + 0 ≤ 3 + 1
      omega
  orient := topOrient label 0 sign
  orient_eq_one := topOrient_eq_one _ _ _

/-! ### The links -/

theorem vertices_circle {v : ℕ} (hv : v ∈ circle.vertices) : v < 3 := by
  by_contra h
  have h' : (circleLabel (L := Label) (n := 1) (fun _ => (PUnit.unit, -1)) (fun _ => PUnit.unit)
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
    (hv : v ∈ (joinSphere c rim 1 circle).vertices) : v ∈ range 6 := by
  rw [mem_range]
  rcases vertices_joinSphere hv with ⟨h, h'⟩ | ⟨h, h'⟩
  · have : v / 2 < 1 + 1 - c + 1 := h'
    omega
  · have := vertices_circle h'
    omega

/-- The signs of the circle. -/
def circleSign (u : Finset ℕ) : ℤˣ :=
  if u = {0} ∨ u = {0, 2} then -1 else 1

/-- The signs of a join with the circle. -/
def joinSign (m : ℕ) (o : ℤˣ) (u : Finset ℕ) : ℤˣ :=
  o * (-1) ^ ((range m \ evenPart u).sum id) *
    (if oddPart u = ∅ then 1 else -(circleSign (oddPart u))) *
    shuffleSign ((oddPart u).image (2 * · + 1)) ((evenPart u).image (2 * ·))

theorem orient_circle {u : Finset ℕ} (hu : circle.IsTop u) : circle.orient u = circleSign u := by
  have hsub : u ⊆ range 3 := fun v hv => mem_range.2
    (vertices_circle (mem_vertices_of_mem hu.mem_faces hv))
  refine (if_pos hu).trans ?_
  have hval : ∀ u ∈ (range 3).powerset,
      (if u = {0, circleSize 1 - 1} then -1 else if u.card = 1 then
        circleVertexSign (L := Label) (n := 1) (fun _ => (PUnit.unit, -1)) (u.sup id) else 1 : ℤˣ) =
        circleSign u := by decide
  exact hval u (mem_powerset.2 hsub)

/-- The sphere around the line is the reversed loop. -/
theorem equivalent_loop : Equivalent loop.reverse circle := by
  refine equivalent_of_table (fun v => (3 - v) % 3) (range 3) (range 3)
    (fun v hv => mem_range.2 (vertices_circle hv)) (fun v hv => mem_range.2 (vertices_circle hv))
    ?_ ?_ ?_ (fun u => -(if u = {0, circleSize 1 - 1} then -1 else if u.card = 1 then
      circleVertexSign (L := Label) (n := 1) (fun _ => (PUnit.unit, 1)) (u.sup id) else 1 : ℤˣ))
    circleSign (fun u hu => ?_) (fun u hu => orient_circle hu) ?_
  case refine_4 =>
    rw [orient_reverse (isTop_reverse.1 hu)]
    exact congrArg Neg.neg (if_pos (isTop_reverse.1 hu))
  all_goals decide

theorem orient_joinCircle {o : ℤˣ} {u : Finset ℕ} (hu : (joinSphere 1 rim o circle).IsTop u) :
    (joinSphere 1 rim o circle).orient u = joinSign 2 o u := by
  refine (if_pos hu).trans ?_
  change _ * (if oddPart u = ∅ then 1 else -(circle.orient (oddPart u))) * _ = _
  unfold joinSign
  by_cases h : oddPart u = ∅
  · simp [h]
  obtain ⟨x, hx, hx'⟩ := hu
  have hlab : joinLabel 1 rim circle u = some x := hx
  simp only [joinLabel] at hlab
  split_ifs at hlab with h1
  suffices h : circle.IsTop (oddPart u) by
    rw [orient_circle h]
    rfl
  refine ⟨x, hlab, ?_⟩
  have hle := circle.card_le hlab
  simp only [not_or, not_not] at h1
  have he := card_lt_card h1.2.1
  have h2 : u.card ≤ (evenPart u).card + (oddPart u).card :=
    (card_le_card (subset_of_parts subset_rfl subset_rfl)).trans
      ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
  rw [card_range] at he
  change (evenPart u).card < 2 at he
  change (oddPart u).card + 2 ≤ (x.1 : ℕ) + 1 at hle
  change (oddPart u).card + 2 = (x.1 : ℕ) + 1
  omega

theorem orient_link {v : ℕ} {u : Finset ℕ} (hu : (plain.link v).IsTop u) :
    (plain.link v).orient u = sign (insert v u) * shuffleSign u {v} := by
  refine (if_pos hu).trans ?_
  obtain ⟨x, hx, hc⟩ := hu
  simp only [link] at hx
  split_ifs at hx with h
  congr 1
  exact if_pos ⟨x, hx, by rw [card_insert_of_notMem fun hv => h (.inl hv)]; omega⟩

theorem vertices_plain {v : ℕ} (hv : v ∈ plain.vertices) : v ∈ range 5 := by
  have h : (label {v}).isSome := hv
  simp only [label] at h
  split_ifs at h with h'
  all_goals first
    | exact singleton_subset_iff.1 h'.1
    | simp at h

theorem vertices_link_plain {v w : ℕ} (hw : w ∈ (plain.link v).vertices) :
    w ∈ (range 5).erase v := by
  refine mem_erase.2 ⟨fun e => ?_, vertices_plain (vertices_link hw)⟩
  subst e
  have h : ((plain.link w).label {w}).isSome := hw
  simp [link] at h

theorem isModelledAt_room {v : ℕ} (hv : v ∈ ({3, 4} : Finset ℕ)) :
    IsModelledAt adjacency plain v := by
  let o : ℤˣ := if v = 3 then -1 else 1
  refine ⟨room, o, ?_, by decide, Or.inl ⟨rfl, fun h => absurd h (by decide), ?_⟩⟩
  · change label {v} = _
    fin_cases hv <;> decide
  let J := joinSphere (0 + 1) room o (StratifiedComplex.empty Label 4)
  have hJ : ∀ {w}, w ∈ J.vertices → w ∈ ({0, 2, 4, 6} : Finset ℕ) := fun {w} hw => by
    rcases vertices_joinSphere hw with ⟨h, h'⟩ | ⟨-, h'⟩
    · have : w / 2 < 4 := h'
      simp only [mem_insert, mem_singleton]
      omega
    · simp [vertices, mem_faces, StratifiedComplex.empty] at h'
  refine equivalent_of_table (roomRenaming v) ((range 5).erase v) {0, 2, 4, 6}
    (fun w hw => vertices_link_plain hw) (fun w hw => hJ hw) ?_ ?_ ?_
    (fun u => sign (insert v u) * shuffleSign u {v}) (tetraSign o)
    (fun u hu => orient_link hu) (fun u hu => if_pos hu) ?_
  all_goals fin_cases hv <;> decide +kernel

/-- The signs of the link of a vertex of the line, its edge between the neighbours cut at `8`. -/
def cutSign (v : ℕ) (u : Finset ℕ) : ℤˣ :=
  let p := (v + 1) % 3
  let q := (v + 2) % 3
  if 8 ∈ u then
    sign (insert v (starParent p q 8 u)) * shuffleSign (starParent p q 8 u) {v} *
      relabelSign (starRenaming p q 8 u) u
  else sign (insert v u) * shuffleSign u {v}

theorem isModelledAt_rim {v : ℕ} (hv : v ∈ ({0, 1, 2} : Finset ℕ)) :
    IsModelledAt adjacency plain v := by
  refine ⟨rim, 1, ?_, by decide, Or.inr ⟨1, PUnit.unit, 1, circle, rfl, rfl,
    fun h => absurd h (by decide), fun _ => rfl, fun h => absurd h (by decide), ?_⟩⟩
  · change label {v} = _
    fin_cases hv <;> decide
  let p := (v + 1) % 3
  let q := (v + 2) % 3
  let K := plain.link v
  have hpq : p ≠ q := by simp only [p, q]; omega
  have hw : (8 : ℕ) ∉ K.vertices := fun h =>
    absurd (mem_erase.1 (vertices_link_plain h)).2 (by decide)
  have hedge : ({p, q} : Finset ℕ) ∈ K.faces := by
    refine mem_faces.2 (show ((plain.link v).label {p, q}).isSome from ?_)
    fin_cases hv <;> decide
  refine equivalence_equivalent.trans ⟨isoStarEdge hpq hw hedge⟩ ?_
  have hsub : ∀ {w}, w ∈ (K.starEdge p q 8).vertices → w ∈ insert 8 ((range 5).erase v) :=
    fun {w} hv => by
    have h := mem_vertexFinset.2 hv
    rw [vertexFinset_starEdge hpq hw hedge, mem_insert, mem_vertexFinset] at h
    exact mem_insert.2 (h.imp id vertices_link_plain)
  refine equivalent_of_table (threadRenaming v) (insert 8 ((range 5).erase v)) (range 6)
    (fun w hw => hsub hw) (fun w hw => vertices_joinCircle le_rfl hw) ?_ ?_ ?_
    (cutSign v) (joinSign 2 1) (fun u hu => ?_) (fun u hu => orient_joinCircle hu) ?_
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
    · rw [orient_starEdge_of_mem hu h8, orient_link htop]
      exact (if_pos h8).symm
    · rw [orient_starEdge_of_notMem hu h8]
      rw [starParent_of_notMem h8] at htop
      exact (orient_link htop).trans (if_neg h8).symm
  all_goals fin_cases hv <;> decide +kernel

theorem isModelled_plain : ∀ v ∈ plain.vertices, IsModelledAt adjacency plain v := fun v hv => by
  have h := mem_range.1 (vertices_plain hv)
  interval_cases v
  all_goals first
    | exact isModelledAt_rim (by decide)
    | exact isModelledAt_room (by decide)

end Membrane

variable {k : Type} [Field k] {σ : SurfaceLabel k} (h : σ.source = σ.target) {M : Type}
  [AddCommGroup M] [Module k M] [Module.Finite k M] (ρ : σ.carrier →ₐ[k] Module.End k M)

/-- A module over the algebra of a surface, as the label of a line at which the surface ends. -/
def moduleLine : LineMultimodule k where
  size := 1
  sheet _ := .mk σ 1
  bulk := σ.source
  bulk_eq _ _ := rfl
  after_eq _ := h.symm
  carrier := M
  act _ := ρ.toLinearMap
  act_one _ := map_one ρ
  act_mul _ a b := map_mul ρ a b
  act_comm _ _ h := absurd (Subsingleton.elim _ _) h
  rotate _ _ := .refl _ _
  rotate_eq_refl _ _ _ := rfl
  rotate_add _ _ _ _ _ := rfl
  rotate_act _ _ _ _ _ h _ := by
    obtain rfl := eq_of_heq h
    rfl

/-- Every line at which one positive sheet ends carries a module. -/
theorem exists_eq_moduleLine {l : LineMultimodule k} (hl : l.size = 1)
    (hs : ∀ i, (l.sheet i).sign = 1) :
    ∃ (σ : SurfaceLabel k) (h : σ.source = σ.target) (M : Type) (_ : AddCommGroup M)
      (_ : Module k M) (_ : Module.Finite k M) (ρ : σ.carrier →ₐ[k] Module.End k M),
        l = moduleLine h ρ := by
  obtain ⟨n, sheet, bulk, hb, ha, M, act, h₁, hm, hc, rot, hr₁, hr₂, hr₃⟩ := l
  subst hl
  obtain ⟨σ, rfl⟩ : ∃ σ : SurfaceLabel k, sheet = fun _ => .mk σ 1 :=
    ⟨(sheet 0).surface, funext fun i => by
      rw [Subsingleton.elim i 0]
      exact Prod.ext rfl (hs 0)⟩
  obtain rfl : bulk = σ.source := hb 0 rfl
  obtain rfl : rot = fun _ _ => .refl _ _ := funext fun r => funext fun h =>
    hr₁ r h (Subsingleton.elim _ _)
  obtain ⟨a, rfl⟩ : ∃ a : σ.carrier →ₗ[k] Module.End k M, act = fun _ => a :=
    ⟨act 0, funext fun i => congrArg act (Subsingleton.elim i 0)⟩
  exact ⟨σ, (ha 0).symm, M, _, _, _, .ofLinearMap a (h₁ 0) (hm 0), rfl⟩

namespace Membrane

/-- The labels of the theory: the line carries a module. -/
def realise : ∀ i, Label i → (eulerRTData k).Label i
  | 0, x => x.elim
  | 1, _ => moduleLine h ρ
  | 2, _ => σ
  | 3, _ => ULift.up σ.source

theorem realise_loop :
    loop.mapLabel (realise h ρ) = (moduleLine h ρ).lineSphere (P := PEmpty.{2}) := by
  refine (circleSphere_mapLabel _ _ _).trans (congrArg (circleSphere _) (funext fun i => ?_))
  refine congrArg ULift.up ?_
  split_ifs
  exacts [h, rfl]

theorem class_realise_circle : Class.mk (circle.mapLabel (realise h ρ)) =
    Class.mk ((moduleLine h ρ).lineSphere (P := PEmpty.{2})).reverse :=
  (class_mk_eq_mk_iff.2 (equivalent_loop.mapLabel (realise h ρ))).symm.trans
    ((congrArg Class.mk (mapLabel_reverse _ _)).trans
      (congrArg (fun K => Class.mk (StratifiedComplex.reverse K)) (realise_loop h ρ)))

theorem realise_points : points.mapLabel (realise h ρ) = surfaceSphere (P := PEmpty.{2}) σ :=
  (twoPointSphere_mapLabel _ _ _).trans (congrArg (twoPointSphere _) (congrArg ULift.up h))

theorem realise_adjacency (i : Fin 3) (y : Label i.castSucc) (ε : ℤˣ)
    (S : StratifiedComplex Label (i + 1)) (hS : Class.mk S = adjacency i y ε) :
    Class.mk (S.mapLabel (realise h ρ)) = (eulerRTData k).adjacency i (realise h ρ _ y) ε := by
  match i, y, S, hS with
  | 0, y, _, _ => exact y.elim
  | 1, y, S, hS =>
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact (class_mk_eq_mk_iff.2 ((class_mk_eq_mk_iff.1 hS).mapLabel _)).trans
        (class_realise_circle h ρ)
    · refine (class_mk_eq_mk_iff.2 ((class_mk_eq_mk_iff.1 hS).mapLabel _)).trans ?_
      change Class.mk (circle.reverse.mapLabel (realise h ρ)) =
        Class.mk ((moduleLine h ρ).lineSphere (P := PEmpty.{2}))
      rw [mapLabel_reverse]
      exact (congrArg Class.reverse (class_realise_circle h ρ)).trans
        (congrArg Class.mk (reverse_reverse_eq _))
  | 2, y, S, hS =>
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact (class_mk_eq_mk_iff.2 ((class_mk_eq_mk_iff.1 hS).mapLabel _)).trans
        (congrArg Class.mk (realise_points h ρ))
    · refine (class_mk_eq_mk_iff.2 ((class_mk_eq_mk_iff.1 hS).mapLabel _)).trans ?_
      change Class.mk (points.reverse.mapLabel (realise h ρ)) =
        Class.mk (surfaceSphere (P := PEmpty.{2}) σ).reverse
      rw [mapLabel_reverse, realise_points]
      rfl

end Membrane

/-- The triangle `012` with the label `σ` in the boundary of the simplex `01234`; its edges are a
line that carries a module. -/
def membrane : StratifiedComplex (eulerRTData k).Label 0 :=
  Membrane.plain.mapLabel (Membrane.realise h ρ)

/-- This three-sphere, as a bordism. -/
def membraneBordism :
    DefectBordism (DefectObj.empty (eulerRTData k)) (DefectObj.empty (eulerRTData k)) where
  complex := membrane h ρ
  inMap := id
  outMap := id
  injOn_in := Set.injOn_id _
  injOn_out := Set.injOn_id _
  label_in s hs := absurd hs Bool.false_ne_true
  label_out s hs := absurd hs Bool.false_ne_true
  disjoint_ends := Set.disjoint_left.2 fun _ ⟨_, h, _⟩ => absurd h Bool.false_ne_true
  isModelled v hv _ _ := by
    refine (Membrane.isModelled_plain v ?_).mapLabel (Membrane.realise h ρ)
      (Membrane.realise_adjacency h ρ)
    change {v} ∈ (Membrane.plain.mapLabel (Membrane.realise h ρ)).faces at hv
    rwa [faces_mapLabel] at hv
  cone_in v hv := absurd hv Bool.false_ne_true
  cone_out v hv := absurd hv Bool.false_ne_true

theorem label_membrane (s : Finset ℕ) :
    (membrane h ρ).label s = if s ⊆ range 5 ∧ s.Nonempty ∧ s.card ≤ 4 then
      some (if s = range 3 then ⟨2, σ⟩ else if s ⊆ range 3 then ⟨1, moduleLine h ρ⟩
        else regionLabel σ.source) else none := by
  change Option.map _ (Membrane.label s) = _
  unfold Membrane.label
  split_ifs <;> rfl

namespace Membrane

/-! ### The surface, the line and the region -/

/-- The triangle. -/
def face : SurfaceCell (membrane h ρ) :=
  .mk (range 3) σ ((label_membrane h ρ _).trans ((if_pos (by decide)).trans
    (congrArg some (if_pos rfl)))) (by decide)

theorem eq_of_label {s : Finset ℕ} {τ : SurfaceLabel k}
    (hs : (membrane h ρ).label s = some ⟨2, τ⟩) : s = range 3 ∧ τ = σ := by
  rw [label_membrane] at hs
  split_ifs at hs with h₀ h₁ h₂
  · exact ⟨h₁, (eq_of_heq (Sigma.mk.inj_iff.1 (Option.some_inj.1 hs)).2).symm⟩
  · exact absurd (congrArg Sigma.fst (Option.some_inj.1 hs)) (by simp)
  · exact absurd (congrArg Sigma.fst (Option.some_inj.1 hs)) (by simp [regionLabel])

theorem eq_face (t : SurfaceCell (membrane h ρ)) : t = face h ρ :=
  SurfaceCell.ext_cell (eq_of_label h ρ t.label_eq).1

/-- The edge of the line opposite to a vertex. -/
def side (i : Fin 3) : LineCell (membrane h ρ) :=
  .mk ((range 3).erase i) (moduleLine h ρ) (congrArg (Option.map _)
    (show label _ = some rim by revert i; decide)) (by revert i; decide)

theorem label_eq_of_line (e : LineCell (membrane h ρ)) :
    e.label = moduleLine h ρ ∧ e.cell ⊆ range 3 := by
  have he := e.label_eq
  rw [label_membrane] at he
  split_ifs at he with h₀ h₁ h₂
  · exact absurd (congrArg Sigma.fst (Option.some_inj.1 he)) (by simp)
  · exact ⟨(eq_of_heq (Sigma.mk.inj_iff.1 (Option.some_inj.1 he)).2).symm, h₂⟩
  · exact absurd (congrArg Sigma.fst (Option.some_inj.1 he)) (by simp [regionLabel])

theorem side_bijective : Function.Bijective (side h ρ) := by
  refine ⟨fun i j hij => ?_, fun e => ?_⟩
  · have h' : (range 3).erase (i : ℕ) = (range 3).erase (j : ℕ) := congrArg LineCell.cell hij
    clear hij
    revert i j
    decide
  · have key : ∀ s ∈ (range 3).powerset, s.card = 2 → ∃ i : Fin 3, (range 3).erase (i : ℕ) = s := by
      decide
    obtain ⟨i, hi⟩ := key _ (mem_powerset.2 (label_eq_of_line h ρ e).2) e.card_eq
    exact ⟨i, LineCell.ext_cell hi⟩

/-- The line runs from each vertex to the next one. -/
theorem vertex_side (i : Fin 3) (s : Fin 2) :
    vertex (side h ρ i) s = (i + s.val + 1) % 3 := by
  have ho : (membrane h ρ).orient (side h ρ i).cell = if i = 1 then -1 else 1 := by
    have h : ∀ i : Fin 3, label ((range 3).erase i) = some rim ∧
        ((range 3).erase (i : ℕ)).card + 0 = (1 : ℕ) + 1 ∧
          sign ((range 3).erase i) = if i = 1 then -1 else 1 := by decide +kernel
    exact (if_pos ⟨rim, (h i).1, (h i).2.1⟩).trans (h i).2.2
  have he (s : Fin 2) : (side h ρ i).cell.orderEmbOfFin (side h ρ i).card_eq s = i.succAbove s :=
    have h' : ∀ i : Fin 3, ∀ m : Fin 2, (i.succAbove m : ℕ) ∈ (range 3).erase i := by decide
    (congrFun (orderEmbOfFin_unique (s := (range 3).erase i) (side h ρ i).card_eq
      (f := fun m => (i.succAbove m : ℕ)) (h' i) (Fin.strictMono_succAbove i)) s).symm
  unfold vertex
  rw [he, ho]
  clear ho he
  revert i s
  decide

/-- The insertion at the triangle. -/
theorem insertion_face : ((show Subalgebra.center k σ.carrier from
    insertion (Globe.noEnds k) (face h ρ)) : σ.carrier) = (σ.euler ^ 2 : σ.carrier) := by
  refine (congrArg Subtype.val (if_pos (isMinOn_iff.2 fun t _ => by rw [eq_face h ρ t]))).trans ?_
  have hs : (∑ᶠ s : {s // (∃ τ, (membrane h ρ).label s = some ⟨2, τ⟩) ∧
      ∃ t' : SurfaceCell (membrane h ρ), SurfaceJoined (membrane h ρ) ∅ (face h ρ) t' ∧
        s ⊆ t'.cell}, eulerTerm (Globe.noEnds k) 2 s) = 2 := by
    let _ : Unique {s // (∃ τ, (membrane h ρ).label s = some ⟨2, τ⟩) ∧
        ∃ t' : SurfaceCell (membrane h ρ), SurfaceJoined (membrane h ρ) ∅ (face h ρ) t' ∧
          s ⊆ t'.cell} :=
      { default := ⟨range 3, ⟨σ, (face h ρ).label_eq⟩, face h ρ, .refl, subset_rfl⟩
        uniq := fun s => Subtype.ext (eq_of_label h ρ s.2.1.choose_spec).1 }
    exact (finsum_unique _).trans (Globe.eulerTerm_noEnds 2 _)
  exact congrArg (fun n : ℤ => (((σ.euler ^ n : (Subalgebra.center k σ.carrier)ˣ) :
    Subalgebra.center k σ.carrier) : σ.carrier)) hs

/-- The simplices of the region. -/
def regions : Finset (Finset ℕ) :=
  (range 5).powerset.filter fun s => s.Nonempty ∧ s.card ≤ 4 ∧ ¬ s ⊆ range 3

/-- They are the simplices with the label of the region. -/
def regionEquiv : {s // s ∈ regions} ≃
    {p : Finset ℕ × kˣ // (membrane h ρ).label p.1 = some (regionLabel p.2)} where
  toFun s := ⟨(s.1, σ.source), by
    obtain ⟨hs, h₁, h₂, h₃⟩ := mem_filter.1 s.2
    rw [label_membrane, if_pos ⟨mem_powerset.1 hs, h₁, h₂⟩, if_neg fun h' => h₃ h'.subset,
      if_neg h₃]⟩
  invFun p := ⟨p.1.1, by
    have hp := p.2
    rw [label_membrane] at hp
    split_ifs at hp with h₀ h₁ h₂
    · exact absurd (congrArg Sigma.fst (Option.some_inj.1 hp)) (by simp [regionLabel])
    · exact absurd (congrArg Sigma.fst (Option.some_inj.1 hp)) (by simp [regionLabel])
    · exact mem_filter.2 ⟨mem_powerset.2 h₀.1, h₀.2.1, h₀.2.2, h₂⟩⟩
  right_inv p := Subtype.ext (Prod.ext rfl (by
    have hp := p.2
    rw [label_membrane] at hp
    split_ifs at hp with h₀ h₁ h₂
    · exact absurd (congrArg Sigma.fst (Option.some_inj.1 hp)) (by simp [regionLabel])
    · exact absurd (congrArg Sigma.fst (Option.some_inj.1 hp)) (by simp [regionLabel])
    · exact ULift.up_injective (eq_of_heq (Sigma.mk.inj_iff.1 (Option.some_inj.1 hp)).2)))

/-- The weight of the region. -/
theorem finprod_regions :
    ∏ᶠ s : {p : Finset ℕ × kˣ // (membrane h ρ).label p.1 = some (regionLabel p.2)},
      ((s.1.2 ^ eulerTerm (Globe.noEnds k) 3 s.1.1 : kˣ) : k) = ((σ.source ^ 2 : kˣ) : k) := by
  have hz (x : kˣ) (f : Finset ℕ → ℤ) (S : Finset (Finset ℕ)) :
      ∏ s ∈ S, x ^ f s = x ^ ∑ s ∈ S, f s := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [prod_insert hi, sum_insert hi, ih, zpow_add]
  rw [← finprod_comp_equiv (regionEquiv h ρ), finprod_eq_prod_of_fintype, ← Units.coe_prod]
  refine congrArg Units.val ((prod_coe_sort regions fun s =>
    σ.source ^ eulerTerm (Globe.noEnds k) 3 s).trans ((hz _ _ _).trans ?_))
  rw [← zpow_ofNat σ.source 2]
  refine congrArg (σ.source ^ ·) ((sum_congr rfl fun s _ => Globe.eulerTerm_noEnds 3 s).trans ?_)
  decide +kernel

/-! ### The contraction -/

/-- Three indices. -/
def triple {α : Type*} : (Fin 3 → α) ≃ α × α × α where
  toFun r := (r 0, r 1, r 2)
  invFun x := ![x.1, x.2.1, x.2.2]
  left_inv r := funext fun i => by fin_cases i <;> rfl
  right_inv _ := rfl

/-- The strands of a triangle that end one after the other. -/
theorem sum_face (A : SurfaceAlgebra k) (z : A.carrier) :
    ∑ r : Fin 3 → Fin A.rank, A.frobenius.counit (z * (A.vec (r 0) * A.vec (r 1) * A.vec (r 2))) •
      (A.copairingVec (r 2) * A.copairingVec (r 1) * A.copairingVec (r 0)) = z := by
  have h₁ : ∑ i : Fin A.rank, A.vec i * A.copairingVec i = 1 :=
    (Fin.sum_univ_eq_sum_range (fun i => A.vec i * A.copairingVec i) _).trans
      A.sum_vec_mul_copairingVec
  refine (triple.symm.sum_comp _).symm.trans ?_
  rw [Fintype.sum_prod_type]
  calc _ = ∑ a : Fin A.rank, ∑ b : Fin A.rank,
          z * A.vec a * (A.vec b * A.copairingVec b) * A.copairingVec a := by
        refine sum_congr rfl fun a _ => ?_
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun b _ => ?_
        rw [← mul_assoc, ← sum_counit_smul_copairingVec A (z * A.vec a * A.vec b), sum_mul, sum_mul]
        refine sum_congr rfl fun c _ => ?_
        simp only [smul_mul_assoc, mul_assoc]
        rfl
    _ = ∑ a : Fin A.rank, z * (A.vec a * A.copairingVec a) := by
        refine sum_congr rfl fun a _ => ?_
        rw [← sum_mul, ← mul_sum, h₁, mul_one, mul_assoc]
    _ = z := by rw [← mul_sum, h₁, mul_one]

/-- Three maps around a triangle. -/
theorem sum_loop (x : LineMultimodule k) (T : Fin 3 → Module.End k x.carrier) :
    ∑ m : Fin 3 → Fin x.rank, ∏ i, x.coord (m (i + 2)) (T i (x.vec (m (i + 1)))) =
      LinearMap.trace k _ (T 2 * T 1 * T 0) := by
  let b := Module.finBasis k x.carrier
  rw [LinearMap.trace_eq_matrix_trace k b, LinearMap.toMatrix_mul, LinearMap.toMatrix_mul]
  have hT (i : Fin 3) (p q : Fin x.rank) :
      x.coord p (T i (x.vec q)) = LinearMap.toMatrix b b (T i) p q := by
    rw [LinearMap.toMatrix_apply, LineMultimodule.coord, LineMultimodule.vec, dif_pos p.2,
      dif_pos q.2]
    rfl
  refine (triple.symm.sum_comp _).symm.trans ?_
  simp only [Fin.prod_univ_three, hT, Matrix.trace, Matrix.diag, Matrix.mul_apply, sum_mul,
    Fintype.sum_prod_type]
  have hm (p q r : k) : p * q * r = r * q * p := by ring
  exact sum_comm.trans (sum_congr rfl fun i _ => sum_comm.trans (sum_congr rfl fun j _ =>
    sum_congr rfl fun l _ => hm _ _ _))

variable {h ρ} {a b : EndColouring (DefectObj.empty (eulerRTData k)).complex}

/-- A strand. -/
def strand (i : Fin 3) : Strand (membrane h ρ) :=
  ⟨face h ρ, (range 3).erase i, erase_subset _ _, by revert i; decide⟩

theorem strand_bijective : Function.Bijective (strand : Fin 3 → Strand (membrane h ρ)) := by
  refine ⟨fun i j hij => ?_, fun ⟨t, e, he, hc⟩ => ?_⟩
  · have h' : (range 3).erase (i : ℕ) = (range 3).erase (j : ℕ) := congrArg (fun q => q.2.1) hij
    clear hij
    revert i j
    decide
  · obtain rfl := eq_face h ρ t
    have key : ∀ s ∈ (range 3).powerset, s.card = 2 → ∃ i : Fin 3, (range 3).erase (i : ℕ) = s := by
      decide
    obtain ⟨i, rfl⟩ := key e (mem_powerset.2 he) hc
    exact ⟨i, rfl⟩

/-- The basis indices on the strands and at the vertices. -/
def index (c : Colouring (membrane h ρ) id id a b) :
    (Fin 3 → Fin σ.rank) × (Fin 3 → Fin (moduleLine h ρ).rank) :=
  (fun i => c.1.1 (strand i), fun v => c.1.2 (side h ρ (v + 2)) 0)

theorem vertex_side_zero (v : Fin 3) : vertex (side h ρ (v + 2)) 0 = v := by
  rw [vertex_side]
  revert v
  decide

/-- The index at the end of an edge of the line. -/
theorem val_eq_index (c : Colouring (membrane h ρ) id id a b) (i : Fin 3) (s : Fin 2) :
    (c.1.2 (side h ρ i) s : ℕ) = (index c).2 (i + s.castSucc + 1) := by
  refine c.2.2.2.2 _ _ _ _ ((vertex_side h ρ i s).trans ((vertex_side_zero _).trans ?_).symm)
  revert i s
  decide

theorem index_bijective :
    Function.Bijective (index : Colouring (membrane h ρ) id id a b → _) := by
  let E := Equiv.ofBijective _ (strand_bijective (h := h) (ρ := ρ))
  refine ⟨fun c c' hc => Subtype.ext (Prod.ext (funext fun q => ?_) (funext fun e => funext fun s =>
    Fin.ext ?_)), fun r => ?_⟩
  · obtain ⟨i, rfl⟩ := strand_bijective.2 q
    exact congrFun (congrArg Prod.fst hc) i
  · obtain ⟨i, rfl⟩ := (side_bijective h ρ).2 e
    rw [val_eq_index, val_eq_index, hc]
  · have hv (e : LineCell (membrane h ρ)) (s : Fin 2) : vertex e s < 3 :=
      mem_range.1 ((label_eq_of_line h ρ e).2 (orderEmbOfFin_mem _ _ _))
    refine ⟨⟨(E.piCongrLeft (fun q => Fin q.1.label.rank) r.1, fun e s => (r.2 ⟨_, hv e s⟩).cast
      (congrArg LineMultimodule.rank (label_eq_of_line h ρ e).1.symm)), fun s => isEmptyElim s,
        fun _ _ p => isEmptyElim p, fun _ _ p => isEmptyElim p, fun e e' s s' he => ?_⟩,
          Prod.ext (funext fun i =>
            E.piCongrLeft_apply_apply (fun q => Fin q.1.label.rank) r.1 i) (funext fun v => ?_)⟩
    · exact congrArg (fun v => (r.2 v : ℕ)) (Fin.ext he)
    · exact congrArg r.2 (Fin.ext (vertex_side_zero v))

/-- The factor of the triangle. -/
theorem factor_face (c : Colouring (membrane h ρ) id id a b) :
    (let u := List.ofFn fun m : Fin 3 => (face h ρ).label.vec (c.1.1 ⟨face h ρ,
        (face h ρ).cell.erase ((face h ρ).cell.orderEmbOfFin (face h ρ).card_eq m),
          erase_subset _ _, (card_erase_of_mem (orderEmbOfFin_mem _ _ _)).trans
            (congrArg (· - 1) (face h ρ).card_eq)⟩);
      (face h ρ).label.frobenius.counit (insertion (Globe.noEnds k) (face h ρ) *
        (if (membrane h ρ).orient (face h ρ).cell = 1 then u else u.reverse).prod)) =
      σ.frobenius.counit ((σ.euler ^ 2 : σ.carrier) * (σ.vec ((index c).1 0) *
        σ.vec ((index c).1 1) * σ.vec ((index c).1 2))) := by
  have he (m : Fin 3) : (face h ρ).cell.orderEmbOfFin (face h ρ).card_eq m = m :=
    (congrFun (orderEmbOfFin_unique (s := range 3) (face h ρ).card_eq (f := fun m => (m : ℕ))
      (fun m => mem_range.2 m.2) Fin.val_strictMono) m).symm
  have hv (m : Fin 3) : (⟨face h ρ, (face h ρ).cell.erase ((face h ρ).cell.orderEmbOfFin
      (face h ρ).card_eq m), erase_subset _ _, (card_erase_of_mem (orderEmbOfFin_mem _ _ _)).trans
        (congrArg (· - 1) (face h ρ).card_eq)⟩ : Strand (membrane h ρ)) = strand m :=
    congrArg (Sigma.mk (face h ρ)) (Subtype.ext (congrArg (range 3).erase (he m)))
  have hu : (fun m : Fin 3 => (face h ρ).label.vec (c.1.1 ⟨face h ρ,
        (face h ρ).cell.erase ((face h ρ).cell.orderEmbOfFin (face h ρ).card_eq m),
          erase_subset _ _, (card_erase_of_mem (orderEmbOfFin_mem _ _ _)).trans
            (congrArg (· - 1) (face h ρ).card_eq)⟩)) = fun m => σ.vec ((index c).1 m) :=
    funext fun m => congrArg (fun q : Strand (membrane h ρ) => σ.vec (c.1.1 q)) (hv m)
  have ho : (membrane h ρ).orient (face h ρ).cell = 1 := by
    have h' : label (range 3) = some skin ∧ (range 3).card + 0 = (2 : ℕ) + 1 ∧
      sign (range 3) = 1 := by decide
    change topOrient label 0 sign (range 3) = 1
    rw [topOrient, if_pos ⟨skin, h'.1, h'.2.1⟩, h'.2.2]
  refine (congrArg₂ (fun (x : σ.carrier) (u : Fin 3 → σ.carrier) => σ.frobenius.counit (x *
    (if (membrane h ρ).orient (face h ρ).cell = 1 then List.ofFn u
      else (List.ofFn u).reverse).prod)) (insertion_face h ρ) hu).trans ?_
  rw [ho]
  simp [List.ofFn_succ, mul_assoc]

/-- The factor of an edge of the line. -/
theorem factor_side (c : Colouring (membrane h ρ) id id a b)
    {μ ν : EndFraming (DefectObj.empty (eulerRTData k)).complex}
    (d : Framing (membrane h ρ) id id μ ν) (i : Fin 3) :
    (side h ρ i).label.coord (c.1.2 (side h ρ i) 1) ((side h ρ i).label.rotation
      (d.1 (side h ρ i)).2 (d.2.1 (side h ρ i)) ((List.ofFn fun j => (side h ρ i).label.act j
        (((side h ρ i).label.sheet j).surface.copairingVec (c.1.1
          ⟨((d.1 (side h ρ i)).1.number.symm j).1, (side h ρ i).cell,
            ((d.1 (side h ρ i)).1.number.symm j).2, (side h ρ i).card_eq⟩))).prod
              ((side h ρ i).label.vec (c.1.2 (side h ρ i) 0)))) =
      (moduleLine h ρ).coord ((index c).2 (i + 2)) (ρ (σ.copairingVec ((index c).1 i))
        ((moduleLine h ρ).vec ((index c).2 (i + 1)))) := by
  have hq (t : SurfaceCell (membrane h ρ)) (ht : (side h ρ i).cell ⊆ t.cell) :
      (⟨t, (side h ρ i).cell, ht, (side h ρ i).card_eq⟩ : Strand (membrane h ρ)) = strand i := by
    obtain rfl := eq_face h ρ t
    rfl
  have hT : (List.ofFn fun j => (side h ρ i).label.act j
      (((side h ρ i).label.sheet j).surface.copairingVec (c.1.1
        ⟨((d.1 (side h ρ i)).1.number.symm j).1, (side h ρ i).cell,
          ((d.1 (side h ρ i)).1.number.symm j).2, (side h ρ i).card_eq⟩))).prod =
      ρ (σ.copairingVec ((index c).1 i)) := by
    exact (mul_one _).trans (congrArg (fun q : Strand (membrane h ρ) =>
      ρ (σ.copairingVec (c.1.1 q))) (hq _ ((d.1 (side h ρ i)).1.number.symm ⟨0, one_pos⟩).2))
  have h₀ : (c.1.2 (side h ρ i) 0 : ℕ) = (index c).2 (i + 1) := (val_eq_index c i 0).trans (by simp)
  have h₁ : (c.1.2 (side h ρ i) 1 : ℕ) = (index c).2 (i + 2) := (val_eq_index c i 1).trans (by
    rw [add_assoc]
    rfl)
  rw [hT, h₀, h₁]
  rfl

end Membrane

open Membrane

variable {h ρ}

/-- **The value of a disc that ends on a line** with a module over its algebra. -/
theorem value_membrane {μ ν : EndFraming (DefectObj.empty (eulerRTData k)).complex}
    (d : Framing (membraneBordism h ρ).complex (membraneBordism h ρ).inMap
      (membraneBordism h ρ).outMap μ ν)
    (f : EndColouring (DefectObj.empty (eulerRTData k)).complex → k) (a b) :
    value d f b = ((σ.source ^ 2 : kˣ) : k) * LinearMap.trace k M (ρ (σ.euler ^ 2 : σ.carrier)) *
      f a := by
  have := finite_endColouring (DefectObj.empty (eulerRTData k)).complex
  let _ := Fintype.ofFinite (EndColouring (DefectObj.empty (eulerRTData k)).complex)
  refine (Finset.sum_eq_single a (fun a' _ h => absurd (Subsingleton.elim a' a) h)
    fun h => absurd (Finset.mem_univ a) h).trans (congrArg (· * f a) ?_)
  refine congrArg₂ (· * ·) (finprod_regions h ρ) ?_
  let x := moduleLine h ρ
  let T (r : Fin 3 → Fin σ.rank) (i : Fin 3) : Module.End k x.carrier := ρ (σ.copairingVec (r i))
  let G (r : (Fin 3 → Fin σ.rank) × (Fin 3 → Fin x.rank)) : k :=
    σ.frobenius.counit ((σ.euler ^ 2 : σ.carrier) * (σ.vec (r.1 0) * σ.vec (r.1 1) *
      σ.vec (r.1 2))) * ∏ i, x.coord (r.2 (i + 2)) (T r.1 i (x.vec (r.2 (i + 1))))
  refine (finsum_eq_of_bijective (g := G) _ index_bijective fun c => ?_).trans
    ((finsum_eq_sum_of_fintype _).trans ((Fintype.sum_prod_type G).trans ?_))
  · let _ : Unique (SurfaceCell (membraneBordism h ρ).complex) := ⟨⟨face h ρ⟩, eq_face h ρ⟩
    refine (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·)
      ((finprod_unique _).trans (factor_face c)) (finprod_eq_one_of_forall_eq_one fun q => ?_))
        (finprod_eq_one_of_forall_eq_one fun q => (IsEmpty.false q.1.1).elim))
          ((finprod_eq_of_bijective _ (side_bijective h ρ) fun i =>
            (factor_side c d i).symm).symm.trans (finprod_eq_prod_of_fintype _))).trans
              (congrArg (· * _) ((mul_one _).trans (mul_one _)))
    obtain ⟨q, -, ⟨τ, hτ⟩, -⟩ := q
    have := congrArg Finset.card (eq_of_label h ρ hτ).1
    rw [q.1.2.2.2, card_range] at this
    omega
  · let ε := σ.frobenius.counit
    calc _ = ∑ r : Fin 3 → Fin σ.rank, LinearMap.trace k M (ρ (ε ((σ.euler ^ 2 : σ.carrier) *
            (σ.vec (r 0) * σ.vec (r 1) * σ.vec (r 2))) •
              (σ.copairingVec (r 2) * σ.copairingVec (r 1) * σ.copairingVec (r 0)))) := by
          refine sum_congr rfl fun r _ => ?_
          dsimp only [G]
          rw [← mul_sum, sum_loop x (T r), map_smul, map_smul, map_mul ρ, map_mul ρ]
          rfl
      _ = _ := by
          rw [← map_sum, ← map_sum]
          exact congrArg (fun z => LinearMap.trace k M (ρ z)) (sum_face σ.toSurfaceAlgebra _)

/-- **Discs that end on a line.**  Every line at which one positive sheet ends is the boundary of a
disc in the three-sphere, whose value depends on the square of the insertion. -/
theorem exists_membrane {l : LineMultimodule k} (hl : l.size = 1) (i : Fin l.size)
    (hi : (l.sheet i).sign = 1) :
    ∃ W : DefectBordism (DefectObj.empty (eulerRTData k)) (DefectObj.empty _),
      (∀ s, W.complex.label s = if s ⊆ range 5 ∧ s.Nonempty ∧ s.card ≤ 4 then
        some (if s = range 3 then ⟨2, (l.sheet i).surface⟩ else if s ⊆ range 3 then ⟨1, l⟩
          else regionLabel l.bulk) else none) ∧
      ∀ {μ ν} (d : Framing W.complex W.inMap W.outMap μ ν) f a b, value d f b =
        (l.bulk ^ 2 : k) * LinearMap.trace k _ (l.act i ((l.sheet i).surface.euler ^ 2 :
          (l.sheet i).surface.carrier)) * f a := by
  obtain ⟨σ, h, M, _, _, _, ρ, rfl⟩ := exists_eq_moduleLine hl fun j => by
    obtain rfl : j = i := by
      have := j.2
      have := i.2
      exact Fin.ext (by omega)
    exact hi
  exact ⟨membraneBordism h ρ, label_membrane h ρ, value_membrane⟩

end FurtherTheory.EulerExamples
