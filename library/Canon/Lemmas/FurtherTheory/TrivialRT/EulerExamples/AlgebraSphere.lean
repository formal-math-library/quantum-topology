import Canon.Lemmas.FurtherTheory.TrivialRT.EulerExamples.Knot
import Canon.Lemmas.FurtherTheory.TrivialRT.EulerExamples.Tetrahedron

/-!
# A sphere with any algebra in the three-sphere

The three-sphere as double cone, with the apices `4` and `5`, on the boundary of the tetrahedron
`0123`, which is a surface between two regions.

## Main definitions

* `FurtherTheory.EulerExamples.globeBordism σ`: this three-sphere, the surface having the label `σ`.

## Main results

* `FurtherTheory.EulerExamples.value_globe`: its value is the product of the squares of the weights
  of the regions with the counit of the fourth power of the insertion.
-/

universe u

open Finset DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.Ribbonisation

noncomputable section

namespace FurtherTheory.EulerExamples

namespace Globe

/-! ### The double cone -/

/-- One kind of surface, and the two regions beside it. -/
def Label : Fin 4 → Type 1
  | 0 => PEmpty.{2}
  | 1 => PEmpty.{2}
  | 2 => PUnit.{2}
  | 3 => ULift.{1} Bool

instance (i : Fin 4) : DecidableEq (Label i) :=
  match i with
  | 0 => inferInstanceAs (DecidableEq PEmpty.{2})
  | 1 => inferInstanceAs (DecidableEq PEmpty.{2})
  | 2 => inferInstanceAs (DecidableEq PUnit.{2})
  | 3 => inferInstanceAs (DecidableEq (ULift.{1} Bool))

/-- The points beside the surface. -/
abbrev points : StratifiedComplex Label 3 :=
  twoPointSphere (L := Label) (.up false) (.up true)

/-- The surface has the two regions beside it. -/
def adjacency : ∀ i : Fin 3, Label i.castSucc → ℤˣ → Class Label (i + 1)
  | 0, x, _ => x.elim
  | 1, x, _ => x.elim
  | 2, _, ε => if ε = 1 then .mk points else .mk points.reverse

/-- The surface. -/
abbrev wall : Σ i, Label i := ⟨2, PUnit.unit⟩

/-- A region. -/
abbrev half (b : Bool) : Σ i, Label i := ⟨3, .up b⟩

/-- The labels of the simplices. -/
def label (s : Finset ℕ) : Option (Σ i, Label i) :=
  if s.Nonempty ∧ s ⊆ range 6 ∧ ¬ range 4 ⊆ s ∧ ¬ {4, 5} ⊆ s then
    some (if 4 ∈ s then half false else if 5 ∈ s then half true else wall)
  else none

/-- The signs of the simplices. -/
def sign (s : Finset ℕ) : ℤˣ :=
  (-1) ^ (range 4 \ s).sum id * if 4 ∈ s then -1 else 1

/-- The double cone. -/
def plain : StratifiedComplex Label 0 where
  label := label
  label_empty := if_neg fun h => by simpa using h.1
  finite_faces := (range 6).powerset.finite_toSet.subset fun s hs => by
    simp only [Set.mem_ofPred_eq, label] at hs
    by_cases h : s.Nonempty ∧ s ⊆ range 6 ∧ ¬ range 4 ⊆ s ∧ ¬ {4, 5} ⊆ s
    · exact mem_powerset.2 h.2.1
    · simp [if_neg h] at hs
  isSome_of_subset s t hs hts ht := by
    simp only [label] at hs ⊢
    by_cases h : s.Nonempty ∧ s ⊆ range 6 ∧ ¬ range 4 ⊆ s ∧ ¬ {4, 5} ⊆ s
    · rw [if_pos ⟨ht, hts.trans h.2.1, fun h' => h.2.2.1 (h'.trans hts),
        fun h' => h.2.2.2 (h'.trans hts)⟩]
      rfl
    · simp [if_neg h] at hs
  card_le s x hx := by
    have key : ∀ s ∈ (range 6).powerset, (label s).all fun x => s.card ≤ x.1 + 1 := by
      decide +kernel
    have hs : s ∈ (range 6).powerset := by
      simp only [label] at hx
      split_ifs at hx with h
      all_goals exact mem_powerset.2 h.2.1
    simpa [hx] using key s hs
  orient := topOrient label 0 sign
  orient_eq_one := topOrient_eq_one _ _ _

theorem orient_link {v : ℕ} {u : Finset ℕ} (hu : (plain.link v).IsTop u) :
    (plain.link v).orient u = sign (insert v u) * shuffleSign u {v} := by
  refine (if_pos hu).trans ?_
  obtain ⟨x, hx, hc⟩ := hu
  simp only [link] at hx
  split_ifs at hx with h
  congr 1
  exact if_pos ⟨x, hx, by rw [card_insert_of_notMem fun hv => h (.inl hv)]; omega⟩

theorem vertices_plain {v : ℕ} (hv : v ∈ plain.vertices) : v ∈ range 6 := by
  have h : (label {v}).isSome := hv
  simp only [label] at h
  split_ifs at h with h'
  all_goals first
    | exact singleton_subset_iff.1 h'.2.1
    | simp at h

theorem vertices_link_plain {v w : ℕ} (hw : w ∈ (plain.link v).vertices) : w ∈ (range 6).erase v :=
    by
  refine mem_erase.2 ⟨fun e => ?_, vertices_plain (vertices_link hw)⟩
  subst e
  have h : ((plain.link w).label {w}).isSome := hw
  simp [link] at h

theorem vertices_join {c : ℕ} {x : Σ i, Label i} {o : ℤˣ} {S : StratifiedComplex Label (x.1 + 1)}
    {v : ℕ} (hv : v ∈ (joinSphere c x o S).vertices) :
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

theorem isModelledAt_apex {v : ℕ} (hv : v ∈ ({4, 5} : Finset ℕ)) :
    IsModelledAt adjacency plain v := by
  let o : ℤˣ := if v = 4 then -1 else 1
  refine ⟨half (v = 5), o, ?_, Nat.zero_le _, Or.inl ⟨rfl, fun h =>
    absurd (show (3 : ℕ) = 0 from h) (by decide), ?_⟩⟩
  · change label {v} = _
    fin_cases hv <;> decide
  let J := joinSphere (0 + 1) (half (v = 5)) o (StratifiedComplex.empty Label 4)
  have hJ : ∀ {w}, w ∈ J.vertices → w ∈ ({0, 2, 4, 6} : Finset ℕ) := fun {w} hw => by
    rcases vertices_join hw with ⟨h, h'⟩ | ⟨-, h'⟩
    · have : w / 2 < 4 := h'
      simp only [mem_insert, mem_singleton]
      omega
    · simp [vertices, mem_faces, StratifiedComplex.empty] at h'
  refine equivalent_of_table (2 * ·) ((range 6).erase v) {0, 2, 4, 6}
    (fun w hw => vertices_link_plain hw) (fun w hw => hJ hw) ?_ ?_ ?_
    (fun u => sign (insert v u) * shuffleSign u {v}) (tetraSign o)
    (fun u hu => orient_link hu) (fun u hu => if_pos hu) ?_
  all_goals fin_cases hv <;> decide +kernel

/-- The signs of the sphere around a point of the surface. -/
def joinSign (o : ℤˣ) (u : Finset ℕ) : ℤˣ :=
  o * (-1) ^ ((range 3 \ evenPart u).sum id) *
    (if oddPart u = ∅ then 1 else -(if oddPart u = {0} then -1 else 1)) *
    shuffleSign ((oddPart u).image (2 * · + 1)) ((evenPart u).image (2 * ·))

/-- The vertices of the link of a vertex of the surface, for those of the sphere around it. -/
def linkVertex (v w : ℕ) : ℕ :=
  if w = 4 then 1 else if w = 5 then 3 else if w < v then 2 * w else 2 * (w - 1)

theorem isModelledAt_wall {v : ℕ} (hv : v ∈ ({0, 1, 2, 3} : Finset ℕ)) :
    IsModelledAt adjacency plain v := by
  let o : ℤˣ := (-1) ^ (v + 1)
  refine ⟨wall, o, ?_, by decide, Or.inr ⟨2, PUnit.unit, 1, points, rfl, rfl,
    fun h => absurd h (by decide), fun _ => rfl, fun h => absurd h (by decide), ?_⟩⟩
  · change label {v} = _
    fin_cases hv <;> decide
  let J := joinSphere (0 + 1) wall o points
  have hJ : ∀ {w}, w ∈ J.vertices → w ∈ range 5 := fun {w} hw => by
    rw [mem_range]
    rcases vertices_join hw with ⟨h, h'⟩ | ⟨h, h'⟩
    · have : w / 2 < 3 := h'
      omega
    · have h' : (points.label {w / 2}).isSome := h'
      simp only [points, twoPointSphere] at h'
      split_ifs at h' with h₀ h₁
      · have := singleton_injective h₀
        omega
      · have := singleton_injective h₁
        omega
      · simp at h'
  refine equivalent_of_table (linkVertex v) ((range 6).erase v) (range 5)
    (fun w hw => vertices_link_plain hw) (fun w hw => hJ hw) ?_ ?_ ?_
    (fun u => sign (insert v u) * shuffleSign u {v}) (joinSign o)
    (fun u hu => orient_link hu) (fun u hu => if_pos hu) ?_
  all_goals fin_cases hv <;> decide +kernel

theorem isModelled_plain : ∀ v ∈ plain.vertices, IsModelledAt adjacency plain v := fun v hv => by
  have h := mem_range.1 (vertices_plain hv)
  interval_cases v
  all_goals first
    | exact isModelledAt_wall (by decide)
    | exact isModelledAt_apex (by decide)

variable {k : Type u} [Field k] (σ : SurfaceLabel k)

/-- The labels of the theory: the surface has the label `σ`. -/
def realise : ∀ i, Label i → (eulerRTData k).Label i
  | 0, x => x.elim
  | 1, x => x.elim
  | 2, _ => σ
  | 3, x => ULift.up (bif x.down then σ.target else σ.source)

theorem realise_adjacency (i : Fin 3) (y : Label i.castSucc) (ε : ℤˣ)
    (S : StratifiedComplex Label (i + 1)) (h : Class.mk S = adjacency i y ε) :
    Class.mk (S.mapLabel (realise σ)) = (eulerRTData k).adjacency i (realise σ _ y) ε := by
  match i, y, S, h with
  | 0, y, _, _ => exact y.elim
  | 1, y, _, _ => exact y.elim
  | 2, y, S, h =>
    have h₀ : points.mapLabel (realise σ) = surfaceSphere (P := PEmpty.{u + 2}) σ :=
      twoPointSphere_mapLabel _ _ _
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact (class_mk_eq_mk_iff.2 ((class_mk_eq_mk_iff.1 h).mapLabel _)).trans
        (congrArg Class.mk h₀)
    · refine (class_mk_eq_mk_iff.2 ((class_mk_eq_mk_iff.1 h).mapLabel _)).trans ?_
      change Class.mk (points.reverse.mapLabel (realise σ)) =
        Class.mk (surfaceSphere (P := PEmpty.{u + 2}) σ).reverse
      rw [mapLabel_reverse, h₀]
      rfl

end Globe

variable {k : Type u} [Field k] (σ : SurfaceLabel k)

/-- The double cone, with the apices `4` and `5`, on the boundary of the tetrahedron `0123` as a
surface with the label `σ`. -/
def globe : StratifiedComplex (eulerRTData k).Label 0 :=
  Globe.plain.mapLabel (Globe.realise σ)

/-- This three-sphere, as a bordism. -/
def globeBordism :
    DefectBordism (DefectObj.empty (eulerRTData k)) (DefectObj.empty (eulerRTData k)) where
  complex := globe σ
  inMap := id
  outMap := id
  injOn_in := Set.injOn_id _
  injOn_out := Set.injOn_id _
  label_in s hs := absurd hs Bool.false_ne_true
  label_out s hs := absurd hs Bool.false_ne_true
  disjoint_ends := Set.disjoint_left.2 fun _ ⟨_, h, _⟩ => absurd h Bool.false_ne_true
  isModelled v hv _ _ := by
    refine (Globe.isModelled_plain v ?_).mapLabel (Globe.realise σ) (Globe.realise_adjacency σ)
    change {v} ∈ (Globe.plain.mapLabel (Globe.realise σ)).faces at hv
    rwa [faces_mapLabel] at hv
  cone_in v hv := absurd hv Bool.false_ne_true
  cone_out v hv := absurd hv Bool.false_ne_true

theorem label_globe (s : Finset ℕ) :
    (globe σ).label s = if s.Nonempty ∧ s ⊆ range 6 ∧ ¬ range 4 ⊆ s ∧ ¬ {4, 5} ⊆ s then
      some (if 4 ∈ s then regionLabel σ.source else if 5 ∈ s then regionLabel σ.target
        else ⟨2, σ⟩) else none := by
  change Option.map _ (Globe.label s) = _
  unfold Globe.label
  split_ifs <;> rfl

namespace Globe

/-! ### The surface and the regions -/

theorem label_of_subset {s : Finset ℕ} (h : s ⊆ range 4) (h0 : s.Nonempty) (h3 : s.card ≤ 3) :
    (globe σ).label s = some ⟨2, σ⟩ := by
  have h4 : ¬ range 4 ⊆ s := fun h' => by
    have := card_le_card h'
    rw [card_range] at this
    omega
  have hn {v} (hv : 4 ≤ v) : v ∉ s := fun h' => by have := mem_range.1 (h h'); omega
  rw [label_globe, if_pos ⟨h0, h.trans (range_mono (by decide)), h4, fun h' =>
    hn le_rfl (h' (by simp))⟩, if_neg (hn le_rfl), if_neg (hn (by decide))]
  rfl

theorem eq_of_label {s : Finset ℕ} {τ : SurfaceLabel k} (h : (globe σ).label s = some ⟨2, τ⟩) :
    τ = σ ∧ s ⊆ range 4 ∧ s.Nonempty ∧ s.card ≤ 3 := by
  have hc := (globe σ).card_le h
  rw [label_globe] at h
  split_ifs at h with h₀ h₁ h₂
  · exact absurd (congrArg Sigma.fst (Option.some_inj.1 h)) (by simp [regionLabel])
  · exact absurd (congrArg Sigma.fst (Option.some_inj.1 h)) (by simp [regionLabel])
  · refine ⟨(eq_of_heq (Sigma.mk.inj_iff.1 (Option.some_inj.1 h)).2).symm, fun v hv => ?_, h₀.1, hc⟩
    have := mem_range.1 (h₀.2.1 hv)
    have : v ≠ 4 := fun h => h₁ (h ▸ hv)
    have : v ≠ 5 := fun h => h₂ (h ▸ hv)
    exact mem_range.2 (by omega)

instance : IsEmpty (LineCell (globe σ)) := ⟨fun e => by
  have h := e.label_eq
  rw [label_globe] at h
  split_ifs at h
  all_goals exact absurd (congrArg Sigma.fst (Option.some_inj.1 h)) (by simp [regionLabel])⟩

/-- The triangle opposite to a vertex. -/
def pane (i : Fin 4) : SurfaceCell (globe σ) :=
  .mk ((range 4).erase i) σ (label_of_subset σ (erase_subset _ _) (by revert i; decide)
    (by revert i; decide)) (by revert i; decide)

theorem pane_bijective : Function.Bijective (pane σ) := by
  refine ⟨fun i j h => ?_, fun t => ?_⟩
  · have h' : (range 4).erase (i : ℕ) = (range 4).erase (j : ℕ) := congrArg SurfaceCell.cell h
    clear h
    revert i j
    decide
  · have h := (eq_of_label σ t.label_eq).2.1
    have hc : t.cell.card = 3 := t.card_eq
    obtain ⟨v, hv⟩ := card_eq_one.1 (by rw [card_sdiff_of_subset h, hc, card_range] :
      (range 4 \ t.cell).card = 1)
    have hv' : v ∈ range 4 := (mem_sdiff.1 (hv ▸ mem_singleton_self v)).1
    refine ⟨⟨v, mem_range.1 hv'⟩, SurfaceCell.ext_cell ?_⟩
    change (range 4).erase v = t.cell
    rw [erase_eq, ← hv, Finset.sdiff_sdiff_eq_self h]

/-- Any two triangles are joined. -/
theorem surfaceJoined (t t' : SurfaceCell (globe σ)) : SurfaceJoined (globe σ) ∅ t t' := by
  obtain ⟨i, rfl⟩ := (pane_bijective σ).2 t
  obtain ⟨j, rfl⟩ := (pane_bijective σ).2 t'
  have h : ∀ i j : Fin 4, 2 ≤ ((range 4).erase i ∩ (range 4).erase j).card := by decide
  obtain ⟨f, hf, hc⟩ := exists_subset_card_eq (h i j)
  exact .single ⟨f, σ, empty_subset _, hf.trans inter_subset_left, hf.trans inter_subset_right, hc,
    label_of_subset σ ((hf.trans inter_subset_left).trans (erase_subset _ _))
      (card_pos.1 (by omega)) (by omega)⟩

/-- The first triangle. -/
theorem isMinOn_pane (i : Fin 4) : IsMinOn (fun t' : SurfaceCell (globe σ) => toColex t'.cell)
    {t' | SurfaceJoined (globe σ) ∅ (pane σ i) t'} (pane σ i) ↔ i = 3 := by
  have h : ∀ i : Fin 4, (∀ j : Fin 4, toColex ((range 4).erase (i : ℕ)) ≤
      toColex ((range 4).erase (j : ℕ))) ↔ i = 3 := by decide
  rw [← h, isMinOn_iff]
  refine ⟨fun h j => h (pane σ j) (surfaceJoined σ _ _), fun h t' _ => ?_⟩
  obtain ⟨j, rfl⟩ := (pane_bijective σ).2 t'
  exact h j

/-- A sum over the simplices of the surface. -/
theorem finsum_surface (t : SurfaceCell (globe σ)) (w : Finset ℕ → ℤ) :
    ∑ᶠ s : {s // (∃ τ, (globe σ).label s = some ⟨2, τ⟩) ∧
      ∃ t' : SurfaceCell (globe σ), SurfaceJoined (globe σ) ∅ t t' ∧ s ⊆ t'.cell}, w s =
      ∑ s ∈ (range 4).powerset with s.Nonempty ∧ s.card ≤ 3, w s := by
  let S : Set (Finset ℕ) := {s | (∃ τ, (globe σ).label s = some ⟨2, τ⟩) ∧
    ∃ t' : SurfaceCell (globe σ), SurfaceJoined (globe σ) ∅ t t' ∧ s ⊆ t'.cell}
  have h : S = (((range 4).powerset.filter fun s => s.Nonempty ∧ s.card ≤ 3 : Finset _) :
      Set (Finset ℕ)) := by
    refine Set.ext fun s => ⟨fun ⟨⟨τ, hτ⟩, _⟩ => ?_, fun hs => ?_⟩
    · have h := eq_of_label σ hτ
      exact mem_coe.2 (mem_filter.2 ⟨mem_powerset.2 h.2.1, h.2.2⟩)
    · obtain ⟨hs, h0, h3⟩ := mem_filter.1 (mem_coe.1 hs)
      have key : ∀ s ∈ (range 4).powerset, s.card ≤ 3 → ∃ i : Fin 4, s ⊆ (range 4).erase i := by
        decide
      obtain ⟨i, hi⟩ := key s hs h3
      exact ⟨⟨σ, label_of_subset σ (mem_powerset.1 hs) h0 h3⟩, pane σ i, surfaceJoined σ _ _, hi⟩
  refine (finsum_set_coe_eq_finsum_mem (f := w) S).trans ?_
  rw [h, finsum_mem_coe_finset]

/-- The simplices of the regions. -/
def regions : Finset (Finset ℕ) :=
  (range 6).powerset.filter fun s => ¬ range 4 ⊆ s ∧ ¬ {4, 5} ⊆ s ∧ (4 ∈ s ∨ 5 ∈ s)

/-- They are the simplices with labels of regions. -/
def regionEquiv : {s // s ∈ regions} ≃
    {p : Finset ℕ × kˣ // (globe σ).label p.1 = some (regionLabel p.2)} where
  toFun s := ⟨(s.1, if 4 ∈ s.1 then σ.source else σ.target), by
    obtain ⟨hs, h₁, h₂, h₃⟩ := mem_filter.1 s.2
    rw [label_globe, if_pos ⟨h₃.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩, mem_powerset.1 hs, h₁, h₂⟩]
    split_ifs with h h'
    exacts [rfl, rfl, absurd (h₃.resolve_left h) h']⟩
  invFun p := ⟨p.1.1, by
    have h := p.2
    rw [label_globe] at h
    split_ifs at h with h₀ h₁ h₂
    · exact mem_filter.2 ⟨mem_powerset.2 h₀.2.1, h₀.2.2.1, h₀.2.2.2, .inl h₁⟩
    · exact mem_filter.2 ⟨mem_powerset.2 h₀.2.1, h₀.2.2.1, h₀.2.2.2, .inr h₂⟩
    · exact absurd (congrArg Sigma.fst (Option.some_inj.1 h)) (by simp [regionLabel])⟩
  right_inv p := Subtype.ext (Prod.ext rfl (by
    have h := p.2
    rw [label_globe] at h
    dsimp only
    split_ifs at h ⊢ with h₀ h₁ h₂
    · exact ULift.up_injective (eq_of_heq (Sigma.mk.inj_iff.1 (Option.some_inj.1 h)).2)
    · exact ULift.up_injective (eq_of_heq (Sigma.mk.inj_iff.1 (Option.some_inj.1 h)).2)
    · exact absurd (congrArg Sigma.fst (Option.some_inj.1 h)) (by simp [regionLabel])))

/-- The weights of the two regions. -/
theorem finprod_regions :
    ∏ᶠ s : {p : Finset ℕ × kˣ // (globe σ).label p.1 = some (regionLabel p.2)},
      ((s.1.2 ^ ((-1) ^ (3 + 1 - s.1.1.card) * 2 : ℤ) : kˣ) : k) =
        ((σ.source ^ 2 * σ.target ^ 2 : kˣ) : k) := by
  have hz (x : kˣ) (f : Finset ℕ → ℤ) (S : Finset (Finset ℕ)) :
      ∏ s ∈ S, x ^ f s = x ^ ∑ s ∈ S, f s := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [prod_insert hi, sum_insert hi, ih, zpow_add]
  rw [← finprod_comp_equiv (regionEquiv σ), finprod_eq_prod_of_fintype, ← Units.coe_prod]
  refine congrArg Units.val ((prod_coe_sort regions fun s =>
    (if 4 ∈ s then σ.source else σ.target) ^ ((-1) ^ (3 + 1 - s.card) * 2 : ℤ)).trans ?_)
  simp only [ite_pow]
  rw [prod_ite, hz, hz, ← zpow_ofNat σ.source 2, ← zpow_ofNat σ.target 2]
  refine congrArg₂ (fun m n : ℤ => σ.source ^ m * σ.target ^ n) ?_ ?_ <;> decide +kernel

/-! ### The strands -/

/-- The edge of a triangle opposite to its vertex with a given number. -/
abbrev edge (p : Fin 4 × Fin 3) : Finset ℕ :=
  ((range 4).erase p.1).erase (p.1.succAbove p.2)

/-- The strand at this edge. -/
def strand (p : Fin 4 × Fin 3) : Strand (globe σ) :=
  ⟨pane σ p.1, edge p, erase_subset _ _, by revert p; decide⟩

theorem strand_bijective : Function.Bijective (strand σ) := by
  refine ⟨fun p q h => ?_, fun ⟨t, e, he, hc⟩ => ?_⟩
  · have h₁ : p.1 = q.1 := (pane_bijective σ).1 (congrArg Sigma.fst h)
    have h₂ : edge p = edge q := congrArg (fun q => q.2.1) h
    clear h
    revert p q
    decide
  · obtain ⟨i, rfl⟩ := (pane_bijective σ).2 t
    have key : ∀ i : Fin 4, ∀ e ∈ ((range 4).erase i).powerset, e.card = 2 →
      ∃ m : Fin 3, edge (i, m) = e := by decide
    obtain ⟨m, rfl⟩ := key i e (mem_powerset.2 he) hc
    exact ⟨(i, m), rfl⟩

/-- The two strands at each of the six edges. -/
def joint : Fin 6 → (Fin 4 × Fin 3) × (Fin 4 × Fin 3) :=
  ![((1, 0), (0, 0)), ((2, 0), (0, 1)), ((3, 0), (0, 2)), ((2, 1), (1, 1)), ((3, 1), (1, 2)),
    ((3, 2), (2, 2))]

/-- They meet there. -/
def strandPair (n : Fin 6) : {q : Strand (globe σ) × Strand (globe σ) // q.1.2.1 = q.2.2.1 ∧
    (∃ τ, (globe σ).label q.1.2.1 = some ⟨2, τ⟩) ∧ toColex q.1.1.cell < toColex q.2.1.cell} :=
  have h : ∀ n : Fin 6, edge (joint n).1 = edge (joint n).2 ∧
    toColex ((range 4).erase ((joint n).1.1 : ℕ)) < toColex ((range 4).erase ((joint n).2.1 : ℕ)) :=
      by decide
  ⟨(strand σ (joint n).1, strand σ (joint n).2), (h n).1, ⟨σ, label_of_subset σ
    ((erase_subset _ _).trans (erase_subset _ _)) (card_pos.1
      (two_pos.trans_eq (strand σ (joint n).1).2.2.2.symm))
        ((strand σ (joint n).1).2.2.2.trans_le (by decide))⟩, (h n).2⟩

theorem strandPair_bijective : Function.Bijective (strandPair σ) := by
  refine ⟨fun m n h => ?_, fun ⟨(q, q'), he, _, hq⟩ => ?_⟩
  · have h' : joint m = joint n := Prod.ext ((strand_bijective σ).1 (congrArg (·.1.1) h))
      ((strand_bijective σ).1 (congrArg (·.1.2) h))
    clear h
    revert m n
    decide
  · obtain ⟨p, rfl⟩ := (strand_bijective σ).2 q
    obtain ⟨p', rfl⟩ := (strand_bijective σ).2 q'
    have key : ∀ p p' : Fin 4 × Fin 3, edge p = edge p' →
        toColex ((range 4).erase (p.1 : ℕ)) < toColex ((range 4).erase (p'.1 : ℕ)) →
          ∃ n, joint n = (p, p') := by decide +kernel
    obtain ⟨n, hn⟩ := key p p' he hq
    exact ⟨n, Subtype.ext (congrArg (Prod.map (strand σ) (strand σ)) hn)⟩

/-- Twelve indices, by triangles. -/
def byTriangles {α : Type*} :
    (Fin 4 × Fin 3 → α) ≃ (α × α × α) × (α × α × α) × (α × α × α) × (α × α × α) where
  toFun r := ((r (3, 0), r (3, 1), r (3, 2)), (r (2, 0), r (2, 1), r (2, 2)),
    (r (1, 0), r (1, 1), r (1, 2)), (r (0, 0), r (0, 1), r (0, 2)))
  invFun x p := ![![x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2], ![x.2.2.1.1, x.2.2.1.2.1, x.2.2.1.2.2],
    ![x.2.1.1, x.2.1.2.1, x.2.1.2.2], ![x.1.1, x.1.2.1, x.1.2.2]] p.1 p.2
  left_inv r := funext fun ⟨i, m⟩ => by fin_cases i <;> fin_cases m <;> rfl
  right_inv _ := rfl

instance : IsEmpty (SurfaceCell (DefectObj.empty (eulerRTData k)).complex) :=
  ⟨fun t => nomatch t.label_eq⟩

instance : IsEmpty (LineCell (DefectObj.empty (eulerRTData k)).complex) :=
  ⟨fun t => nomatch t.label_eq⟩

/-- The simplices in the ends of a closed bordism. -/
abbrev noEnds (k : Type u) [Field k] : Set (Finset ℕ) :=
  ends (DefectObj.empty (eulerRTData k)).complex (DefectObj.empty (eulerRTData k)).complex id id

theorem eulerTerm_noEnds (m : ℕ) (s : Finset ℕ) :
    eulerTerm (noEnds k) m s = (-1) ^ (m + 1 - s.card) * 2 := by
  have hn : ∀ s, s ∉ (DefectObj.empty (eulerRTData k)).complex.faces := fun _ => Bool.false_ne_true
  exact congrArg _ (if_neg fun h => h.elim (fun ⟨t, ht, _⟩ => hn t ht) fun ⟨t, ht, _⟩ => hn t ht)

theorem insertion_pane (i : Fin 4) :
    ((show Subalgebra.center k σ.carrier from insertion (noEnds k) (pane σ i)) : σ.carrier) =
      if i = 3 then (σ.euler ^ 4 : σ.carrier) else 1 := by
  by_cases hi : i = 3
  · rw [if_pos hi]
    refine (congrArg Subtype.val (if_pos ((isMinOn_pane σ i).2 hi))).trans ?_
    have h : (∑ᶠ s : {s // (∃ τ, (globe σ).label s = some ⟨2, τ⟩) ∧
      ∃ t' : SurfaceCell (globe σ), SurfaceJoined (globe σ) ∅ (pane σ i) t' ∧ s ⊆ t'.cell},
        eulerTerm (noEnds k) 2 s) = 4 := by
      refine (finsum_congr fun _ => eulerTerm_noEnds 2 _).trans ((finsum_surface σ _
        fun s => (-1) ^ (2 + 1 - s.card) * 2).trans ?_)
      decide +kernel
    exact congrArg (fun n : ℤ => (((σ.euler ^ n : (Subalgebra.center k σ.carrier)ˣ) :
      Subalgebra.center k σ.carrier) : σ.carrier)) h
  · rw [if_neg hi]
    exact congrArg Subtype.val (if_neg fun h => hi ((isMinOn_pane σ i).1 h))

theorem orient_pane (i : Fin 4) :
    (globe σ).orient (pane σ i).cell = if i = 1 ∨ i = 3 then -1 else 1 := by
  have h : ∀ i : Fin 4, label ((range 4).erase i) = some wall ∧
      ((range 4).erase (i : ℕ)).card + 0 = (2 : ℕ) + 1 ∧
        sign ((range 4).erase i) = if i = 1 ∨ i = 3 then -1 else 1 := by decide +kernel
  exact (if_pos ⟨wall, (h i).1, (h i).2.1⟩).trans (h i).2.2

theorem orderEmbOfFin_pane (i : Fin 4) (m : Fin 3) :
    (pane σ i).cell.orderEmbOfFin (pane σ i).card_eq m = i.succAbove m :=
  have h : ∀ i : Fin 4, ∀ m : Fin 3, (i.succAbove m : ℕ) ∈ (range 4).erase i := by decide
  (congrFun (orderEmbOfFin_unique (s := (range 4).erase i) (pane σ i).card_eq
    (f := fun m => (i.succAbove m : ℕ)) (h i) (Fin.strictMono_succAbove i)) m).symm

variable {σ} {a b : EndColouring (DefectObj.empty (eulerRTData k)).complex}

/-- The basis indices on the strands. -/
def index (c : Colouring (globe σ) id id a b) (p : Fin 4 × Fin 3) : Fin σ.rank :=
  c.1.1 (strand σ p)

theorem index_bijective :
    Function.Bijective (index : Colouring (globe σ) id id a b → _) := by
  let e := Equiv.ofBijective _ (strand_bijective σ)
  refine ⟨fun c c' h => Subtype.ext (Prod.ext (funext fun q => ?_) (Subsingleton.elim _ _)),
    fun r => ⟨⟨(e.piCongrLeft (fun q => Fin q.1.label.rank) r, isEmptyElim), fun s => isEmptyElim s,
      fun e => isEmptyElim e, fun e => isEmptyElim e, fun e => isEmptyElim e⟩, funext fun p =>
        e.piCongrLeft_apply_apply (fun q => Fin q.1.label.rank) r p⟩⟩
  obtain ⟨p, rfl⟩ := (strand_bijective σ).2 q
  exact congrFun h p

/-- The factor of a triangle. -/
theorem factor_pane (c : Colouring (globe σ) id id a b) (i : Fin 4) :
    (let u := List.ofFn fun m : Fin 3 => (pane σ i).label.vec (c.1.1 ⟨pane σ i,
        (pane σ i).cell.erase ((pane σ i).cell.orderEmbOfFin (pane σ i).card_eq m),
          erase_subset _ _, (card_erase_of_mem (orderEmbOfFin_mem _ _ _)).trans
            (congrArg (· - 1) (pane σ i).card_eq)⟩);
      (pane σ i).label.frobenius.counit (insertion (noEnds k) (pane σ i) *
        (if (globe σ).orient (pane σ i).cell = 1 then u else u.reverse).prod)) =
      σ.frobenius.counit ((if i = 3 then (σ.euler ^ 4 : σ.carrier) else 1) *
        if i = 1 ∨ i = 3 then
          σ.vec (index c (i, 2)) * σ.vec (index c (i, 1)) * σ.vec (index c (i, 0))
        else σ.vec (index c (i, 0)) * σ.vec (index c (i, 1)) * σ.vec (index c (i, 2))) := by
  have hv (m : Fin 3) : (⟨pane σ i, (pane σ i).cell.erase ((pane σ i).cell.orderEmbOfFin
      (pane σ i).card_eq m), erase_subset _ _, (card_erase_of_mem (orderEmbOfFin_mem _ _ _)).trans
        (congrArg (· - 1) (pane σ i).card_eq)⟩ : Strand (globe σ)) = strand σ (i, m) :=
    congrArg (Sigma.mk (pane σ i))
      (Subtype.ext (congrArg ((range 4).erase (i : ℕ)).erase (orderEmbOfFin_pane σ i m)))
  have hu : (fun m : Fin 3 => (pane σ i).label.vec (c.1.1 ⟨pane σ i,
        (pane σ i).cell.erase ((pane σ i).cell.orderEmbOfFin (pane σ i).card_eq m),
          erase_subset _ _, (card_erase_of_mem (orderEmbOfFin_mem _ _ _)).trans
            (congrArg (· - 1) (pane σ i).card_eq)⟩)) = fun m => σ.vec (index c (i, m)) :=
    funext fun m => congrArg (fun q : Strand (globe σ) => σ.vec (c.1.1 q)) (hv m)
  refine (congrArg₂ (fun (x : σ.carrier) (u : Fin 3 → σ.carrier) => σ.frobenius.counit (x *
    (if (globe σ).orient (pane σ i).cell = 1 then List.ofFn u else (List.ofFn u).reverse).prod))
      (insertion_pane σ i) hu).trans ?_
  rw [orient_pane]
  by_cases h : i = 1 ∨ i = 3 <;> simp [h, List.ofFn_succ, mul_assoc]

end Globe

open Globe

variable {σ}

/-- **The value of a sphere** between two regions. -/
theorem value_globe {μ ν : EndFraming (DefectObj.empty (eulerRTData k)).complex}
    (d : Framing (globeBordism σ).complex (globeBordism σ).inMap (globeBordism σ).outMap μ ν)
    (f : EndColouring (DefectObj.empty (eulerRTData k)).complex → k) (a b) :
    value d f b = ((σ.source ^ 2 * σ.target ^ 2 : kˣ) : k) *
      σ.frobenius.counit (σ.euler ^ 4 : σ.carrier) * f a := by
  have := finite_endColouring (DefectObj.empty (eulerRTData k)).complex
  let _ := Fintype.ofFinite (EndColouring (DefectObj.empty (eulerRTData k)).complex)
  refine (Finset.sum_eq_single a (fun a' _ h => absurd (Subsingleton.elim a' a) h)
    fun h => absurd (Finset.mem_univ a) h).trans (congrArg (· * f a) ?_)
  have : IsEmpty (LineCell (globeBordism σ).complex) :=
    inferInstanceAs (IsEmpty (LineCell (globe σ)))
  let R := {p : Finset ℕ × kˣ // (globe σ).label p.1 = some (regionLabel p.2)}
  refine congrArg₂ (· * ·) ((finprod_congr fun s : R => congrArg (fun n : ℤ =>
    ((s.1.2 ^ n : kˣ) : k)) (eulerTerm_noEnds (k := k) 3 s.1.1)).trans (finprod_regions σ)) ?_
  let G (x : Triple σ.toSurfaceAlgebra × Triple σ.toSurfaceAlgebra × Triple σ.toSurfaceAlgebra ×
      Triple σ.toSurfaceAlgebra) : k :=
    (σ.frobenius.counit (σ.vec x.2.2.2.1 * σ.vec x.2.2.2.2.1 * σ.vec x.2.2.2.2.2) *
      σ.frobenius.counit (σ.vec x.2.2.1.2.2 * σ.vec x.2.2.1.2.1 * σ.vec x.2.2.1.1) *
      σ.frobenius.counit (σ.vec x.2.1.1 * σ.vec x.2.1.2.1 * σ.vec x.2.1.2.2) *
      σ.frobenius.counit (σ.euler ^ 4 * (σ.vec x.1.2.2 * σ.vec x.1.2.1 * σ.vec x.1.1))) *
    (σ.coord x.2.2.2.1 (σ.copairingVec x.2.2.1.1) * σ.coord x.2.2.2.2.1 (σ.copairingVec x.2.1.1) *
      σ.coord x.2.2.2.2.2 (σ.copairingVec x.1.1) * σ.coord x.2.2.1.2.1 (σ.copairingVec x.2.1.2.1) *
      σ.coord x.2.2.1.2.2 (σ.copairingVec x.1.2.1) * σ.coord x.2.1.2.2 (σ.copairingVec x.1.2.2))
  refine (finsum_eq_of_bijective (g := G) _ (byTriangles.bijective.comp index_bijective)
    fun c => ?_).trans ((finsum_eq_sum_of_fintype _).trans ((Fintype.sum_prod_type G).trans
      ((sum_congr rfl fun r₃ _ => (Fintype.sum_prod_type _).trans (sum_congr rfl fun r₂ _ =>
        Fintype.sum_prod_type _)).trans (sum_tetrahedron σ.toSurfaceAlgebra _))))
  let F (i : Fin 4) : k := σ.frobenius.counit ((if i = 3 then (σ.euler ^ 4 : σ.carrier) else 1) *
    if i = 1 ∨ i = 3 then σ.vec (index c (i, 2)) * σ.vec (index c (i, 1)) * σ.vec (index c (i, 0))
    else σ.vec (index c (i, 0)) * σ.vec (index c (i, 1)) * σ.vec (index c (i, 2)))
  let H (n : Fin 6) : k := σ.coord (index c (joint n).2) (σ.copairingVec (index c (joint n).1))
  refine (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) (x' := ∏ i, F i)
    (y' := ∏ n, H n)
    ((finprod_eq_of_bijective _ (pane_bijective σ) fun i => (factor_pane c i).symm).symm.trans
      (finprod_eq_prod_of_fintype _))
    ((finprod_eq_of_bijective (f := H) _ (strandPair_bijective σ) fun n => rfl).symm.trans
      (finprod_eq_prod_of_fintype _))) (finprod_of_isEmpty _)) (finprod_of_isEmpty _)).trans ?_
  rw [Fin.prod_univ_four, Fin.prod_univ_six]
  simp [joint, G, F, H, byTriangles, mul_assoc]

end FurtherTheory.EulerExamples
