/-
Finite complexes of cells of the unit grid of a finite-dimensional coordinate space.
-/
import Mathlib.Analysis.Normed.Group.Pointwise
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Int.Interval
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Finite grid complexes

A grid cell of `ι → ℝ` is a product of intervals `[k i, k i + 1]`, for `i` in a finite set of
free coordinates, and of points `{k i}` in the other coordinates, with integers `k i`.  A finite
set of cells is a complex when it contains every cell that lies in one of its cells.  These
complexes are the finite polyhedra used to count the homotopy classes of maps out of compact
manifolds.

## Main results

* `HomotopyFinite.induction_on_cells`: a complex is built from a subcomplex by attaching one cell
  at a time, each cell meeting what is there exactly in its boundary.
* `HomotopyFinite.exists_isComplex_of_isCompact`: after a rescaling, a compact set has a complex
  as neighbourhood inside any given open set that contains it.
* `HomotopyFinite.GridCell.exists_param`: a cell is a cube.
-/

open Set Topology
open scoped unitInterval

noncomputable section

namespace HomotopyFinite

/-- A cell of the unit grid of `ι → ℝ`: an integral corner and the coordinates in which the
cell has length one. -/
@[ext]
structure GridCell (ι : Type*) where
  /-- The least point of the cell. -/
  corner : ι → ℤ
  /-- The coordinates in which the cell is a unit interval. -/
  free : Finset ι

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

namespace GridCell

/-- The greatest point of a cell. -/
def top (c : GridCell ι) (i : ι) : ℤ :=
  if i ∈ c.free then c.corner i + 1 else c.corner i

/-- In a free coordinate the top is one above the corner. -/
theorem top_of_mem {c : GridCell ι} {i : ι} (h : i ∈ c.free) : c.top i = c.corner i + 1 :=
  if_pos h

/-- In a coordinate that is not free the top is the corner. -/
theorem top_of_notMem {c : GridCell ι} {i : ι} (h : i ∉ c.free) : c.top i = c.corner i :=
  if_neg h

/-- The corner lies below the top. -/
theorem corner_le_top (c : GridCell ι) (i : ι) : c.corner i ≤ c.top i := by
  unfold top; split <;> omega

/-- The top lies at most one above the corner. -/
theorem top_le (c : GridCell ι) (i : ι) : c.top i ≤ c.corner i + 1 := by
  unfold top; split <;> omega

/-- The points of a cell. -/
def carrier (c : GridCell ι) : Set (ι → ℝ) :=
  Set.univ.pi fun i => Icc (c.corner i : ℝ) (c.top i : ℝ)

/-- The points of a cell with a free coordinate at an end of its interval. -/
def boundary (c : GridCell ι) : Set (ι → ℝ) :=
  {x ∈ c.carrier | ∃ i ∈ c.free, x i = (c.corner i : ℝ) ∨ x i = (c.top i : ℝ)}

/-- Membership in a cell, coordinatewise. -/
theorem mem_carrier {c : GridCell ι} {x : ι → ℝ} :
    x ∈ c.carrier ↔ ∀ i, (c.corner i : ℝ) ≤ x i ∧ x i ≤ (c.top i : ℝ) := by
  simp [carrier, Pi.le_def, forall_and]

/-- The corner is a point of the cell. -/
theorem corner_mem_carrier (c : GridCell ι) : (fun i => (c.corner i : ℝ)) ∈ c.carrier :=
  mem_carrier.2 fun i => ⟨le_rfl, Int.cast_le.2 (c.corner_le_top i)⟩

/-- The top is a point of the cell. -/
theorem top_mem_carrier (c : GridCell ι) : (fun i => (c.top i : ℝ)) ∈ c.carrier :=
  mem_carrier.2 fun i => ⟨Int.cast_le.2 (c.corner_le_top i), le_rfl⟩

/-- A cell lies in another exactly when its intervals do. -/
theorem carrier_subset_iff {c d : GridCell ι} :
    c.carrier ⊆ d.carrier ↔ ∀ i, d.corner i ≤ c.corner i ∧ c.top i ≤ d.top i := by
  refine ⟨fun h i => ?_, fun h x hx => mem_carrier.2 fun i => ?_⟩
  · exact ⟨Int.cast_le.1 (mem_carrier.1 (h c.corner_mem_carrier) i).1,
      Int.cast_le.1 (mem_carrier.1 (h c.top_mem_carrier) i).2⟩
  · exact ⟨(Int.cast_le.2 (h i).1).trans (mem_carrier.1 hx i).1,
      (mem_carrier.1 hx i).2.trans (Int.cast_le.2 (h i).2)⟩

/-- A cell is determined by its points. -/
theorem carrier_injective : Function.Injective (carrier : GridCell ι → Set (ι → ℝ)) := by
  intro c d h
  have h1 := carrier_subset_iff.1 h.le
  have h2 := carrier_subset_iff.1 h.ge
  have hc : c.corner = d.corner := funext fun i => le_antisymm (h2 i).1 (h1 i).1
  refine GridCell.ext hc (Finset.ext fun i => ?_)
  have ht : c.top i = d.top i := le_antisymm (h1 i).2 (h2 i).2
  have hci : c.corner i = d.corner i := congrFun hc i
  unfold top at ht
  split_ifs at ht <;> simp_all

/-- A cell is compact. -/
theorem isCompact_carrier (c : GridCell ι) : IsCompact c.carrier :=
  isCompact_univ_pi fun _ => isCompact_Icc

/-- A cell is closed. -/
theorem isClosed_carrier (c : GridCell ι) : IsClosed c.carrier :=
  c.isCompact_carrier.isClosed

/-- A cell is convex. -/
theorem convex_carrier (c : GridCell ι) : Convex ℝ c.carrier :=
  convex_pi fun _ _ => convex_Icc _ _

/-- The boundary of a cell lies in the cell. -/
theorem boundary_subset (c : GridCell ι) : c.boundary ⊆ c.carrier := fun _ hx => hx.1

/-- A cell that contains a point off the boundary of another contains that cell. -/
theorem carrier_subset_of_mem {c d : GridCell ι} {x : ι → ℝ} (hxc : x ∈ c.carrier)
    (hxb : x ∉ c.boundary) (hxd : x ∈ d.carrier) : c.carrier ⊆ d.carrier := by
  refine carrier_subset_iff.2 fun i => ?_
  have hc := mem_carrier.1 hxc i
  have hd := mem_carrier.1 hxd i
  by_cases hi : i ∈ c.free
  · have h1 : (c.corner i : ℝ) ≠ x i := fun h => hxb ⟨hxc, i, hi, Or.inl h.symm⟩
    have h2 : x i ≠ (c.top i : ℝ) := fun h => hxb ⟨hxc, i, hi, Or.inr h⟩
    have h3 : (c.corner i : ℝ) < (d.top i : ℝ) := lt_of_lt_of_le (lt_of_le_of_ne hc.1 h1) hd.2
    have h4 : (d.corner i : ℝ) < (c.top i : ℝ) := lt_of_le_of_lt hd.1 (lt_of_le_of_ne hc.2 h2)
    rw [Int.cast_lt] at h3 h4
    rw [top_of_mem hi] at h4 ⊢
    constructor <;> omega
  · rw [top_of_notMem hi] at hc ⊢
    have hx : x i = (c.corner i : ℝ) := le_antisymm hc.2 hc.1
    rw [hx, Int.cast_le, Int.cast_le] at hd
    exact hd

/-- The product of two cells, in the sum of the coordinate sets. -/
def prod (c : GridCell ι) (d : GridCell κ) : GridCell (ι ⊕ κ) :=
  ⟨Sum.elim c.corner d.corner, c.free.disjSum d.free⟩

/-- A point lies in a product of cells exactly when its two halves lie in the factors. -/
theorem mem_carrier_prod {c : GridCell ι} {d : GridCell κ} {x : ι ⊕ κ → ℝ} :
    x ∈ (c.prod d).carrier ↔ x ∘ Sum.inl ∈ c.carrier ∧ x ∘ Sum.inr ∈ d.carrier := by
  simp only [mem_carrier, Sum.forall, prod, top, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum,
    Sum.elim_inl, Sum.elim_inr, Function.comp_apply]

/-- A cell is a cube, its boundary the boundary of the cube. -/
theorem exists_param (c : GridCell ι) :
    ∃ φ : C(I^(Fin c.free.card), ι → ℝ), Function.Injective φ ∧ range φ = c.carrier ∧
      ∀ t, φ t ∈ c.boundary ↔ t ∈ Cube.boundary (Fin c.free.card) := by
  let e := c.free.equivFin
  let f : (I^(Fin c.free.card)) → ι → ℝ := fun t i =>
    if h : i ∈ c.free then (c.corner i : ℝ) + (t (e ⟨i, h⟩) : ℝ) else (c.corner i : ℝ)
  have hf : Continuous f := continuous_pi fun i => by
    by_cases h : i ∈ c.free
    · simp only [f, h, ↓reduceDIte]; fun_prop
    · simp only [f, h, ↓reduceDIte]; fun_prop
  have hfree : ∀ t (k : Fin c.free.card),
      f t (e.symm k) = (c.corner (e.symm k) : ℝ) + (t k : ℝ) := fun t k => by
    simp [f, (e.symm k).2]
  have hmem : ∀ t, f t ∈ c.carrier := fun t => mem_carrier.2 fun i => by
    by_cases h : i ∈ c.free
    · simp only [f, h, ↓reduceDIte, top_of_mem h, Int.cast_add, Int.cast_one]
      exact ⟨le_add_of_nonneg_right (t _).2.1, by gcongr; exact (t _).2.2⟩
    · simp [f, h, top_of_notMem h]
  refine ⟨⟨f, hf⟩, fun t t' h => funext fun k => ?_, Subset.antisymm
    (range_subset_iff.2 hmem) fun x hx => ?_, fun t => ?_⟩
  · have h' := congrFun h (e.symm k)
    change f t _ = f t' _ at h'
    rw [hfree, hfree] at h'
    exact Subtype.ext (add_left_cancel h')
  · have hx' := mem_carrier.1 hx
    refine ⟨fun k => ⟨x (e.symm k) - c.corner (e.symm k), ?_, ?_⟩, funext fun i => ?_⟩
    · exact sub_nonneg.2 (hx' _).1
    · have := (hx' (e.symm k)).2
      rw [top_of_mem (e.symm k).2] at this
      push_cast at this
      linarith
    · by_cases h : i ∈ c.free
      · simp [f, h]
      · have := hx' i
        rw [top_of_notMem h] at this
        simpa [f, h] using le_antisymm this.1 this.2
  · constructor
    · rintro ⟨-, i, hi, h⟩
      refine ⟨e ⟨i, hi⟩, h.imp (fun h => Subtype.ext ?_) fun h => Subtype.ext ?_⟩
      · simpa [f, hi] using h
      · simpa [f, hi, top_of_mem hi] using h
    · rintro ⟨k, hk⟩
      refine ⟨hmem t, _, (e.symm k).2, hk.imp (fun h => ?_) fun h => ?_⟩
      · change f t _ = _
        rw [hfree, h]; simp
      · change f t _ = _
        rw [hfree, top_of_mem (e.symm k).2, h]; simp

end GridCell

/-- A finite set of cells is a complex when it contains every cell inside one of its cells. -/
def IsComplex (K : Finset (GridCell ι)) : Prop :=
  ∀ c ∈ K, ∀ d : GridCell ι, d.carrier ⊆ c.carrier → d ∈ K

/-- The points of a finite set of cells. -/
def support (K : Finset (GridCell ι)) : Set (ι → ℝ) :=
  ⋃ c ∈ K, c.carrier

/-- Membership in the points of a set of cells. -/
theorem mem_support {K : Finset (GridCell ι)} {x : ι → ℝ} :
    x ∈ support K ↔ ∃ c ∈ K, x ∈ c.carrier := by
  simp [support]

/-- A cell of a set of cells lies in its points. -/
theorem carrier_subset_support {K : Finset (GridCell ι)} {c : GridCell ι} (hc : c ∈ K) :
    c.carrier ⊆ support K := fun _ hx => mem_support.2 ⟨c, hc, hx⟩

/-- More cells have more points. -/
theorem support_mono {K L : Finset (GridCell ι)} (h : L ⊆ K) : support L ⊆ support K :=
  biUnion_subset_biUnion_left fun _ hc => h hc

/-- The points of finitely many cells form a compact set. -/
theorem isCompact_support (K : Finset (GridCell ι)) : IsCompact (support K) :=
  K.finite_toSet.isCompact_biUnion fun c _ => c.isCompact_carrier

/-- The points of finitely many cells form a closed set. -/
theorem isClosed_support (K : Finset (GridCell ι)) : IsClosed (support K) :=
  (isCompact_support K).isClosed

/-- The points after adding a cell. -/
theorem support_insert [DecidableEq (GridCell ι)] (c : GridCell ι) (K : Finset (GridCell ι)) :
    support (insert c K) = c.carrier ∪ support K := by
  simp [support]

/-- The union of two complexes is a complex. -/
theorem IsComplex.union [DecidableEq (GridCell ι)] {K L : Finset (GridCell ι)} (hK : IsComplex K)
    (hL : IsComplex L) : IsComplex (K ∪ L) := fun c hc d hd => by
  rcases Finset.mem_union.1 hc with h | h
  exacts [Finset.mem_union_left _ (hK c h d hd), Finset.mem_union_right _ (hL c h d hd)]

/-- The empty set of cells is a complex. -/
theorem isComplex_empty : IsComplex (∅ : Finset (GridCell ι)) := fun _ h => by simp at h

/-- A new cell of a complex meets the old ones exactly in its boundary. -/
theorem IsComplex.carrier_inter_support [DecidableEq (GridCell ι)] {K : Finset (GridCell ι)}
    {c : GridCell ι} (hK : IsComplex K) (hc : IsComplex (insert c K)) (hcK : c ∉ K) :
    c.carrier ∩ support K = c.boundary := by
  refine Subset.antisymm ?_ ?_
  · rintro x ⟨hx, hxK⟩
    by_contra hb
    obtain ⟨d, hd, hxd⟩ := mem_support.1 hxK
    exact hcK (hK d hd c (GridCell.carrier_subset_of_mem hx hb hxd))
  · rintro x ⟨hx, i, hi, hxi⟩
    obtain ⟨k, hk, hxk⟩ : ∃ k : ℤ, (k = c.corner i ∨ k = c.top i) ∧ x i = (k : ℝ) :=
      hxi.elim (fun h => ⟨_, Or.inl rfl, h⟩) fun h => ⟨_, Or.inr rfl, h⟩
    let f : GridCell ι := ⟨Function.update c.corner i k, c.free.erase i⟩
    have hxf : x ∈ f.carrier := GridCell.mem_carrier.2 fun j => by
      rcases eq_or_ne j i with rfl | hj
      · simp [f, GridCell.top, hxk]
      · simpa [f, GridCell.top, hj] using GridCell.mem_carrier.1 hx j
    have hfc : f.carrier ⊆ c.carrier := GridCell.carrier_subset_iff.2 fun j => by
      rcases eq_or_ne j i with rfl | hj
      · have := c.corner_le_top j
        rcases hk with rfl | rfl <;> simp [f, GridCell.top] at this ⊢ <;> exact this
      · simp [f, GridCell.top, hj]
    have hne : f ≠ c := fun h => by
      have h' : c.free.erase i = c.free := congrArg GridCell.free h
      simp [Finset.erase_eq_self] at h'
      exact h' hi
    exact ⟨hx, mem_support.2 ⟨f, Finset.mem_of_mem_insert_of_ne
      (hc c (Finset.mem_insert_self c K) f hfc) hne, hxf⟩⟩

/-- **Induction over the cells.**  A complex `K` arises from a subcomplex `L` by attaching one
cell at a time; each cell meets the complex built before in its boundary. -/
theorem induction_on_cells [DecidableEq (GridCell ι)] {L K : Finset (GridCell ι)}
    (hL : IsComplex L) (hK : IsComplex K) (hLK : L ⊆ K) (P : Finset (GridCell ι) → Prop)
    (base : P L)
    (step : ∀ K' c, L ⊆ K' → IsComplex K' → IsComplex (insert c K') → c ∈ K → c ∉ K' →
      insert c K' ⊆ K → c.carrier ∩ support K' = c.boundary → P K' → P (insert c K')) :
    P K := by
  suffices H : ∀ K', IsComplex K' → L ⊆ K' → K' ⊆ K → P K' from H K hK hLK subset_rfl
  intro K'
  induction K' using Finset.strongInduction with
  | _ S ih =>
    intro hS hLS hSK
    by_cases hne : (S \ L).Nonempty
    · obtain ⟨c, hc, hmax⟩ :=
        (S \ L).exists_maximalFor GridCell.carrier hne
      rw [Finset.mem_sdiff] at hc
      have hS' : IsComplex (S.erase c) := by
        intro e he d hd
        obtain ⟨hec, heS⟩ := Finset.mem_erase.1 he
        refine Finset.mem_erase.2 ⟨fun hdc => ?_, hS e heS d hd⟩
        subst hdc
        by_cases heL : e ∈ L
        · exact hc.2 (hL e heL d hd)
        · exact hec (GridCell.carrier_injective
            (Subset.antisymm (hmax (Finset.mem_sdiff.2 ⟨heS, heL⟩) hd) hd))
      have hL' : L ⊆ S.erase c := fun d hd =>
        Finset.mem_erase.2 ⟨fun h => hc.2 (h ▸ hd), hLS hd⟩
      have hins : insert c (S.erase c) = S := Finset.insert_erase hc.1
      have h := step (S.erase c) c hL' hS' (by rwa [hins]) (hSK hc.1) (Finset.notMem_erase c S)
        (by rwa [hins]) (hS'.carrier_inter_support (by rwa [hins]) (Finset.notMem_erase c S))
        (ih _ (Finset.erase_ssubset hc.1) hS' hL' ((Finset.erase_subset c S).trans hSK))
      rwa [hins] at h
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hne
      rwa [Finset.Subset.antisymm hne hLS]

/-- The products of a complex with a complex form a complex. -/
theorem IsComplex.image_prod [DecidableEq (GridCell (ι ⊕ κ))] {K : Finset (GridCell ι)}
    {L : Finset (GridCell κ)} (hK : IsComplex K) (hL : IsComplex L) :
    IsComplex ((K ×ˢ L).image fun p => p.1.prod p.2) := by
  intro e he d hd
  obtain ⟨⟨c, f⟩, hp, rfl⟩ := Finset.mem_image.1 he
  obtain ⟨hc, hf⟩ := Finset.mem_product.1 hp
  let d₁ : GridCell ι := ⟨d.corner ∘ Sum.inl, d.free.toLeft⟩
  let d₂ : GridCell κ := ⟨d.corner ∘ Sum.inr, d.free.toRight⟩
  have hd₁₂ : d = d₁.prod d₂ := GridCell.ext (funext fun s => by cases s <;> rfl)
    Finset.toLeft_disjSum_toRight.symm
  rw [hd₁₂] at hd
  have h₁ : d₁.carrier ⊆ c.carrier := fun x hx => by
    have := hd (GridCell.mem_carrier_prod (x := Sum.elim x fun i => (d₂.corner i : ℝ)) |>.2
      ⟨by simpa using hx, by simpa using d₂.corner_mem_carrier⟩)
    simpa using (GridCell.mem_carrier_prod.1 this).1
  have h₂ : d₂.carrier ⊆ f.carrier := fun x hx => by
    have := hd (GridCell.mem_carrier_prod (x := Sum.elim (fun i => (d₁.corner i : ℝ)) x) |>.2
      ⟨by simpa using d₁.corner_mem_carrier, by simpa using hx⟩)
    simpa using (GridCell.mem_carrier_prod.1 this).2
  exact Finset.mem_image.2
    ⟨(d₁, d₂), Finset.mem_product.2 ⟨hK c hc d₁ h₁, hL f hf d₂ h₂⟩, hd₁₂.symm⟩

/-- The points of a product of complexes. -/
theorem mem_support_image_prod [DecidableEq (GridCell (ι ⊕ κ))] {K : Finset (GridCell ι)}
    {L : Finset (GridCell κ)} {x : ι ⊕ κ → ℝ} :
    x ∈ support ((K ×ˢ L).image fun p => p.1.prod p.2) ↔
      x ∘ Sum.inl ∈ support K ∧ x ∘ Sum.inr ∈ support L := by
  simp only [mem_support, Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨-, ⟨c, d, ⟨hc, hd⟩, rfl⟩, hx⟩
    exact ⟨⟨c, hc, (GridCell.mem_carrier_prod.1 hx).1⟩, d, hd, (GridCell.mem_carrier_prod.1 hx).2⟩
  · rintro ⟨⟨c, hc, hxc⟩, d, hd, hxd⟩
    exact ⟨_, ⟨c, d, ⟨hc, hd⟩, rfl⟩, GridCell.mem_carrier_prod.2 ⟨hxc, hxd⟩⟩

section Finite

variable [Fintype ι]

/-- Only finitely many cells lie in a given cell. -/
theorem finite_setOf_carrier_subset (c : GridCell ι) :
    {d : GridCell ι | d.carrier ⊆ c.carrier}.Finite := by
  refine Finite.of_finite_image (f := fun d => (d.corner, d.free)) (Finite.subset
    (Finite.prod (Finite.pi (t := fun i => Icc (c.corner i) (c.top i)) fun i => finite_Icc _ _)
      (finite_univ (α := Finset ι))) ?_)
    fun d _ e _ h => GridCell.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  rintro _ ⟨d, hd, rfl⟩
  exact ⟨fun i _ => ⟨(GridCell.carrier_subset_iff.1 hd i).1,
    (d.corner_le_top i).trans (GridCell.carrier_subset_iff.1 hd i).2⟩, mem_univ _⟩

/-- The cells inside a cell, as a finite set. -/
def faces (c : GridCell ι) : Finset (GridCell ι) :=
  (finite_setOf_carrier_subset c).toFinset

/-- Membership in the cells inside a cell. -/
theorem mem_faces {c d : GridCell ι} : d ∈ faces c ↔ d.carrier ⊆ c.carrier := by
  simp [faces]

/-- The cells inside a cell form a complex. -/
theorem isComplex_faces (c : GridCell ι) : IsComplex (faces c) := fun _ he _ hd =>
  mem_faces.2 (hd.trans (mem_faces.1 he))

/-- The points of the cells inside a cell are those of the cell. -/
theorem support_faces (c : GridCell ι) : support (faces c) = c.carrier :=
  Subset.antisymm (iUnion₂_subset fun _ hd => mem_faces.1 hd)
    (carrier_subset_support (mem_faces.2 subset_rfl))

/-- The proper faces of a cell, as a finite set. -/
def properFaces [DecidableEq (GridCell ι)] (c : GridCell ι) : Finset (GridCell ι) :=
  (faces c).erase c

/-- The proper faces of a cell form a complex. -/
theorem isComplex_properFaces [DecidableEq (GridCell ι)] (c : GridCell ι) :
    IsComplex (properFaces c) := by
  intro e he d hd
  obtain ⟨hec, he⟩ := Finset.mem_erase.1 he
  refine Finset.mem_erase.2 ⟨fun h => hec ?_, isComplex_faces c e he d hd⟩
  exact GridCell.carrier_injective (Subset.antisymm (mem_faces.1 he) (h ▸ hd))

/-- The points of the proper faces of a cell are the boundary. -/
theorem support_properFaces [DecidableEq (GridCell ι)] (c : GridCell ι) :
    support (properFaces c) = c.boundary := by
  have hins : insert c (properFaces c) = faces c :=
    Finset.insert_erase (mem_faces.2 subset_rfl)
  have h := (isComplex_properFaces c).carrier_inter_support
    (by rw [hins]; exact isComplex_faces c) (Finset.notMem_erase _ _)
  rw [inter_eq_self_of_subset_right] at h
  · exact h
  · exact (support_mono (Finset.erase_subset _ _)).trans (support_faces c).subset

/-- The unit cube as a cell. -/
def unitCell (κ : Type*) [Fintype κ] : GridCell κ :=
  ⟨0, Finset.univ⟩

/-- The unit cell is the set of points with coordinates in the unit interval. -/
theorem mem_carrier_unitCell {κ : Type*} [DecidableEq κ] [Fintype κ] {x : κ → ℝ} :
    x ∈ (unitCell κ).carrier ↔ ∀ i, x i ∈ Icc (0 : ℝ) 1 := by
  simp [GridCell.mem_carrier, unitCell, GridCell.top]

/-- The boundary of the unit cell. -/
theorem mem_boundary_unitCell {κ : Type*} [DecidableEq κ] [Fintype κ] {x : κ → ℝ} :
    x ∈ (unitCell κ).boundary ↔ (∀ i, x i ∈ Icc (0 : ℝ) 1) ∧ ∃ i, x i = 0 ∨ x i = 1 := by
  rw [← mem_carrier_unitCell]
  simp [GridCell.boundary, unitCell, GridCell.top]

/-- The only cell of the unit cell that is not in its boundary has all coordinates free. -/
theorem eq_unitCell_of_notMem_properFaces {κ : Type*} [DecidableEq κ] [Fintype κ]
    [DecidableEq (GridCell κ)] {d : GridCell κ} (hd : d ∈ faces (unitCell κ))
    (hd' : d ∉ properFaces (unitCell κ)) : d = unitCell κ := by
  by_contra h
  exact hd' (Finset.mem_erase.2 ⟨h, hd⟩)

/-- **Complex neighbourhoods.**  A compact set inside an open set has, after a rescaling, a
complex around it inside the open set. -/
theorem exists_isComplex_of_isCompact {A U : Set (ι → ℝ)} (hA : IsCompact A) (hU : IsOpen U)
    (hAU : A ⊆ U) :
    ∃ (s : ℝ) (K : Finset (GridCell ι)), 0 < s ∧ IsComplex K ∧ (∀ x ∈ A, s • x ∈ support K) ∧
      ∀ y ∈ support K, s⁻¹ • y ∈ U := by
  classical
  obtain ⟨δ, hδ, hδU⟩ := hA.exists_cthickening_subset_open hU hAU
  let s : ℝ := δ⁻¹
  have hs : 0 < s := inv_pos.2 hδ
  let big : (ι → ℝ) → GridCell ι := fun x => ⟨fun i => ⌊s * x i⌋, Finset.univ⟩
  have hbig : ∀ x, s • x ∈ (big x).carrier := fun x => GridCell.mem_carrier.2 fun i => by
    simp only [big, GridCell.top, Finset.mem_univ, if_true, Pi.smul_apply, smul_eq_mul,
      Int.cast_add, Int.cast_one]
    exact ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩
  have hfin : (big '' A).Finite := by
    obtain ⟨C, hC⟩ := hA.isBounded.exists_norm_le
    have hsub : big '' A ⊆ (fun v => (⟨v, Finset.univ⟩ : GridCell ι)) ''
        (Set.univ.pi fun _ : ι => Icc ⌊-(s * C)⌋ ⌊s * C⌋) := by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨_, fun i _ => ?_, rfl⟩
      have hxi : |x i| ≤ C := (norm_le_pi_norm x i).trans (hC x hx)
      rw [abs_le] at hxi
      refine ⟨Int.floor_le_floor ?_, Int.floor_le_floor ?_⟩
      · rw [← mul_neg]; exact mul_le_mul_of_nonneg_left hxi.1 hs.le
      · exact mul_le_mul_of_nonneg_left hxi.2 hs.le
    exact ((Finite.pi fun _ => finite_Icc _ _).image _).subset hsub
  refine ⟨s, hfin.toFinset.biUnion faces, hs, ?_, ?_, ?_⟩
  · intro e he d hd
    obtain ⟨c, hc, hec⟩ := Finset.mem_biUnion.1 he
    exact Finset.mem_biUnion.2 ⟨c, hc, isComplex_faces c e hec d hd⟩
  · intro x hx
    refine mem_support.2 ⟨big x, Finset.mem_biUnion.2 ⟨big x, ?_, mem_faces.2 subset_rfl⟩, hbig x⟩
    exact hfin.mem_toFinset.2 ⟨x, hx, rfl⟩
  · intro y hy
    obtain ⟨d, hd, hyd⟩ := mem_support.1 hy
    obtain ⟨c, hc, hdc⟩ := Finset.mem_biUnion.1 hd
    obtain ⟨x, hx, rfl⟩ := hfin.mem_toFinset.1 hc
    refine hδU (Metric.mem_cthickening_of_dist_le _ x δ A hx ((dist_pi_le_iff hδ.le).2 fun i => ?_))
    have h1 := GridCell.mem_carrier.1 (mem_faces.1 hdc hyd) i
    have h2 := GridCell.mem_carrier.1 (hbig x) i
    simp only [big, GridCell.top, Finset.mem_univ, if_true, Int.cast_add, Int.cast_one,
      Pi.smul_apply, smul_eq_mul] at h1 h2
    have h3 : |y i - s * x i| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    rw [Real.dist_eq]
    calc |(s⁻¹ • y) i - x i| = s⁻¹ * |y i - s * x i| := by
          rw [← abs_of_pos (inv_pos.2 hs), ← abs_mul, Pi.smul_apply, smul_eq_mul, mul_sub,
            ← mul_assoc (s⁻¹) s, inv_mul_cancel₀ hs.ne', one_mul, abs_of_pos (inv_pos.2 hs)]
      _ ≤ s⁻¹ * 1 := mul_le_mul_of_nonneg_left h3 (inv_pos.2 hs).le
      _ = δ := by simp [s]

end Finite

end HomotopyFinite
