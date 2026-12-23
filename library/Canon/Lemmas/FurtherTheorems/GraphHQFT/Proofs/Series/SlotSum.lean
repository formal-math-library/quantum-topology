/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.SlotColouring

/-!
# A coupon next to a coupon with one slot as a sum over colourings

The weight of the composite of a coupon with a morphism at one strand is a sum over the colourings
of the annulus between the two.

## Main results

* `FurtherTheorems.GraphHQFT.sum_slotColouring_comp`: a morphism at one strand last.
* `FurtherTheorems.GraphHQFT.sum_slotColouring_placeHom`: a morphism at one strand first.
-/

open Set Function CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open DefectTQFT DefectTQFT.TetraSystem
open FieldTheoryResults.SurgeryHQFT FieldTheoryResults.CouponRows FieldTheoryResults.CouponWeights FurtherProofs.HQFTComparison
open FieldTheoryResults.DeltaSurface
open HQFT HQFT.StateSum TensorCat.Grading TensorCat.Grading.GCentre DefectTQFT.SurgeryHQFT
open CenterInduction Pivotal CategoryTheory.Semisimple
open scoped Classical

universe w w' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

section Cells

variable {G J I₀ : Type*} {ι : Type} [Group G] {deg : J → G} {st : J → J → J → Finset I₀}
  {hi lo : ι → J}

/-- One of some cells with states. -/
theorem isStateCell_of_isStateCells {t : J} {x : G × ι} {r₂ : List (G × ι)} {z : Cell J I₀}
    {l₂ : List (Cell J I₀)} : ∀ (r₁ : List (G × ι)) (v : J) (l₁ : List (Cell J I₀)),
      l₁.length = r₁.length → IsStateCells deg st t (dualRow hi lo ((r₁ ++ x :: r₂).map
        (moveLabel 1))) v (l₁ ++ z :: l₂) →
        IsStateCell deg st (dualSlit hi lo (moveLabel 1 x)) (endSide v l₁) z
  | [], _, [], _, h => h.1
  | _ :: r₁, _, y :: l₁, hl, h =>
    isStateCell_of_isStateCells r₁ y.side l₁ (Nat.succ.inj hl) h.2
  | [], _, _ :: _, hl, _ => by simp at hl
  | _ :: _, _, [], hl, _ => by simp at hl

theorem endSide_map {J J' I₀ : Type*} (f : J → J') : ∀ (v : J) (l : List (Cell J I₀)),
    endSide (f v) (l.map (Cell.map f)) = f (endSide v l)
  | _, [] => rfl
  | _, y :: l => endSide_map f y.side l

end Cells

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {R : Reps k γ} {ι : Type} [Finite ι] {hi lo : ι → R.Label}

/-- **Finitely many degrees** for some cells and rows. -/
theorem exists_degrees_slot (A : Finset G) (q : List (G × ι)) (L : List (Cell R.Label ℕ))
    (x : G × ι) (g : G) : ∃ E : Finset G, A ⊆ E ∧ (∀ g ∈ E, g⁻¹ ∈ E) ∧ (∀ s ∈ q, s.1⁻¹ ∈ E) ∧
      (∀ c ∈ L, c ∈ range (Cell.map (R.incl E))) ∧
      ∃ hE : ∀ a, (hi a).1 ∈ E ∧ (lo a).1 ∈ E, IsCellsCovered (_root_.StateSum.Graded.label R.S E) γ
        (_root_.StateSum.Graded.labelDeg E) [dualSlit (fun a => labelIn (hi a) (hE a).1)
          (fun a => labelIn (lo a) (hE a).2) (moveLabel 1 x)] g := by
  let s := (1 * x.1)⁻¹
  let B : Set G := A ∪ (range (fun a => (hi a).1) ∪ range fun a => (lo a).1) ∪
    (((fun s : G × ι => s.1) '' {s | s ∈ q}) ∪ ⋃ c ∈ {c | c ∈ L}, Sigma.fst '' {j | j ∈ c.labels}) ∪
    {s, g * s⁻¹, g * s⁻¹ * (hi x.2).1, (lo x.2).1⁻¹ * s, g * s⁻¹ * (hi x.2).1 * ((lo x.2).1⁻¹ * s)}
  have hB : B.Finite := ((A.finite_toSet.union ((finite_range _).union (finite_range _))).union
    (((List.finite_toSet q).image _).union ((List.finite_toSet L).biUnion fun c _ =>
      (List.finite_toSet c.labels).image _))).union (toFinite _)
  let E := (hB.union hB.inv).toFinset
  have hmem : ∀ {g}, g ∈ B → g ∈ E := fun h => (Finite.mem_toFinset _).2 (.inl h)
  have hinv : ∀ g ∈ E, g⁻¹ ∈ E := fun g hg => (Finite.mem_toFinset _).2
    (((Finite.mem_toFinset _).1 hg).symm.imp id fun h => Set.inv_mem_inv.2 h)
  refine ⟨E, fun g hg => hmem (.inl (.inl (.inl hg))), hinv, fun s hs =>
    hinv _ (hmem (.inl (.inr (.inl ⟨s, hs, rfl⟩)))), fun c hc => ?_, fun a =>
      ⟨hmem (.inl (.inl (.inr (.inl ⟨a, rfl⟩)))), hmem (.inl (.inl (.inr (.inr ⟨a, rfl⟩))))⟩,
    ⟨?_, ?_, ?_, ?_, ?_⟩, trivial⟩
  · have h : ∀ j ∈ c.labels, j.1 ∈ E := fun j hj =>
      hmem (.inl (.inr (.inr (mem_biUnion hc ⟨j, hj, rfl⟩))))
    simp only [Cell.labels, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at h
    exact ⟨⟨labelIn _ h.1, labelIn _ h.2.1, labelIn _ h.2.2.1, labelIn _ h.2.2.2.1,
      labelIn _ h.2.2.2.2, c.state⟩, rfl⟩
  all_goals
    exact _root_.StateSum.Graded.covers_label R.isRepresentative E
      (hmem (.inr (by simp [s, cellsDegree, moveLabel, _root_.StateSum.Graded.labelDeg])))

variable (hγ : γ.IsGFusion k) [IsIdempotentComplete C]
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  (cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A)

/-- Cells with a weight have states. -/
theorem isStateCells_of_cellsWeight_ne_zero {E : Finset G}
    (hE : ∀ a, (hi a).1 ∈ E ∧ (lo a).1 ∈ E) {r r' : List (G × ι)} (hr : ∀ s ∈ r, s.1⁻¹ ∈ E)
    (f : rowObj (Crossing.structure' hγ.anchor cr) (slit hi lo) r ⟶
      rowObj (Crossing.structure' hγ.anchor cr) (slit hi lo) r') {v t : R.FinLabel E}
    {l l' : List (Cell (R.FinLabel E) ℕ)}
    (h : cellsWeight hγ cr f (R.incl E v) (R.incl E t) (l.map (Cell.map (R.incl E)))
      (l'.map (Cell.map (R.incl E))) ≠ 0) :
    IsStateCells (_root_.StateSum.Graded.labelDeg E)
      (fun a b c => Finset.range (R.rank (R.incl E a) (R.incl E b) (R.incl E c))) t
      (dualRow (fun a => labelIn (hi a) (hE a).1) (fun a => labelIn (lo a) (hE a).2)
        (r'.map (moveLabel 1))) v l := by
  by_contra hl
  refine h ((cellsWeight_incl hγ cr f hE hr v t l l').trans ?_)
  have key := cellsVector_eq_zero_of_not_isStateCells (_root_.StateSum.Graded.label R.S E)
    (fun j => ((_root_.StateSum.Graded.label R.S E j)ᘁ : C)) (fun j => R.finTraceDual j)
    (fun a b e => R.B (R.incl E a) (R.incl E b) (R.incl E e))
    (fun a b e => R.B' (R.incl E a) (R.incl E b) (R.incl E e)) R.isRepresentative
    (_root_.StateSum.Graded.isLabelFamily_label R.isRepresentative E).mem
    (fun a b c i hi => ?_) t _ v l hl
  · refine (congrArg (fun u => _root_.StateSum.scalarTraceForm k _ (u ≫ _) * _) key).trans ?_
    rw [zero_comp, map_zero, zero_mul]
  · rw [Finset.mem_range, not_lt] at hi
    exact ⟨R.B_eq_zero _ _ _ _ hi, R.B'_eq_zero _ _ _ _ hi⟩

variable {x y : G × ι}
  (h : ((Crossing.structure' hγ.anchor cr).action.F x.1).obj (slit hi lo x.2) ⟶
    ((Crossing.structure' hγ.anchor cr).action.F y.1).obj (slit hi lo y.2))
  {r r₁ r₂ : List (G × ι)} (v t : R.Label) (l : List (Cell R.Label ℕ))
  {l₁ l₂ : List (Cell R.Label ℕ)} (hl : l₁.length = r₁.length)
  {ρ : PathDegree slotPattern.Space G} {Y : Type} [TopologicalSpace Y]
  {tri : Fin 4 → C(stdSimplex ℝ (Fin 3), Y)} (htri : IsRing tri) {d : Fin 4 → Fin 3 → G}
  (c₀ : Colouring tri d R) (hv : endSide v l₁ = c₀.label 0 1)

include htri hv hl in
/-- **The weight of a coupon with a morphism at one strand last**, as a sum over the colourings of
the annulus between the two. -/
theorem sum_slotColouring_comp
    (f : rowObj (Crossing.structure' hγ.anchor cr) (slit hi lo) r ⟶
      rowObj (Crossing.structure' hγ.anchor cr) (slit hi lo) (r₁ ++ x :: r₂))
    (hd : ∀ m l, slotDegree ρ (false, m) l = d m l) (hhi : (hi x.2).1 = slotDegree ρ (true, 1) 2)
    (hcut : slotDegree ρ (true, 3) 2 = x.1⁻¹) :
    (∑ c : Colouring slotTri (slotDegree ρ) R,
      if ((∀ m l, c.label (false, m) l = c₀.label m l) ∧
          ∀ m, c.state (false, m) = c₀.state m) ∧
        c.label (true, 1) 2 = hi x.2 ∧ c.label (true, 2) 0 = lo x.2
      then sideDims (ringCell (fun m => c.label (true, m)) fun m => c.state (true, m)) *
        cellsWeight hγ cr (placeHom (Crossing.structure' hγ.anchor cr) (slit hi lo) [] h [])
          (c₀.label 0 1) (c₀.label 3 1) [ringCell c₀.label c₀.state]
          [ringCell (fun m => c.label (true, m)) fun m => c.state (true, m)] *
        cellsWeight hγ cr f v t
          (l₁ ++ ringCell (fun m => c.label (true, m)) (fun m => c.state (true, m)) :: l₂) l
      else 0) =
      cellsWeight hγ cr (f ≫ placeHom _ _ r₂ h r₁) v t (l₁ ++ ringCell c₀.label c₀.state :: l₂)
        l := by
  let A : Finset G := {v.1, t.1, x.1⁻¹} ∪ Finset.univ.image
    fun p : Fin 4 × Fin 3 => slotDegree ρ (true, p.1) p.2
  obtain ⟨E, hA, hinv, hr, hL, hE, hc⟩ := exists_degrees_slot (R := R) (hi := hi) (lo := lo) A r
    (l ++ (l₁ ++ ringCell c₀.label c₀.state :: l₂)) x (c₀.label 3 1).1
  obtain ⟨N, hN⟩ := R.exists_rank_le E
  simp only [A, Finset.union_subset_iff, Finset.insert_subset_iff, Finset.singleton_subset_iff,
    Finset.image_subset_iff, Finset.mem_univ, true_imp_iff, Prod.forall] at hA
  simp only [List.mem_append, List.mem_cons, or_imp, forall_and, forall_eq] at hL
  have hlift : ∀ {L : List (Cell R.Label ℕ)}, (∀ c ∈ L, c ∈ range (Cell.map (R.incl E))) →
      ∃ L' : List (Cell (R.FinLabel E) ℕ), L'.map (Cell.map (R.incl E)) = L :=
    fun h => (range_list_map _).ge h
  obtain ⟨l, rfl⟩ := hlift hL.1
  obtain ⟨l₁, rfl⟩ := hlift hL.2.1
  obtain ⟨c, hc'⟩ := hL.2.2.1
  obtain ⟨l₂, rfl⟩ := hlift hL.2.2.2
  obtain ⟨⟨hv', ht, hx⟩, hA⟩ := hA
  obtain ⟨v, rfl⟩ : ∃ v', R.incl E v' = v := ⟨labelIn v hv', rfl⟩
  obtain ⟨t, rfl⟩ : ∃ t', R.incl E t' = t := ⟨labelIn t ht, rfl⟩
  have hb : R.incl E c.side = c₀.label 3 1 := congrArg Cell.side hc'
  rw [endSide_map] at hv
  rw [← hb] at hc
  rw [← hc', ← hv, ← hb]
  refine Eq.trans (sum_slotColouring htri c₀ false hd c.side hb hA hN hhi (fun z => sideDims z *
    cellsWeight hγ cr (placeHom (Crossing.structure' hγ.anchor cr) (slit hi lo) [] h [])
      (R.incl E (endSide v l₁)) (R.incl E c.side) [c.map (R.incl E)] [z] *
    cellsWeight hγ cr f (R.incl E v) (R.incl E t) (l₁.map (Cell.map (R.incl E)) ++ z ::
      l₂.map (Cell.map (R.incl E))) (l.map (Cell.map (R.incl E)))) fun z hz => ?_) ?_
  · have hz₁ := right_ne_zero_of_mul hz
    have hs := isStateCell_of_isStateCells r₁ v l₁ (by simpa using hl)
      (isStateCells_of_cellsWeight_ne_zero hγ cr hE hr f (v := v) (t := t)
      (l := l₁ ++ (z.cell c.side).mapState Fin.val :: l₂) (l' := l) (by
        rw [List.map_append, List.map_cons]
        exact hz₁))
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hs
    refine ⟨h₁.trans ((congrArg (·⁻¹) (one_mul x.1)).trans hcut.symm), ?_, Finset.mem_range.1 h₃,
      Finset.mem_range.1 h₄, Finset.mem_range.1 h₅⟩
    exact hv ▸ Finset.mem_range.1 h₂
  · have key := cellsWeight_comp_placeHom hγ cr hE hinv hN h v t (l := l) (l₂ := l₂)
      ((List.length_map _).symm.trans hl) c f hr hx hc
    rw [List.map_append, List.map_cons] at key
    exact key.symm

include htri hv hl in
/-- **The weight of a coupon with a morphism at one strand first**, as a sum over the colourings of
the annulus between the two. -/
theorem sum_slotColouring_placeHom
    (f : rowObj (Crossing.structure' hγ.anchor cr) (slit hi lo) (r₁ ++ y :: r₂) ⟶
      rowObj (Crossing.structure' hγ.anchor cr) (slit hi lo) r)
    (hd : ∀ m l, slotDegree ρ (true, m) l = d m l) (hhi : (hi y.2).1 = slotDegree ρ (false, 1) 2)
    (hcut : slotDegree ρ (false, 3) 2 = y.1⁻¹) :
    (∑ c : Colouring slotTri (slotDegree ρ) R,
      if ((∀ m l, c.label (true, m) l = c₀.label m l) ∧
          ∀ m, c.state (true, m) = c₀.state m) ∧
        c.label (false, 1) 2 = hi y.2 ∧ c.label (false, 2) 0 = lo y.2
      then sideDims (ringCell (fun m => c.label (false, m)) fun m => c.state (false, m)) *
        cellsWeight hγ cr (placeHom (Crossing.structure' hγ.anchor cr) (slit hi lo) [] h [])
          (c₀.label 0 1) (c₀.label 3 1)
          [ringCell (fun m => c.label (false, m)) fun m => c.state (false, m)]
          [ringCell c₀.label c₀.state] *
        cellsWeight hγ cr f v t l
          (l₁ ++ ringCell (fun m => c.label (false, m)) (fun m => c.state (false, m)) :: l₂)
      else 0) =
      cellsWeight hγ cr (placeHom _ _ r₂ h r₁ ≫ f) v t l
        (l₁ ++ ringCell c₀.label c₀.state :: l₂) := by
  let A : Finset G := {v.1, t.1, x.1⁻¹, y.1⁻¹} ∪ Finset.univ.image
    fun p : Fin 4 × Fin 3 => slotDegree ρ (false, p.1) p.2
  obtain ⟨E, hA, hinv, hr, hL, hE, hc⟩ := exists_degrees_slot (R := R) (hi := hi) (lo := lo) A
    (r₁ ++ r₂) (l ++ (l₁ ++ ringCell c₀.label c₀.state :: l₂)) y (c₀.label 3 1).1
  obtain ⟨N, hN⟩ := R.exists_rank_le E
  simp only [A, Finset.union_subset_iff, Finset.insert_subset_iff, Finset.singleton_subset_iff,
    Finset.image_subset_iff, Finset.mem_univ, true_imp_iff, Prod.forall] at hA
  simp only [List.mem_append, List.mem_cons, or_imp, forall_and, forall_eq] at hL
  have hlift : ∀ {L : List (Cell R.Label ℕ)}, (∀ c ∈ L, c ∈ range (Cell.map (R.incl E))) →
      ∃ L' : List (Cell (R.FinLabel E) ℕ), L'.map (Cell.map (R.incl E)) = L :=
    fun h => (range_list_map _).ge h
  obtain ⟨l, rfl⟩ := hlift hL.1
  obtain ⟨l₁, rfl⟩ := hlift hL.2.1
  obtain ⟨c, hc'⟩ := hL.2.2.1
  obtain ⟨l₂, rfl⟩ := hlift hL.2.2.2
  obtain ⟨⟨hv', ht, hx, hy⟩, hA⟩ := hA
  obtain ⟨v, rfl⟩ : ∃ v', R.incl E v' = v := ⟨labelIn v hv', rfl⟩
  obtain ⟨t, rfl⟩ : ∃ t', R.incl E t' = t := ⟨labelIn t ht, rfl⟩
  have hb : R.incl E c.side = c₀.label 3 1 := congrArg Cell.side hc'
  rw [endSide_map] at hv
  rw [← hb] at hc
  rw [← hc', ← hv, ← hb]
  refine Eq.trans (sum_slotColouring htri c₀ true hd c.side hb hA hN hhi (fun z => sideDims z *
    cellsWeight hγ cr (placeHom (Crossing.structure' hγ.anchor cr) (slit hi lo) [] h [])
      (R.incl E (endSide v l₁)) (R.incl E c.side) [z] [c.map (R.incl E)] *
    cellsWeight hγ cr f (R.incl E v) (R.incl E t) (l.map (Cell.map (R.incl E)))
      (l₁.map (Cell.map (R.incl E)) ++ z :: l₂.map (Cell.map (R.incl E)))) fun z hz => ?_) ?_
  · obtain ⟨⟨h₁, h₂, h₃, h₄, h₅⟩, -⟩ := isStateCells_of_cellsWeight_ne_zero hγ cr hE
      (r := [x]) (r' := [y]) (by simpa using hx) (placeHom _ (slit hi lo) [] h [])
      (l := [(z.cell c.side).mapState Fin.val]) (l' := [c])
      (right_ne_zero_of_mul (left_ne_zero_of_mul hz))
    refine ⟨h₁.trans ((congrArg (·⁻¹) (one_mul y.1)).trans hcut.symm), ?_, Finset.mem_range.1 h₃,
      Finset.mem_range.1 h₄, Finset.mem_range.1 h₅⟩
    exact hv ▸ Finset.mem_range.1 h₂
  · have key := cellsWeight_placeHom_comp hγ cr hE hinv hN h v t (l := l) (l₂ := l₂)
      ((List.length_map _).symm.trans hl) c f hr hx hy hc
    rw [List.map_append, List.map_cons] at key
    exact key.symm

end FurtherTheorems.GraphHQFT

end
