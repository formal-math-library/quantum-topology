import Canon.Lemmas.HigherFusion.Ribbon.Cells.Basic
import Canon.Lemmas.HigherFusion.Ribbon.Proofs.RegionMoves

/-!
# Cells over a simplex are isomorphic to constant cells

The endpoints of two separated families of intervals over a simplex, with the same numbers of
intervals, and the middles of the intervals are carried to each other by a move of the coordinates.
This move is an isomorphism of the cells of the families, by framed maps of the strand regions that
restrict to the stratified spaces.  So every cell over a simplex is isomorphic to a standard cell
over the point.

## Main definitions

* `HigherFusion.halves`: the first half and the last quarter of every interval of a family.
* `HigherFusion.middleMove`: the move of the coordinates.
* `HigherFusion.SimplexCell.pairIso`: the isomorphism of cells.

## Main results

* `HigherFusion.nonempty_pairIso_standard`, `HigherFusion.nonempty_fatIso_standard`,
  `HigherFusion.nonempty_thinIso_standard`: cells are isomorphic to constant ones.
-/

open CategoryTheory HigherBord Opposite Simplicial TangleGeneral.Generation

noncomputable section

namespace HigherFusion

open Region

open ParameterSpace (simplex)

variable {k l q : ℕ}

/-- The point that divides an interval in the ratio `r : 1 - r`. -/
def divide (I : IntSimplex k l) (r : ℝ) (j : Fin (k + 1)) (s : ExtSimplex l) : ℝ :=
  I.a j s + r * (I.b j s - I.a j s)

/-- The points that divide an interval are in their order. -/
theorem divide_lt_divide (I : IntSimplex k l) {r r' : ℝ} (h : r < r') (j : Fin (k + 1))
    (s : ExtSimplex l) : divide I r j s < divide I r' j s :=
  add_lt_add_right (mul_lt_mul_of_pos_right h (sub_pos.2 (I.lt j s))) _

/-- The points that divide an interval depend smoothly on the parameter. -/
theorem isSmooth_divide (I : IntSimplex k l) (r : ℝ) (j : Fin (k + 1)) :
    ExtSimplex.IsSmooth (divide I r j) :=
  (I.smooth_a j).add ((ExtSimplex.isSmooth_const r).mul ((I.smooth_b j).sub (I.smooth_a j)))

/-- The first half and the last quarter of every interval are separated. -/
theorem divide_halves_lt {I : IntSimplex k l} (hI : IsSeparatedFamily I)
    {n n' : Fin (2 * k + 1 + 1)} (h : n < n') (s : ExtSimplex l) :
    divide I (if (n : ℕ) % 2 = 0 then 1 / 2 else 1) ⟨n / 2, by omega⟩ s <
      divide I (if (n' : ℕ) % 2 = 0 then 0 else 3 / 4) ⟨n' / 2, by omega⟩ s := by
  have h : (n : ℕ) < n' := h
  rcases (Nat.div_le_div_right h.le : (n : ℕ) / 2 ≤ n' / 2).lt_or_eq with hj | hj
  · have h₁ := (I.lt ⟨n / 2, by omega⟩ s)
    have h₂ := hI ⟨n / 2, by omega⟩ ⟨n' / 2, by omega⟩ hj s
    have h₃ := (I.lt ⟨n' / 2, by omega⟩ s)
    unfold divide
    split_ifs <;> linarith
  · rw [if_pos (by omega), if_neg (by omega)]
    simp only [hj]
    exact divide_lt_divide I (by norm_num) _ s

/-- The first half and the last quarter of every interval of a separated family. -/
def halves (I : IntSimplex k l) (hI : IsSeparatedFamily I) : IntSimplex (2 * k + 1) l :=
  have hlt : ∀ (n : Fin (2 * k + 1 + 1)) (s : ExtSimplex l),
      divide I (if (n : ℕ) % 2 = 0 then 0 else 3 / 4) ⟨n / 2, by omega⟩ s <
        divide I (if (n : ℕ) % 2 = 0 then 1 / 2 else 1) ⟨n / 2, by omega⟩ s := fun n s =>
    divide_lt_divide I (by split_ifs <;> norm_num) _ s
  { a := fun n => divide I (if (n : ℕ) % 2 = 0 then 0 else 3 / 4) ⟨n / 2, by omega⟩
    b := fun n => divide I (if (n : ℕ) % 2 = 0 then 1 / 2 else 1) ⟨n / 2, by omega⟩
    smooth_a := fun _ => isSmooth_divide I _ _
    smooth_b := fun _ => isSmooth_divide I _ _
    lt := hlt
    a_mono := fun n n' h s => by
      obtain rfl | h := h.eq_or_lt
      exacts [le_rfl, ((hlt n s).trans (divide_halves_lt hI h s)).le]
    b_mono := fun n n' h s => by
      obtain rfl | h := h.eq_or_lt
      exacts [le_rfl, ((divide_halves_lt hI h s).trans (hlt n' s)).le] }

/-- The endpoints and the middle of an interval are endpoints of its halves. -/
theorem halves_apply {I : IntSimplex k l} (hI : IsSeparatedFamily I) (j : Fin (k + 1))
    (s : ExtSimplex l) : (halves I hI).a ⟨2 * j, by omega⟩ s = I.a j s ∧
      (halves I hI).b ⟨2 * j, by omega⟩ s = (I.a j s + I.b j s) / 2 ∧
      (halves I hI).b ⟨2 * j + 1, by omega⟩ s = I.b j s := by
  have h₀ : (⟨2 * (j : ℕ) / 2, by omega⟩ : Fin (k + 1)) = j := Fin.ext (by simp)
  have h₁ : (⟨(2 * (j : ℕ) + 1) / 2, by omega⟩ : Fin (k + 1)) = j := Fin.ext (by simp; omega)
  simp only [halves, divide, h₀, h₁]
  refine ⟨?_, ?_, ?_⟩
  · rw [if_pos (by omega)]
    ring
  · rw [if_pos (by omega)]
    ring
  · rw [if_neg (by omega)]
    ring

/-- The halves are separated. -/
theorem isSeparatedFamily_halves {I : IntSimplex k l} (hI : IsSeparatedFamily I) :
    IsSeparatedFamily (halves I hI) := fun _ _ h s => divide_halves_lt hI h s

variable {len : Fin 3 → ℕ} {I K : ∀ i, IntSimplex (len i) q} (hI : ∀ i, IsSeparatedFamily (I i))
  (hK : ∀ i, IsSeparatedFamily (K i))

/-- The move of the coordinates that carries the endpoints and the middles of separated intervals to
those of others. -/
def middleMove : BoxMove 3 q :=
  transportMove (fun i => halves (I i) (hI i)) (fun i => halves (K i) (hK i))
    (fun i => isSeparatedFamily_halves (hI i)) fun i => isSeparatedFamily_halves (hK i)

/-- The move carries endpoints and middles to endpoints and middles. -/
theorem middleMove_divide (i : Fin 3) (j : Fin (len i + 1)) (s : ExtSimplex q) :
    (middleMove hI hK).toFun i s ((I i).a j s) = (K i).a j s ∧
      (middleMove hI hK).toFun i s (((I i).a j s + (I i).b j s) / 2) =
        ((K i).a j s + (K i).b j s) / 2 ∧
      (middleMove hI hK).toFun i s ((I i).b j s) = (K i).b j s := by
  have h := congrFun (intervals_transportMove (fun i => halves (I i) (hI i))
    (fun i => halves (K i) (hK i)) (fun i => isSeparatedFamily_halves (hI i))
      fun i => isSeparatedFamily_halves (hK i)) i
  have ha : ∀ n, (middleMove hI hK).toFun i s ((halves (I i) (hI i)).a n s) =
      (halves (K i) (hK i)).a n s := fun n => by
    rw [← h]
    exact (middleMove hI hK).toFun_inv i s _
  have hb : ∀ n, (middleMove hI hK).toFun i s ((halves (I i) (hI i)).b n s) =
      (halves (K i) (hK i)).b n s := fun n => by
    rw [← h]
    exact (middleMove hI hK).toFun_inv i s _
  have h₁ := halves_apply (hI i) j s
  have h₂ := halves_apply (hK i) j s
  refine ⟨?_, ?_, ?_⟩
  · rw [← h₁.1, ← h₂.1, ha]
  · rw [← h₁.2.1, ← h₂.2.1, hb]
  · rw [← h₁.2.2, ← h₂.2.2, hb]

/-- The cell of separated families of intervals over a simplex. -/
abbrev SimplexCell.ofIntervals (I : ∀ i, IntSimplex (len i) q) (hI : ∀ i, IsSeparatedFamily (I i)) :
    SimplexCell q :=
  ⟨len, I, hI⟩

/-- The move carries the intervals to the intervals. -/
theorem inSlab_middleMove (i : Fin 3) (x : SpacePoint q) :
    (SimplexCell.ofIntervals K hK).cell.InSlab i (movedSpacePoint (middleMove hI hK) x) ↔
      (SimplexCell.ofIntervals I hI).cell.InSlab i x := by
  have hm := (middleMove hI hK).strictMono i x.2
  refine exists_congr fun j => and_congr ?_ ?_
  · exact (iff_of_eq (congrArg (· ≤ _) (middleMove_divide hI hK i j x.2).1.symm)).trans hm.le_iff_le
  · exact (iff_of_eq (congrArg (_ ≤ ·) (middleMove_divide hI hK i j x.2).2.2.symm)).trans
      hm.le_iff_le

/-- The move carries the box to the box. -/
theorem mem_boxFamily_middleMove (x : SpacePoint q) :
    movedSpacePoint (middleMove hI hK) x ∈ boxFamily K ↔ x ∈ boxFamily I := by
  refine forall_congr' fun i => and_congr ?_ ?_
  all_goals have hm := (middleMove hI hK).strictMono i x.2
  · exact (iff_of_eq (congrArg (· < _) (middleMove_divide hI hK i 0 x.2).1.symm)).trans hm.lt_iff_lt
  · exact (iff_of_eq (congrArg (_ < ·) (middleMove_divide hI hK i _ x.2).2.2.symm)).trans
      hm.lt_iff_lt

/-- The move carries the strand region to the strand region. -/
theorem isMove_fatRegion : IsMove (middleMove hI hK) (SimplexCell.ofIntervals I hI).cell.fatRegion
    (SimplexCell.ofIntervals K hK).cell.fatRegion where
  mem_space x := and_congr (mem_boxFamily_middleMove hI hK x)
    (and_congr (not_congr (inSlab_middleMove hI hK 0 x)) (not_congr (inSlab_middleMove hI hK 1 x)))
  wall x := (inSlab_middleMove hI hK 2 x).2
  box x := (mem_boxFamily_middleMove hI hK x).2

/-- The move carries the stratified space to the stratified space. -/
theorem isMove_region : IsMove (middleMove hI hK) (SimplexCell.ofIntervals I hI).cell.region
    (SimplexCell.ofIntervals K hK).cell.region where
  mem_space x := by
    have hm := (middleMove hI hK).strictMono 2 x.2
    refine and_congr ((isMove_fatRegion hI hK).mem_space x) (and_congr ?_ ?_)
    · exact (iff_of_eq (congrArg (· ≤ _) (middleMove_divide hI hK 2 0 x.2).2.1.symm)).trans
        hm.le_iff_le
    · exact (iff_of_eq (congrArg (_ ≤ ·) (middleMove_divide hI hK 2 _ x.2).2.1.symm)).trans
        hm.le_iff_le
  wall x := fun ⟨j, hj⟩ => ⟨j, (congrArg ((middleMove hI hK).toFun 2 x.2) hj).trans
    (middleMove_divide hI hK 2 j x.2).2.1⟩
  box _ _ := Set.mem_univ _

/-- The inclusion of the stratified space of a cell in its strand region changes nothing. -/
theorem Cell.inclusionMap_apply (J : Cell) {x : SpacePoint J.dim} (hx : x ∈ J.region.space) :
    J.inclusionMap.toTarget x = x ∧ ∀ t, J.inclusionMap.frame x t = 1 := by
  refine ⟨Prod.ext ((Map.vertical_ψ J.isVertical_inclusion hx).trans
    (funext fun i => by fin_cases i <;> rfl)) rfl, fun t => ?_⟩
  refine (Map.vertical_frame J.isVertical_inclusion hx t).trans ?_
  rw [slopeFrame, ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp

/-- The move of the strand regions restricts to that of the stratified spaces. -/
theorem inclusionMap_comp_move : (SimplexCell.ofIntervals I hI).cell.inclusionMap.comp
    (Map.move (isMove_fatRegion hI hK)) =
      (Map.move (isMove_region hI hK)).comp (SimplexCell.ofIntervals K hK).cell.inclusionMap := by
  let J := (SimplexCell.ofIntervals I hI).cell
  let L := (SimplexCell.ofIntervals K hK).cell
  have hi : ∀ x ∈ J.region.space, J.inclusionMap.toTarget x = x := fun x hx =>
    (J.inclusionMap_apply hx).1
  have hJ : ∀ x ∈ J.region.space, x ∈ J.fatRegion.space := fun x hx => hx.1
  have hL : ∀ x ∈ J.region.space, (Map.move (isMove_region hI hK)).toTarget x ∈ L.region.space :=
    (Map.move (isMove_region hI hK)).isFramedMap.mapsTo
  have h₁ : ∀ x ∈ J.region.space,
      x ∈ Map.compSet J.inclusionMap (Map.move (isMove_fatRegion hI hK)) := fun x hx =>
    ⟨hx, (congrArg (· ∈ J.fatRegion.space) (hi x hx)).mpr (hJ x hx)⟩
  have h₂ : ∀ x ∈ J.region.space,
      x ∈ Map.compSet (Map.move (isMove_region hI hK)) L.inclusionMap := fun x hx => ⟨hx, hL x hx⟩
  refine Map.ext_of_mem (Set.ext fun x => ⟨fun hx => h₂ x hx.1, fun hx => h₁ x hx.1⟩)
    (fun x hx => ?_) fun x hx t => ?_
  all_goals replace hx := hx.1
  · rw [Map.comp_ψ _ _ (h₁ x hx), Map.comp_ψ _ _ (h₂ x hx), hi x hx, Map.move_ψ _ (hJ x hx)]
    refine Eq.trans ?_ (congrArg Prod.fst (L.inclusionMap_apply (hL x hx)).1).symm
    exact (Map.move_ψ (isMove_region hI hK) hx).symm
  · rw [Map.comp_frame _ _ (h₁ x hx), Map.comp_frame _ _ (h₂ x hx), hi x hx,
      (J.inclusionMap_apply hx).2, (L.inclusionMap_apply (hL x hx)).2, mul_one, one_mul,
      Map.move_frame _ (hJ x hx), Map.move_frame _ hx]

/-- Moving back and forth changes no coordinate. -/
theorem middleMove_middleMove (i : Fin 3) (s : ExtSimplex q) (t : ℝ) :
    (middleMove hK hI).toFun i s ((middleMove hI hK).toFun i s t) = t :=
  transportMove_transportMove _ _ _ _ i s t

/-- Cells over one simplex with the same numbers of intervals are isomorphic, by framed maps of the
strand regions that restrict to the stratified spaces. -/
def SimplexCell.pairIso :
    Iso (C := PairCell q) (SimplexCell.ofIntervals I hI) (SimplexCell.ofIntervals K hK) where
  hom := ⟨(Map.move (isMove_fatRegion hK hI), Map.move (isMove_region hK hI)),
    inclusionMap_comp_move hK hI⟩
  inv := ⟨(Map.move (isMove_fatRegion hI hK), Map.move (isMove_region hI hK)),
    inclusionMap_comp_move hI hK⟩
  hom_inv_id := Subtype.ext <| Prod.ext
    (Map.move_comp (isMove_fatRegion hI hK) (isMove_fatRegion hK hI) (middleMove_middleMove hI hK))
    (Map.move_comp (isMove_region hI hK) (isMove_region hK hI) (middleMove_middleMove hI hK))
  inv_hom_id := Subtype.ext <| Prod.ext
    (Map.move_comp (isMove_fatRegion hK hI) (isMove_fatRegion hI hK) (middleMove_middleMove hK hI))
    (Map.move_comp (isMove_region hK hI) (isMove_region hI hK) (middleMove_middleMove hK hI))

/-- **Every cell over a simplex is isomorphic to a constant one**, by framed maps of the strand
regions that restrict to the stratified spaces. -/
theorem nonempty_pairIso_standard (J : PairCell q) : Nonempty
    (J ≅ (pairCells.map (SimplexCategory.const ⦋q⦌ ⦋0⦌ 0).op).toFunctor.obj
      (Cell.standard J.cell.len).2) :=
  ⟨SimplexCell.pairIso J.2.2 _⟩

/-- Every cell over a simplex is isomorphic to a constant one, by framed maps of the strand
regions. -/
theorem nonempty_fatIso_standard (J : RegionCell Cell.fatRegion q) : Nonempty
    (J ≅ (fatCells.map (SimplexCategory.const ⦋q⦌ ⦋0⦌ 0).op).toFunctor.obj
      (Cell.standard J.cell.len).2) :=
  (nonempty_pairIso_standard J).map (pairToFat.app (op ⦋q⦌)).toFunctor.mapIso

/-- Every cell over a simplex is isomorphic to a constant one, by framed maps of the stratified
spaces. -/
theorem nonempty_thinIso_standard (J : RegionCell Cell.region q) : Nonempty
    (J ≅ (thinCells.map (SimplexCategory.const ⦋q⦌ ⦋0⦌ 0).op).toFunctor.obj
      (Cell.standard J.cell.len).2) :=
  (nonempty_pairIso_standard J).map (pairToThin.app (op ⦋q⦌)).toFunctor.mapIso

end HigherFusion

end
