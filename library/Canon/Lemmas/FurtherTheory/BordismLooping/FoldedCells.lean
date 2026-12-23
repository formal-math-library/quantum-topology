import Canon.Lemmas.FurtherTheory.BordismLooping.FoldedFamilies
import Canon.Lemmas.FurtherTheory.BordismLooping.LoopedCells
import Canon.Lemmas.FurtherTheory.BordismLooping.ShiftedTuples

/-!
# Bordisms held at height `0` and folded cells

The cells with empty boundary of the bordisms cut along `d + k` directions are, up to homotopy, the
bordisms cut along the `d` old directions: these are held at height `0` in the `k` new ones, and
such cells are folded back. So holding bordisms at height `0` is a weak homotopy equivalence in
every level.

## Main definitions

* `FurtherTheory.heightCells n d k`, `FurtherTheory.foldCells n d k`: the two maps.
* `FurtherTheory.IsAtHeightZero p q`: the bordisms of `q` are those of `p`, held at height `0`.

## Main results

* `FurtherTheory.isWeakEquivalence_heightCells`
-/

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace HigherBord HigherBord.PBordGamma

noncomputable section

namespace FurtherTheory

variable {n d k l m : ℕ}

/-- The multi-index `(1, …, 1, K)` has in the old directions the lengths of `K`. -/
theorem len_loopIndex_addNat (k : ℕ) (K : Fin d → SimplexCategory) (j : Fin d) :
    (loopIndex k K (j.addNat k)).len = (K j).len :=
  congrArg SimplexCategory.len (loopIndex_addNat k K j)

/-- The intervals on either side of `0` in the new directions, and given ones in the old. -/
def newIntervals (k : ℕ) (K : Fin d → SimplexCategory) (I : ∀ j, IntSimplex (K j).len l)
    (i : Fin (d + k)) : IntSimplex (loopIndex k K i).len l :=
  if h : (i : ℕ) < k then (IntSimplex.gap 1 l).reindex (castHom (len_loopIndex_of_lt k K i h))
  else (I (i.subNat k (not_lt.1 h))).reindex (castHom
    ((congrArg (fun i => (loopIndex k K i).len) (Fin.addNat_subNat (not_lt.1 h)).symm).trans
      (len_loopIndex_addNat k K _)))

/-- The intervals in the new directions. -/
theorem newIntervals_of_lt (K : Fin d → SimplexCategory) (I : ∀ j, IntSimplex (K j).len l)
    (i : Fin (d + k)) (h : (i : ℕ) < k) :
    newIntervals k K I i = (IntSimplex.gap 1 l).reindex (castHom (len_loopIndex_of_lt k K i h)) :=
  dif_pos h

/-- The intervals in the old directions are kept. -/
theorem newIntervals_addNat (K : Fin d → SimplexCategory) (I : ∀ j, IntSimplex (K j).len l)
    (j : Fin d) :
    newIntervals k K I (j.addNat k) = (I j).reindex (castHom (len_loopIndex_addNat k K j)) := by
  have h : ∀ (j' : Fin d) (e : j' = j) (e' : (loopIndex k K (j.addNat k)).len = (K j').len),
      (I j').reindex (castHom e') = (I j).reindex (castHom (len_loopIndex_addNat k K j)) := by
    rintro _ rfl _
    rfl
  exact (dif_neg (addNat_not_lt k j)).trans (h _ (Fin.ext (by simp)) _)

/-- The new intervals contain no `0` and span it. -/
theorem newIntervals_avoid (K : Fin d → SimplexCategory) (I : ∀ j, IntSimplex (K j).len l)
    (i : Fin (d + k)) (h : (i : ℕ) < k) (s : ExtSimplex l) :
    ((newIntervals k K I i).a 0 s < 0 ∧ 0 < (newIntervals k K I i).b (Fin.last _) s) ∧
    ∀ j, ¬((newIntervals k K I i).a j s ≤ 0 ∧ 0 ≤ (newIntervals k K I i).b j s) := by
  rw [newIntervals_of_lt K I i h]
  refine ⟨by simp [IntSimplex.gap], fun j => ?_⟩
  rw [IntSimplex.reindex_a, IntSimplex.reindex_b]
  by_cases hj : castHom (len_loopIndex_of_lt k K i h) j = 0 <;>
    simp [IntSimplex.gap, hj]

/-- Selection in an old direction after reading at `(1, …, 1, K)`. -/
theorem reindex_castHom_loopIndexMap {K K' : Fin d → SimplexCategory} (g : K ⟶ K') (j : Fin d)
    (I : IntSimplex (K' j).len l) :
    (I.reindex (castHom (len_loopIndex_addNat k K' j))).reindex
        (loopIndexMap k g (j.addNat k)).toOrderHom =
      (I.reindex (g j).toOrderHom).reindex (castHom (len_loopIndex_addNat k K j)) := by
  rw [← IntSimplex.reindex_comp, ← IntSimplex.reindex_comp]
  congr 1
  ext x
  exact val_loopIndexMap_addNat k g j x _ rfl

/-- Selection in an old direction before reading at `K`. -/
theorem reindex_loopIndexMap_castHom {K K' : Fin d → SimplexCategory} (g : K ⟶ K') (j : Fin d)
    (I : IntSimplex (loopIndex k K' (j.addNat k)).len l) :
    (I.reindex (loopIndexMap k g (j.addNat k)).toOrderHom).reindex
        (castHom (len_loopIndex_addNat k K j).symm) =
      (I.reindex (castHom (len_loopIndex_addNat k K' j).symm)).reindex (g j).toOrderHom := by
  rw [← IntSimplex.reindex_comp, ← IntSimplex.reindex_comp]
  congr 1
  ext x
  exact val_loopIndexMap_addNat k g j _ x rfl

/-- The outer end points of selected intervals in an old direction. -/
theorem ends_reindex_loopIndexMap {K K' : Fin d → SimplexCategory} (g : K ⟶ K') (j : Fin d)
    (I : IntSimplex (loopIndex k K' (j.addNat k)).len l) (s : ExtSimplex l) :
    ((I.reindex (castHom (len_loopIndex_addNat k K' j).symm)).reindex (g j).toOrderHom).a 0 s =
        (I.reindex (loopIndexMap k g (j.addNat k)).toOrderHom).a 0 s ∧
      ((I.reindex (castHom (len_loopIndex_addNat k K' j).symm)).reindex (g j).toOrderHom).b
          (Fin.last _) s =
        (I.reindex (loopIndexMap k g (j.addNat k)).toOrderHom).b (Fin.last _) s := by
  rw [← reindex_loopIndexMap_castHom g j I, IntSimplex.reindex_a, IntSimplex.reindex_b,
    castHom_zero, castHom_last]
  exact ⟨rfl, rfl⟩

/-- The maps of cells keep the first and the last interval in the new directions. -/
theorem loopIndexMap_of_lt {K K' : Fin d → SimplexCategory} (g : K ⟶ K') (i : Fin (d + k))
    (hi : (i : ℕ) < k) :
    (loopIndexMap k g i).toOrderHom 0 = 0 ∧
      (loopIndexMap k g i).toOrderHom (Fin.last _) = Fin.last _ := by
  refine ⟨Fin.ext (val_loopIndexMap_of_lt k g i hi 0), Fin.ext ?_⟩
  rw [val_loopIndexMap_of_lt k g i hi, Fin.val_last, Fin.val_last, len_loopIndex_of_lt k K i hi,
    len_loopIndex_of_lt k K' i hi]

/-- A tuple cut along `d` directions, held at height `0` in `k` new directions. -/
def heightTuple {K : (Fin d → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ} (k : ℕ)
    (p : (((PBordGamma n d).obj m).obj K).obj L) : (((emptyCells n d k).obj m).obj K).obj L :=
  ⟨⟨(newIntervals k K.unop (intervals p), fun β => atHeightZero k '' total p β),
      isPBordTuple_atHeightZero p.2 (len_loopIndex_addNat k K.unop) (newIntervals_addNat _ _)
        (fun i hi s => (newIntervals_avoid _ _ i hi s).1)
        fun i hi j s => (newIntervals_avoid _ _ i hi s).2 j⟩,
    (hasEmptyBoundary_iff _).2 fun i hi j β x hx h => by
      obtain ⟨y, -, rfl⟩ := hx
      rw [atHeightZero_of_lt y hi] at h
      exact (newIntervals_avoid _ _ i hi y.2.2).2 j ⟨h.1.le, h.2.le⟩⟩

/-- Tuples cut along `d` directions, held at height `0` in `k` new directions. -/
def heightCells (n d k : ℕ) : PBordGamma n d ⟶ emptyCells n d k where
  app m :=
    { app := fun K =>
        { app := fun L => TypeCat.ofHom (heightTuple k)
          naturality := fun L L' f => by
            ext p : 3
            refine Subtype.ext (Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun β => ?_)))
            · change newIntervals k K.unop (fun j => (intervals p j).spatial _) i =
                (newIntervals k K.unop (intervals p) i).spatial _
              unfold newIntervals
              split_ifs <;> rfl
            · exact image_preimage_map f.unop.toOrderHom (F := atHeightZero k)
                (G := atHeightZero k) (fun y => rfl) (fun _ => rfl) (fun _ => rfl) _ }
      naturality := fun K K' g => by
        ext L p : 4
        refine Subtype.ext (Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun β => ?_)))
        · change newIntervals k K'.unop (fun j => (intervals p j).reindex (g.unop j).toOrderHom) i =
            (newIntervals k K.unop (intervals p) i).reindex (loopIndexMap k g.unop i).toOrderHom
          by_cases hi : (i : ℕ) < k
          · rw [newIntervals_of_lt _ _ i hi, newIntervals_of_lt _ _ i hi,
              ← IntSimplex.reindex_comp]
            congr 1
            ext x
            exact (val_loopIndexMap_of_lt k g.unop i hi x).symm
          · obtain ⟨j, rfl⟩ := exists_eq_addNat hi
            rw [newIntervals_addNat, newIntervals_addNat]
            exact (reindex_castHom_loopIndexMap g.unop j _).symm
        · change atHeightZero k '' (total p β ∩ Prod.snd ⁻¹' boxFamily
              fun j => (intervals p j).reindex (g.unop j).toOrderHom) =
            atHeightZero k '' total p β ∩ Prod.snd ⁻¹' boxFamily fun i =>
              (newIntervals k K.unop (intervals p) i).reindex (loopIndexMap k g.unop i).toOrderHom
          refine image_inter_box fun x _ => ⟨fun hb j => ?_, fun hb i => ?_⟩
          · have h := hb (j.addNat k)
            dsimp only at h
            rwa [newIntervals_addNat, reindex_castHom_loopIndexMap, IntSimplex.reindex_a,
              IntSimplex.reindex_b, castHom_zero, castHom_last, atHeightZero_addNat] at h
          · by_cases hi : (i : ℕ) < k
            · obtain ⟨h0, h1⟩ := loopIndexMap_of_lt g.unop i hi
              rw [IntSimplex.reindex_a, IntSimplex.reindex_b, h0, h1, atHeightZero_of_lt x hi]
              exact (newIntervals_avoid _ _ i hi _).1
            · obtain ⟨j, rfl⟩ := exists_eq_addNat hi
              dsimp only
              rw [newIntervals_addNat, reindex_castHom_loopIndexMap, IntSimplex.reindex_a,
                IntSimplex.reindex_b, castHom_zero, castHom_last, atHeightZero_addNat]
              exact hb j }
  naturality m m' f := by
    ext K L p : 6
    refine Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun β => ?_)))
    change atHeightZero k '' (⋃ b, ⋃ (_ : f.hom.toFun b.succ = β.succ), total p b) =
      ⋃ b, ⋃ (_ : f.hom.toFun b.succ = β.succ), atHeightZero k '' total p b
    simp only [Set.image_iUnion]

section

variable {K : (Fin d → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}

/-- The points of a cell with empty boundary lie over no interval in the new directions. -/
theorem avoidsNew_emptyCells (p : (((emptyCells n d k).obj m).obj K).obj L) (β : Fin m) :
    AvoidsNew (intervals p.1) (total p.1 β) :=
  avoidsNew_of_isPBordTuple p.1.2 ((hasEmptyBoundary_iff p.1).1 p.2) β

/-- The cell under a looped tuple of bordisms lies over no interval in the new directions. -/
theorem avoidsNew_toCell
    (x : (((loopGamma k (PBordGamma n (d + k)) (PBordGamma.empty n (d + k) 0)).obj m).obj K).obj L)
    (β : Fin m) : AvoidsNew (intervals ((iteratedLooping.toCell k _ _ K.unop).app L x))
      (total ((iteratedLooping.toCell k _ _ K.unop).app L x) β) := by
  let q := (((inv (emptyLooping n d k)).app m).app K).app L x
  have hq : (((emptyLooping n d k).app m).app K).app L q = x :=
    congrArg (fun f => ((f.app (m : SegalGamma)).app K).app L x)
      (IsIso.inv_hom_id (emptyLooping n d k))
  let c : (((emptyCells n d k).obj m).obj K).obj L := (iteratedLooping.toCell k
    ((emptyBoundary (n := d) k (PBordGamma n (d + k))).obj m)
    (gammaBase _ (emptyBoundaryObj k _ (PBordGamma.empty n (d + k) 0)) m) K.unop).app L q
  have e : c.1 = (iteratedLooping.toCell k _ _ K.unop).app L x :=
    (toCell_emptyLooping (K := K.unop) q).symm.trans (congrArg _ hq)
  exact e ▸ avoidsNew_emptyCells c β

/-- The weights of a tuple of cells with empty boundary. -/
def newWeight (p : (((emptyCells n d k).obj m).obj K).obj L) (a : Fin k) :
    ExtSimplex L.unop.len → ℝ :=
  (intervals p.1 (newDir d a)).weight

/-- The weights commute with the structure maps. -/
theorem newWeight_map {K' : (Fin d → SimplexCategory)ᵒᵖ} (g : K ⟶ K')
    (p : (((emptyCells n d k).obj m).obj K).obj L) :
    newWeight ((((emptyCells n d k).obj m).map g).app L p) = newWeight p :=
  funext fun a => by
    obtain ⟨h0, h1⟩ := loopIndexMap_of_lt g.unop (newDir d a) a.isLt
    exact IntSimplex.weight_reindex _ _ h0 h1

/-- A tuple of cells with empty boundary, folded. -/
def foldTuple (p : (((emptyCells n d k).obj m).obj K).obj L) :
    (((PBordGamma n d).obj m).obj K).obj L :=
  ⟨(fun j => (intervals p.1 (j.addNat k)).reindex (castHom (len_loopIndex_addNat k K.unop j).symm),
    fun β => foldPoint (newWeight p) '' total p.1 β),
    isPBordTuple_foldPoint p.1.2 (avoidsNew_emptyCells p)
      (fun j => (len_loopIndex_addNat k K.unop j).symm) fun _ => rfl⟩

/-- The box of a simplex contains its points. -/
theorem mem_boxFamily_emptyCells (p : (((emptyCells n d k).obj m).obj K).obj L) (β : Fin m)
    {x : TotalInf (d + k) L.unop.len} (hx : x ∈ total p.1 β) : x.2 ∈ boxFamily (intervals p.1) := by
  obtain ⟨σ, hI, hM⟩ := p.1.2.1.choose_spec β
  obtain ⟨y, hy, rfl⟩ := hM.symm.subset hx
  exact Eq.mp (congrArg (fun J => y.2 ∈ boxFamily J) hI) (σ.subset_box y hy)

end

/-- Cells with empty boundary, folded. -/
def foldCells (n d k : ℕ) : emptyCells n d k ⟶ PBordGamma n d where
  app m :=
    { app := fun K =>
        { app := fun L => TypeCat.ofHom foldTuple
          naturality := fun L L' f => by
            ext p : 3
            refine Subtype.ext (Prod.ext (funext fun i => rfl) (funext fun β => ?_))
            exact image_preimage_map f.unop.toOrderHom (F := foldPoint (newWeight p))
              (G := foldPoint (newWeight ((((emptyCells n d k).obj m).obj K).map f p)))
              (fun y => rfl) (fun _ => rfl) (fun _ => rfl) _ }
      naturality := fun K K' g => by
        ext L p : 4
        refine Subtype.ext (Prod.ext (funext fun j => ?_) (funext fun β => ?_))
        · exact reindex_loopIndexMap_castHom g.unop j _
        · change foldPoint (newWeight ((((emptyCells n d k).obj m).map g).app L p)) ''
              (total p.1 β ∩ Prod.snd ⁻¹' boxFamily fun i =>
                (intervals p.1 i).reindex (loopIndexMap k g.unop i).toOrderHom) =
            foldPoint (newWeight p) '' total p.1 β ∩ Prod.snd ⁻¹' boxFamily fun j =>
              ((intervals (foldTuple p) j).reindex (g.unop j).toOrderHom)
          rw [newWeight_map]
          refine image_inter_box fun x hx => ⟨fun hb i => ?_, fun hb j => ?_⟩
          · by_cases hi : (i : ℕ) < k
            · obtain ⟨h0, h1⟩ := loopIndexMap_of_lt g.unop i hi
              have h := mem_boxFamily_emptyCells p β hx i
              exact ⟨(congrArg (fun j => (intervals p.1 i).a j x.2.2) h0).trans_lt h.1,
                h.2.trans_eq (congrArg (fun j => (intervals p.1 i).b j x.2.2) h1).symm⟩
            · obtain ⟨j, rfl⟩ := exists_eq_addNat hi
              obtain ⟨e0, e1⟩ := ends_reindex_loopIndexMap g.unop j (intervals p.1 _) x.2.2
              exact ⟨e0.symm.trans_lt (hb j).1, (hb j).2.trans_eq e1⟩
          · obtain ⟨e0, e1⟩ := ends_reindex_loopIndexMap g.unop j (intervals p.1 _) x.2.2
            exact ⟨e0.trans_lt (hb (j.addNat k)).1, (hb (j.addNat k)).2.trans_eq e1.symm⟩ }
  naturality m m' f := by
    ext K L p : 6
    refine Subtype.ext (Prod.ext rfl (funext fun β => ?_))
    change foldPoint (newWeight p) '' (⋃ b, ⋃ (_ : f.hom.toFun b.succ = β.succ), total p.1 b) =
      ⋃ b, ⋃ (_ : f.hom.toFun b.succ = β.succ), foldPoint (newWeight p) '' total p.1 b
    simp only [Set.image_iUnion]

/-- Coordinates `0` in front of a sequence. -/
theorem foldVec_zero (c : Fin k → ℝ) (v : ℕ → ℝ) :
    foldVec c (fun _ => 0) v = (shiftInf 0)^[k] v := by
  funext a
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    cases a with
    | zero => simp [foldVec, shiftInf]
    | succ a =>
      have h := ih (fun _ => 0) a
      simp only [foldVec, mul_zero, dite_eq_ite] at h ⊢
      simp only [shiftInf, ← h, Nat.succ_lt_succ_iff, Nat.succ_sub_succ]

/-- A point held at height `0` and folded back has `k` coordinates `0` in front. -/
theorem foldPoint_atHeightZero (c : Fin k → ExtSimplex l → ℝ) (x : TotalInf d l) :
    foldPoint c (atHeightZero k x) = ((shiftInf 0)^[k] x.1, x.2) := by
  refine Prod.ext ?_ (Prod.ext (funext fun j => atHeightZero_addNat x j) rfl)
  rw [← foldVec_zero fun a => c a x.2.2]
  exact congrArg (fun u => foldVec (fun a => c a x.2.2) u x.1)
    (funext fun a => atHeightZero_of_lt x a.isLt)

section

variable {K : Fin d → SimplexCategory} {L : SimplexCategoryᵒᵖ}

/-- The tuple `q` of bordisms cut along `d + k` directions is the tuple `p` of bordisms cut along
`d` directions, held at height `0` in the `k` new directions: its manifolds are those of `p`, at
height `0`, and it has the intervals of `p` in the old directions. The intervals in the new ones are
free. -/
def IsAtHeightZero (p : (((PBordGamma n d).obj m).obj (op K)).obj L)
    (q : (((PBordGamma n (d + k)).obj m).obj (op (loopIndex k K))).obj L) : Prop :=
  (∀ β, total q β = atHeightZero k '' total p β) ∧
    ∀ (i : Fin d) (j : Fin ((K i).len + 1)) (j' : Fin ((loopIndex k K (i.addNat k)).len + 1)),
      (j' : ℕ) = j → (intervals q (i.addNat k)).a j' = (intervals p i).a j ∧
        (intervals q (i.addNat k)).b j' = (intervals p i).b j

/-- A tuple at height `0` in `k` new directions is folded back to the tuple, shifted by `k`
coordinates `0`. -/
theorem foldTuple_of_isAtHeightZero {p : (((PBordGamma n d).obj m).obj (op K)).obj L}
    {q : (((emptyCells n d k).obj m).obj (op K)).obj L} (h : IsAtHeightZero p q.1) :
    foldTuple q = (shiftPower 0 (op K) k).app L p := by
  refine PBordGamma.ext ?_ ?_
  · refine Eq.trans (funext fun j => ?_) (intervals_shiftPower 0 (op K) p k).symm
    exact IntSimplex.ext (funext fun i => (h.2 j i _ rfl).1) (funext fun i => (h.2 j i _ rfl).2)
  · funext β
    refine ((congrArg (foldPoint (newWeight q) '' ·) (h.1 β)).trans
      (Set.image_image _ _ _)).trans ?_
    exact (Set.image_congr fun x _ => foldPoint_atHeightZero _ x).trans
      (total_shiftPower 0 (op K) p β k).symm

/-- The copy of a tuple at height `0` is at height `0`. -/
theorem isAtHeightZero_heightTuple (p : (((PBordGamma n d).obj m).obj (op K)).obj L) :
    IsAtHeightZero p (heightTuple k p).1 := by
  refine ⟨fun β => rfl, fun j i i' h => ?_⟩
  obtain rfl : castHom (len_loopIndex_addNat k K j) i' = i := Fin.ext h
  have e := newIntervals_addNat (k := k) K (intervals p) j
  exact ⟨congrArg (IntSimplex.a · i') e, congrArg (IntSimplex.b · i') e⟩

end

/-- A tuple of cells with empty boundary, moved towards the copy at height `0` of its folding. -/
def mixTuple {K : (Fin d → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (c : Fin (L.unop.len + 1) → ℝ) (p : (((emptyCells n d k).obj m).obj K).obj L) :
    (((emptyCells n d k).obj m).obj K).obj L :=
  ⟨⟨(fun i => if (i : ℕ) < k then IntSimplex.conv c (intervals p.1 i) (IntSimplex.gap _ _)
      else intervals p.1 i,
      fun β => mixPoint (fun s => Real.smoothTransition (ExtSimplex.affine c s)) (newWeight p) ''
        total p.1 β),
      isPBordTuple_mixPoint p.1.2 (fun i hi => len_loopIndex_of_lt k K.unop i hi)
        (avoidsNew_emptyCells p) c⟩,
    (hasEmptyBoundary_iff _).2 fun i hi j β x hx h => by
      obtain ⟨y, hy, rfl⟩ := hx
      have hb := between_of_avoidsNew (avoidsNew_emptyCells p β) hy
        (mem_boxFamily_emptyCells p β hy) hi
      have hI' : (if (i : ℕ) < k then IntSimplex.conv c (intervals p.1 i) (IntSimplex.gap _ _)
          else intervals p.1 i) = IntSimplex.conv c (intervals p.1 i) (IntSimplex.gap _ _) :=
        if_pos hi
      have ht : (mixPoint (fun s => Real.smoothTransition (ExtSimplex.affine c s)) (newWeight p)
          y).2.1 i = (1 - Real.smoothTransition (ExtSimplex.affine c y.2.2)) * y.2.1 i := if_pos hi
      rw [ht] at h
      change (if (i : ℕ) < k then _ else _ : IntSimplex _ _).a j y.2.2 < _ ∧
        _ < (if (i : ℕ) < k then _ else _ : IntSimplex _ _).b j y.2.2 at h
      rw [hI'] at h
      exact IsPBordTuple.not_mem_conv_gap c (len_loopIndex_of_lt k K.unop i hi) hb j
        ⟨h.1.le, h.2.le⟩⟩

section

variable (n d k m : ℕ) (K : (Fin d → SimplexCategory)ᵒᵖ)

/-- The homotopy, at every level, from the identity of the cells with empty boundary to folding
followed by holding at height `0`. -/
def mixCells : Δ[1] ⊗ ((emptyCells n d k).obj m).obj K ⟶ ((emptyCells n d k).obj m).obj K where
  app L := TypeCat.ofHom fun q => mixTuple (edgeValues q.1) q.2
  naturality L L' f := by
    ext q : 3
    refine Subtype.ext (Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun β => ?_)))
    · change (if (i : ℕ) < k then IntSimplex.conv (edgeValues q.1 ∘ f.unop.toOrderHom)
          ((intervals q.2.1 i).spatial _) (IntSimplex.gap _ _)
        else (intervals q.2.1 i).spatial _) =
        (if (i : ℕ) < k then IntSimplex.conv (edgeValues q.1)
          (intervals q.2.1 i) (IntSimplex.gap _ _)
        else intervals q.2.1 i).spatial f.unop.toOrderHom
      split_ifs
      · exact (IntSimplex.conv_spatial f.unop.toOrderHom (edgeValues q.1) _
          (IntSimplex.gap _ _)).symm
      · rfl
    · refine image_preimage_map f.unop.toOrderHom
        (F := mixPoint (fun s => Real.smoothTransition (ExtSimplex.affine (edgeValues q.1) s))
          (newWeight q.2))
        (G := mixPoint (fun s => Real.smoothTransition (ExtSimplex.affine
            (edgeValues q.1 ∘ f.unop.toOrderHom) s))
          (newWeight ((((emptyCells n d k).obj m).obj K).map f q.2)))
        (fun y => ?_) (fun _ => rfl) (fun _ => rfl) _
      simp only [TotalInf.map, mixPoint, foldPoint, ExtSimplex.affine_map]
      rfl

/-- The homotopy starts at the identity. -/
theorem incl_zero_mixCells : pathSpace.incl _ 0 ≫ mixCells n d k m K = 𝟙 _ := by
  refine SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun p => ?_
  have hc : ∀ j, edgeValues ((pathSpace.incl _ 0).app L p).1 j = 0 := fun _ => Nat.cast_zero
  refine Subtype.ext (Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun β => ?_)))
  · change (if (i : ℕ) < k then IntSimplex.conv _ (intervals p.1 i) (IntSimplex.gap _ _)
      else intervals p.1 i) = _
    split_ifs
    · exact IntSimplex.conv_eq_left (fun j => hc j) _ _
    · rfl
  · change mixPoint (fun s => Real.smoothTransition (ExtSimplex.affine _ s)) _ '' _ = _
    refine (Set.image_congr fun x _ => mixPoint_of_eq_zero _ x ?_).trans (Set.image_id' _)
    refine (congrArg Real.smoothTransition (?_ : _ = (0 : ℝ))).trans Real.smoothTransition.zero
    exact (congrArg (ExtSimplex.affine · x.2.2) (funext hc)).trans (ExtSimplex.affine_zero _)

/-- The homotopy ends at folding followed by holding at height `0`. -/
theorem incl_one_mixCells : pathSpace.incl _ 1 ≫ mixCells n d k m K =
    ((foldCells n d k).app m).app K ≫ ((heightCells n d k).app m).app K := by
  refine SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun p => ?_
  have hc : ∀ j, edgeValues ((pathSpace.incl _ 1).app L p).1 j = 1 := fun _ => Nat.cast_one
  refine Subtype.ext (Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun β => ?_)))
  · change (if (i : ℕ) < k then IntSimplex.conv _ (intervals p.1 i) (IntSimplex.gap _ _)
        else intervals p.1 i) = newIntervals k K.unop (fun j => (intervals p.1 (j.addNat k)).reindex
          (castHom (len_loopIndex_addNat k K.unop j).symm)) i
    by_cases hi : (i : ℕ) < k
    · rw [if_pos hi, newIntervals_of_lt _ _ i hi]
      refine (IntSimplex.conv_eq_right (fun j => hc j) _ _).trans ?_
      refine IntSimplex.ext (funext fun j => ?_) (funext fun j => ?_) <;> funext s <;>
        exact if_congr ⟨fun h => by subst h; exact castHom_zero _,
          fun h => Fin.ext (congrArg Fin.val h :)⟩ rfl rfl
    · obtain ⟨j, rfl⟩ := exists_eq_addNat hi
      rw [if_neg hi, newIntervals_addNat]
      exact IntSimplex.ext rfl rfl
  · change mixPoint (fun s => Real.smoothTransition (ExtSimplex.affine _ s)) _ '' _ =
      atHeightZero k '' (foldPoint (newWeight p) '' _)
    rw [Set.image_image]
    refine Set.image_congr fun x _ => mixPoint_of_eq_one _ x ?_
    refine (congrArg Real.smoothTransition (?_ : _ = (1 : ℝ))).trans Real.smoothTransition.one
    exact (congrArg (ExtSimplex.affine · x.2.2) (funext hc)).trans (ExtSimplex.affine_one _)

/-- Holding at height `0` and folding back shifts by `k` coordinates `0`. -/
theorem heightCells_comp_foldCells :
    ((heightCells n d k).app m).app K ≫ ((foldCells n d k).app m).app K = shiftPower 0 K k :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun p =>
    foldTuple_of_isAtHeightZero (isAtHeightZero_heightTuple p)

/-- Holding tuples at height `0` is a weak homotopy equivalence at every level. -/
theorem isWeakEquivalence_heightCells :
    IsWeakEquivalence (((heightCells n d k).app m).app K) := by
  refine isWeakEquivalence_of_homotopyInverse _ (((foldCells n d k).app m).app K) ?_ ?_
  · rw [heightCells_comp_foldCells, mk_shiftPower]
  · rw [← incl_one_mixCells, ← mk_incl_comp_eq, incl_zero_mixCells]

end

end FurtherTheory
