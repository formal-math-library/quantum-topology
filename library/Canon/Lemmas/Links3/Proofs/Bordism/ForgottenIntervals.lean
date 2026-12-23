import Canon.Bridge.Proofs.HigherBord.SmoothFamily.Restriction
import Canon.FurtherTheory.ForgetIntervals
import Canon.Other.Proofs.HigherCategory.Bordism.Realisation

/-!
# Looped bordisms without their first intervals

A bordism that is looped at the empty bordism becomes a bordism cut in fewer directions when its
intervals in the first directions are forgotten.  The proofs keep the heights in these directions as
coordinates in `ℝ^∞`.  The official map first identifies the open intervals that are spanned there
with the line, by a diffeomorphism.  Up to this diffeomorphism the two constructions agree.

## Main definitions

* `castDirections h σ`: a family of bordisms with its directions numbered by an equal number.
* `loopedFamily x`: the cell of a looped bordism `x`, restricted to the topological simplex.
* `ontoIntervals x`: the diffeomorphism from lines to intervals, on the first coordinates.

## Main results

* `exists_cell_eq`: which tuples of bordisms are the cells of looped bordisms.
* `isLoopingOf_iff`: `IsLoopingOf` is, up to the diffeomorphism, the graph of `forgetIntervals`.
-/

open CategoryTheory Opposite HigherBord HigherBord.PBordGamma Canon.Bordism FurtherTheory
open HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace Published3.Links.ForgottenIntervals

section Cast

variable {n a b m l : ℕ} {k : Fin a → ℕ}

/-- A family of bordisms cut in `a` directions as one cut in `b` directions, for `a = b`. -/
def castDirections (h : a = b) (σ : BordismFamilyOfDim n a m k l) :
    BordismFamilyOfDim n b m (fun i => k (Fin.cast h.symm i)) l := by
  subst h
  exact σ

/-- The intervals are renumbered. -/
theorem intervals_castDirections (h : a = b) (σ : BordismFamilyOfDim n a m k l) (i : Fin b) :
    (castDirections h σ).intervals i = σ.intervals (Fin.cast h.symm i) := by
  subst h
  rfl

/-- The times of the points are renumbered. -/
theorem mem_part_castDirections (h : a = b) (σ : BordismFamilyOfDim n a m k l) {β : Fin m}
    {p : Point b l} : p ∈ (castDirections h σ).part β ↔
      ((p.1.1, fun i => p.1.2 (Fin.cast h i)), p.2) ∈ σ.part β := by
  subst h
  rfl

end Cast

section Interval

variable {b l : ℕ} {N : Fin b → ℕ} (I : ∀ i, IntSimplex (N i) l)

/-- The end points of equal intervals are equal. -/
theorem ends_congr {i i' : Fin b} (h : i = i') {j : Fin (N i + 1)} {j' : Fin (N i' + 1)}
    (hj : (j : ℕ) = j') : (I i).a j = (I i').a j' ∧ (I i).b j = (I i').b j' := by
  subst h
  obtain rfl := Fin.ext hj
  exact ⟨rfl, rfl⟩

/-- A point over the box is a point with first coordinates read as heights. -/
theorem exists_splitPoint {d k : ℕ} {N : Fin (d + k) → ℕ} {I : ∀ i, IntSimplex (N i) l}
    {y : TotalInf (d + k) l} (hy : y.2 ∈ boxFamily I) : ∃ z : TotalInf d l, splitPoint I z = y := by
  choose g hg using fun a : Fin k =>
    (range_ofLine (I (newDir d a)) y.2.2).ge (hy (newDir d a))
  refine ⟨(fun a => if h : a < k then g (Fin.rev ⟨a, h⟩) else y.1 (a - k),
    fun j => y.2.1 (j.addNat k), y.2.2), Prod.ext (funext fun a => ?_)
      (Prod.ext (funext fun i => ?_) rfl)⟩
  · exact (dif_neg (by omega)).trans (congrArg y.1 (Nat.add_sub_cancel a k))
  · by_cases hi : (i : ℕ) < k
    · have hr : Fin.rev (⟨k - (i + 1), by omega⟩ : Fin k) = ⟨i, hi⟩ := Fin.ext (by simp; omega)
      rw [splitPoint_of_lt _ hi]
      simp only [dif_pos (show k - ((i : ℕ) + 1) < k by omega), hr]
      exact hg ⟨i, hi⟩
    · obtain ⟨j, rfl⟩ := exists_eq_addNat hi
      exact splitPoint_addNat _ j

end Interval

variable {n d k m : ℕ} {K : (Fin d → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
  (x : (((loopGamma k (PBordGamma n (d + k)) (PBordGamma.empty n (d + k) 0)).obj m).obj K).obj L)

/-- The cell of a looped bordism, a tuple of bordisms cut in `d + k` directions. -/
abbrev cell : (((PBordGamma n (d + k)).obj m).obj (op (loopIndex k K.unop))).obj L :=
  (iteratedLooping.toCell k _ _ K.unop).app L x

/-- A tuple of bordisms with two intervals in each of its first `k` directions is the cell of a
looped bordism if it lies over none of them. -/
theorem exists_cell_eq (q : (((PBordGamma n (d + k)).obj m).obj (op (loopIndex k K.unop))).obj L)
    (hq : ∀ β, AvoidsNew (intervals q) (total q β)) : ∃ x, cell x = q :=
  ⟨_, toCell_cellLooping ⟨q, (hasEmptyBoundary_iff q).2 fun i hi j β y hy h =>
    hq β y hy i hi j ⟨h.1.le, h.2.le⟩⟩⟩

/-- The cell of a looped bordism, restricted to the topological simplex. -/
def loopedFamily : BordismFamilyOfDim n (k + d) m
    (fun i => (loopIndex k K.unop (Fin.cast (Nat.add_comm k d) i)).len) L.unop.len :=
  castDirections (Nat.add_comm d k) (StablePBordTuple.toOfDim (cell x))

/-- The first `k` coordinates, in reverse order, are taken from the line to the open intervals that
the looped bordism `x` spans in its first `k` directions. -/
def ontoIntervals (z : Point d L.unop.len) : Point d L.unop.len :=
  ((fun a => if h : a < k then ofLine (intervals (cell x) (newDir d ⟨a, h⟩)) (stdToExt z.2)
    (z.1.1 (k - (a + 1))) else z.1.1 a, z.1.2), z.2)

/-- A point of the restricted cell is a point of the cell. -/
theorem mem_part_loopedFamily {β : Fin m} {p : Point (k + d) L.unop.len} :
    p ∈ (loopedFamily x).part β ↔
      ((p.1.1, fun i => p.1.2 (Fin.cast (Nat.add_comm d k) i), stdToExt p.2) :
        TotalInf (d + k) L.unop.len) ∈ total (cell x) β :=
  mem_part_castDirections _ _

/-- Reading the first times of the cell as coordinates gives the manifold without the intervals,
with its first coordinates taken to the intervals. -/
theorem image_prependTimes (β : Fin m) :
    (fun p : Point (k + d) L.unop.len => (prependTimes k p.1, p.2)) '' (loopedFamily x).part β =
      ontoIntervals x ''
        restrictStd (total ((((forgetIntervals n d k).app m).app K).app L x) β) := by
  have hz : ∀ (z : Point d L.unop.len) (y : TotalInf (d + k) L.unop.len),
      splitPoint (intervals (cell x)) (z.1.1, z.1.2, stdToExt z.2) = y →
        (prependTimes k (y.1, fun i => y.2.1 (Fin.cast (Nat.add_comm k d) i)), z.2) =
          ontoIntervals x z := by
    rintro z y rfl
    refine Prod.ext (Prod.ext (funext fun a => ?_) (funext fun i => ?_)) rfl
    · by_cases h : a < k
      · refine (dif_pos h).trans (Eq.trans ?_ (dif_pos h).symm)
        exact splitPoint_of_lt _ (i := newDir d ⟨a, h⟩) h
      · refine (dif_neg h).trans (Eq.trans ?_ (dif_neg h).symm)
        exact congrArg z.1.1 (Nat.sub_add_cancel (not_lt.1 h))
    · have hi : Fin.cast (Nat.add_comm k d) (Fin.natAdd k i) = i.addNat k :=
        Fin.ext (Nat.add_comm k i)
      exact (congrArg (splitPoint (intervals (cell x)) (z.1.1, z.1.2, stdToExt z.2)).2.1 hi).trans
        (splitPoint_addNat _ i)
  ext p
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [mem_part_loopedFamily] at hp
    obtain ⟨z, hzy⟩ := exists_splitPoint (I := intervals (cell x))
      (StablePBordTuple.mem_box (cell x) hp)
    have hs : (z.1, z.2.1, stdToExt p.2) = z :=
      Prod.ext rfl (Prod.ext rfl (congrArg (fun y : TotalInf (d + k) L.unop.len => y.2.2) hzy).symm)
    refine ⟨((z.1, z.2.1), p.2), ?_, (hz ((z.1, z.2.1), p.2) _ (hs ▸ hzy)).symm⟩
    show splitPoint (intervals (cell x)) (z.1, z.2.1, stdToExt p.2) ∈ total (cell x) β
    rwa [hs, hzy]
  · rintro ⟨z, hz', rfl⟩
    refine ⟨((_, fun i => (splitPoint (intervals (cell x)) (z.1.1, z.1.2, stdToExt z.2)).2.1
      (Fin.cast (Nat.add_comm k d) i)), z.2), ?_, hz z _ rfl⟩
    exact (mem_part_loopedFamily x).2 hz'

/-- **Forgetting the intervals.** Let `x` be a looped bordism.  In the sense of the proofs a family
`v` of bordisms is its cell without the first intervals if and only if `v` has the intervals of the
official image of `x`, and the manifolds of this image, with the first `k` coordinates taken from
the line to the open intervals. -/
theorem isLoopingOf_iff {v : BordismFamilyOfDim n d m (fun i => (K.unop i).len) L.unop.len} :
    IsLoopingOf v (loopedFamily x) ↔
      v.intervals = toGrid (intervals ((((forgetIntervals n d k).app m).app K).app L x)) ∧
        ∀ β, v.part β = ontoIntervals x ''
          restrictStd (total ((((forgetIntervals n d k).app m).app K).app L x) β) := by
  have hlen : ∀ i : Fin d, (K.unop i).len =
      (loopIndex k K.unop (Fin.cast (Nat.add_comm k d) (Fin.natAdd k i))).len := fun i => by
    rw [← len_loopIndex_addNat k K.unop i]
    exact congrArg (fun i => (loopIndex k K.unop i).len) (Fin.ext (Nat.add_comm (i : ℕ) k))
  have hends : ∀ (i : Fin d) (j : Fin ((K.unop i).len + 1)) (s : Canon.TopologicalSimplex _),
      ((loopedFamily x).intervals (Fin.natAdd k i)).lo (Fin.cast (by rw [hlen]) j) s =
        (intervals ((((forgetIntervals n d k).app m).app K).app L x) i).a j (stdToExt s) ∧
      ((loopedFamily x).intervals (Fin.natAdd k i)).hi (Fin.cast (by rw [hlen]) j) s =
        (intervals ((((forgetIntervals n d k).app m).app K).app L x) i).b j (stdToExt s) := by
    intro i j s
    rw [show (loopedFamily x).intervals (Fin.natAdd k i) = _ from intervals_castDirections _ _ _]
    obtain ⟨h1, h2⟩ := ends_congr (intervals (cell x))
      (Fin.ext (Nat.add_comm k i) : Fin.cast (Nat.add_comm k d) (Fin.natAdd k i) = i.addNat k)
      (j := Fin.cast (by rw [hlen]) j)
      (j' := castHom (len_loopIndex_addNat k K.unop i).symm j) rfl
    exact ⟨congrFun h1 _, congrFun h2 _⟩
  refine ⟨fun ⟨hI, _, hM, _⟩ => ⟨?_, fun β => (hM β).trans (image_prependTimes x β)⟩,
    fun ⟨hI, hM⟩ => ⟨fun i => ⟨hlen i, fun j s => ?_⟩, fun β p hp i j h => ?_,
      fun β => (hM β).trans (image_prependTimes x β).symm, fun i => ?_⟩⟩
  · refine funext fun i => IntervalFamily.ext ?_ ?_
    · funext j s
      exact ((hI i).choose_spec j s).1.trans (hends i j s).1
    · funext j s
      exact ((hI i).choose_spec j s).2.trans (hends i j s).2
  · rw [hI]
    exact ⟨(hends i j s).1.symm, (hends i j s).2.symm⟩
  · rw [mem_part_loopedFamily] at hp
    rw [show (loopedFamily x).intervals (Fin.castAdd d i) = _ from
      intervals_castDirections _ _ _] at h
    exact avoidsNew_toCell x β _ hp (Fin.cast (Nat.add_comm k d) (Fin.castAdd d i)) i.isLt j h
  · exact len_loopIndex_of_lt k K.unop _ i.isLt

end Published3.Links.ForgottenIntervals
