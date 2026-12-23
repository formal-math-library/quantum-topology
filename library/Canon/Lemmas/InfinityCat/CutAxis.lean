import Canon.InfinityCat.DeltaOfSymmetric
import Canon.Lemmas.InfinityCat.TruthValuesDelta

/-!
# The cut functor on an axis of `Δⁿ`

The inclusion of the `k`-th axis of `Δⁿ` sends `[m]` to the object with `[m]` in the
coordinate `k` and `[1]` elsewhere.  Its cells are the cells of `[m]`, with the same numbers,
so the cut functor of `Δⁿ` restricted to an axis is the cut functor of `Δ`.  Hence the
underlying monoidal infinity-categories of the infinity-category with `n` compatible tensor
products of a symmetric monoidal infinity-category are all the monoidal infinity-category of
that symmetric monoidal infinity-category.

## Main results

* `InfinityCat.DeltaN.incl_op_comp_cut`: the cut functor of `Δⁿ` after the inclusion of an
  axis is the cut functor of `Δ`.
* `InfinityCat.NDelta.incl_comp_cut`: the same for the maps of nerves.
* `InfinityCat.IsDeltaOfSymmetric.of_isUnderlyingMonoidal`: a pullback, along the inclusion of
  an axis, of a pullback of `q` along the nerve of the cut functor of `Δⁿ` is a pullback of
  `q` along the nerve of the cut functor of `Δ`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits

namespace InfinityCat

/-- Renaming the points of a finite set along an equality of cardinalities does not change
whether an optional point is a given point. -/
theorem option_map_finCast_eq_some_iff {a b : ℕ} (h : a = b) (o : Option (Fin a)) (x : Fin a) :
    o.map (Fin.cast h) = some (Fin.cast h x) ↔ o = some x := by
  subst h
  cases o <;> simp

namespace DeltaN

variable {n : ℕ} (k : Fin n)

/-- The image of `X` under the inclusion of the `k`-th axis has as many cells as `X`. -/
theorem numCells_incl (X : DeltaN.{u} 1) :
    numCells ((incl.{u} k).obj X).shape = numCells X.shape := by
  have h1 : numCells ((incl.{u} k).obj X).shape = (X.shape 0).len :=
    (Finset.prod_eq_single k (fun j _ hj => len_inclFactor_of_ne k hj _)
      fun h => absurd (Finset.mem_univ k) h).trans (len_inclFactor_self k _)
  have h2 : numCells X.shape = (X.shape 0).len := Fin.prod_univ_one _
  exact h1.trans h2.symm

/-- The number of a cell of the image of `X` under the inclusion of the `k`-th axis is its
coordinate `k`. -/
theorem cellEquiv_incl_val (X : DeltaN.{u} 1) (c : Cell ((incl.{u} k).obj X).shape) :
    (cellEquiv _ c : ℕ) = c k := by
  rw [cellEquiv_val, Finset.sum_eq_single (Fin.rev k)]
  · rw [Fin.rev_rev, Finset.prod_eq_one, mul_one]
    intro j _
    refine len_inclFactor_of_ne k (fun h => ?_) _
    have h' := congrArg (fun x : Fin n => (Fin.rev x : ℕ)) h
    simp only [Fin.rev_rev, Fin.val_castLE] at h'
    exact absurd h' (Nat.ne_of_lt j.2)
  · intro i _ hi
    rw [cell_val_of_ne k X c fun h => hi (by rw [← h, Fin.rev_rev]), zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The cell of the image of `X` under the inclusion of the `k`-th axis given by a cell `i` of
`X` has the number `i`. -/
theorem cellEquiv_inclCell_val (X : DeltaN.{u} 1) (i : Fin (X.shape 0).len) :
    (cellEquiv _ (inclCell k X i) : ℕ) = i :=
  (cellEquiv_incl_val k X _).trans (inclCell_val_self k X i)

/-- The cut functor of `Δⁿ`, on the image of a morphism `g` of `Δ` under the inclusion of the
`k`-th axis, sends the cell given by a cell `c` of the target to the cell given by a cell `d`
of the source exactly when the cut functor of `Δ` sends `c` to `d`. -/
theorem cut_map_incl_eq_some_iff {X Y : DeltaN.{u} 1} (g : X ⟶ Y) (c : Cell Y.shape)
    (d : Cell X.shape) :
    (cut n).map ((incl.{u} k).map g).op (cellEquiv _ (inclCell k Y (c 0))) =
        some (cellEquiv _ (inclCell k X (d 0))) ↔
      (cut 1).map g.op (cellEquiv Y.shape c) = some (cellEquiv X.shape d) := by
  rw [cut_map_eq_some_iff, cut_map_eq_some_iff]
  have h1 : (((inclFactor k k).map (g 0)).toOrderHom (inclCell k X (d 0) k).castSucc : ℕ) =
      (g 0).toOrderHom (d 0).castSucc :=
    (val_inclFactor_map_self k (g 0) (inclCell k X (d 0) k).castSucc).trans
      (congrArg (fun x : Fin ((X.shape 0).len + 1) => ((g 0).toOrderHom x : ℕ))
        (Fin.ext (inclCell_val_self k X (d 0))))
  have h2 : (((inclFactor k k).map (g 0)).toOrderHom (inclCell k X (d 0) k).succ : ℕ) =
      (g 0).toOrderHom (d 0).succ :=
    (val_inclFactor_map_self k (g 0) (inclCell k X (d 0) k).succ).trans
      (congrArg (fun x : Fin ((X.shape 0).len + 1) => ((g 0).toOrderHom x : ℕ))
        (Fin.ext (congrArg (· + 1) (inclCell_val_self k X (d 0)))))
  have h3 : ((inclCell k Y (c 0) k).castSucc : ℕ) = c 0 := inclCell_val_self k Y (c 0)
  have h4 : ((inclCell k Y (c 0) k).succ : ℕ) = c 0 + 1 :=
    congrArg (· + 1) (inclCell_val_self k Y (c 0))
  have h5 : ((c 0).castSucc : ℕ) = c 0 := rfl
  have h6 : ((c 0).succ : ℕ) = c 0 + 1 := rfl
  constructor
  · intro h j
    obtain rfl : j = 0 := Subsingleton.elim j 0
    obtain ⟨ha, hb⟩ := h k
    have ha' := Fin.le_def.1 ha
    have hb' := Fin.le_def.1 hb
    exact ⟨Fin.le_def.2 ((h1.symm.trans_le ha').trans (h3.trans h5.symm).le),
      Fin.le_def.2 (((h6.trans h4.symm).le.trans hb').trans h2.le)⟩
  · intro h j
    by_cases hj : j = k
    · subst hj
      obtain ⟨ha, hb⟩ := h 0
      have ha' := Fin.le_def.1 ha
      have hb' := Fin.le_def.1 hb
      exact ⟨Fin.le_def.2 ((h1.trans_le ha').trans (h5.trans h3.symm).le),
        Fin.le_def.2 (((h4.trans h6.symm).le.trans hb').trans h2.symm.le)⟩
    · have e1 := val_inclFactor_map_of_ne k hj (g 0) (inclCell k X (d 0) j).castSucc
      have e2 := val_inclFactor_map_of_ne k hj (g 0) (inclCell k X (d 0) j).succ
      have e3 : ((inclCell k X (d 0) j).castSucc : ℕ) = 0 :=
        cell_val_of_ne k X (inclCell k X (d 0)) hj
      have e4 : ((inclCell k X (d 0) j).succ : ℕ) = 0 + 1 :=
        congrArg (· + 1) (cell_val_of_ne k X (inclCell k X (d 0)) hj)
      have e5 : ((inclCell k Y (c 0) j).castSucc : ℕ) = 0 :=
        cell_val_of_ne k Y (inclCell k Y (c 0)) hj
      have e6 : ((inclCell k Y (c 0) j).succ : ℕ) = 0 + 1 :=
        congrArg (· + 1) (cell_val_of_ne k Y (inclCell k Y (c 0)) hj)
      exact ⟨Fin.le_def.2 ((e1.trans e3).le.trans e5.symm.le),
        Fin.le_def.2 (e6.le.trans (e2.trans e4).symm.le)⟩

/-- Every cell of the image of `X` under the inclusion of the `k`-th axis is given by a cell
of `X`. -/
theorem exists_inclCell_eq (X : DeltaN.{u} 1) (c' : Cell ((incl.{u} k).obj X).shape) :
    ∃ c : Cell X.shape, inclCell k X (c 0) = c' := by
  obtain ⟨i, rfl⟩ := inclCell_surjective k X c'
  exact ⟨fun j => Fin.cast (by rw [Subsingleton.elim j 0]) i, rfl⟩

/-- The cut functor of `Δⁿ` on the image of a morphism `g` of `Δ` under the inclusion of the
`k`-th axis is the cut functor of `Δ` on `g`, through the identification of the cells. -/
theorem cut_map_incl_apply {X Y : DeltaN.{u} 1} (g : X ⟶ Y)
    (a : Fin (numCells ((incl.{u} k).obj Y).shape)) :
    (cut n).map ((incl.{u} k).map g).op a =
      ((cut 1).map g.op (Fin.cast (numCells_incl k Y) a)).map
        (Fin.cast (numCells_incl k X).symm) := by
  obtain ⟨c', rfl⟩ := (cellEquiv _).surjective a
  obtain ⟨c, rfl⟩ := exists_inclCell_eq k Y c'
  have hc : Fin.cast (numCells_incl k Y) (cellEquiv _ (inclCell k Y (c 0))) =
      cellEquiv Y.shape c :=
    Fin.ext ((cellEquiv_inclCell_val k Y (c 0)).trans (cellEquiv_one _ c).symm)
  refine Eq.trans ?_ (congrArg (fun x : Fin (numCells Y.shape) =>
    ((cut.{u} 1).map g.op x).map (Fin.cast (numCells_incl k X).symm)) hc.symm)
  refine Option.ext fun b => ?_
  obtain ⟨d', rfl⟩ := (cellEquiv _).surjective b
  obtain ⟨d, rfl⟩ := exists_inclCell_eq k X d'
  have hd : cellEquiv _ (inclCell k X (d 0)) =
      Fin.cast (numCells_incl k X).symm (cellEquiv X.shape d) :=
    Fin.ext ((cellEquiv_inclCell_val k X (d 0)).trans (cellEquiv_one _ d).symm)
  refine (cut_map_incl_eq_some_iff k g c d).trans ?_
  change _ ↔ Option.map (Fin.cast (numCells_incl k X).symm)
    ((cut.{u} 1).map g.op (cellEquiv Y.shape c)) = some (cellEquiv _ (inclCell k X (d 0)))
  rw [hd]
  exact (option_map_finCast_eq_some_iff (numCells_incl k X).symm _ _).symm

/-- In the category of pointed finite sets, a map between two maps given by equalities of
objects is the map itself, up to the renaming of the points. -/
theorem _root_.InfinityCat.FinPtd.eqToHom_comp_comp_apply {m m' l' l : FinPtd.{u}} (h : m = m')
    (g : m' ⟶ l') (h' : l' = l) (a : Fin m.card) :
    (eqToHom h ≫ g ≫ eqToHom h') a =
      (g (Fin.cast (congrArg FinPtd.card h) a)).map (Fin.cast (congrArg FinPtd.card h')) := by
  subst h h'
  change (g a).bind some = (g a).map id
  simp

/-- The cut functor of `Δⁿ` after the inclusion of the `k`-th axis is the cut functor of `Δ`:
the cells of the object with `[m]` in the coordinate `k` and `[1]` elsewhere are the cells of
`[m]`, with the same numbers, and a morphism of the axis covers the same cells. -/
theorem incl_op_comp_cut : (incl.{u} k).op ⋙ cut n = cut 1 := by
  refine CategoryTheory.Functor.ext
    (fun X => congrArg FinPtd.of (numCells_incl k X.unop)) fun X Y f => ?_
  funext a
  exact (cut_map_incl_apply k f.unop a).trans
    (FinPtd.eqToHom_comp_comp_apply (congrArg FinPtd.of (numCells_incl k X.unop))
      ((cut.{u} 1).map f) (congrArg FinPtd.of (numCells_incl k Y.unop)).symm a).symm

end DeltaN

namespace NDelta

variable {n : ℕ} (k : Fin n)

/-- The nerve of the cut functor of `Δⁿ` after the inclusion of the `k`-th axis is the nerve of
the cut functor of `Δ`. -/
theorem incl_comp_cut : NDelta.incl.{u} k ≫ NDelta.cut n = NDelta.cut 1 :=
  congrArg nerveMap (DeltaN.incl_op_comp_cut k)

end NDelta

variable {n : ℕ} {V C D : SSet.{u}} {q : V ⟶ NFin.{u}} {p : C ⟶ NDelta.{u} n} {k : Fin n}
  {r : D ⟶ NDelta.{u} 1}

/-- If `p` is a pullback of `q` along the nerve of the cut functor of `Δⁿ`, then every pullback
of `p` along the inclusion of an axis is a pullback of `q` along the nerve of the cut functor
of `Δ`: the underlying monoidal infinity-categories of the infinity-category with `n`
compatible tensor products of a symmetric monoidal infinity-category `q` are the monoidal
infinity-category of `q`. -/
theorem IsDeltaOfSymmetric.of_isUnderlyingMonoidal (h : IsDeltaOfSymmetric q p)
    (hr : IsUnderlyingMonoidal p k r) : IsDeltaOfSymmetric q r := by
  obtain ⟨t, sq⟩ := h
  obtain ⟨-, t', sq'⟩ := hr
  exact ⟨t' ≫ t, NDelta.incl_comp_cut k ▸ sq'.paste_horiz sq⟩

end InfinityCat
