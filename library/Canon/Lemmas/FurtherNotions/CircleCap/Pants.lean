/-
Doubling a circle: the pair of pants and an annulus with two intervals.
-/
import Canon.Lemmas.ChainFactorization.OpenPresentation.GenerationMoves
import Canon.Lemmas.FurtherNotions.CircleCap.CapBoundary

/-!
# The pair of pants

A disc that closes one of the two outgoing circles of a pair of pants leaves a cylinder.  An annulus
with an interval on its other side, glued to this circle instead, gives a surface that also arises
from the annuli of two intervals: the free boundary moves from one leg to the other.

## Main definitions

* `FurtherNotions.CircleCap.capDisc`, `FurtherNotions.CircleCap.pants`: the disc and the pair of pants.
* `FurtherNotions.CircleCap.annulusCell`: the annulus from an interval to a circle.
* `FurtherNotions.CircleCap.slitCell`: an annulus with two intervals on its other side.
* `FurtherNotions.CircleCap.IsAlike`: chains that agree up to a sign and a boundary.

## Main results

* `FurtherNotions.CircleCap.isNodal_of_circle`: surfaces with one incoming circle.
* `FurtherNotions.CircleCap.exists_pants_cap`: **the disc closes a leg of the pair of pants.**
* `FurtherNotions.CircleCap.isAlike_pants_capCell`: **the free boundary moves to the other leg.**
-/

universe w u

noncomputable section

open ChainFactorization ChainFactorization.CellItem ChainFactorization.CellList

namespace ChainFactorization.UpToSign

variable {K : Type w} [CommRing K] {L : Type u} {d : ℤ} {α β : OpenClosedBoundary L}

/-- A surface with a rotated disc is alike. -/
theorem of_rotate {pre post : CellList α β} {h : ℕ × Option L} {t : List (ℕ × Option L)}
    (hl : CellList.IsNodal (pre ++ disc (h :: t) :: post)) :
    UpToSign K d (pre ++ disc (h :: t) :: post) (pre ++ disc (t ++ [h]) :: post) :=
  of_relation (c := (((h :: t).length - 3 : ℕ) : ℤ).negOnePow) hl (.rotate pre post h t)

/-- A surface with a reversed edge is alike. -/
theorem of_reverse {pre post : CellList α β} {a b : ℕ}
    (hl : CellList.IsNodal (pre ++ edge a b :: post)) :
    UpToSign K d (pre ++ edge a b :: post) (pre ++ edge b a :: post) :=
  of_relation (c := d.negOnePow) hl (.reverse pre post a b)

/-- A surface with its slots renamed by a table and its items in the order `σ` is alike. -/
theorem of_table {l l' : CellList α β} (hl : l.IsNodal) (t : List (ℕ × ℕ)) (σ : List ℕ)
    (ht : ∀ a ∈ l.slots, ∀ b ∈ l.slots, (t.lookup a).getD a = (t.lookup b).getD b → a = b)
    (hσ : (List.range σ.length).Perm σ) (hl' : σ.length = l.length)
    (h : σ.map (fun i => (l.map (mapSlots fun x => (t.lookup x).getD x)).getD i (edge 0 0)) = l') :
    UpToSign K d l l' := by
  have h₁ := of_rename (K := K) (d := d) hl ht
  refine h₁.trans (of_perm h₁.1 ?_)
  set m := l.map (mapSlots fun x => (t.lookup x).getD x) with hm
  rw [← h]
  have e : (List.range l.length).map (fun i => m.getD i (edge 0 0)) = m := by
    refine List.ext_getElem (by simp [hm]) fun i h₁ h₂ => ?_
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂]
  conv_lhs => rw [← e]
  exact (hl' ▸ hσ).map _

/-- The sign of a surface alike. -/
theorem exists_eq {l l' : CellList α β} (h : UpToSign K d l l') {x : SurfaceChains K d α β}
    {u : ℤˣ} (hx : x = ((u : ℤ) : K) • chainClass K d l) :
    ∃ v : ℤˣ, x = ((v : ℤ) : K) • chainClass K d l' := by
  obtain ⟨-, v, hv⟩ := h
  exact ⟨u * v, by rw [hx, hv, chains_smul_smul, Units.val_mul, Int.cast_mul]⟩

end ChainFactorization.UpToSign

namespace FurtherNotions.CircleCap

variable {L : Type u}

section Cells

variable (L) in
/-- The disc whose boundary is an incoming circle. -/
def capDisc : CellList (circleBoundary L) ⟨0, 0, Fin.elim0, Fin.elim0⟩ :=
  [disc [(0, none)], closedIn 0 0]

variable (L) in
/-- The pair of pants from one circle to two. -/
def pants : CellList (circleBoundary L) ((circleBoundary L).union (circleBoundary L)) :=
  [annulus (0 : Fin 2) [(0, none)], annulus (1 : Fin 2) [(1, none)],
    disc [(2, none), (3, none), (4, none)], closedIn 0 2, edge 3 0, edge 4 1]

/-- The annulus from an interval to a circle. -/
def annulusCell (b : L) : CellList (capInterval b) (circleBoundary L) :=
  [annulus 0 [(0, some b)], openIn 0 0]

/-- The annulus from a circle to two intervals on the other boundary circle. -/
def slitCell (b : L) : CellList (circleBoundary L) ((capInterval b).union (capInterval b)) :=
  [disc [(0, none), (1, some b), (2, none)], disc [(3, some b), (4, none), (5, some b)],
    disc [(6, none), (7, some b), (8, some b)], closedIn 0 0, edge 5 2, edge 4 7, edge 1 6,
    openOut (0 : Fin 2) 8, openOut (1 : Fin 2) 3]

/-- A pair of pants with a free boundary in one leg, beside the node of the other leg. -/
def flipCell (b : L) : CellList (circleBoundary L) ((circleBoundary L).union (capInterval b)) :=
  [annulus (0 : Fin 1) [(0, none)], disc [(1, none), (2, none), (3, some b), (4, none)],
    disc [(5, some b), (6, none), (7, some b)], closedIn 0 1, edge 2 0, edge 6 3, edge 7 4,
    openOut (0 : Fin 1) 5]

/-- A pair of pants with a free boundary that touches the node of the other leg. -/
def passCell (b : L) : CellList (circleBoundary L) ((circleBoundary L).union (capInterval b)) :=
  [annulus (0 : Fin 1) [(0, some b), (1, none)], disc [(2, none), (3, some b), (4, none)],
    disc [(5, some b), (6, none), (7, some b)], closedIn 0 2, edge 6 0, edge 3 1, edge 7 4,
    openOut (0 : Fin 1) 5]

/-- The word of an item is not empty, if it has one. -/
def hasCorners {W CI OI OO : Type} : CellItem L W CI OI OO → Bool
  | disc [] | annulus _ [] => false
  | _ => true

/-- The branes beside the ends of an item in the list `l`, and those that have to be the same. -/
def endLabels {β : OpenClosedBoundary L} (l : CellList (circleBoundary L) β) :
    CellItem L (Fin β.numClosed) (Fin 1) (Fin 0) (Fin β.numOpen) →
      List (Option L) × List (Option L)
  | edge a b => ([l.labelAfter a, l.labelAfter b], [l.labelBefore b, l.labelBefore a])
  | openOut o a => ([l.labelBefore a, l.labelAfter a], [some (β.tgt o), some (β.src o)])
  | closedIn _ a => ([l.labelBefore a, l.labelAfter a], [none, none])
  | _ => ([], [])

/-- **Surfaces with one incoming circle**, at the slot `s`: every corner without brane is on the
circle, which is reached after the given numbers of steps. -/
theorem isNodal_of_circle {β : OpenClosedBoundary L} {l : CellList (circleBoundary L) β} (s : ℕ)
    (steps : List ℕ) (h₁ : l.slots.Nodup) (h₂ : (l.flatMap CellItem.ends).Perm l.slots)
    (h₃ : (l.filterMap annulusIndex).Perm (List.finRange β.numClosed))
    (h₄ : l.filterMap closedInIndex = [(0, s)]) (h₅ : l.filterMap openInIndex = [])
    (h₆ : ((l.filterMap openOutIndex).map Prod.fst).Perm (List.finRange β.numOpen))
    (h₇ : l.all hasCorners = true)
    (h₈ : l.map (fun x => (endLabels l x).1) = l.map fun x => (endLabels l x).2)
    (h₉ : l.slots.zipWith (fun a n => (l.labelAfter a).isSome || l.faceStep^[n] a == s) steps =
      l.slots.map fun _ => true) : l.IsNodal := by
  have hs : l.closedInSlots = [s] := by rw [closedInSlots, h₄]; rfl
  have h {x} (hx : x ∈ l) : (endLabels l x).1 = (endLabels l x).2 := List.map_inj_left.1 h₈ x hx
  refine ⟨h₁, h₂, h₃, by rw [h₄]; exact .refl _, by rw [h₅]; exact .refl _, h₆,
    fun w hw e => ?_, fun c w hw e => ?_,
    fun a b hx => by simpa [endLabels] using h hx, fun o => o.elim0,
    fun o a hx => by simpa [endLabels] using h hx, fun c a hx => by simpa [endLabels] using h hx,
    fun a ha hn => ?_, fun a ha b hb _ => ?_⟩
  · exact Bool.false_ne_true (List.all_eq_true.1 h₇ (disc []) (e ▸ hw))
  · exact Bool.false_ne_true (List.all_eq_true.1 h₇ (annulus c []) (e ▸ hw))
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    have := congrArg (·[i]?) h₉
    simp only [List.getElem?_zipWith, List.getElem?_map, List.getElem?_eq_getElem hi,
      Option.map_some] at this
    obtain ⟨n, hn', h'⟩ : ∃ n, steps[i]? = some n ∧ l.faceStep^[n] l.slots[i] = s := by
      cases h : steps[i]? <;> simp_all
    exact ⟨s, by simp [hs], n, by rw [zpow_natCast, ← h', ← Equiv.Perm.iterate_eq_pow]⟩
  · rw [hs, List.mem_singleton] at ha hb
    rw [ha, hb]

theorem isNodal_capDisc : (capDisc L).IsNodal :=
  isNodal_of_circle 0 [0] (show [0].Nodup by decide) (.refl _) (.refl _) rfl rfl (.refl _) rfl
    (by cbv) (by cbv)

theorem isNodal_pants : (pants L).IsNodal :=
  isNodal_of_circle 2 [4, 2, 0, 3, 1] (show [0, 1, 2, 3, 4].Nodup by decide)
    (show [2, 3, 0, 4, 1].Perm [0, 1, 2, 3, 4] by decide) (.refl _) rfl rfl (.refl _) rfl (by cbv)
    (by cbv)

theorem isNodal_slitCell (b : L) : (slitCell b).IsNodal :=
  isNodal_of_circle 0 [0, 0, 1, 0, 2, 0, 3, 0, 0]
    (show [0, 1, 2, 3, 4, 5, 6, 7, 8].Nodup by decide)
    (show [0, 5, 2, 4, 7, 1, 6, 8, 3].Perm [0, 1, 2, 3, 4, 5, 6, 7, 8] by decide)
    (.refl _) rfl rfl (.refl _) rfl (by cbv) (by cbv)

theorem isNodal_flipCell (b : L) : (flipCell b).IsNodal :=
  isNodal_of_circle 1 [4, 0, 3, 0, 1, 0, 2, 0] (show [0, 1, 2, 3, 4, 5, 6, 7].Nodup by decide)
    (show [1, 2, 0, 6, 3, 7, 4, 5].Perm [0, 1, 2, 3, 4, 5, 6, 7] by decide)
    (.refl _) rfl rfl (.refl _) rfl (by cbv) (by cbv)

theorem isNodal_passCell (b : L) : (passCell b).IsNodal :=
  isNodal_of_circle 2 [0, 3, 0, 0, 1, 0, 2, 0] (show [0, 1, 2, 3, 4, 5, 6, 7].Nodup by decide)
    (show [2, 6, 0, 3, 1, 7, 4, 5].Perm [0, 1, 2, 3, 4, 5, 6, 7] by decide)
    (.refl _) rfl rfl (.refl _) rfl (by cbv) (by cbv)

theorem isNodal_annulusCell (b : L) : (annulusCell b).IsNodal := by
  refine ⟨show [0].Nodup by decide, .refl _, .refl _, .refl _, .refl _, .refl _,
    by simp [annulusCell], by simp [annulusCell], by simp [annulusCell], fun o a h => ?_,
    by simp [annulusCell], by simp [annulusCell], fun a ha h => ?_, fun a ha => ?_⟩
  · obtain ⟨rfl, rfl⟩ : o = 0 ∧ a = 0 := by simpa [annulusCell] using h
    exact ⟨rfl, rfl⟩
  · obtain rfl : a = 0 := List.mem_singleton.1 ha
    exact absurd h (Option.some_ne_none b)
  · exact absurd ha List.not_mem_nil

/-- The circle beside the empty boundary type. -/
def circleUnit (L : Type u) :
    BoundaryIso (circleBoundary L) ((circleBoundary L).union ⟨0, 0, Fin.elim0, Fin.elim0⟩) where
  closed := Equiv.refl (Fin 1)
  intervals := Equiv.refl (Fin 0)
  src_eq o := o.elim0
  tgt_eq o := o.elim0

end Cells

section Alike

variable {K : Type*} [CommRing K] {M : Type*} [AddCommGroup M] [Module K M] {D : M →ₗ[K] M}
  {x y z : M}

variable (D) in
/-- Two chains that agree up to a sign and a boundary. -/
def IsAlike (x y : M) : Prop :=
  ∃ u : ℤˣ, x - ((u : ℤ) : K) • y ∈ LinearMap.range D

theorem units_mul_self (u : ℤˣ) : ((u : ℤ) : K) * ((u : ℤ) : K) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

namespace IsAlike

theorem trans (h : IsAlike D x y) (h' : IsAlike D y z) : IsAlike D x z := by
  obtain ⟨u, a, hu⟩ := h
  obtain ⟨v, b, hv⟩ := h'
  refine ⟨u * v, a + ((u : ℤ) : K) • b, ?_⟩
  rw [map_add, map_smul, hu, hv, smul_sub, smul_smul, Units.val_mul, Int.cast_mul]
  abel

theorem symm (h : IsAlike D x y) : IsAlike D y x := by
  obtain ⟨u, a, hu⟩ := h
  refine ⟨u, -(((u : ℤ) : K) • a), ?_⟩
  rw [map_neg, map_smul, hu, smul_sub, smul_smul, units_mul_self, one_smul, neg_sub]

theorem of_eq {u : ℤˣ} (h : x = ((u : ℤ) : K) • y) : IsAlike D x y :=
  ⟨u, 0, by rw [map_zero, h, sub_self]⟩

/-- Two chains whose sum or difference is a boundary are alike. -/
theorem of_boundary {u v : ℤˣ} (h : D z = ((u : ℤ) : K) • x + ((v : ℤ) : K) • y) :
    IsAlike D x y := by
  refine ⟨-(u * v), ((u : ℤ) : K) • z, ?_⟩
  rw [map_smul, h, smul_add, smul_smul, smul_smul, units_mul_self, one_smul, Units.val_neg,
    Int.cast_neg, neg_smul, sub_neg_eq_add, Units.val_mul, Int.cast_mul]

end IsAlike

end Alike

section Relations

variable {K : Type w} [Field K] [CharZero K] {d : ℤ} {α β γ : OpenClosedBoundary L}

theorem _root_.ChainFactorization.UpToSign.isAlike {l l' : CellList α β} (h : UpToSign K d l l') :
    IsAlike (boundaryChain K d α β) (chainClass K d l) (chainClass K d l') :=
  let ⟨_, _, h⟩ := h
  .of_eq h

/-- A composite with one term. -/
theorem exists_glueChain_eq {l : CellList α β} {r : CellList β γ} {t : CellList α γ}
    (hl : l.IsNodal) (hr : r.IsNodal) (h : (glueTerms d l r).map Prod.snd = [t]) : t.IsNodal ∧
      ∃ u : ℤˣ, glueChain K d α β γ (chainClass K d l) (chainClass K d r) =
        ((u : ℤ) : K) • chainClass K d t := by
  obtain ⟨⟨e, t'⟩, h', rfl⟩ := List.map_eq_singleton_iff.1 h
  refine ⟨isNodal_glueTerms hl hr d (h' ▸ List.mem_singleton_self _), e.negOnePow, ?_⟩
  rw [glueChain_chainClass hl hr, glueSum, h', signedSum_cons, signedSum_nil, add_zero]

/-- A boundary with two terms. -/
theorem exists_boundaryChain_eq {l t t' : CellList α β} (hl : l.IsNodal)
    (h : (boundaryTerms d l).map Prod.snd = [t, t']) : t.IsNodal ∧ t'.IsNodal ∧
      ∃ u v : ℤˣ, boundaryChain K d α β (chainClass K d l) =
        ((u : ℤ) : K) • chainClass K d t + ((v : ℤ) : K) • chainClass K d t' := by
  obtain ⟨⟨e, t₁⟩, ts, h', rfl, h''⟩ := List.map_eq_cons_iff.1 h
  obtain ⟨⟨e', t₂⟩, rfl, rfl⟩ := List.map_eq_singleton_iff.1 h''
  refine ⟨(isNodal_boundaryTerms d hl (t := (e, t₁)) (by simp [h'])).1,
    (isNodal_boundaryTerms d hl (t := (e', t₂)) (by simp [h'])).1, e.negOnePow, e'.negOnePow, ?_⟩
  rw [boundaryChain_chainClass hl, boundarySum, h', signedSum_cons, signedSum_cons, signedSum_nil,
    add_zero]

/-- **The disc closes a leg of the pair of pants.** -/
theorem exists_pants_cap : ∃ u : ℤˣ, glueChain K d _ _ _ (chainClass K d (pants L))
    (unionChains K d _ _ _ _ (surfaceId K d (circleBoundary L)) (chainClass K d (capDisc L))) =
      ((u : ℤ) : K) • surfaceRelabel K d (circleUnit L) := by
  let Y := (circleBoundary L).union ⟨0, 0, Fin.elim0, Fin.elim0⟩
  obtain ⟨ht, u, hu⟩ := exists_glueChain_eq (K := K) (d := d) (l := pants L)
    (r := (relabelling _ _ (Equiv.refl _) (Equiv.refl _)).disjointUnion (capDisc L))
    (t := [annulus (0 : Fin 1) [(0, none)], disc [(2, none)],
      disc [(4, none), (6, none), (8, none)], closedIn 0 4, edge 6 0, edge 8 2]) isNodal_pants
    ((isNodal_relabelling_refl _).disjointUnion isNodal_capDisc) (by cbv)
  let l₁ : CellList (circleBoundary L) Y :=
    [annulus (0 : Fin 1) [(0, none)], closedIn 0 4, edge 6 0]
  let l₂ : CellList (circleBoundary L) Y :=
    [annulus (0 : Fin 1) [(0, none)], closedIn 0 4, edge 6 0, disc [(2, none)], edge 8 2]
  have h₁ : UpToSign K d _ (l₂ ++ disc [(4, none), (6, none), (8, none)] :: []) :=
    .of_table ht [] [0, 3, 4, 1, 5, 2] (by simp) (by decide) rfl (by cbv)
  have h₂ := h₁.trans (.of_rotate h₁.1)
  have h₃ := h₂.trans (.of_rotate h₂.1)
  have h₄ : UpToSign K d _ (l₁ ++ disc [(4, none), (6, none)] :: []) :=
    h₃.trans (.of_relation (c := 1) h₃.1 (.absorbUnit l₁ [] 8 2 none none _ _ rfl rfl))
  have h₅ := h₄.trans (.of_table (K := K) (d := d) (l' := [disc [(4, none), (6, none)], edge 6 0,
    closedIn 0 4, annulus (0 : Fin 1) [(0, none)]]) h₄.1 [] [3, 2, 1, 0] (by simp) (by decide) rfl
    (by cbv))
  have h₆ := h₅.trans (.absorb h₅.1 (.refl _) (.inr rfl) (.inr rfl) (List.mem_singleton_self _))
  have h₇ : UpToSign K d _ (relabelling (circleBoundary L) Y (circleUnit L).closed
      (circleUnit L).intervals) := h₆.trans (.of_table (K := K) (d := d) h₆.1 [(0, 1)] [1, 0]
    (show ∀ a ∈ [0], ∀ b ∈ [0], _ by decide) (by decide) rfl (by cbv))
  rw [surfaceId, unionChains_chainClass]
  exact h₇.exists_eq hu

/-- **The free boundary moves to the other leg** of the pair of pants: with an annulus that has an
interval on its other side in one leg, it is alike the annulus of an interval in the other leg,
glued to an annulus with two intervals. -/
theorem isAlike_pants_capCell (b : L) : IsAlike (boundaryChain K d _ _)
    (glueChain K d _ _ _ (chainClass K d (pants L)) (unionChains K d _ _ _ _
      (surfaceId K d (circleBoundary L)) (chainClass K d (capCell b))))
    (glueChain K d _ _ _ (chainClass K d (slitCell b)) (unionChains K d _ _ _ _
      (chainClass K d (annulusCell b)) (surfaceId K d (capInterval b)))) := by
  let Y := (circleBoundary L).union (capInterval b)
  obtain ⟨h₁, u₁, e₁⟩ := exists_glueChain_eq (K := K) (d := d) (l := pants L)
    (r := (relabelling _ _ (Equiv.refl _) (Equiv.refl _)).disjointUnion (capCell b))
    (t := [annulus (0 : Fin 1) [(0, none)], disc [(3, some b), (7, none), (11, some b)],
      disc [(2, none), (19, some b), (23, none)], edge 7 19, edge 11 23, openOut (0 : Fin 1) 3,
      disc [(4, none), (6, none), (8, none)], closedIn 0 4, edge 6 0, edge 8 2]) isNodal_pants
    ((isNodal_relabelling_refl _).disjointUnion (isNodal_capCell b)) (by cbv)
  obtain ⟨h₂, h₃, _, _, e₂⟩ := exists_boundaryChain_eq (K := K) (d := d) (l := flipCell b)
    (t := [annulus (0 : Fin 1) [(2, none)], disc [(3, none), (0, some b), (6, none)],
      disc [(4, none), (5, some b), (1, none)], edge 0 1,
      disc [(7, some b), (8, none), (9, some b)], closedIn 0 3, edge 4 2, edge 8 5, edge 9 6,
      openOut (0 : Fin 1) 7])
    (t' := [annulus (0 : Fin 1) [(2, none)], disc [(3, none), (4, none), (0, none)],
      disc [(5, some b), (6, none), (1, none)], edge 0 1,
      disc [(7, some b), (8, none), (9, some b)], closedIn 0 3, edge 4 2, edge 8 5, edge 9 6,
      openOut (0 : Fin 1) 7]) (isNodal_flipCell b) (by cbv)
  obtain ⟨h₄, h₅, _, _, e₃⟩ := exists_boundaryChain_eq (K := K) (d := d) (l := passCell b)
    (t := [annulus (0 : Fin 1) [(0, some b)], disc [(3, none), (2, some b), (1, some b)], edge 0 1,
      disc [(4, none), (5, some b), (6, none)], disc [(7, some b), (8, none), (9, some b)],
      closedIn 0 4, edge 8 2, edge 5 3, edge 9 6, openOut (0 : Fin 1) 7])
    (t' := [annulus (0 : Fin 1) [(0, none)], disc [(2, some b), (3, none), (1, none)], edge 0 1,
      disc [(4, none), (5, some b), (6, none)], disc [(7, some b), (8, none), (9, some b)],
      closedIn 0 4, edge 8 2, edge 5 3, edge 9 6, openOut (0 : Fin 1) 7]) (isNodal_passCell b)
    (by cbv)
  obtain ⟨h₆, u₄, e₄⟩ := exists_glueChain_eq (K := K) (d := d) (l := slitCell b)
    (r := (annulusCell b).disjointUnion (relabelling _ _ (Equiv.refl _) (Equiv.refl _)))
    (t := [annulus (0 : Fin 1) [(1, some b)], disc [(3, some b), (11, some b)],
      openOut (0 : Fin 1) 11, disc [(0, none), (2, some b), (4, none)],
      disc [(6, some b), (8, none), (10, some b)], disc [(12, none), (14, some b), (16, some b)],
      closedIn 0 0, edge 10 4, edge 8 14, edge 2 12, edge 1 16, edge 3 6]) (isNodal_slitCell b)
    (IsNodal.disjointUnion (isNodal_annulusCell b) (isNodal_relabelling_refl _)) (by cbv)
  -- the leg with the free boundary, and the boundary of `flipCell b`
  have k₁ := UpToSign.of_table (K := K) (d := d) (l' := ([annulus (0 : Fin 1) [(2, none)],
      disc [(3, none), (4, none), (0, none)]] : CellList _ Y) ++
      disc [(1, none), (5, some b), (6, none)] :: [edge 0 1,
      disc [(7, some b), (8, none), (9, some b)], closedIn 0 3, edge 4 2, edge 8 5, edge 9 6,
      openOut (0 : Fin 1) 7]) h₁
    [(0, 2), (4, 3), (6, 4), (8, 0), (2, 1), (19, 5), (23, 6), (7, 8), (11, 9), (3, 7)]
    [0, 6, 2, 9, 1, 7, 8, 3, 4, 5]
    (show ∀ a ∈ [0, 3, 7, 11, 2, 19, 23, 4, 6, 8], ∀ b ∈ [0, 3, 7, 11, 2, 19, 23, 4, 6, 8], _ by
      decide) (by decide) rfl (by cbv)
  have k₂ := k₁.trans (.of_rotate k₁.1)
  -- the boundaries of `flipCell b` and of `passCell b`
  have k₃ := UpToSign.of_table (K := K) (d := d) (l' := ([annulus (0 : Fin 1) [(0, none)]] :
      CellList _ Y) ++ disc [(1, none), (2, some b), (3, none)] :: [edge 1 0,
      disc [(4, none), (5, some b), (6, none)], disc [(7, some b), (8, none), (9, some b)],
      closedIn 0 4, edge 8 2, edge 5 3, edge 9 6, openOut (0 : Fin 1) 7]) h₂
    [(2, 0), (4, 1), (5, 2), (1, 3), (0, 5), (3, 4)] [0, 2, 6, 1, 4, 5, 7, 3, 8, 9]
    (show ∀ a ∈ [2, 3, 0, 6, 4, 5, 1, 7, 8, 9], ∀ b ∈ [2, 3, 0, 6, 4, 5, 1, 7, 8, 9], _ by decide)
    (by decide) rfl (by cbv)
  have k₄ := k₃.trans (.of_rotate k₃.1)
  have k₅ := k₄.trans (.of_reverse (pre := ([annulus (0 : Fin 1) [(0, none)],
    disc [(2, some b), (3, none), (1, none)]] : CellList _ Y)) k₄.1)
  -- the boundary of `passCell b` and the annulus with two intervals
  have k₆ := UpToSign.of_table (K := K) (d := d) (l' := [disc [(3, some b), (11, some b)],
      edge 3 6, openOut (0 : Fin 1) 11, annulus (0 : Fin 1) [(1, some b)],
      disc [(0, none), (2, some b), (4, none)], disc [(6, some b), (8, none), (10, some b)],
      disc [(12, none), (14, some b), (16, some b)], closedIn 0 0, edge 10 4, edge 8 14, edge 2 12,
      edge 1 16]) h₆ [] [1, 11, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10] (by simp) (by decide) rfl (by cbv)
  have k₇ := k₆.trans (.absorb k₆.1 (.refl _) (.inl rfl) (.inr rfl) (List.mem_singleton_self _))
  have k₈ := k₇.trans (.of_table k₇.1
    [(1, 0), (12, 3), (14, 2), (16, 1), (0, 4), (2, 5), (4, 6), (6, 7), (10, 9)]
    [1, 4, 9, 2, 3, 5, 7, 8, 6, 0] (show ∀ a ∈ [1, 0, 2, 4, 6, 8, 10, 12, 14, 16],
      ∀ b ∈ [1, 0, 2, 4, 6, 8, 10, 12, 14, 16], _ by decide) (by decide) rfl rfl)
  rw [surfaceId, surfaceId, unionChains_chainClass, unionChains_chainClass]
  exact (((((IsAlike.of_eq e₁).trans k₂.isAlike).trans (IsAlike.of_boundary e₂).symm).trans
    k₅.isAlike).trans (IsAlike.of_boundary e₃).symm).trans
      (k₈.isAlike.symm.trans (IsAlike.of_eq e₄).symm)

end Relations

end FurtherNotions.CircleCap

end
