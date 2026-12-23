import Canon.Lemmas.Jacobi.Wheeling.Graft
import Canon.Lemmas.Jacobi.Wheeling.Strut
import Canon.Lemmas.Jacobi.Wheeling.ColouredWheel
import Canon.Lemmas.Jacobi.Wheeling.Palette
import Canon.Lemmas.Jacobi.Wheeling.RecolourAll
import Canon.Lemmas.Jacobi.Wheeling.StrutFuse
import Canon.Lemmas.Jacobi.Wheeling.WheelPoly
import Canon.Lemmas.Jacobi.Turn
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Paths with teeth and the wheels they close to

The path with `n` teeth from a site `ρ` to a site `e` is the Jacobi diagram made of a chain of
`n` trivalent vertices that joins a leg at `ρ` to a leg at `e`, each vertex of the chain carrying
one more edge, a tooth, that ends at a leg of a given colour. Without teeth it is a strut.
Attaching a tooth at the first end gives the path with one more tooth, and merging the first end
into the last end closes the path to a wheel: the wheel with `n + 1` spokes whose legs are the
ends of the teeth, in their order along the path, followed by the last end of the path.

In the calculus of wheels (`Jacobi.TangleSpace.Palette`) this computes the wheel closed from the
rim of a word: the teeth of the letters are attached to the seed one after the other, the open
end is merged into the marked end, and the marked spoke is given the colour of a last letter.

## Main definitions

* `Jacobi.pathDiagram ρ e c`: the path from `ρ` to `e` whose teeth end at the colours `c i`.

## Main results

* `Jacobi.TangleSpace.fuseSum_struts_mul_pathDiagram`: attaching a tooth to a path.
* `Jacobi.TangleSpace.fuseSum_pathDiagram`: closing a path gives a coloured wheel.
* `Jacobi.TangleSpace.fuseSum_foldr_fuseSum_struts_mul`: the wheel of a word of teeth.
* `Jacobi.TangleSpace.recolourAll_fuseSum_foldr_app`: the wheel closed from the rim of a word,
  with its marked spoke at the colour of a variable.
-/

noncomputable section

namespace Jacobi

open TangleDiagram

/-- The pairing of the path with `n` teeth. The legs are the ends `Sum.inl i` of the teeth and
the two ends `Sum.inr 0`, `Sum.inr 1` of the path. At the vertex `i` slot `1` carries the tooth,
which ends at the leg `Sum.inl i`; slot `0` carries the edge towards the first end of the path,
which ends at slot `2` of the vertex before, or at the leg `Sum.inr 0` for the first vertex; slot
`2` carries the edge towards the last end, which ends at slot `0` of the next vertex, or at the
leg `Sum.inr 1` for the last vertex. Without teeth the two ends are joined by an edge. -/
def pathFun : (n : ℕ) → HalfEdge (Fin n) (Fin n ⊕ Fin 2) → HalfEdge (Fin n) (Fin n ⊕ Fin 2)
  | 0, Sum.inl (i, _) => i.elim0
  | 0, Sum.inr (Sum.inl i) => i.elim0
  | 0, Sum.inr (Sum.inr x) => if x = 0 then Sum.inr (Sum.inr 1) else Sum.inr (Sum.inr 0)
  | _ + 1, Sum.inl (i, j) =>
    if j = 0 then Fin.cases (Sum.inr (Sum.inr 0)) (fun i' => Sum.inl (i'.castSucc, 2)) i
    else if j = 1 then Sum.inr (Sum.inl i)
    else Fin.lastCases (Sum.inr (Sum.inr 1)) (fun i' => Sum.inl (i'.succ, 0)) i
  | _ + 1, Sum.inr (Sum.inl i) => Sum.inl (i, 1)
  | n + 1, Sum.inr (Sum.inr x) => if x = 0 then Sum.inl (0, 0) else Sum.inl (Fin.last n, 2)

/-- Slot `1` of a vertex of the path carries its tooth. -/
theorem pathFun_inl_one {n : ℕ} (i : Fin n) :
    pathFun n (Sum.inl (i, 1)) = Sum.inr (Sum.inl i) := by
  cases n with
  | zero => exact i.elim0
  | succ n => rfl

/-- Slot `0` of a vertex of the path other than the first is joined to slot `2` of the vertex
before. -/
theorem pathFun_succ_inl_succ_zero {n : ℕ} (i : Fin n) :
    pathFun (n + 1) (Sum.inl (i.succ, 0)) = Sum.inl (i.castSucc, 2) := rfl

/-- Slot `2` of the last vertex of the path is joined to the last end. -/
theorem pathFun_succ_inl_last_two (n : ℕ) :
    pathFun (n + 1) (Sum.inl (Fin.last n, 2)) = Sum.inr (Sum.inr 1) := by
  simp [pathFun]

/-- Slot `2` of a vertex of the path other than the last is joined to slot `0` of the next
vertex. -/
theorem pathFun_succ_inl_castSucc_two {n : ℕ} (i : Fin n) :
    pathFun (n + 1) (Sum.inl (i.castSucc, 2)) = Sum.inl (i.succ, 0) := by
  simp [pathFun]

/-- The pairing of the path exchanges the two halves of every edge. -/
theorem pathFun_involutive (n : ℕ) : Function.Involutive (pathFun n) := by
  cases n with
  | zero =>
    rintro (⟨i, _⟩ | i | x)
    · exact i.elim0
    · exact i.elim0
    · fin_cases x <;> rfl
  | succ n =>
    rintro (⟨i, j⟩ | i | x)
    · fin_cases j
      · induction i using Fin.cases with
        | zero => rfl
        | succ i =>
          exact (congrArg _ (pathFun_succ_inl_succ_zero i)).trans (pathFun_succ_inl_castSucc_two i)
      · rfl
      · induction i using Fin.lastCases with
        | last => exact (congrArg _ (pathFun_succ_inl_last_two n)).trans rfl
        | cast i =>
          exact (congrArg _ (pathFun_succ_inl_castSucc_two i)).trans (pathFun_succ_inl_succ_zero i)
    · rfl
    · fin_cases x
      · rfl
      · exact (pathFun_succ_inl_last_two n)

/-- The pairing of the path has no fixed half-edge. -/
theorem pathFun_ne (n : ℕ) (x : HalfEdge (Fin n) (Fin n ⊕ Fin 2)) : pathFun n x ≠ x := by
  cases n with
  | zero =>
    rcases x with ⟨i, _⟩ | i | x
    · exact i.elim0
    · exact i.elim0
    · fin_cases x <;> simp [pathFun]
  | succ n =>
    rcases x with ⟨i, j⟩ | i | x
    · fin_cases j
      · induction i using Fin.cases with
        | zero => simp [pathFun]
        | succ i => simp [pathFun]
      · simp [pathFun]
      · induction i using Fin.lastCases with
        | last => simp [pathFun]
        | cast i => simp [pathFun]
    · simp [pathFun]
    · fin_cases x <;> simp [pathFun]

/-- The graph of the path with `n` teeth: a chain of trivalent vertices `0, …, n - 1` between
the legs `Sum.inr 0` and `Sum.inr 1`, the vertex `i` being joined to the leg `Sum.inl i`. -/
def pathGraph (n : ℕ) : Diagram (Fin n) (Fin n ⊕ Fin 2) where
  pair := (pathFun_involutive n).toPerm
  pair_pair := pathFun_involutive n
  pair_ne := pathFun_ne n

variable {S : Type} [DecidableEq S]

/-- The legs of the path with `n` teeth at the site `s`: the ends of the teeth of colour `s`, in
their order along the path, then the first end of the path if `s = ρ`, then its last end if
`s = e`. -/
def pathLegs (ρ e : S) {n : ℕ} (c : Fin n → S) (s : S) : List (Fin n ⊕ Fin 2) :=
  ((List.finRange n).filter fun i => c i = s).map Sum.inl ++
    ((if s = ρ then [Sum.inr 0] else []) ++ if s = e then [Sum.inr 1] else [])

/-- The end of a tooth lies at the site of its colour. -/
theorem inl_mem_pathLegs (ρ e : S) {n : ℕ} (c : Fin n → S) (s : S) (i : Fin n) :
    Sum.inl i ∈ pathLegs ρ e c s ↔ c i = s := by
  unfold pathLegs
  split_ifs <;> simp

/-- The first end of the path lies at the site `ρ`. -/
theorem inr_zero_mem_pathLegs (ρ e : S) {n : ℕ} (c : Fin n → S) (s : S) :
    Sum.inr 0 ∈ pathLegs ρ e c s ↔ s = ρ := by
  unfold pathLegs
  by_cases h1 : s = ρ <;> by_cases h2 : s = e <;> simp [h1, h2]

/-- The last end of the path lies at the site `e`. -/
theorem inr_one_mem_pathLegs (ρ e : S) {n : ℕ} (c : Fin n → S) (s : S) :
    Sum.inr 1 ∈ pathLegs ρ e c s ↔ s = e := by
  unfold pathLegs
  by_cases h1 : s = ρ <;> by_cases h2 : s = e <;> simp [h1, h2]

/-- No leg of the path is listed twice at a site. -/
theorem nodup_pathLegs (ρ e : S) {n : ℕ} (c : Fin n → S) (s : S) : (pathLegs ρ e c s).Nodup := by
  refine List.Nodup.append (((List.nodup_finRange n).filter _).map Sum.inl_injective) ?_ ?_
  · split_ifs <;> simp
  · intro a ha hb
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
    split_ifs at hb <;> simp at hb

/-- The path with `n` teeth from the site `ρ` to the site `e`, the `i`-th tooth ending at the
site `c i`: a chain of `n` trivalent vertices joins a leg at `ρ`, the first end, to a leg at `e`,
the last end, and the `i`-th vertex of the chain carries one more edge, the `i`-th tooth, which
ends at a leg at `c i`. At every vertex the cyclic order is: edge towards the first end, tooth,
edge towards the last end. Without teeth the path is a strut from `ρ` to `e`. -/
def pathDiagram (ρ e : S) {n : ℕ} (c : Fin n → S) : TangleDiagram S where
  V := Fin n
  L := Fin n ⊕ Fin 2
  graph := pathGraph n
  legs := pathLegs ρ e c
  legs_nodup := nodup_pathLegs ρ e c
  legs_disjoint := fun s s' hss' => by
    intro a ha hb
    rcases a with i | x
    · exact hss' (((inl_mem_pathLegs ρ e c s i).mp ha).symm.trans
        ((inl_mem_pathLegs ρ e c s' i).mp hb))
    · fin_cases x
      · exact hss' (((inr_zero_mem_pathLegs ρ e c s).mp ha).trans
          ((inr_zero_mem_pathLegs ρ e c s').mp hb).symm)
      · exact hss' (((inr_one_mem_pathLegs ρ e c s).mp ha).trans
          ((inr_one_mem_pathLegs ρ e c s').mp hb).symm)
  legs_cover := fun l => by
    rcases l with i | x
    · exact ⟨c i, (inl_mem_pathLegs ρ e c _ i).mpr rfl⟩
    · fin_cases x
      · exact ⟨ρ, (inr_zero_mem_pathLegs ρ e c _).mpr rfl⟩
      · exact ⟨e, (inr_one_mem_pathLegs ρ e c _).mpr rfl⟩
  linked_leg := fun v => ⟨Sum.inl v, Relation.ReflTransGen.single
    ⟨Sum.inl (v, 1), rfl, congrArg Diagram.vertexOf (pathFun_inl_one v)⟩⟩

/-- The path has one leg at its first site when no tooth ends there. -/
theorem pathDiagram_legs_left {ρ e : S} (hρe : ρ ≠ e) {n : ℕ} {c : Fin n → S}
    (hc : ∀ i, c i ≠ ρ) : (pathDiagram ρ e c).legs ρ = [Sum.inr 0] := by
  change pathLegs ρ e c ρ = _
  unfold pathLegs
  rw [if_pos rfl, if_neg hρe, List.append_nil,
    List.filter_eq_nil_iff.mpr fun i _ => by simpa using hc i]
  rfl

/-- The path has one leg at its last site when no tooth ends there. -/
theorem pathDiagram_legs_right {ρ e : S} (hρe : ρ ≠ e) {n : ℕ} {c : Fin n → S}
    (hc : ∀ i, c i ≠ e) : (pathDiagram ρ e c).legs e = [Sum.inr 1] := by
  change pathLegs ρ e c e = _
  unfold pathLegs
  rw [if_pos rfl, if_neg (Ne.symm hρe), List.filter_eq_nil_iff.mpr fun i _ => by simpa using hc i]
  rfl

/-- The path has no leg at a site that is neither one of its two sites nor the colour of a
tooth. -/
theorem pathDiagram_legs_of_ne {ρ e s : S} (hsρ : s ≠ ρ) (hse : s ≠ e) {n : ℕ} {c : Fin n → S}
    (hc : ∀ i, c i ≠ s) : (pathDiagram ρ e c).legs s = [] := by
  change pathLegs ρ e c s = _
  unfold pathLegs
  rw [if_neg hsρ, if_neg hse, List.filter_eq_nil_iff.mpr fun i _ => by simpa using hc i]
  rfl

/-! ### Closing a path -/

/-- The rotation by one spoke moves every spoke but the last to the next one. -/
theorem finRotate_castSucc {n : ℕ} (i : Fin n) : finRotate (n + 1) i.castSucc = i.succ := by
  apply Fin.ext
  rw [coe_finRotate_of_ne_last (Fin.castSucc_lt_last i).ne]
  rfl

/-- The half-edge of the wheel with `n + 1` spokes that takes the place of a half-edge of the
path with `n` teeth when the path is closed. -/
def pathCloseMap (n : ℕ) : HalfEdge (Fin n) (Fin n ⊕ Fin 2) → HalfEdge (Fin (n + 1)) (Fin (n + 1))
  | Sum.inl (i, j) => Sum.inl (i.castSucc, j + 2)
  | Sum.inr (Sum.inl i) => Sum.inr i.castSucc
  | Sum.inr (Sum.inr x) => Sum.inl (Fin.last n, if x = 0 then 1 else 2)

/-- Closing a path carries its edges to edges of the wheel. -/
theorem wheelFun_pathCloseMap (n : ℕ) (y : HalfEdge (Fin n) (Fin n ⊕ Fin 2)) :
    wheelFun (n + 1) (pathCloseMap n y) = pathCloseMap n (pathFun n y) := by
  cases n with
  | zero =>
    rcases y with ⟨i, _⟩ | i | x
    · exact i.elim0
    · exact i.elim0
    · fin_cases x
      · exact congrArg (fun i => (Sum.inl (i, 2) : HalfEdge (Fin 1) (Fin 1)))
          (Subsingleton.elim _ _)
      · exact congrArg (fun i => (Sum.inl (i, 1) : HalfEdge (Fin 1) (Fin 1)))
          (Subsingleton.elim _ _)
  | succ n =>
    have h0 : ∀ i : Fin (n + 1), wheelFun (n + 2) (pathCloseMap (n + 1) (Sum.inl (i, 0)))
        = pathCloseMap (n + 1) (pathFun (n + 1) (Sum.inl (i, 0))) := by
      intro i
      induction i using Fin.cases with
      | zero =>
        refine congrArg (fun i => (Sum.inl (i, 1) : HalfEdge (Fin (n + 2)) (Fin (n + 2)))) ?_
        rw [Equiv.symm_apply_eq, finRotate_last]
        rfl
      | succ i =>
        rw [pathFun_succ_inl_succ_zero]
        refine congrArg (fun i => (Sum.inl (i, 1) : HalfEdge (Fin (n + 2)) (Fin (n + 2)))) ?_
        rw [Equiv.symm_apply_eq, finRotate_castSucc]
        rfl
    have h2 : ∀ i : Fin (n + 1), wheelFun (n + 2) (pathCloseMap (n + 1) (Sum.inl (i, 2)))
        = pathCloseMap (n + 1) (pathFun (n + 1) (Sum.inl (i, 2))) := by
      intro i
      induction i using Fin.lastCases with
      | last =>
        rw [pathFun_succ_inl_last_two]
        refine congrArg (fun i => (Sum.inl (i, 2) : HalfEdge (Fin (n + 2)) (Fin (n + 2)))) ?_
        rw [finRotate_castSucc, Fin.succ_last]
      | cast i =>
        rw [pathFun_succ_inl_castSucc_two]
        refine congrArg (fun i => (Sum.inl (i, 2) : HalfEdge (Fin (n + 2)) (Fin (n + 2)))) ?_
        rw [finRotate_castSucc]
        rfl
    rcases y with ⟨i, j⟩ | i | x
    · fin_cases j
      · exact h0 i
      · rfl
      · exact h2 i
    · rfl
    · fin_cases x
      · refine congrArg (fun i => (Sum.inl (i, 2) : HalfEdge (Fin (n + 2)) (Fin (n + 2)))) ?_
        rw [finRotate_last]
        rfl
      · refine congrArg (fun i => (Sum.inl (i, 1) : HalfEdge (Fin (n + 2)) (Fin (n + 2)))) ?_
        rw [Equiv.symm_apply_eq, finRotate_castSucc, Fin.succ_last]

/-- The legs of a path whose first end has been merged into its last end, as the legs of the
wheel: the end of the `i`-th tooth is the leg of the `i`-th spoke, and the last end of the path
is the leg of the last spoke. -/
def pathCloseLegEquiv (n : ℕ) : {l : Fin n ⊕ Fin 2 // l ≠ Sum.inr 0} ≃ Fin (n + 1) where
  toFun l := match l with
    | ⟨Sum.inl i, _⟩ => i.castSucc
    | ⟨Sum.inr _, _⟩ => Fin.last n
  invFun := Fin.lastCases ⟨Sum.inr 1, by simp⟩ fun i => ⟨Sum.inl i, by simp⟩
  left_inv := by
    rintro ⟨i | x, h⟩
    · simp
    · fin_cases x
      · exact absurd rfl h
      · simp
  right_inv := by
    intro a
    induction a using Fin.lastCases with
    | last => simp
    | cast i => simp

/-- Two lists without repetition that have the same members place the legs in the same way at a
site that is a plain colour as soon as it carries a leg. -/
theorem SiteKind.SameLegs.of_forall_mem_iff {α : Type*} {k : SiteKind} {l l' : List α}
    (hl : l.Nodup) (hl' : l'.Nodup) (h : ∀ a, a ∈ l ↔ a ∈ l')
    (hk : ∀ a ∈ l, k = SiteKind.asterisk) : k.SameLegs l l' := by
  rcases l with _ | ⟨a, l⟩
  · have hnil : l' = [] :=
      List.eq_nil_iff_forall_not_mem.mpr fun a ha => by simpa using (h a).mpr ha
    rw [hnil]
    exact SiteKind.SameLegs.refl _ _
  · exact SiteKind.SameLegs.of_nodup (Or.inl (hk a List.mem_cons_self)) hl hl' h

variable {k : Type*} [CommRing k] {κ : S → SiteKind}

/-- The wheel obtained by closing a path: merging the first end of the path with `n` teeth into
its last end gives the wheel with `n + 1` spokes whose legs are the ends of the teeth, in their
order along the path, followed by the last end of the path. -/
theorem of_fuse_pathDiagram (ρ e : S) (he : κ e = SiteKind.asterisk) {n : ℕ} (c : Fin n → S)
    (hc : ∀ i, κ (c i) = SiteKind.asterisk)
    (h : (Sum.inr 1 : Fin n ⊕ Fin 2) ≠ Sum.inr 0) :
    TangleSpace.of k κ ((pathDiagram ρ e c).fuse (Sum.inr 1) (Sum.inr 0) h)
      = TangleSpace.of k κ (colouredWheel (Fin.snoc c e : Fin (n + 1) → S)) := by
  have hmap : ∀ y : HalfEdge (Fin n) (Fin n ⊕ Fin 2),
      turnMap (finSuccEquivLast (n := n)).symm (pathCloseLegEquiv n)
          (fun v : Option (Fin n) => if v = none then 0 else 2)
          (Diagram.fuseEquiv (Sum.inr 1) (Sum.inr 0) h (Sum.inl y)) = pathCloseMap n y := by
    rintro (⟨i, j⟩ | i | x)
    · change (Sum.inl ((finSuccEquivLast (n := n)).symm (some i), j + 2) :
        HalfEdge (Fin (n + 1)) (Fin (n + 1))) = Sum.inl (i.castSucc, j + 2)
      rw [finSuccEquivLast_symm_some]
    · rw [Diagram.fuseEquiv_inl_inr_of_ne (Sum.inr 1) (Sum.inr 0) h (l := Sum.inl i) (by simp)
        (by simp)]
      rfl
    · fin_cases x
      · change turnMap _ _ _ (Diagram.fuseEquiv (Sum.inr 1) (Sum.inr 0) h (Sum.inl (Sum.inr
          (Sum.inr 0)))) = _
        rw [Diagram.fuseEquiv_inl_inr_right]
        change (Sum.inl ((finSuccEquivLast (n := n)).symm none, 1 + 0) :
          HalfEdge (Fin (n + 1)) (Fin (n + 1))) = Sum.inl (Fin.last n, 1)
        rw [finSuccEquivLast_symm_none]
        rfl
      · change turnMap _ _ _ (Diagram.fuseEquiv (Sum.inr 1) (Sum.inr 0) h (Sum.inl (Sum.inr
          (Sum.inr 1)))) = _
        rw [Diagram.fuseEquiv_inl_inr_left]
        change (Sum.inl ((finSuccEquivLast (n := n)).symm none, 2 + 0) :
          HalfEdge (Fin (n + 1)) (Fin (n + 1))) = Sum.inl (Fin.last n, 2)
        rw [finSuccEquivLast_symm_none]
        rfl
  have hcast : ∀ i : Fin n, (Fin.snoc c e : Fin (n + 1) → S) i.castSucc = c i :=
    fun i => Fin.snoc_castSucc (α := fun _ => S) e c i
  have hlast : (Fin.snoc c e : Fin (n + 1) → S) (Fin.last n) = e :=
    Fin.snoc_last (α := fun _ => S) e c
  refine (TangleSpace.of_eq_of_turnMap (D := (pathDiagram ρ e c).fuse (Sum.inr 1) (Sum.inr 0) h)
    (E := colouredWheel (Fin.snoc c e : Fin (n + 1) → S)) (finSuccEquivLast (n := n)).symm
    (pathCloseLegEquiv n) (fun v : Option (Fin n) => if v = none then 0 else 2) (fun x => ?_)
    (fun s => ?_)).symm
  · rcases fuse_cases (pathDiagram ρ e c) h x with ⟨y, rfl⟩ | rfl | rfl
    · exact ((congrArg (wheelFun (n + 1)) (hmap y)).trans
        ((wheelFun_pathCloseMap n y).trans (hmap (pathFun n y)).symm)).trans
        (congrArg _ (fuse_pair_emb (pathDiagram ρ e c) h y).symm)
    · refine Eq.trans ?_ (congrArg _ (fuse_pair_none_zero (pathDiagram ρ e c) h).symm)
      change wheelFun (n + 1) (Sum.inl ((finSuccEquivLast (n := n)).symm none, 0 + 0))
        = Sum.inr (Fin.last n)
      rw [finSuccEquivLast_symm_none]
      rfl
    · refine Eq.trans ?_ (congrArg _ (fuse_pair_leg (pathDiagram ρ e c) h).symm)
      change wheelFun (n + 1) (Sum.inr (Fin.last n))
        = Sum.inl ((finSuccEquivLast (n := n)).symm none, 0 + 0)
      rw [finSuccEquivLast_symm_none]
      rfl
  · refine SiteKind.SameLegs.of_forall_mem_iff ((colouredWheel _).legs_nodup s)
      ((((pathDiagram ρ e c).fuse (Sum.inr 1) (Sum.inr 0) h).legs_nodup s).map
        (pathCloseLegEquiv n).injective) (fun a => ?_) (fun a ha => ?_)
    · obtain ⟨l, rfl⟩ := (pathCloseLegEquiv n).surjective a
      refine Iff.trans ?_ (List.mem_map_of_injective (pathCloseLegEquiv n).injective).symm
      refine Iff.trans (mem_colouredWheel_legs _ s _) ?_
      refine Iff.trans ?_ (mem_fuse_legs (pathDiagram ρ e c) h s l).symm
      rcases l with ⟨i | x, hl⟩
      · exact (Eq.congr_left (hcast i)).trans (inl_mem_pathLegs ρ e c s i).symm
      · fin_cases x
        · exact absurd rfl hl
        · exact (Eq.congr_left hlast).trans (eq_comm.trans (inr_one_mem_pathLegs ρ e c s).symm)
    · have ha' : (Fin.snoc c e : Fin (n + 1) → S) a = s := (mem_colouredWheel_legs _ s a).mp ha
      subst ha'
      induction a using Fin.lastCases with
      | last => rw [hlast]; exact he
      | cast i => rw [hcast]; exact hc i

/-! ### Attaching a tooth -/

/-- The half-edge of the path with `n + 1` teeth that takes the place of a half-edge of the path
with `n` teeth when a new tooth is attached at the first end of the path. -/
def pathStepMap (n : ℕ) :
    HalfEdge (Fin n) (Fin n ⊕ Fin 2) → HalfEdge (Fin (n + 1)) (Fin (n + 1) ⊕ Fin 2)
  | Sum.inl (i, j) => Sum.inl (i.succ, j)
  | Sum.inr (Sum.inl i) => Sum.inr (Sum.inl i.succ)
  | Sum.inr (Sum.inr x) => if x = 0 then Sum.inl (0, 2) else Sum.inr (Sum.inr 1)

/-- Attaching a tooth carries the edges of the path to edges of the longer path. -/
theorem pathFun_pathStepMap (n : ℕ) (y : HalfEdge (Fin n) (Fin n ⊕ Fin 2)) :
    pathFun (n + 1) (pathStepMap n y) = pathStepMap n (pathFun n y) := by
  cases n with
  | zero =>
    rcases y with ⟨i, _⟩ | i | x
    · exact i.elim0
    · exact i.elim0
    · fin_cases x
      · exact pathFun_succ_inl_last_two 0
      · rfl
  | succ n =>
    have h0 : ∀ i : Fin (n + 1), pathFun (n + 2) (pathStepMap (n + 1) (Sum.inl (i, 0)))
        = pathStepMap (n + 1) (pathFun (n + 1) (Sum.inl (i, 0))) := by
      intro i
      induction i using Fin.cases with
      | zero => rfl
      | succ i => rfl
    have h2 : ∀ i : Fin (n + 1), pathFun (n + 2) (pathStepMap (n + 1) (Sum.inl (i, 2)))
        = pathStepMap (n + 1) (pathFun (n + 1) (Sum.inl (i, 2))) := by
      intro i
      induction i using Fin.lastCases with
      | last =>
        rw [pathFun_succ_inl_last_two]
        exact pathFun_succ_inl_last_two (n + 1)
      | cast i =>
        rw [pathFun_succ_inl_castSucc_two]
        exact pathFun_succ_inl_castSucc_two i.succ
    rcases y with ⟨i, j⟩ | i | x
    · fin_cases j
      · exact h0 i
      · rfl
      · exact h2 i
    · rfl
    · fin_cases x
      · exact pathFun_succ_inl_castSucc_two (0 : Fin (n + 1))
      · rfl

/-- The trivalent vertices of a tooth stacked on a path with `n` teeth, with the end of the tooth
merged into the first end of the path, as those of the path with `n + 1` teeth: the new vertex
comes first. -/
def pathStepVertexEquiv (n : ℕ) : Option (Empty ⊕ Fin n) ≃ Fin (n + 1) :=
  (Equiv.optionCongr (Equiv.emptySum Empty (Fin n))).trans (finSuccEquiv n).symm

/-- The new vertex is the first vertex of the longer path. -/
theorem pathStepVertexEquiv_none (n : ℕ) : pathStepVertexEquiv n none = 0 :=
  finSuccEquiv_symm_none

/-- The vertices of the path move on by one place in the longer path. -/
theorem pathStepVertexEquiv_some (n : ℕ) (i : Fin n) :
    pathStepVertexEquiv n (some (Sum.inr i)) = i.succ :=
  finSuccEquiv_symm_some i

/-- The legs of a tooth stacked on a path with `n` teeth, without the merged end of the tooth,
as the legs of the path with `n + 1` teeth: the other end of the tooth is the end of the first
tooth. -/
def pathStepLegEquiv (n : ℕ) :
    {l : (Fin 1 ⊕ Fin 1) ⊕ (Fin n ⊕ Fin 2) // l ≠ Sum.inl (Sum.inl 0)} ≃ Fin (n + 1) ⊕ Fin 2 where
  toFun l := match l with
    | ⟨Sum.inl _, _⟩ => Sum.inl 0
    | ⟨Sum.inr (Sum.inl i), _⟩ => Sum.inl i.succ
    | ⟨Sum.inr (Sum.inr x), _⟩ => Sum.inr x
  invFun a := match a with
    | Sum.inl i => Fin.cases ⟨Sum.inl (Sum.inr 0), by simp⟩
        (fun i' => ⟨Sum.inr (Sum.inl i'), by simp⟩) i
    | Sum.inr x => ⟨Sum.inr (Sum.inr x), by simp⟩
  left_inv := by
    rintro ⟨(a | a) | i | x, h⟩
    · exact absurd (congrArg Sum.inl (congrArg Sum.inl (Subsingleton.elim a 0))) h
    · obtain rfl : a = 0 := Subsingleton.elim a 0
      rfl
    · simp
    · rfl
  right_inv := by
    rintro (i | x)
    · induction i using Fin.cases with
      | zero => rfl
      | succ i => simp
    · rfl

/-- The ends of the struts at their second site lie there and at no other site. -/
theorem TangleDiagram.inr_mem_struts_legs (s t : S) (hst : s ≠ t) (n : ℕ) (u : S) (i : Fin n) :
    Sum.inr i ∈ (struts s t hst n).legs u ↔ u = t := by
  by_cases h1 : u = s
  · rw [h1, struts_legs_left]
    refine ⟨fun h => ?_, fun h => absurd h hst⟩
    obtain ⟨j, -, hj⟩ := List.mem_map.mp h
    exact absurd hj Sum.inl_ne_inr
  · by_cases h2 : u = t
    · rw [h2, struts_legs_right]
      exact ⟨fun _ => rfl, fun _ => List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩⟩
    · rw [struts_legs_of_ne s t hst n h1 h2]
      exact ⟨fun h => absurd h List.not_mem_nil, fun h => absurd h h2⟩

/-- Attaching a tooth: the diagram made of a strut from `t` to `b` and the path with `n` teeth,
with the end of the strut at `t` merged into the first end of the path, is the path with
`n + 1` teeth whose first tooth ends at `b`. -/
theorem iso_fuse_stack_struts_pathDiagram (κ : S → SiteKind) {t b : S} (htb : t ≠ b) (ρ e : S)
    (hb : κ b = SiteKind.asterisk) (hρ : κ ρ = SiteKind.asterisk) (he : κ e = SiteKind.asterisk)
    {n : ℕ} (c : Fin n → S) (hc : ∀ i, κ (c i) = SiteKind.asterisk)
    (h : (Sum.inr (Sum.inr 0) : (Fin 1 ⊕ Fin 1) ⊕ (Fin n ⊕ Fin 2)) ≠ Sum.inl (Sum.inl 0)) :
    Iso κ (((struts t b htb 1).stack (pathDiagram ρ e c)).fuse (Sum.inr (Sum.inr 0))
        (Sum.inl (Sum.inl 0)) h)
      (pathDiagram ρ e (Fin.cons b c : Fin (n + 1) → S)) := by
  have hstep : ∀ y : HalfEdge (Fin n) (Fin n ⊕ Fin 2),
      halfEdgeEquiv (pathStepVertexEquiv n) (pathStepLegEquiv n)
          (Diagram.fuseEquiv (Sum.inr (Sum.inr 0)) (Sum.inl (Sum.inl 0)) h
            (Sum.inl (Diagram.sumEquiv Empty (Fin n) (Fin 1 ⊕ Fin 1) (Fin n ⊕ Fin 2) (Sum.inr y))))
        = pathStepMap n y := by
    rintro (⟨i, j⟩ | i | x)
    · change (Sum.inl (pathStepVertexEquiv n (some (Sum.inr i)), j) :
        HalfEdge (Fin (n + 1)) (Fin (n + 1) ⊕ Fin 2)) = Sum.inl (i.succ, j)
      rw [pathStepVertexEquiv_some]
    · change halfEdgeEquiv (pathStepVertexEquiv n) (pathStepLegEquiv n)
        (Diagram.fuseEquiv (Sum.inr (Sum.inr 0)) (Sum.inl (Sum.inl 0)) h
          (Sum.inl (Sum.inr (Sum.inr (Sum.inl i))))) = _
      rw [Diagram.fuseEquiv_inl_inr_of_ne _ _ h (l := Sum.inr (Sum.inl i)) (by simp) (by simp)]
      rfl
    · fin_cases x
      · change halfEdgeEquiv (pathStepVertexEquiv n) (pathStepLegEquiv n)
          (Diagram.fuseEquiv (Sum.inr (Sum.inr 0)) (Sum.inl (Sum.inl 0)) h
            (Sum.inl (Sum.inr (Sum.inr (Sum.inr 0))))) = _
        rw [Diagram.fuseEquiv_inl_inr_left]
        change (Sum.inl (pathStepVertexEquiv n none, 2) :
          HalfEdge (Fin (n + 1)) (Fin (n + 1) ⊕ Fin 2)) = Sum.inl (0, 2)
        rw [pathStepVertexEquiv_none]
      · change halfEdgeEquiv (pathStepVertexEquiv n) (pathStepLegEquiv n)
          (Diagram.fuseEquiv (Sum.inr (Sum.inr 0)) (Sum.inl (Sum.inl 0)) h
            (Sum.inl (Sum.inr (Sum.inr (Sum.inr 1))))) = _
        rw [Diagram.fuseEquiv_inl_inr_of_ne _ _ h (l := Sum.inr (Sum.inr 1)) (by simp) (by simp)]
        rfl
  have hcons0 : (Fin.cons b c : Fin (n + 1) → S) 0 = b := Fin.cons_zero (α := fun _ => S) b c
  have hconsS : ∀ i : Fin n, (Fin.cons b c : Fin (n + 1) → S) i.succ = c i :=
    fun i => Fin.cons_succ (α := fun _ => S) b c i
  refine Iso.of_fuse ((struts t b htb 1).stack (pathDiagram ρ e c)) h (pathStepVertexEquiv n)
    (pathStepLegEquiv n) (fun x => ?_) ?_ (fun s => ?_)
  · obtain ⟨z, rfl⟩ := (Diagram.sumEquiv Empty (Fin n) (Fin 1 ⊕ Fin 1) (Fin n ⊕ Fin 2)).surjective x
    rcases z with (⟨v, _⟩ | a | a) | y
    · exact v.elim
    · obtain rfl : a = 0 := Subsingleton.elim a 0
      refine Eq.trans ?_ (congrArg
        (fun z => halfEdgeEquiv (pathStepVertexEquiv n) (pathStepLegEquiv n)
        (Diagram.fuseEquiv (Sum.inr (Sum.inr 0)) (Sum.inl (Sum.inl 0)) h (Sum.inl z)))
        (Diagram.sum_pair_inl (struts t b htb 1).graph (pathDiagram ρ e c).graph
          (Sum.inr (Sum.inl 0))).symm)
      change pathFun (n + 1) (halfEdgeEquiv (pathStepVertexEquiv n) (pathStepLegEquiv n)
          (Diagram.fuseEquiv (Sum.inr (Sum.inr 0)) (Sum.inl (Sum.inl 0)) h
            (Sum.inl (Sum.inr (Sum.inl (Sum.inl 0))))))
        = halfEdgeEquiv (pathStepVertexEquiv n) (pathStepLegEquiv n)
          (Diagram.fuseEquiv (Sum.inr (Sum.inr 0)) (Sum.inl (Sum.inl 0)) h
            (Sum.inl (Sum.inr (Sum.inl (Sum.inr 0)))))
      rw [Diagram.fuseEquiv_inl_inr_right,
        Diagram.fuseEquiv_inl_inr_of_ne _ _ h (l := Sum.inl (Sum.inr 0)) (by simp) (by simp)]
      change pathFun (n + 1) (Sum.inl (pathStepVertexEquiv n none, 1)) = Sum.inr (Sum.inl 0)
      rw [pathStepVertexEquiv_none]
      rfl
    · obtain rfl : a = 0 := Subsingleton.elim a 0
      refine Eq.trans ?_ (congrArg
        (fun z => halfEdgeEquiv (pathStepVertexEquiv n) (pathStepLegEquiv n)
        (Diagram.fuseEquiv (Sum.inr (Sum.inr 0)) (Sum.inl (Sum.inl 0)) h (Sum.inl z)))
        (Diagram.sum_pair_inl (struts t b htb 1).graph (pathDiagram ρ e c).graph
          (Sum.inr (Sum.inr 0))).symm)
      change pathFun (n + 1) (halfEdgeEquiv (pathStepVertexEquiv n) (pathStepLegEquiv n)
          (Diagram.fuseEquiv (Sum.inr (Sum.inr 0)) (Sum.inl (Sum.inl 0)) h
            (Sum.inl (Sum.inr (Sum.inl (Sum.inr 0))))))
        = halfEdgeEquiv (pathStepVertexEquiv n) (pathStepLegEquiv n)
          (Diagram.fuseEquiv (Sum.inr (Sum.inr 0)) (Sum.inl (Sum.inl 0)) h
            (Sum.inl (Sum.inr (Sum.inl (Sum.inl 0)))))
      rw [Diagram.fuseEquiv_inl_inr_right,
        Diagram.fuseEquiv_inl_inr_of_ne _ _ h (l := Sum.inl (Sum.inr 0)) (by simp) (by simp)]
      change pathFun (n + 1) (Sum.inr (Sum.inl 0)) = Sum.inl (pathStepVertexEquiv n none, 1)
      rw [pathStepVertexEquiv_none]
      rfl
    · refine Eq.trans ?_ (congrArg
        (fun z => halfEdgeEquiv (pathStepVertexEquiv n) (pathStepLegEquiv n)
        (Diagram.fuseEquiv (Sum.inr (Sum.inr 0)) (Sum.inl (Sum.inl 0)) h (Sum.inl z)))
        (Diagram.sum_pair_inr (struts t b htb 1).graph (pathDiagram ρ e c).graph y).symm)
      exact ((congrArg (pathFun (n + 1)) (hstep y)).trans (pathFun_pathStepMap n y)).trans
        (hstep (pathFun n y)).symm
  · change pathFun (n + 1) (Sum.inl (pathStepVertexEquiv n none, 0)) = Sum.inr (Sum.inr 0)
    rw [pathStepVertexEquiv_none]
    rfl
  · refine SiteKind.SameLegs.of_forall_mem_iff ((pathDiagram ρ e _).legs_nodup s)
      (((((struts t b htb 1).stack (pathDiagram ρ e c)).fuse (Sum.inr (Sum.inr 0))
        (Sum.inl (Sum.inl 0)) h).legs_nodup s).map (pathStepLegEquiv n).injective)
      (fun a => ?_) (fun a ha => ?_)
    · obtain ⟨l, rfl⟩ := (pathStepLegEquiv n).surjective a
      refine Iff.trans ?_ (List.mem_map_of_injective (pathStepLegEquiv n).injective).symm
      refine Iff.trans ?_
        (mem_fuse_legs ((struts t b htb 1).stack (pathDiagram ρ e c)) h s l).symm
      rcases l with ⟨(a | a) | i | x, hl⟩
      · exact absurd (congrArg Sum.inl (congrArg Sum.inl (Subsingleton.elim a 0))) hl
      · refine ((inl_mem_pathLegs ρ e _ s 0).trans ?_).trans
          (inl_mem_stack_legs (struts t b htb 1) (pathDiagram ρ e c) s (Sum.inr a)).symm
        exact (Eq.congr_left hcons0).trans
          (eq_comm.trans (inr_mem_struts_legs t b htb 1 s a).symm)
      · refine ((inl_mem_pathLegs ρ e _ s i.succ).trans ?_).trans
          (inr_mem_stack_legs (struts t b htb 1) (pathDiagram ρ e c) s (Sum.inl i)).symm
        exact (Eq.congr_left (hconsS i)).trans (inl_mem_pathLegs ρ e c s i).symm
      · refine Iff.trans ?_
          (inr_mem_stack_legs (struts t b htb 1) (pathDiagram ρ e c) s (Sum.inr x)).symm
        fin_cases x
        · exact (inr_zero_mem_pathLegs ρ e _ s).trans (inr_zero_mem_pathLegs ρ e c s).symm
        · exact (inr_one_mem_pathLegs ρ e _ s).trans (inr_one_mem_pathLegs ρ e c s).symm
    · rcases a with i | x
      · have hi := (inl_mem_pathLegs ρ e _ s i).mp ha
        subst hi
        induction i using Fin.cases with
        | zero => rw [hcons0]; exact hb
        | succ i => rw [hconsS]; exact hc i
      · fin_cases x
        · rw [(inr_zero_mem_pathLegs ρ e _ s).mp ha]
          exact hρ
        · rw [(inr_one_mem_pathLegs ρ e _ s).mp ha]
          exact he

/-! ### The path without teeth -/

/-- The two ends of a strut as the two ends of the path without teeth. -/
def pathZeroLegEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 0 ⊕ Fin 2 where
  toFun
    | Sum.inl _ => Sum.inr 0
    | Sum.inr _ => Sum.inr 1
  invFun
    | Sum.inl i => i.elim0
    | Sum.inr x => if x = 0 then Sum.inl 0 else Sum.inr 0
  left_inv := by
    rintro (a | a)
    · exact congrArg Sum.inl (Subsingleton.elim 0 a)
    · exact congrArg Sum.inr (Subsingleton.elim 0 a)
  right_inv := by
    rintro (i | x)
    · exact i.elim0
    · fin_cases x <;> rfl

/-- The path without teeth is a strut. -/
theorem iso_struts_pathDiagram (κ : S → SiteKind) {ρ e : S} (hρe : ρ ≠ e) (c : Fin 0 → S) :
    Iso κ (struts ρ e hρe 1) (pathDiagram ρ e c) := by
  refine Iso.of_pair (D := struts ρ e hρe 1) (E := pathDiagram ρ e c) finZeroEquiv.symm
    pathZeroLegEquiv (fun x => ?_) (fun s => SiteKind.SameLegs.of_eq _ ?_)
  · rcases x with ⟨v, _⟩ | a | a
    · exact v.elim
    · rfl
    · rfl
  · change pathLegs ρ e c s = ((struts ρ e hρe 1).legs s).map pathZeroLegEquiv
    unfold pathLegs
    by_cases h1 : s = ρ
    · subst h1
      rw [struts_legs_left, if_pos rfl, if_neg hρe]
      rfl
    · by_cases h2 : s = e
      · subst h2
        rw [struts_legs_right, if_neg h1, if_pos rfl]
        rfl
      · rw [struts_legs_of_ne ρ e hρe 1 h1 h2, if_neg h1, if_neg h2]
        rfl

namespace TangleSpace

/-- The class of the path without teeth is the class of a strut. -/
theorem of_pathDiagram_zero {ρ e : S} (hρe : ρ ≠ e) (c : Fin 0 → S) :
    of k κ (pathDiagram ρ e c) = of k κ (struts ρ e hρe 1) :=
  of_iso (iso_struts_pathDiagram κ hρe c)

variable [hκ : Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)]

/-- Attaching a tooth to a path: the product of the strut from `t` to `b` with the path with `n`
teeth from `ρ` to `e` goes, under the sum of all mergings of the legs of colour `t` into the legs
of colour `ρ`, to the path with `n + 1` teeth whose first tooth ends at `b`. -/
theorem fuseSum_struts_mul_pathDiagram {ρ e t b : S} (hρ : κ ρ = SiteKind.asterisk)
    (ht : κ t = SiteKind.asterisk) (he : κ e = SiteKind.asterisk) (hb : κ b = SiteKind.asterisk)
    (htb : t ≠ b) (hρt : ρ ≠ t) (hρe : ρ ≠ e) (hρb : ρ ≠ b) (hte : t ≠ e) {n : ℕ} (c : Fin n → S)
    (hc : ∀ i, κ (c i) = SiteKind.asterisk) (hcρ : ∀ i, c i ≠ ρ) (hct : ∀ i, c i ≠ t) :
    fuseSum κ ρ t hρ ht (of k κ (struts t b htb 1) * of k κ (pathDiagram ρ e c))
      = of k κ (pathDiagram ρ e (Fin.cons b c : Fin (n + 1) → S)) := by
  have hne : (Sum.inr (Sum.inr 0) : (Fin 1 ⊕ Fin 1) ⊕ (Fin n ⊕ Fin 2)) ≠ Sum.inl (Sum.inl 0) :=
    Sum.inr_ne_inl
  have hlρ : ((struts t b htb 1).stack (pathDiagram ρ e c)).legs ρ = [Sum.inr (Sum.inr 0)] := by
    change ((struts t b htb 1).legs ρ).map Sum.inl ++ ((pathDiagram ρ e c).legs ρ).map Sum.inr = _
    rw [struts_legs_of_ne t b htb 1 hρt hρb, pathDiagram_legs_left hρe hcρ]
    rfl
  have hlt : ((struts t b htb 1).stack (pathDiagram ρ e c)).legs t = [Sum.inl (Sum.inl 0)] := by
    change ((struts t b htb 1).legs t).map Sum.inl ++ ((pathDiagram ρ e c).legs t).map Sum.inr = _
    rw [struts_legs_left, pathDiagram_legs_of_ne (Ne.symm hρt) hte hct]
    rfl
  rw [of_mul_of, fuseSum_of, fuseSum_eq_of_legs_eq_singleton _ hne hlρ hlt]
  exact (of_iso (iso_fuse_stack_struts_pathDiagram κ htb ρ e hb hρ he c hc hne)).symm

/-- Closing a path: the sum of all mergings of the legs of colour `ρ` into the legs of colour `e`
takes the path with `n` teeth from `ρ` to `e` to the wheel with `n + 1` spokes whose legs are the
ends of the teeth, in their order along the path, followed by the last end of the path. -/
theorem fuseSum_pathDiagram {ρ e : S} (hρ : κ ρ = SiteKind.asterisk)
    (he : κ e = SiteKind.asterisk) (hρe : ρ ≠ e) {n : ℕ} (c : Fin n → S)
    (hc : ∀ i, κ (c i) = SiteKind.asterisk) (hcρ : ∀ i, c i ≠ ρ) (hce : ∀ i, c i ≠ e) :
    fuseSum κ e ρ he hρ (of k κ (pathDiagram ρ e c))
      = of k κ (colouredWheel (Fin.snoc c e : Fin (n + 1) → S)) := by
  have hne : (Sum.inr 1 : Fin n ⊕ Fin 2) ≠ Sum.inr 0 := fun h => by simp at h
  rw [fuseSum_of, fuseSum_eq_of_legs_eq_singleton _ hne (pathDiagram_legs_right hρe hce)
    (pathDiagram_legs_left hρe hcρ)]
  exact of_fuse_pathDiagram ρ e he c hc hne

variable {ι : Type*}

/-- Attaching the teeth of a word, one after the other, to a strut from `ρ` to `e` gives the path
whose teeth end at the colours of the letters, the tooth of the first letter being the nearest
to the end at `ρ`. -/
theorem foldr_fuseSum_struts_mul {ρ e t : S} (hρ : κ ρ = SiteKind.asterisk)
    (ht : κ t = SiteKind.asterisk) (he : κ e = SiteKind.asterisk) (hρt : ρ ≠ t) (hρe : ρ ≠ e)
    (hte : t ≠ e) (col : ι → S) (hcol : ∀ j, κ (col j) = SiteKind.asterisk)
    (htc : ∀ j, t ≠ col j) (hρc : ∀ j, ρ ≠ col j) (w : List ι) :
    w.foldr (fun j Y => fuseSum κ ρ t hρ ht (of k κ (struts t (col j) (htc j) 1) * Y))
        (of k κ (struts ρ e hρe 1))
      = of k κ (pathDiagram ρ e fun i : Fin w.length => col (w.get i)) := by
  induction w with
  | nil => exact (of_pathDiagram_zero hρe _).symm
  | cons j w ih =>
    rw [List.foldr_cons, ih, fuseSum_struts_mul_pathDiagram hρ ht he (hcol j) (htc j) hρt hρe
      (hρc j) hte _ (fun i => hcol _) (fun i => (hρc _).symm) (fun i => (htc _).symm)]
    exact congrArg (fun c : Fin (w.length + 1) → S => of k κ (pathDiagram ρ e c))
      (funext (Fin.cases rfl fun i => rfl))

/-- The wheel of a word: attaching the teeth of a word, one after the other, to a strut from `ρ`
to `e`, and then merging the end at `ρ` into the end at `e`, gives the wheel whose spokes end at
the colours of the letters, in the order of the word, followed by a spoke that ends at `e`. -/
theorem fuseSum_foldr_fuseSum_struts_mul {ρ e t : S} (hρ : κ ρ = SiteKind.asterisk)
    (ht : κ t = SiteKind.asterisk) (he : κ e = SiteKind.asterisk) (hρt : ρ ≠ t) (hρe : ρ ≠ e)
    (hte : t ≠ e) (col : ι → S) (hcol : ∀ j, κ (col j) = SiteKind.asterisk)
    (htc : ∀ j, t ≠ col j) (hρc : ∀ j, ρ ≠ col j) (hec : ∀ j, e ≠ col j) (w : List ι) :
    fuseSum κ e ρ he hρ
        (w.foldr (fun j Y => fuseSum κ ρ t hρ ht (of k κ (struts t (col j) (htc j) 1) * Y))
          (of k κ (struts ρ e hρe 1)))
      = of k κ (colouredWheel
          (Fin.snoc (fun i : Fin w.length => col (w.get i)) e : Fin (w.length + 1) → S)) := by
  rw [foldr_fuseSum_struts_mul hρ ht he hρt hρe hte col hcol htc hρc w,
    fuseSum_pathDiagram hρ he hρe _ (fun i => hcol _) (fun i => (hρc _).symm)
      (fun i => (hec _).symm)]

/-- The wheel closed from the rim of a word: attaching the teeth of the letters of a word `w`
to the seed, the tooth of the first letter last, then merging the open end into the marked end
and giving the marked spoke the colour of a variable `j`, gives the wheel whose spokes end at the
colours of the letters of the word `w` followed by `j`, in this order along the rim. -/
theorem recolourAll_fuseSum_foldr_app (p : Palette κ) (w : List (Fin 2)) (j : Fin 2) :
    recolourAll κ p.e (p.a j) p.he (p.ha j) (p.a_ne_e j).symm
        (fuseSum κ p.e p.ρ p.he p.hρ (w.foldr (fun i Y => app p i Y) (seed p)))
      = of k κ (colouredWheel fun i : Fin (w ++ [j]).length => p.a ((w ++ [j]).get i)) := by
  have h1 : fuseSum κ p.e p.ρ p.he p.hρ (w.foldr (fun i Y => app p i Y) (seed p))
      = of k κ (colouredWheel
          (Fin.snoc (fun i : Fin w.length => p.a (w.get i)) p.e : Fin (w.length + 1) → S)) :=
    fuseSum_foldr_fuseSum_struts_mul p.hρ p.ht p.he p.ρ_ne_t p.e_ne_ρ.symm p.e_ne_t.symm p.a p.ha
      (fun i => (p.a_ne_t i).symm) (fun i => (p.a_ne_ρ i).symm) (fun i => (p.a_ne_e i).symm) w
  have hlen : w.length + 1 = (w ++ [j]).length := by
    rw [List.length_append, List.length_singleton]
  have hcast : ∀ i : Fin w.length,
      (Fin.snoc (fun i : Fin w.length => p.a (w.get i)) p.e : Fin (w.length + 1) → S) i.castSucc
        = p.a (w.get i) :=
    fun i => Fin.snoc_castSucc (α := fun _ => S) p.e (fun i : Fin w.length => p.a (w.get i)) i
  have hlast :
      (Fin.snoc (fun i : Fin w.length => p.a (w.get i)) p.e : Fin (w.length + 1) → S)
        (Fin.last w.length) = p.e :=
    Fin.snoc_last (α := fun _ => S) p.e (fun i : Fin w.length => p.a (w.get i))
  rw [h1, recolourAll_of_colouredWheel]
  refine congrArg (of k κ) (colouredWheel_congr hlen _ _ fun i => ?_)
  induction i using Fin.lastCases with
  | last =>
    rw [hlast, if_pos rfl]
    refine congrArg p.a ?_
    simp
  | cast i =>
    rw [hcast, if_neg (p.a_ne_e _)]
    refine congrArg p.a ?_
    simp [List.getElem_append_left]

end TangleSpace

end Jacobi
