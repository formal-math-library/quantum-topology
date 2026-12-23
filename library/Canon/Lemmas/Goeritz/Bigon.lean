/-
The signature of the corner form under the second Reidemeister move.
-/
import Canon.Lemmas.Goeritz.Erase
import Canon.Lemmas.Goeritz.Triangle
import Canon.Lemmas.Goeritz.BigonPlanar
import Canon.Lemmas.CombinatorialMap.Orientation
import Canon.Lemmas.Perm.SwapCycles

/-!
# The corner form and a bigon

The signature `Goeritz.cornerSig` of the corner form of a planar link diagram does not change
when one strand is pushed over another (second Reidemeister move).

Let two arcs of a diagram `D` bound a face with two sides between the crossings of the darts `a`
and `b`.  The eight darts at the two crossings are modelled on `Fin 2 × ZMod 4`.  On the functions
constant around the faces, the corner form is the form without the eight corners plus a product
`z * y` of two linear forms, where `z` is the difference of the values at the two corners opposite
to the bigon; the indicator of the bigon is not seen by the first summand, so the product is a
hyperbolic plane and can be split off.  What remains is compared, by two substitutions of darts,
with the functions invariant under the permutation passing straight through the two crossings
(the functions on the faces of the diagram without the bigon) that take equal values at the two
opposite corners.  If these corners lie in different faces of `D`, every such invariant function
takes equal values there.  If they lie in one face, planarity gives a function that separates
them and is not seen by the form (`Goeritz.exists_separating_of_isPlanar`).

The main results are `Goeritz.sig_bigon`, on one diagram, and `Goeritz.cornerSig_of_addsBigon`.
-/

open QuadraticMap Module

namespace Goeritz

open Diagram

/-- The model of the eight darts at the two crossings of a bigon with corners at the darts `a`,
`b`: the position `(j, m)` stands for the dart `m` quarter turns after the `j`-th corner. -/
def biDart (D : PD) (a b : D.Dart) (p : Fin 2 × ZMod 4) : D.Dart :=
  (![a.1, b.1] p.1, ![a.2, b.2] p.1 + p.2)

/-- The two sides of a bigon, on the model of its eight darts: the pairing of the four inner
darts, those at the positions `(j, 0)` and `(j, 1)`. -/
def biEdge (p : Fin 2 × ZMod 4) : Fin 2 × ZMod 4 :=
  if p.2 = 1 then (p.1 + 1, 0) else (p.1 + 1, 1)

/-- The substitution of positions that carries functions constant around the faces of the diagram
with the two outer faces of a bigon joined to functions invariant under the permutation passing
straight through the two crossings. -/
def biLam (p : Fin 2 × ZMod 4) : Fin 2 × ZMod 4 :=
  if p.2 = 1 then (p.1 + 1, 0) else if p.2 = 2 then (p.1 + 1, 3) else p

/-- The substitution of positions in the direction opposite to `biLam`. -/
def biMu (p : Fin 2 × ZMod 4) : Fin 2 × ZMod 4 :=
  if p.2 = 1 then (0, 3) else if p.2 = 2 then (p.1 + 1, 0) else p

/-- On the model: the sides of a bigon end at inner darts. -/
theorem biEdge_inner : ∀ p : Fin 2 × ZMod 4, (biEdge p).2 = 0 ∨ (biEdge p).2 = 1 := by decide

/-- On the model: `biLam` and a step of the permutation passing straight through the crossings,
at a dart before an inner dart. -/
theorem biLam_step_inner : ∀ p : Fin 2 × ZMod 4, p.2 = 3 ∨ p.2 = 0 →
    biLam ((biEdge (p.1, p.2 + 1)).1, (biEdge (p.1, p.2 + 1)).2 + 1) = biLam p := by decide

/-- On the model: `biLam` and a step of the permutation passing straight through the crossings,
at a dart before an outer dart. -/
theorem biLam_step_outer : ∀ p : Fin 2 × ZMod 4, p.2 = 1 ∨ p.2 = 2 →
    Equiv.swap ((0, 3) : Fin 2 × ZMod 4) (1, 3) (p.1, p.2 + 1) = biLam p ∨
      (((biLam p).2 = 0 ∨ (biLam p).2 = 1) ∧
        Equiv.swap ((0, 3) : Fin 2 × ZMod 4) (1, 3) (biLam p) = biLam p ∧
        ((biEdge (biLam p)).1, (biEdge (biLam p)).2 + 1) =
          Equiv.swap ((0, 3) : Fin 2 × ZMod 4) (1, 3) (p.1, p.2 + 1)) := by decide

/-- On the model: `biMu` and a step of the face permutation at an inner dart. -/
theorem biMu_step_inner : ∀ p : Fin 2 × ZMod 4, p.2 = 0 ∨ p.2 = 1 →
    Equiv.swap ((0, 3) : Fin 2 × ZMod 4) (1, 3) p = p ∧
      biMu ((biEdge p).1, (biEdge p).2 + 1) = biMu p := by decide

/-- On the model: `biMu` and a step of the face permutation at an outer dart. -/
theorem biMu_step_outer : ∀ p : Fin 2 × ZMod 4, p.2 = 2 ∨ p.2 = 3 →
    ((Equiv.swap ((0, 3) : Fin 2 × ZMod 4) (1, 3) p).2 = 2 ∨
      (Equiv.swap ((0, 3) : Fin 2 × ZMod 4) (1, 3) p).2 = 3) ∧
    ((biMu p).2 + 1 = 0 ∨ (biMu p).2 + 1 = 1) ∧
      ((biEdge ((biMu p).1, (biMu p).2 + 1)).1, (biEdge ((biMu p).1, (biMu p).2 + 1)).2 + 1) =
        ((Equiv.swap ((0, 3) : Fin 2 × ZMod 4) (1, 3) p).1,
          (Equiv.swap ((0, 3) : Fin 2 × ZMod 4) (1, 3) p).2 - 1) := by decide

/-- On the model: the two substitutions fix the positions `(0, 3)` and `(1, 3)`, and `biMu`
carries the positions `(j, 1)` to `(0, 3)`. -/
theorem biLam_biMu_values : biLam (0, 3) = (0, 3) ∧ biLam (1, 3) = (1, 3) ∧ biMu (0, 3) = (0, 3) ∧
    biMu (1, 3) = (1, 3) ∧ biMu (0, 1) = (0, 3) := by decide

section Bi

variable (D : PD) (a b : D.Dart)

/-- The quarter turn on the model of the darts of a bigon. -/
theorem rot_biDart (p : Fin 2 × ZMod 4) :
    D.rot (biDart D a b p) = biDart D a b (p.1, p.2 + 1) :=
  Prod.ext rfl (add_assoc _ _ _)

/-- The half turn on the model of the darts of a bigon. -/
theorem opp_biDart (p : Fin 2 × ZMod 4) :
    D.opp (biDart D a b p) = biDart D a b (p.1, p.2 + 2) :=
  Prod.ext rfl (add_assoc _ _ _)

/-- The first corner of a bigon in the model of its darts. -/
theorem biDart_zero : biDart D a b (0, 0) = a := Prod.ext rfl (add_zero _)

/-- The second corner of a bigon in the model of its darts. -/
theorem biDart_one : biDart D a b (1, 0) = b := Prod.ext rfl (add_zero _)

variable {D a b}

/-- The model of the darts of a bigon at two different crossings is faithful. -/
theorem biDart_injective (hab : a.1 ≠ b.1) : Function.Injective (biDart D a b) := by
  rintro ⟨j, m⟩ ⟨j', m'⟩ h
  have h1 : (![a.1, b.1] : Fin 2 → D.Crossing) j = ![a.1, b.1] j' := congrArg Prod.fst h
  have h2 : (![a.2, b.2] : Fin 2 → ZMod 4) j + m = ![a.2, b.2] j' + m' := congrArg Prod.snd h
  have hj : j = j' := by
    fin_cases j <;> fin_cases j' <;> first | rfl | exact absurd h1 hab | exact absurd h1.symm hab
  subst hj
  exact Prod.ext rfl (add_left_cancel h2)

/-- The darts at the two crossings of a bigon are those of the model. -/
theorem mem_range_biDart {v : D.Dart} :
    v ∈ Set.range (biDart D a b) ↔ v.1 ∈ [a.1, b.1] := by
  constructor
  · rintro ⟨⟨j, m⟩, rfl⟩
    fin_cases j
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
  · intro h
    rcases List.mem_cons.1 h with h | h
    · exact ⟨(0, v.2 - a.2), Prod.ext h.symm (add_sub_cancel _ _)⟩
    · rw [List.mem_singleton] at h
      exact ⟨(1, v.2 - b.2), Prod.ext h.symm (add_sub_cancel _ _)⟩

/-- The arcs along the sides of a bigon, in terms of positions. -/
theorem edge_biDart (h1 : D.edge (D.rot a) = b) (h2 : D.edge (D.rot b) = a)
    (p : Fin 2 × ZMod 4) (hp : p.2 = 0 ∨ p.2 = 1) :
    D.edge (biDart D a b p) = biDart D a b (biEdge p) := by
  have r0 : biDart D a b (0, 1) = D.rot a := rfl
  have r1 : biDart D a b (1, 1) = D.rot b := rfl
  obtain ⟨j, m⟩ := p
  rcases hp with hp | hp
  · change m = 0 at hp
    subst hp
    fin_cases j
    · change D.edge (biDart D a b (0, 0)) = biDart D a b (1, 1)
      rw [biDart_zero, r1, ← h2, D.edge_edge]
    · change D.edge (biDart D a b (1, 0)) = biDart D a b (0, 1)
      rw [biDart_one, r0, ← h1, D.edge_edge]
  · change m = 1 at hp
    subst hp
    fin_cases j
    · change D.edge (biDart D a b (0, 1)) = biDart D a b (1, 0)
      rw [biDart_one, r0, h1]
    · change D.edge (biDart D a b (1, 1)) = biDart D a b (0, 0)
      rw [biDart_zero, r1, h2]

/-- The face after a dart that is not on a side of the bigon is not marked by a dart at the
positions `(j, 1)`, `(j, 2)`. -/
theorem rot_edge_ne_biDart (h1 : D.edge (D.rot a) = b) (h2 : D.edge (D.rot b) = a) {u : D.Dart}
    (hu : ∀ p : Fin 2 × ZMod 4, p.2 = 0 ∨ p.2 = 1 → u ≠ biDart D a b p)
    (q : Fin 2 × ZMod 4) (hq : q.2 = 1 ∨ q.2 = 2) : D.rot (D.edge u) ≠ biDart D a b q := by
  intro h
  have hq' : (q.1, q.2 - 1).2 = 0 ∨ (q.1, q.2 - 1).2 = 1 := by
    rcases hq with hq | hq
    · left; change q.2 - 1 = 0; rw [hq]; rfl
    · right; change q.2 - 1 = 1; rw [hq]; rfl
  have h3 : D.edge u = biDart D a b (q.1, q.2 - 1) := by
    apply D.rotPerm.injective
    change D.rot (D.edge u) = D.rot (biDart D a b (q.1, q.2 - 1))
    rw [rot_biDart, h]
    simp
  apply hu (biEdge (q.1, q.2 - 1)) (biEdge_inner _)
  rw [← edge_biDart h1 h2 _ hq', ← h3, D.edge_edge]

/-- The substitution of darts given by a substitution `m` of the positions of the darts of a
bigon; the other darts are fixed. -/
noncomputable def biSubst (D : PD) (a b : D.Dart) (m : Fin 2 × ZMod 4 → Fin 2 × ZMod 4) :
    D.Dart → D.Dart :=
  Function.extend (biDart D a b) (fun p => biDart D a b (m p)) id

/-- The substitution of darts at a dart of the bigon. -/
theorem biSubst_biDart (hτ : Function.Injective (biDart D a b))
    (m : Fin 2 × ZMod 4 → Fin 2 × ZMod 4) (p : Fin 2 × ZMod 4) :
    biSubst D a b m (biDart D a b p) = biDart D a b (m p) :=
  hτ.extend_apply _ _ p

/-- The substitution of darts away from the bigon. -/
theorem biSubst_of_notMem (m : Fin 2 × ZMod 4 → Fin 2 × ZMod 4) {v : D.Dart}
    (hv : v ∉ Set.range (biDart D a b)) : biSubst D a b m v = v :=
  Function.extend_apply' _ _ _ (by rintro ⟨p, hp⟩; exact hv ⟨p, hp⟩)

/-- A substitution of positions that fixes the positions `(j, 0)` and `(j, 3)` fixes the darts
that are not at the positions `(j, 1)`, `(j, 2)`. -/
theorem biSubst_of_ne (hτ : Function.Injective (biDart D a b))
    {m : Fin 2 × ZMod 4 → Fin 2 × ZMod 4} (hm : ∀ p, ¬ (p.2 = 1 ∨ p.2 = 2) → m p = p) {v : D.Dart}
    (hv : ∀ q : Fin 2 × ZMod 4, q.2 = 1 ∨ q.2 = 2 → v ≠ biDart D a b q) :
    biSubst D a b m v = v := by
  by_cases hr : v ∈ Set.range (biDart D a b)
  · obtain ⟨p, rfl⟩ := hr
    rw [biSubst_biDart hτ, hm p fun hp => hv p hp rfl]
  · exact biSubst_of_notMem m hr

/-- The permutation of the darts that is the face permutation of the diagram with the two faces
opposite to a bigon, at its two crossings, cut and joined crosswise. -/
def biPerm (D : PD) (a b : D.Dart) : Equiv.Perm D.Dart :=
  D.rotPerm * D.edgePerm * Equiv.swap (biDart D a b (0, 3)) (biDart D a b (1, 3))

/-- The value of `biPerm`. -/
theorem biPerm_apply (v : D.Dart) :
    biPerm D a b v =
      D.rot (D.edge (Equiv.swap (biDart D a b (0, 3)) (biDart D a b (1, 3)) v)) :=
  rfl

/-- The permutation `biPerm` at a dart of the bigon. -/
theorem biPerm_biDart (hτ : Function.Injective (biDart D a b)) (p : Fin 2 × ZMod 4) :
    biPerm D a b (biDart D a b p) =
      D.rot (D.edge (biDart D a b (Equiv.swap ((0, 3) : Fin 2 × ZMod 4) (1, 3) p))) := by
  rw [biPerm_apply, hτ.swap_apply]

/-- The permutation `biPerm` away from the bigon. -/
theorem biPerm_of_notMem {v : D.Dart} (hv : v ∉ Set.range (biDart D a b)) :
    biPerm D a b v = D.rot (D.edge v) := by
  rw [biPerm_apply, Equiv.swap_apply_of_ne_of_ne (fun h => hv ⟨_, h.symm⟩)
    (fun h => hv ⟨_, h.symm⟩)]

/-- The permutation passing straight through the two crossings of a bigon, at a dart of the
bigon. -/
theorem passPerm_biDart (p : Fin 2 × ZMod 4) :
    passPerm D [a.1, b.1] (biDart D a b p) = D.rot (D.edge (biDart D a b (p.1, p.2 + 1))) := by
  rw [passPerm_apply, if_pos (mem_range_biDart.1 ⟨p, rfl⟩), rot_biDart]

/-- The permutation passing straight through the two crossings of a bigon, away from the
bigon. -/
theorem passPerm_of_notMem {v : D.Dart} (hv : v ∉ Set.range (biDart D a b)) :
    passPerm D [a.1, b.1] v = D.rot (D.edge v) := by
  rw [passPerm_apply, if_neg fun h => hv (mem_range_biDart.2 h)]

/-- A function invariant under `biPerm`, pulled back along the substitution `biLam`, is invariant
under the permutation passing straight through the two crossings of the bigon. -/
theorem comp_biLam_mem_invSpace (hτ : Function.Injective (biDart D a b))
    (h1 : D.edge (D.rot a) = b) (h2 : D.edge (D.rot b) = a) {x : D.Dart → ℝ}
    (hx : x ∈ invSpace (biPerm D a b)) :
    x ∘ biSubst D a b biLam ∈ invSpace (passPerm D [a.1, b.1]) := by
  have hm : ∀ p : Fin 2 × ZMod 4, ¬ (p.2 = 1 ∨ p.2 = 2) → biLam p = p := by decide
  intro v
  change x (biSubst D a b biLam (passPerm D [a.1, b.1] v)) = x (biSubst D a b biLam v)
  by_cases hv : v ∈ Set.range (biDart D a b)
  · obtain ⟨p, rfl⟩ := hv
    rw [passPerm_biDart, biSubst_biDart hτ]
    by_cases hp : p.2 = 3 ∨ p.2 = 0
    · have hp' : (p.1, p.2 + 1).2 = 0 ∨ (p.1, p.2 + 1).2 = 1 := by
        rcases hp with hp | hp
        · left; change p.2 + 1 = 0; rw [hp]; rfl
        · right; change p.2 + 1 = 1; rw [hp]; rfl
      rw [edge_biDart h1 h2 _ hp', rot_biDart, biSubst_biDart hτ, biLam_step_inner p hp]
    · have hp2 : p.2 = 1 ∨ p.2 = 2 := by
        have : ∀ m : ZMod 4, ¬ (m = 3 ∨ m = 0) → m = 1 ∨ m = 2 := by decide
        exact this p.2 hp
      have hout : ∀ q : Fin 2 × ZMod 4, q.2 = 0 ∨ q.2 = 1 →
          biDart D a b (p.1, p.2 + 1) ≠ biDart D a b q := by
        intro q hq h
        have := hτ h
        rw [← this] at hq
        rcases hp2 with hp2 | hp2 <;> rcases hq with hq | hq <;>
          · change p.2 + 1 = _ at hq
            rw [hp2] at hq
            exact absurd hq (by decide)
      rw [biSubst_of_ne hτ hm (rot_edge_ne_biDart h1 h2 hout)]
      have hstep : x (D.rot (D.edge (biDart D a b (p.1, p.2 + 1)))) =
          x (biDart D a b (Equiv.swap ((0, 3) : Fin 2 × ZMod 4) (1, 3) (p.1, p.2 + 1))) := by
        have := hx (biDart D a b (Equiv.swap ((0, 3) : Fin 2 × ZMod 4) (1, 3) (p.1, p.2 + 1)))
        rw [biPerm_biDart hτ, Equiv.swap_apply_self] at this
        exact this
      rw [hstep]
      rcases biLam_step_outer p hp2 with h | ⟨hin, hsw, h⟩
      · rw [h]
      · rw [← h, ← rot_biDart, ← edge_biDart h1 h2 _ hin]
        have := hx (biDart D a b (biLam p))
        rw [biPerm_biDart hτ, hsw] at this
        exact this
  · rw [passPerm_of_notMem hv, biSubst_of_notMem _ hv,
      biSubst_of_ne hτ hm (rot_edge_ne_biDart h1 h2 fun p _ h => hv ⟨p, h.symm⟩)]
    have := hx v
    rw [biPerm_of_notMem hv] at this
    exact this

/-- A function invariant under the permutation passing straight through the two crossings of a
bigon, pulled back along the substitution `biMu`, is invariant under `biPerm`. -/
theorem comp_biMu_mem_invSpace (hτ : Function.Injective (biDart D a b))
    (h1 : D.edge (D.rot a) = b) (h2 : D.edge (D.rot b) = a) {y : D.Dart → ℝ}
    (hy : y ∈ invSpace (passPerm D [a.1, b.1])) :
    y ∘ biSubst D a b biMu ∈ invSpace (biPerm D a b) := by
  have hm : ∀ p : Fin 2 × ZMod 4, ¬ (p.2 = 1 ∨ p.2 = 2) → biMu p = p := by decide
  intro v
  change y (biSubst D a b biMu (biPerm D a b v)) = y (biSubst D a b biMu v)
  by_cases hv : v ∈ Set.range (biDart D a b)
  · obtain ⟨p, rfl⟩ := hv
    rw [biPerm_biDart hτ, biSubst_biDart hτ]
    by_cases hp : p.2 = 0 ∨ p.2 = 1
    · obtain ⟨hsw, hk⟩ := biMu_step_inner p hp
      rw [hsw, edge_biDart h1 h2 _ hp, rot_biDart, biSubst_biDart hτ, hk]
    · have hp2 : p.2 = 2 ∨ p.2 = 3 := by
        have : ∀ m : ZMod 4, ¬ (m = 0 ∨ m = 1) → m = 2 ∨ m = 3 := by decide
        exact this p.2 hp
      obtain ⟨hs, hin, hk⟩ := biMu_step_outer p hp2
      have hout : ∀ q : Fin 2 × ZMod 4, q.2 = 0 ∨ q.2 = 1 →
          biDart D a b (Equiv.swap ((0, 3) : Fin 2 × ZMod 4) (1, 3) p) ≠ biDart D a b q := by
        intro q hq h
        have := hτ h
        rw [← this] at hq
        rcases hs with hs | hs <;> rcases hq with hq | hq <;>
          · rw [hs] at hq
            exact absurd hq (by decide)
      rw [biSubst_of_ne hτ hm (rot_edge_ne_biDart h1 h2 hout)]
      have e1 : D.rot (D.edge (biDart D a b (Equiv.swap ((0, 3) : Fin 2 × ZMod 4) (1, 3) p))) =
          passPerm D [a.1, b.1] (biDart D a b
            ((Equiv.swap ((0, 3) : Fin 2 × ZMod 4) (1, 3) p).1,
              (Equiv.swap ((0, 3) : Fin 2 × ZMod 4) (1, 3) p).2 - 1)) := by
        rw [passPerm_biDart]
        simp
      rw [e1, hy _, ← hk, ← rot_biDart, ← edge_biDart h1 h2 _ hin, ← passPerm_biDart]
      exact hy _
  · rw [biPerm_of_notMem hv, biSubst_of_notMem _ hv,
      biSubst_of_ne hτ hm (rot_edge_ne_biDart h1 h2 fun p _ h => hv ⟨p, h.symm⟩)]
    have := hy v
    rw [passPerm_of_notMem hv] at this
    exact this

/-- A sum over the positions of the eight darts of a bigon, written out. -/
theorem sum_bi (f : Fin 2 × ZMod 4 → ℝ) :
    ∑ p, f p = f (0, 0) + f (0, 1) + f (0, 2) + f (0, 3) +
      (f (1, 0) + f (1, 1) + f (1, 2) + f (1, 3)) := by
  have h4 : ∀ g : ZMod 4 → ℝ, ∑ m, g m = g 0 + g 1 + g 2 + g 3 := fun g => Fin.sum_univ_four g
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, h4, h4]

/-- The corner form without the corners at the crossings of a list depends only on the values of
a function at the other crossings. -/
theorem sqForm_erased_congr (D : PD) (cs : List D.Crossing) {x y : D.Dart → ℝ}
    (h : ∀ d : D.Dart, d.1 ∉ cs → y d = x d) :
    sqForm D.opp (fun v => if v.1 ∈ cs then 0 else wt D v) y =
      sqForm D.opp (fun v => if v.1 ∈ cs then 0 else wt D v) x := by
  rw [sqForm_apply, sqForm_apply]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases hd : d.1 ∈ cs
  · simp only [if_pos hd, zero_mul]
  · rw [h d hd, h (D.opp d) hd]

/-- The corner form without the corners at the crossings of a list does not see a function that
takes equal values at opposite corners of the other crossings. -/
theorem sqForm_erased_add_smul (D : PD) (cs : List D.Crossing) {χ : D.Dart → ℝ}
    (hχ : ∀ v : D.Dart, v.1 ∉ cs → χ (D.opp v) = χ v) (x : D.Dart → ℝ) (t : ℝ) :
    sqForm D.opp (fun v => if v.1 ∈ cs then 0 else wt D v) (x + t • χ) =
      sqForm D.opp (fun v => if v.1 ∈ cs then 0 else wt D v) x := by
  rw [sqForm_apply, sqForm_apply]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases hd : d.1 ∈ cs
  · simp only [if_pos hd, zero_mul]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hχ d hd]
    ring

/-- The weights at the eight darts of a bigon. -/
theorem wt_biDart (j : Fin 2) :
    wt D (biDart D a b (j, 1)) = -wt D (biDart D a b (j, 0)) ∧
    wt D (biDart D a b (j, 2)) = wt D (biDart D a b (j, 0)) ∧
    wt D (biDart D a b (j, 3)) = -wt D (biDart D a b (j, 0)) := by
  have e1 : biDart D a b (j, 1) = D.rot (biDart D a b (j, 0)) := by
    rw [rot_biDart]; rfl
  have e2 : biDart D a b (j, 2) = D.opp (biDart D a b (j, 0)) := by
    rw [opp_biDart]; rfl
  have e3 : biDart D a b (j, 3) = D.opp (biDart D a b (j, 1)) := by
    rw [opp_biDart]; rfl
  rw [e3, wt_opp, e1, wt_rot, e2, wt_opp]
  exact ⟨rfl, rfl, rfl⟩

/-- The values of a function that is constant around the faces, along the sides of a bigon. -/
theorem apply_biDart_of_mem (h1 : D.edge (D.rot a) = b) (h2 : D.edge (D.rot b) = a)
    {x : D.Dart → ℝ} (hx : x ∈ faceSpace D) (p : Fin 2 × ZMod 4) (hp : p.2 = 0 ∨ p.2 = 1) :
    x (biDart D a b ((biEdge p).1, (biEdge p).2 + 1)) = x (biDart D a b p) := by
  rw [← rot_biDart, ← edge_biDart h1 h2 p hp]
  exact hx _

/-- The difference of the values at the two corners opposite to a bigon, as a linear form. -/
def biZ (D : PD) (a b : D.Dart) : (D.Dart → ℝ) →ₗ[ℝ] ℝ :=
  (LinearMap.proj (biDart D a b (1, 3)) : (D.Dart → ℝ) →ₗ[ℝ] ℝ) -
    LinearMap.proj (biDart D a b (0, 3))

/-- The linear form that multiplies `biZ` in the terms of the corner form at a bigon. -/
def biY (D : PD) (a b : D.Dart) : (D.Dart → ℝ) →ₗ[ℝ] ℝ :=
  (2 * wt D (biDart D a b (0, 1))) •
    ((2 : ℝ) • (LinearMap.proj (biDart D a b (0, 1)) : (D.Dart → ℝ) →ₗ[ℝ] ℝ) -
      LinearMap.proj (biDart D a b (0, 3)) - LinearMap.proj (biDart D a b (1, 3)))

/-- The value of `biZ`. -/
theorem biZ_apply (x : D.Dart → ℝ) :
    biZ D a b x = x (biDart D a b (1, 3)) - x (biDart D a b (0, 3)) :=
  rfl

/-- The value of `biY`. -/
theorem biY_apply (x : D.Dart → ℝ) :
    biY D a b x = 2 * wt D (biDart D a b (0, 1)) *
      (2 * x (biDart D a b (0, 1)) - x (biDart D a b (0, 3)) - x (biDart D a b (1, 3))) :=
  rfl

/-- On the functions that are constant around the faces, the corner form is the form without the
corners at the two crossings of a bigon plus a product of two linear forms. -/
theorem cornerForm_eq_bigon (hτ : Function.Injective (biDart D a b))
    (h1 : D.edge (D.rot a) = b) (h2 : D.edge (D.rot b) = a) (hov : D.isOver a ≠ D.isOver b)
    {x : D.Dart → ℝ} (hx : x ∈ faceSpace D) :
    cornerForm D x = sqForm D.opp (fun v => if v.1 ∈ [a.1, b.1] then 0 else wt D v) x +
      biZ D a b x * biY D a b x := by
  have f1 : x (biDart D a b (1, 2)) = x (biDart D a b (0, 0)) :=
    apply_biDart_of_mem h1 h2 hx (0, 0) (Or.inl rfl)
  have f2 : x (biDart D a b (0, 2)) = x (biDart D a b (1, 0)) :=
    apply_biDart_of_mem h1 h2 hx (1, 0) (Or.inl rfl)
  have f3 : x (biDart D a b (1, 1)) = x (biDart D a b (0, 1)) :=
    apply_biDart_of_mem h1 h2 hx (0, 1) (Or.inr rfl)
  have hwb : wt D b = -wt D a := by
    unfold wt
    cases ha : D.isOver a <;> cases hb : D.isOver b <;> simp [ha, hb] at hov ⊢
  have hrest : (∑ d, if d ∈ Set.range (biDart D a b) then (0 : ℝ) else
      wt D d * (x d - x (D.opp d)) ^ 2) =
      ∑ d : D.Dart, (if d.1 ∈ [a.1, b.1] then 0 else wt D d) * (x d - x (D.opp d)) ^ 2 := by
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hd : d ∈ Set.range (biDart D a b)
    · rw [if_pos hd, if_pos (mem_range_biDart.1 hd), zero_mul]
    · rw [if_neg hd, if_neg fun h => hd (mem_range_biDart.2 h)]
  have z0 : (0 : ZMod 4) + 2 = 2 := rfl
  have z1 : (1 : ZMod 4) + 2 = 3 := rfl
  have z2 : (2 : ZMod 4) + 2 = 0 := rfl
  have z3 : (3 : ZMod 4) + 2 = 1 := rfl
  obtain ⟨a1, a2, a3⟩ := wt_biDart (D := D) (a := a) (b := b) 0
  obtain ⟨b1, b2, b3⟩ := wt_biDart (D := D) (a := a) (b := b) 1
  rw [cornerForm_apply, sqForm_apply, sum_eq_sum_range_add (biDart D a b) hτ, hrest, sum_bi,
    biZ_apply, biY_apply]
  simp only [opp_biDart, z0, z1, z2, z3]
  have hwb' : wt D (biDart D a b (1, 0)) = -wt D (biDart D a b (0, 0)) := by
    rw [biDart_zero, biDart_one]
    exact hwb
  rw [a1, a2, a3, b1, b2, b3, hwb', f1, f2, f3]
  ring

/-- On the model: which inner dart a side of the bigon ends at. -/
theorem biEdge_snd_add_one : ∀ p : Fin 2 × ZMod 4, p.2 = 0 ∨ p.2 = 1 →
    ((biEdge p).2 + 1 = 1 ↔ p.2 = 1) := by decide

/-- The indicator function of the two corners of a bigon. -/
noncomputable def biInd (D : PD) (a b : D.Dart) : D.Dart → ℝ :=
  Function.extend (biDart D a b) (fun p => if p.2 = 1 then 1 else 0) 0

/-- The indicator of the bigon at a dart of the bigon. -/
theorem biInd_biDart (hτ : Function.Injective (biDart D a b)) (p : Fin 2 × ZMod 4) :
    biInd D a b (biDart D a b p) = if p.2 = 1 then 1 else 0 :=
  hτ.extend_apply _ _ p

/-- The indicator of the bigon away from the bigon. -/
theorem biInd_of_notMem {v : D.Dart} (hv : v ∉ Set.range (biDart D a b)) :
    biInd D a b v = 0 :=
  Function.extend_apply' _ _ _ (by rintro ⟨p, hp⟩; exact hv ⟨p, hp⟩)

/-- The indicator of the bigon vanishes at the darts that are not at the positions `(j, 1)`. -/
theorem biInd_of_ne (hτ : Function.Injective (biDart D a b)) {v : D.Dart}
    (hv : ∀ q : Fin 2 × ZMod 4, q.2 = 1 → v ≠ biDart D a b q) : biInd D a b v = 0 := by
  by_cases hr : v ∈ Set.range (biDart D a b)
  · obtain ⟨p, rfl⟩ := hr
    rw [biInd_biDart hτ, if_neg fun hp => hv p hp rfl]
  · exact biInd_of_notMem hr

/-- The indicator function of the two corners of a bigon is constant around the faces. -/
theorem biInd_mem_faceSpace (hτ : Function.Injective (biDart D a b))
    (h1 : D.edge (D.rot a) = b) (h2 : D.edge (D.rot b) = a) : biInd D a b ∈ faceSpace D := by
  intro v
  change biInd D a b (D.rot (D.edge v)) = biInd D a b v
  by_cases hv : ∃ p : Fin 2 × ZMod 4, (p.2 = 0 ∨ p.2 = 1) ∧ v = biDart D a b p
  · obtain ⟨p, hp, rfl⟩ := hv
    rw [edge_biDart h1 h2 p hp, rot_biDart, biInd_biDart hτ, biInd_biDart hτ]
    by_cases h : p.2 = 1
    · rw [if_pos h, if_pos ((biEdge_snd_add_one p hp).2 h)]
    · rw [if_neg h, if_neg fun h' => h ((biEdge_snd_add_one p hp).1 h')]
  · have hv' : ∀ p : Fin 2 × ZMod 4, p.2 = 0 ∨ p.2 = 1 → v ≠ biDart D a b p :=
      fun p hp h => hv ⟨p, hp, h⟩
    rw [biInd_of_ne hτ fun q hq => rot_edge_ne_biDart h1 h2 hv' q (Or.inl hq),
      biInd_of_ne hτ fun q hq => hv' q (Or.inr hq)]

/-- A function with equal values at two points is not changed by exchanging the two points. -/
theorem apply_swap_of_eq {H : Type*} [DecidableEq H] {x : H → ℝ} {p q : H} (h : x p = x q)
    (v : H) : x (Equiv.swap p q v) = x v := by
  by_cases hp : v = p
  · rw [hp, Equiv.swap_apply_left, h]
  · by_cases hq : v = q
    · rw [hq, Equiv.swap_apply_right, h]
    · rw [Equiv.swap_apply_of_ne_of_ne hp hq]

/-- For a function with equal values at the two corners opposite to a bigon, being constant
around the faces is the same as being invariant under `biPerm`. -/
theorem mem_faceSpace_iff_mem_invSpace_biPerm {x : D.Dart → ℝ}
    (h : x (biDart D a b (0, 3)) = x (biDart D a b (1, 3))) :
    x ∈ faceSpace D ↔ x ∈ invSpace (biPerm D a b) := by
  constructor
  · intro hx v
    change x (D.rot (D.edge (Equiv.swap (biDart D a b (0, 3)) (biDart D a b (1, 3)) v))) = x v
    rw [mem_faceSpace.1 hx, apply_swap_of_eq h]
  · intro hx v
    change x (D.rot (D.edge v)) = x v
    have := hx (Equiv.swap (biDart D a b (0, 3)) (biDart D a b (1, 3)) v)
    rw [biPerm_apply, Equiv.swap_apply_self, apply_swap_of_eq h] at this
    exact this

/-- The corner opposite to a bigon at its first crossing. -/
theorem biDart_zero_three : biDart D a b (0, 3) = D.rot (D.opp a) :=
  Prod.ext rfl (by
    change a.2 + 3 = a.2 + 2 + 1
    rw [add_assoc]
    rfl)

/-- The corner opposite to a bigon at its second crossing. -/
theorem biDart_one_three : biDart D a b (1, 3) = D.rot (D.opp b) :=
  Prod.ext rfl (by
    change b.2 + 3 = b.2 + 2 + 1
    rw [add_assoc]
    rfl)

end Bi

/-- **The bigon lemma.**  In a planar diagram let two arcs bound a face with two sides, between
the crossings of the darts `a` and `b`, at which one of the two strands passes over the other.
Then the signature of the corner form does not change when the corners at the two crossings are
left out of the form and the functions constant around the faces are replaced by the functions
invariant under the permutation passing straight through the two crossings. -/
theorem sig_bigon (D : PD) (hp : D.IsPlanar) (a b : D.Dart) (hab : a.1 ≠ b.1)
    (h1 : D.edge (D.rot a) = b) (h2 : D.edge (D.rot b) = a) (hov : D.isOver a ≠ D.isOver b) :
    sig ((sqForm D.opp (fun v => if v.1 ∈ [a.1, b.1] then 0 else wt D v)).restrict
      (invSpace fun v => D.rot (D.edge (if v.1 ∈ [a.1, b.1] then D.rot v else v)))) =
      cornerSig D := by
  have hτ := biDart_injective hab
  have hl3 : biLam (0, 3) = (0, 3) := biLam_biMu_values.1
  have hl13 : biLam (1, 3) = (1, 3) := biLam_biMu_values.2.1
  have hm3 : biMu (0, 3) = (0, 3) := biLam_biMu_values.2.2.1
  have hm13 : biMu (1, 3) = (1, 3) := biLam_biMu_values.2.2.2.1
  have hm1 : biMu (0, 1) = (0, 3) := biLam_biMu_values.2.2.2.2
  change sig ((sqForm D.opp (fun v => if v.1 ∈ [a.1, b.1] then 0 else wt D v)).restrict
    (invSpace (passPerm D [a.1, b.1]))) = cornerSig D
  generalize hN : sqForm D.opp (fun v => if v.1 ∈ [a.1, b.1] then 0 else wt D v) = N
  have hNcongr : ∀ {x y : D.Dart → ℝ}, (∀ d : D.Dart, d.1 ∉ [a.1, b.1] → y d = x d) →
      N y = N x := by
    intro x y h
    rw [← hN]
    exact sqForm_erased_congr D _ h
  -- step 1: the hyperbolic summand
  have s1 : cornerSig D = sig (N.restrict
      (faceSpace D ⊓ LinearMap.ker (biZ D a b) ⊓ LinearMap.ker (biY D a b))) := by
    let z : faceSpace D →ₗ[ℝ] ℝ := (biZ D a b).domRestrict (faceSpace D)
    let y : faceSpace D →ₗ[ℝ] ℝ := (biY D a b).domRestrict (faceSpace D)
    let bvec : faceSpace D := ⟨biInd D a b, biInd_mem_faceSpace hτ h1 h2⟩
    have i1 : biInd D a b (biDart D a b (0, 1)) = 1 := by rw [biInd_biDart hτ]; rfl
    have i3 : ∀ j : Fin 2, biInd D a b (biDart D a b (j, 3)) = 0 := fun j => by
      rw [biInd_biDart hτ]; rfl
    have hzb : z bvec = 0 := by
      change biZ D a b (biInd D a b) = 0
      rw [biZ_apply, i3, i3, sub_zero]
    have hyb : y bvec ≠ 0 := by
      change biY D a b (biInd D a b) ≠ 0
      rw [biY_apply, i1, i3, i3]
      rcases wt_eq_one_or D (biDart D a b (0, 1)) with h | h <;> rw [h] <;> norm_num
    have hP : ∀ (v : faceSpace D) (t : ℝ),
        (N.restrict (faceSpace D)) (v + t • bvec) = (N.restrict (faceSpace D)) v := by
      intro v t
      change N ((v : D.Dart → ℝ) + t • biInd D a b) = N v
      refine hNcongr fun d hd => ?_
      rw [Pi.add_apply, Pi.smul_apply, biInd_of_notMem fun h => hd (mem_range_biDart.1 h),
        smul_zero, add_zero]
    have hQ : ∀ v : faceSpace D, ((cornerForm D).restrict (faceSpace D)) v =
        (N.restrict (faceSpace D)) v + z v * y v := by
      intro v
      have := cornerForm_eq_bigon hτ h1 h2 hov v.2
      rw [hN] at this
      exact this
    have e1 := sig_add_mul ((cornerForm D).restrict (faceSpace D)) (N.restrict (faceSpace D))
      z y bvec hzb hyb hP hQ
    have e2 := sig_restrict_comp_of_surjOn N (faceSpace D).subtype
      (LinearMap.ker z ⊓ LinearMap.ker y)
      (faceSpace D ⊓ LinearMap.ker (biZ D a b) ⊓ LinearMap.ker (biY D a b))
      (fun u hu => ⟨⟨u.2, hu.1⟩, hu.2⟩) (fun u' hu' => ⟨⟨u', hu'.1.1⟩, ⟨hu'.1.2, hu'.2⟩, rfl⟩)
    unfold cornerSig
    rw [e1]
    exact e2
  -- step 2: the two substitutions
  have s2 : sig (N.restrict
      (faceSpace D ⊓ LinearMap.ker (biZ D a b) ⊓ LinearMap.ker (biY D a b))) =
      sig (N.restrict (invSpace (passPerm D [a.1, b.1]) ⊓ LinearMap.ker (biZ D a b))) := by
    have hlam : N.comp (LinearMap.funLeft ℝ ℝ (biSubst D a b biLam)) = N := by
      ext x
      exact hNcongr fun d hd => by
        rw [LinearMap.funLeft_apply, biSubst_of_notMem _ fun h => hd (mem_range_biDart.1 h)]
    have hmu : N.comp (LinearMap.funLeft ℝ ℝ (biSubst D a b biMu)) = N := by
      ext x
      exact hNcongr fun d hd => by
        rw [LinearMap.funLeft_apply, biSubst_of_notMem _ fun h => hd (mem_range_biDart.1 h)]
    have hlmem : ∀ x ∈ faceSpace D ⊓ LinearMap.ker (biZ D a b) ⊓ LinearMap.ker (biY D a b),
        LinearMap.funLeft ℝ ℝ (biSubst D a b biLam) x ∈
          invSpace (passPerm D [a.1, b.1]) ⊓ LinearMap.ker (biZ D a b) := by
      rintro x ⟨⟨hx, hz⟩, -⟩
      have hz' : x (biDart D a b (0, 3)) = x (biDart D a b (1, 3)) := by
        have : biZ D a b x = 0 := hz
        rw [biZ_apply] at this
        linarith
      refine ⟨comp_biLam_mem_invSpace hτ h1 h2
        ((mem_faceSpace_iff_mem_invSpace_biPerm hz').1 hx), ?_⟩
      change biZ D a b (x ∘ biSubst D a b biLam) = 0
      rw [biZ_apply, Function.comp_apply, Function.comp_apply, biSubst_biDart hτ,
        biSubst_biDart hτ, hl3, hl13, hz', sub_self]
    have hmmem : ∀ y ∈ invSpace (passPerm D [a.1, b.1]) ⊓ LinearMap.ker (biZ D a b),
        LinearMap.funLeft ℝ ℝ (biSubst D a b biMu) y ∈
          faceSpace D ⊓ LinearMap.ker (biZ D a b) ⊓ LinearMap.ker (biY D a b) := by
      rintro y ⟨hy, hz⟩
      have hz' : y (biDart D a b (0, 3)) = y (biDart D a b (1, 3)) := by
        have : biZ D a b y = 0 := hz
        rw [biZ_apply] at this
        linarith
      have e3 : (y ∘ biSubst D a b biMu) (biDart D a b (0, 3)) = y (biDart D a b (0, 3)) := by
        rw [Function.comp_apply, biSubst_biDart hτ, hm3]
      have e13 : (y ∘ biSubst D a b biMu) (biDart D a b (1, 3)) = y (biDart D a b (1, 3)) := by
        rw [Function.comp_apply, biSubst_biDart hτ, hm13]
      have e1 : (y ∘ biSubst D a b biMu) (biDart D a b (0, 1)) = y (biDart D a b (0, 3)) := by
        rw [Function.comp_apply, biSubst_biDart hτ, hm1]
      have e4 : (y ∘ biSubst D a b biMu) (biDart D a b (0, 3)) =
          (y ∘ biSubst D a b biMu) (biDart D a b (1, 3)) := by rw [e3, e13, hz']
      refine ⟨⟨(mem_faceSpace_iff_mem_invSpace_biPerm e4).2
        (comp_biMu_mem_invSpace hτ h1 h2 hy), ?_⟩, ?_⟩
      · change biZ D a b (y ∘ biSubst D a b biMu) = 0
        rw [biZ_apply, e3, e13, hz', sub_self]
      · change biY D a b (y ∘ biSubst D a b biMu) = 0
        rw [biY_apply, e3, e13, e1, hz']
        ring
    have p1 := sigPos_restrict_comp_le N (LinearMap.funLeft ℝ ℝ (biSubst D a b biLam)) _ _ hlmem
    have p2 := sigPos_restrict_comp_le N (LinearMap.funLeft ℝ ℝ (biSubst D a b biMu)) _ _ hmmem
    have n1 := sigNeg_restrict_comp_le N (LinearMap.funLeft ℝ ℝ (biSubst D a b biLam)) _ _ hlmem
    have n2 := sigNeg_restrict_comp_le N (LinearMap.funLeft ℝ ℝ (biSubst D a b biMu)) _ _ hmmem
    rw [hlam] at p1 n1
    rw [hmu] at p2 n2
    unfold sig
    rw [le_antisymm p1 p2, le_antisymm n1 n2]
  -- step 3: the two corners opposite to the bigon
  have s3 : sig (N.restrict (invSpace (passPerm D [a.1, b.1]) ⊓ LinearMap.ker (biZ D a b))) =
      sig (N.restrict (invSpace (passPerm D [a.1, b.1]))) := by
    by_cases hsc : (D.rotPerm * D.edgePerm).SameCycle (biDart D a b (0, 3)) (biDart D a b (1, 3))
    · have hface : ∀ u : D.Dart → ℝ, (∀ d, u (D.rot (D.edge d)) = u d) →
          u (D.rot (D.opp a)) = u (D.rot (D.opp b)) := by
        intro u hu
        rw [← biDart_zero_three (b := b), ← biDart_one_three (a := a)]
        exact CombinatorialMapB.eq_of_sameCycle (θ := D.rotPerm * D.edgePerm) hu hsc
      obtain ⟨χ, hχW, hχopp, hχ⟩ := exists_separating_of_isPlanar hp hab h1 h2 hface
      rw [← biDart_zero_three (b := b), ← biDart_one_three (a := a)] at hχ
      have hzχ : biZ D a b χ = 1 := by
        rw [biZ_apply]
        linarith
      have hχW' : χ ∈ invSpace (passPerm D [a.1, b.1]) := hχW
      refine (sig_restrict_of_invisible N _ _ χ inf_le_left hχW' ?_ ?_).symm
      · intro u hu
        refine ⟨u - biZ D a b u • χ, ⟨Submodule.sub_mem _ hu (Submodule.smul_mem _ _ hχW'), ?_⟩,
          biZ D a b u, by simp⟩
        show biZ D a b (u - biZ D a b u • χ) = 0
        rw [map_sub, map_smul, hzχ, smul_eq_mul, mul_one, sub_self]
      · intro v t
        rw [← hN]
        exact sqForm_erased_add_smul D _ hχopp v t
    · have hsc' : (biPerm D a b).SameCycle (biDart D a b (0, 3)) (biDart D a b (1, 3)) :=
        (Equiv.Perm.sameCycle_mul_swap_self_iff (hτ.ne (by decide))).2 hsc
      have hW : invSpace (passPerm D [a.1, b.1]) ≤ LinearMap.ker (biZ D a b) := by
        intro y hy
        have e := CombinatorialMapB.eq_of_sameCycle (θ := biPerm D a b)
          (o := y ∘ biSubst D a b biMu) (comp_biMu_mem_invSpace hτ h1 h2 hy) hsc'
        rw [Function.comp_apply, Function.comp_apply, biSubst_biDart hτ, biSubst_biDart hτ, hm3,
          hm13] at e
        rw [LinearMap.mem_ker, biZ_apply, e, sub_self]
      rw [inf_eq_left.2 hW]
  rw [← s3, ← s2, ← s1]

/-- **Invariance under the second Reidemeister move.**  Pushing one strand over another, in a
planar diagram, keeps the signature of the corner form. -/
theorem cornerSig_of_addsBigon {D D' : PD} (h : PD.AddsBigon D D') (hp : D'.IsPlanar) :
    cornerSig D' = cornerSig D := by
  obtain ⟨a, b, hab, h1, h2, hov, hE⟩ := h
  rw [cornerSig_eq_of_erases hE (List.nodup_cons.2 ⟨by simpa using hab, List.nodup_singleton _⟩)]
  exact (sig_bigon D' hp a b hab h1 h2 hov).symm

end Goeritz
