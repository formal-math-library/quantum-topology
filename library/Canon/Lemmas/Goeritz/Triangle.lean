/-
The signature of the corner form under the third Reidemeister move.
-/
import Canon.Diagram.Reidemeister
import Canon.Lemmas.Goeritz.Form

/-!
# The corner form under a triangle flip

The signature `Goeritz.cornerSig` of the corner form of a link diagram does not change when a
strand is moved across a crossing (third Reidemeister move), whatever the three layers of the
strands, provided they are not cyclically ordered.

The twelve darts at the three crossings of the triangle are modelled on `Fin 3 × ZMod 4`, where
all the incidences are decided by computation.  The functions constant around the faces of the
flipped diagram pull back, along a substitution of darts, to functions constant around the faces
of the given one; the two corner forms then differ by a multiple of the square of a linear form
(the star-triangle relation), and the indicator of the triangle face is invisible for the
pulled-back form.  This bounds the positive and negative indices of the flipped form by those of
the given one, and the flip being an involution gives equality.

The statement `Goeritz.sig_restrict_flip` is made for an arbitrary pairing of the darts in the
place of the arcs; `Goeritz.cornerSig_of_flipsTriangle` is its consequence for diagrams.
-/

open QuadraticMap Module

namespace Goeritz

open Diagram

/-- The model of the twelve darts at the three crossings of a triangle with corners at the darts
`a`, `b`, `c`: the position `(j, m)` stands for the dart `m` quarter turns after the `j`-th
corner. -/
def triDart (D : PD) (a b c : D.Dart) (p : Fin 3 × ZMod 4) : D.Dart :=
  (![a.1, b.1, c.1] p.1, ![a.2, b.2, c.2] p.1 + p.2)

/-- The exchange of passages at a triangle, on the model of its twelve darts. -/
def triSwap : Equiv.Perm (Fin 3 × ZMod 4) :=
  Equiv.swap (0, 1) (1, 2) * Equiv.swap (0, 3) (1, 0) * Equiv.swap (1, 1) (2, 2) *
    Equiv.swap (1, 3) (2, 0) * Equiv.swap (2, 1) (0, 2) * Equiv.swap (2, 3) (0, 0)

/-- The three sides of a triangle, on the model of its twelve darts: the pairing of the six inner
darts, those at the positions `(j, 0)` and `(j, 1)`. -/
def triEdge (p : Fin 3 × ZMod 4) : Fin 3 × ZMod 4 :=
  if p.2 = 1 then (p.1 + 1, 0) else (p.1 - 1, 1)

/-- The corner of the given diagram whose face carries the value that a position receives after
the triangle is flipped. -/
def triKappa (p : Fin 3 × ZMod 4) : Fin 3 × ZMod 4 :=
  if p.2 = 1 then (p.1 - 1, 0) else if p.2 = 3 then (0, 1) else if p.2 = 0 then (p.1 - 1, 3)
  else (p.1 + 1, 3)

/-- The model exchange of passages is an involution. -/
theorem triSwap_triSwap : ∀ p, triSwap (triSwap p) = p := by decide

/-- On the model: the face of the flipped triangle at a dart next to an outer dart. -/
theorem triKappa_rot_triSwap : ∀ p : Fin 3 × ZMod 4, ¬ (p.2 = 0 ∨ p.2 = 1) →
    triKappa ((triSwap p).1, (triSwap p).2 + 1) = (p.1, p.2 + 1) := by decide

/-- On the model: the exchange of passages carries inner darts to outer darts. -/
theorem triSwap_inner : ∀ p : Fin 3 × ZMod 4, p.2 = 0 ∨ p.2 = 1 →
    ¬ ((triSwap p).2 = 0 ∨ (triSwap p).2 = 1) := by decide

/-- On the model: the sides of the triangle pair inner darts with inner darts. -/
theorem triEdge_inner : ∀ p : Fin 3 × ZMod 4, p.2 = 0 ∨ p.2 = 1 →
    (triEdge p).2 = 0 ∨ (triEdge p).2 = 1 := by decide

/-- On the model: the two cases for the face of the flipped triangle at an inner dart. -/
theorem triSwap_eq_triKappa_or : ∀ p : Fin 3 × ZMod 4, p.2 = 0 ∨ p.2 = 1 →
    triSwap p = triKappa p ∨ (((triKappa p).2 = 0 ∨ (triKappa p).2 = 1) ∧
      ((triEdge (triKappa p)).1, (triEdge (triKappa p)).2 + 1) = triSwap p) := by decide

/-- On the model: the face of the flipped triangle reached from an outer dart across a side. -/
theorem triKappa_flip_outer : ∀ p : Fin 3 × ZMod 4, ¬ (p.2 = 0 ∨ p.2 = 1) →
    ((triSwap p).2 = 0 ∨ (triSwap p).2 = 1) ∧
      triKappa ((triSwap (triEdge (triSwap p))).1, (triSwap (triEdge (triSwap p))).2 + 1) =
        triKappa p := by decide

/-- On the model: which inner dart a side of the triangle ends at. -/
theorem triEdge_snd_add_one : ∀ p : Fin 3 × ZMod 4, p.2 = 0 ∨ p.2 = 1 →
    ((triEdge p).2 + 1 = 1 ↔ p.2 = 1) := by decide

/-- On the model: the flipped pairing at the outer darts in position three. -/
theorem triSwap_triEdge_triSwap : ∀ j : Fin 3,
    triSwap (triEdge (triSwap (j, 3))) = (j + 1, 2) := by decide

/-- On the model: the exchange of passages commutes with the half turn at a crossing. -/
theorem triSwap_shift : ∀ p : Fin 3 × ZMod 4,
    triSwap (p.1, p.2 + 2) = ((triSwap p).1, (triSwap p).2 + 2) := by decide

section Tri

variable (D : PD) (a b c : D.Dart)

/-- The quarter turn on the model of the darts of a triangle. -/
theorem rot_triDart (p : Fin 3 × ZMod 4) :
    D.rot (triDart D a b c p) = triDart D a b c (p.1, p.2 + 1) :=
  Prod.ext rfl (add_assoc _ _ _)

/-- The half turn on the model of the darts of a triangle. -/
theorem opp_triDart (p : Fin 3 × ZMod 4) :
    D.opp (triDart D a b c p) = triDart D a b c (p.1, p.2 + 2) :=
  Prod.ext rfl (add_assoc _ _ _)

/-- The first corner of a triangle in the model of its darts. -/
theorem triDart_zero : triDart D a b c (0, 0) = a := Prod.ext rfl (add_zero _)

/-- The second corner of a triangle in the model of its darts. -/
theorem triDart_one : triDart D a b c (1, 0) = b := Prod.ext rfl (add_zero _)

/-- The third corner of a triangle in the model of its darts. -/
theorem triDart_two : triDart D a b c (2, 0) = c := Prod.ext rfl (add_zero _)

/-- The exchange of passages at a triangle, written with the positions of its twelve darts. -/
theorem trianglePerm_eq :
    D.trianglePerm a b c =
      Equiv.swap (triDart D a b c (0, 1)) (triDart D a b c (1, 2)) *
        Equiv.swap (triDart D a b c (0, 3)) (triDart D a b c (1, 0)) *
        Equiv.swap (triDart D a b c (1, 1)) (triDart D a b c (2, 2)) *
        Equiv.swap (triDart D a b c (1, 3)) (triDart D a b c (2, 0)) *
        Equiv.swap (triDart D a b c (2, 1)) (triDart D a b c (0, 2)) *
        Equiv.swap (triDart D a b c (2, 3)) (triDart D a b c (0, 0)) := by
  have t0 : triDart D a b c (0, 3) = D.opp (D.rot a) := (opp_triDart D a b c (0, 1)).symm
  have t1 : triDart D a b c (1, 3) = D.opp (D.rot b) := (opp_triDart D a b c (1, 1)).symm
  have t2 : triDart D a b c (2, 3) = D.opp (D.rot c) := (opp_triDart D a b c (2, 1)).symm
  have r0 : triDart D a b c (0, 1) = D.rot a := rfl
  have r1 : triDart D a b c (1, 1) = D.rot b := rfl
  have r2 : triDart D a b c (2, 1) = D.rot c := rfl
  have o0 : triDart D a b c (0, 2) = D.opp a := rfl
  have o1 : triDart D a b c (1, 2) = D.opp b := rfl
  have o2 : triDart D a b c (2, 2) = D.opp c := rfl
  rw [t0, t1, t2, r0, r1, r2, o0, o1, o2, triDart_zero, triDart_one, triDart_two]
  rfl

variable {D a b c}

/-- The model of the darts of a triangle at three different crossings is faithful. -/
theorem triDart_injective (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1) :
    Function.Injective (triDart D a b c) := by
  rintro ⟨j, m⟩ ⟨j', m'⟩ h
  have h1 : ![a.1, b.1, c.1] j = ![a.1, b.1, c.1] j' := congrArg Prod.fst h
  have hj : j = j' := by
    fin_cases j <;> fin_cases j' <;>
      first
        | rfl
        | exact absurd h1 hab
        | exact absurd h1 hbc
        | exact absurd h1 hac
        | exact absurd h1.symm hab
        | exact absurd h1.symm hbc
        | exact absurd h1.symm hac
  subst hj
  have h2 : ![a.2, b.2, c.2] j + m = ![a.2, b.2, c.2] j + m' := congrArg Prod.snd h
  rw [add_left_cancel h2]

/-- On the twelve darts of a triangle the exchange of passages acts by `triSwap`. -/
theorem trianglePerm_triDart (hτ : Function.Injective (triDart D a b c)) (p : Fin 3 × ZMod 4) :
    D.trianglePerm a b c (triDart D a b c p) = triDart D a b c (triSwap p) := by
  rw [trianglePerm_eq]
  unfold triSwap
  simp only [Equiv.Perm.mul_apply, hτ.swap_apply]

/-- The exchange of passages at a triangle fixes every other dart. -/
theorem trianglePerm_of_notMem {v : D.Dart} (hv : v ∉ Set.range (triDart D a b c)) :
    D.trianglePerm a b c v = v := by
  have h : ∀ p, v ≠ triDart D a b c p := fun p hp => hv ⟨p, hp.symm⟩
  rw [trianglePerm_eq]
  simp only [Equiv.Perm.mul_apply]
  rw [Equiv.swap_apply_of_ne_of_ne (h _) (h _), Equiv.swap_apply_of_ne_of_ne (h _) (h _),
    Equiv.swap_apply_of_ne_of_ne (h _) (h _), Equiv.swap_apply_of_ne_of_ne (h _) (h _),
    Equiv.swap_apply_of_ne_of_ne (h _) (h _), Equiv.swap_apply_of_ne_of_ne (h _) (h _)]

/-- The exchange of passages at a triangle is an involution. -/
theorem trianglePerm_trianglePerm (hτ : Function.Injective (triDart D a b c)) (v : D.Dart) :
    D.trianglePerm a b c (D.trianglePerm a b c v) = v := by
  by_cases hv : v ∈ Set.range (triDart D a b c)
  · obtain ⟨p, rfl⟩ := hv
    rw [trianglePerm_triDart hτ, trianglePerm_triDart hτ, triSwap_triSwap]
  · rw [trianglePerm_of_notMem hv, trianglePerm_of_notMem hv]

/-- The inverse of the exchange of passages at a triangle is the exchange itself. -/
theorem trianglePerm_symm_apply (hτ : Function.Injective (triDart D a b c)) (v : D.Dart) :
    (D.trianglePerm a b c).symm v = D.trianglePerm a b c v := by
  rw [Equiv.symm_apply_eq, trianglePerm_trianglePerm hτ]

/-- The arcs along the sides of a triangle, in terms of positions, for an arbitrary pairing `e`
of the darts. -/
theorem pair_triDart {e : D.Dart → D.Dart} (he : ∀ d, e (e d) = d) (h1 : e (D.rot a) = b)
    (h2 : e (D.rot b) = c) (h3 : e (D.rot c) = a) (p : Fin 3 × ZMod 4) (hp : p.2 = 0 ∨ p.2 = 1) :
    e (triDart D a b c p) = triDart D a b c (triEdge p) := by
  have r0 : triDart D a b c (0, 1) = D.rot a := rfl
  have r1 : triDart D a b c (1, 1) = D.rot b := rfl
  have r2 : triDart D a b c (2, 1) = D.rot c := rfl
  obtain ⟨j, m⟩ := p
  rcases hp with hp | hp
  · change m = 0 at hp
    subst hp
    fin_cases j
    · change e (triDart D a b c (0, 0)) = triDart D a b c (2, 1)
      rw [triDart_zero, r2, ← h3, he]
    · change e (triDart D a b c (1, 0)) = triDart D a b c (0, 1)
      rw [triDart_one, r0, ← h1, he]
    · change e (triDart D a b c (2, 0)) = triDart D a b c (1, 1)
      rw [triDart_two, r1, ← h2, he]
  · change m = 1 at hp
    subst hp
    fin_cases j
    · change e (triDart D a b c (0, 1)) = triDart D a b c (1, 0)
      rw [triDart_one, r0, h1]
    · change e (triDart D a b c (1, 1)) = triDart D a b c (2, 0)
      rw [triDart_two, r1, h2]
    · change e (triDart D a b c (2, 1)) = triDart D a b c (0, 0)
      rw [triDart_zero, r2, h3]

/-- The darts away from a triangle are carried to such darts by a quarter turn. -/
theorem rot_notMem_range {v : D.Dart} (hv : v ∉ Set.range (triDart D a b c)) :
    D.rot v ∉ Set.range (triDart D a b c) := by
  rintro ⟨p, hp⟩
  apply hv
  refine ⟨(p.1, p.2 - 1), ?_⟩
  have h : D.rot (triDart D a b c (p.1, p.2 - 1)) = D.rot v := by
    rw [rot_triDart, ← hp]
    simp
  exact D.rotPerm.injective h

/-- The darts away from a triangle are carried to such darts by the passage across a crossing. -/
theorem opp_notMem_range {v : D.Dart} (hv : v ∉ Set.range (triDart D a b c)) :
    D.opp v ∉ Set.range (triDart D a b c) := by
  rw [← D.rot_rot]
  exact rot_notMem_range (rot_notMem_range hv)

/-- The arc at a dart that is not on a side of the triangle does not end on a side. -/
theorem pair_ne_triDart {e : D.Dart → D.Dart} (he : ∀ d, e (e d) = d) (h1 : e (D.rot a) = b)
    (h2 : e (D.rot b) = c) (h3 : e (D.rot c) = a) {u : D.Dart}
    (hu : ∀ p : Fin 3 × ZMod 4, p.2 = 0 ∨ p.2 = 1 → u ≠ triDart D a b c p)
    (p : Fin 3 × ZMod 4) (hp : p.2 = 0 ∨ p.2 = 1) : e u ≠ triDart D a b c p := by
  intro h
  apply hu (triEdge p) (triEdge_inner p hp)
  rw [← pair_triDart he h1 h2 h3 p hp, ← h, he]

/-- The dart of the given diagram whose face carries the value that a dart receives after the
triangle is flipped: the twelve darts at the triangle are moved by `triKappa`, the others are
fixed. -/
noncomputable def triPull (D : PD) (a b c : D.Dart) : D.Dart → D.Dart :=
  Function.extend (triDart D a b c) (fun p => triDart D a b c (triKappa p)) id

/-- The face substitution at a dart of the triangle. -/
theorem triPull_triDart (hτ : Function.Injective (triDart D a b c)) (p : Fin 3 × ZMod 4) :
    triPull D a b c (triDart D a b c p) = triDart D a b c (triKappa p) :=
  hτ.extend_apply _ _ p

/-- The face substitution away from the triangle. -/
theorem triPull_of_notMem {v : D.Dart} (hv : v ∉ Set.range (triDart D a b c)) :
    triPull D a b c v = v :=
  Function.extend_apply' _ _ _ (by rintro ⟨p, hp⟩; exact hv ⟨p, hp⟩)

/-- After the exchange of passages and a quarter turn, a dart that is not on a side of the
triangle is pulled back to its own quarter turn. -/
theorem triPull_rot_trianglePerm (hτ : Function.Injective (triDart D a b c)) {q : D.Dart}
    (hq : ∀ p : Fin 3 × ZMod 4, p.2 = 0 ∨ p.2 = 1 → q ≠ triDart D a b c p) :
    triPull D a b c (D.rot (D.trianglePerm a b c q)) = D.rot q := by
  by_cases hq' : q ∈ Set.range (triDart D a b c)
  · obtain ⟨p, rfl⟩ := hq'
    have hp : ¬ (p.2 = 0 ∨ p.2 = 1) := fun h => hq p h rfl
    rw [trianglePerm_triDart hτ, rot_triDart, triPull_triDart hτ, triKappa_rot_triSwap p hp,
      rot_triDart]
  · rw [trianglePerm_of_notMem hq', triPull_of_notMem (rot_notMem_range hq')]

/-- A function that is constant around the faces cut out by a pairing `e` of the darts, pulled
back along `triPull`, is constant around the faces cut out by the pairing with the triangle
flipped. -/
theorem comp_triPull_mem_invSpace (hτ : Function.Injective (triDart D a b c))
    {e : D.Dart → D.Dart} (he : ∀ d, e (e d) = d) (h1 : e (D.rot a) = b)
    (h2 : e (D.rot b) = c) (h3 : e (D.rot c) = a)
    {x : D.Dart → ℝ} (hx : x ∈ invSpace fun d => D.rot (e d)) :
    x ∘ triPull D a b c ∈
      invSpace fun d => D.rot (D.trianglePerm a b c (e ((D.trianglePerm a b c).symm d))) := by
  intro v
  change x (triPull D a b c (D.rot (D.trianglePerm a b c (e ((D.trianglePerm a b c).symm v)))))
    = x (triPull D a b c v)
  rw [trianglePerm_symm_apply hτ]
  -- the case of a dart that is not at an outer position
  have key : ∀ u : D.Dart, (∀ p : Fin 3 × ZMod 4, p.2 = 0 ∨ p.2 = 1 → u ≠ triDart D a b c p) →
      x (triPull D a b c (D.rot (D.trianglePerm a b c (e u)))) = x u := by
    intro u hu
    rw [triPull_rot_trianglePerm hτ (pair_ne_triDart he h1 h2 h3 hu)]
    exact hx u
  by_cases hv : v ∈ Set.range (triDart D a b c)
  · obtain ⟨p, rfl⟩ := hv
    rw [trianglePerm_triDart hτ, triPull_triDart hτ]
    by_cases hp : p.2 = 0 ∨ p.2 = 1
    · rw [key]
      · rcases triSwap_eq_triKappa_or p hp with h | ⟨hin, h⟩
        · rw [h]
        · rw [← h, ← rot_triDart, ← pair_triDart he h1 h2 h3 _ hin]
          exact hx _
      · intro p' hp' h
        exact triSwap_inner p hp ((hτ h) ▸ hp')
    · obtain ⟨hin, hk⟩ := triKappa_flip_outer p hp
      rw [pair_triDart he h1 h2 h3 _ hin, trianglePerm_triDart hτ, rot_triDart,
        triPull_triDart hτ, hk]
  · rw [trianglePerm_of_notMem hv, triPull_of_notMem hv]
    exact key v fun p _ h => hv ⟨p, h.symm⟩

/-- A sum over the positions of the twelve darts of a triangle, written out. -/
theorem sum_tri (f : Fin 3 × ZMod 4 → ℝ) :
    ∑ p, f p = f (0, 0) + f (0, 1) + f (0, 2) + f (0, 3) + (f (1, 0) + f (1, 1) + f (1, 2) +
      f (1, 3)) + (f (2, 0) + f (2, 1) + f (2, 2) + f (2, 3)) := by
  have h4 : ∀ g : ZMod 4 → ℝ, ∑ m, g m = g 0 + g 1 + g 2 + g 3 := fun g => Fin.sum_univ_four g
  rw [Fintype.sum_prod_type, Fin.sum_univ_three, h4, h4, h4]

/-- The corner form, with the terms of the twelve darts of a triangle separated from the rest. -/
theorem cornerForm_eq_tri (hτ : Function.Injective (triDart D a b c)) (x : D.Dart → ℝ) :
    cornerForm D x =
      (∑ p : Fin 3 × ZMod 4, wt D (triDart D a b c p) *
        (x (triDart D a b c p) - x (triDart D a b c (p.1, p.2 + 2))) ^ 2) +
      ∑ d, if d ∈ Set.range (triDart D a b c) then 0 else wt D d * (x d - x (D.opp d)) ^ 2 := by
  rw [cornerForm_apply, sum_eq_sum_range_add (triDart D a b c) hτ]
  simp only [opp_triDart]

/-- The terms of the corner form away from a triangle depend only on the values of the function
away from the triangle. -/
theorem sum_rest_congr {x y : D.Dart → ℝ}
    (h : ∀ d, d ∉ Set.range (triDart D a b c) → y d = x d) :
    (∑ d, if d ∈ Set.range (triDart D a b c) then 0 else wt D d * (y d - y (D.opp d)) ^ 2) =
      ∑ d, if d ∈ Set.range (triDart D a b c) then 0 else wt D d * (x d - x (D.opp d)) ^ 2 := by
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases hd : d ∈ Set.range (triDart D a b c)
  · rw [if_pos hd, if_pos hd]
  · rw [if_neg hd, if_neg hd, h d hd, h _ (opp_notMem_range hd)]

/-- The weights at the twelve darts of a triangle. -/
theorem wt_triDart (j : Fin 3) :
    wt D (triDart D a b c (j, 1)) = -wt D (triDart D a b c (j, 0)) ∧
    wt D (triDart D a b c (j, 2)) = wt D (triDart D a b c (j, 0)) ∧
    wt D (triDart D a b c (j, 3)) = -wt D (triDart D a b c (j, 0)) := by
  have e1 : triDart D a b c (j, 1) = D.rot (triDart D a b c (j, 0)) := by
    rw [rot_triDart]; rfl
  have e2 : triDart D a b c (j, 2) = D.opp (triDart D a b c (j, 0)) := by
    rw [opp_triDart]; rfl
  have e3 : triDart D a b c (j, 3) = D.opp (triDart D a b c (j, 1)) := by
    rw [opp_triDart]; rfl
  rw [e3, wt_opp, e1, wt_rot, e2, wt_opp]
  exact ⟨rfl, rfl, rfl⟩

/-- The values of a function that is constant around the faces, along the sides of a triangle. -/
theorem apply_triDart_of_mem {e : D.Dart → D.Dart} (he : ∀ d, e (e d) = d)
    (h1 : e (D.rot a) = b) (h2 : e (D.rot b) = c) (h3 : e (D.rot c) = a)
    {x : D.Dart → ℝ} (hx : x ∈ invSpace fun d => D.rot (e d)) (p : Fin 3 × ZMod 4)
    (hp : p.2 = 0 ∨ p.2 = 1) :
    x (triDart D a b c ((triEdge p).1, (triEdge p).2 + 1)) = x (triDart D a b c p) := by
  rw [← rot_triDart, ← pair_triDart he h1 h2 h3 p hp]
  exact hx _

/-- The terms of the corner form at the twelve darts of a triangle, collected by crossings. -/
theorem sum_tri_eq (y : D.Dart → ℝ) :
    (∑ p : Fin 3 × ZMod 4, wt D (triDart D a b c p) *
        (y (triDart D a b c p) - y (triDart D a b c (p.1, p.2 + 2))) ^ 2) =
      2 * (wt D a * ((y (triDart D a b c (0, 0)) - y (triDart D a b c (0, 2))) ^ 2 -
          (y (triDart D a b c (0, 1)) - y (triDart D a b c (0, 3))) ^ 2) +
        wt D b * ((y (triDart D a b c (1, 0)) - y (triDart D a b c (1, 2))) ^ 2 -
          (y (triDart D a b c (1, 1)) - y (triDart D a b c (1, 3))) ^ 2) +
        wt D c * ((y (triDart D a b c (2, 0)) - y (triDart D a b c (2, 2))) ^ 2 -
          (y (triDart D a b c (2, 1)) - y (triDart D a b c (2, 3))) ^ 2)) := by
  have z0 : (0 : ZMod 4) + 2 = 2 := rfl
  have z1 : (1 : ZMod 4) + 2 = 3 := rfl
  have z2 : (2 : ZMod 4) + 2 = 0 := rfl
  have z3 : (3 : ZMod 4) + 2 = 1 := rfl
  rw [sum_tri]
  simp only [z0, z1, z2, z3]
  obtain ⟨a1, a2, a3⟩ := wt_triDart (D := D) (a := a) (b := b) (c := c) 0
  obtain ⟨b1, b2, b3⟩ := wt_triDart (D := D) (a := a) (b := b) (c := c) 1
  obtain ⟨c1, c2, c3⟩ := wt_triDart (D := D) (a := a) (b := b) (c := c) 2
  rw [a1, a2, a3, b1, b2, b3, c1, c2, c3, triDart_zero, triDart_one, triDart_two]
  ring

/-- The sign of a triangle: minus the sum of the weights of its three given darts. -/
def triSign (D : PD) (a b c : D.Dart) : ℝ := -(wt D a + wt D b + wt D c)

/-- The linear form whose square is split off from the corner form at a triangle. -/
def triLin (D : PD) (a b c : D.Dart) : (D.Dart → ℝ) →ₗ[ℝ] ℝ :=
  (LinearMap.proj (triDart D a b c (0, 1)) : (D.Dart → ℝ) →ₗ[ℝ] ℝ) +
    triSign D a b c • (wt D a • LinearMap.proj (triDart D a b c (0, 3)) +
      wt D b • LinearMap.proj (triDart D a b c (1, 3)) +
      wt D c • LinearMap.proj (triDart D a b c (2, 3)))

/-- The linear form whose square is split off from the corner form after the triangle is
flipped. -/
def triLin' (D : PD) (a b c : D.Dart) : (D.Dart → ℝ) →ₗ[ℝ] ℝ :=
  (LinearMap.proj (triDart D a b c (0, 1)) : (D.Dart → ℝ) →ₗ[ℝ] ℝ) +
    triSign D a b c • (wt D a • LinearMap.proj (triDart D a b c (2, 0)) +
      wt D b • LinearMap.proj (triDart D a b c (0, 0)) +
      wt D c • LinearMap.proj (triDart D a b c (1, 0)))

/-- The value of the linear form of a triangle. -/
theorem triLin_apply (x : D.Dart → ℝ) :
    triLin D a b c x = x (triDart D a b c (0, 1)) + triSign D a b c *
      (wt D a * x (triDart D a b c (0, 3)) + wt D b * x (triDart D a b c (1, 3)) +
        wt D c * x (triDart D a b c (2, 3))) :=
  rfl

/-- The value of the linear form of a flipped triangle. -/
theorem triLin'_apply (x : D.Dart → ℝ) :
    triLin' D a b c x = x (triDart D a b c (0, 1)) + triSign D a b c *
      (wt D a * x (triDart D a b c (2, 0)) + wt D b * x (triDart D a b c (0, 0)) +
        wt D c * x (triDart D a b c (1, 0))) :=
  rfl

/-- A weight is `1` or `-1`. -/
theorem wt_eq_one_or (D : PD) (d : D.Dart) : wt D d = 1 ∨ wt D d = -1 := by
  unfold wt
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Darts with the same weight lie both on over strands or both on under strands. -/
theorem isOver_eq_of_wt_eq {D : PD} {d d' : D.Dart} (h : wt D d = wt D d') :
    D.isOver d = D.isOver d' := by
  unfold wt at h
  cases hd : D.isOver d <;> cases hd' : D.isOver d' <;> simp [hd, hd'] at h ⊢ <;> linarith

/-- The corner form of a function that is constant around the faces, pulled back along
`triPull`: the square of one linear form is replaced by the square of another. -/
theorem cornerForm_comp_triPull (hτ : Function.Injective (triDart D a b c))
    {e : D.Dart → D.Dart} (he : ∀ d, e (e d) = d) (h1 : e (D.rot a) = b)
    (h2 : e (D.rot b) = c) (h3 : e (D.rot c) = a)
    (hov : ¬ (D.isOver a = D.isOver b ∧ D.isOver b = D.isOver c))
    {x : D.Dart → ℝ} (hx : x ∈ invSpace fun d => D.rot (e d)) :
    cornerForm D (x ∘ triPull D a b c) =
      cornerForm D x - 2 * triSign D a b c * triLin D a b c x ^ 2 +
        2 * triSign D a b c * triLin' D a b c x ^ 2 := by
  have f1 : x (triDart D a b c (1, 1)) = x (triDart D a b c (0, 1)) :=
    apply_triDart_of_mem he h1 h2 h3 hx (0, 1) (Or.inr rfl)
  have f2 : x (triDart D a b c (2, 1)) = x (triDart D a b c (0, 1)) :=
    (apply_triDart_of_mem he h1 h2 h3 hx (1, 1) (Or.inr rfl)).trans f1
  have f3 : x (triDart D a b c (2, 2)) = x (triDart D a b c (0, 0)) :=
    apply_triDart_of_mem he h1 h2 h3 hx (0, 0) (Or.inl rfl)
  have f4 : x (triDart D a b c (0, 2)) = x (triDart D a b c (1, 0)) :=
    apply_triDart_of_mem he h1 h2 h3 hx (1, 0) (Or.inl rfl)
  have f5 : x (triDart D a b c (1, 2)) = x (triDart D a b c (2, 0)) :=
    apply_triDart_of_mem he h1 h2 h3 hx (2, 0) (Or.inl rfl)
  have k00 : triKappa (0, 0) = (2, 3) := rfl
  have k01 : triKappa (0, 1) = (2, 0) := rfl
  have k02 : triKappa (0, 2) = (1, 3) := rfl
  have k03 : triKappa (0, 3) = (0, 1) := rfl
  have k10 : triKappa (1, 0) = (0, 3) := rfl
  have k11 : triKappa (1, 1) = (0, 0) := rfl
  have k12 : triKappa (1, 2) = (2, 3) := rfl
  have k13 : triKappa (1, 3) = (0, 1) := rfl
  have k20 : triKappa (2, 0) = (1, 3) := rfl
  have k21 : triKappa (2, 1) = (1, 0) := rfl
  have k22 : triKappa (2, 2) = (0, 3) := rfl
  have k23 : triKappa (2, 3) = (0, 1) := rfl
  have hne : ¬ (wt D a = wt D b ∧ wt D b = wt D c) := fun h =>
    hov ⟨isOver_eq_of_wt_eq h.1, isOver_eq_of_wt_eq h.2⟩
  rw [cornerForm_eq_tri hτ (x ∘ triPull D a b c), cornerForm_eq_tri hτ x,
    sum_rest_congr (x := x) (y := x ∘ triPull D a b c)
      (fun d hd => by rw [Function.comp_apply, triPull_of_notMem hd]), sum_tri_eq, sum_tri_eq,
    triLin_apply, triLin'_apply]
  simp only [Function.comp_apply, triPull_triDart hτ, k00, k01, k02, k03, k10, k11, k12, k13, k20,
    k21, k22, k23, f1, f2, f3, f4, f5]
  unfold triSign
  rcases wt_eq_one_or D a with ha | ha <;> rcases wt_eq_one_or D b with hb | hb <;>
    rcases wt_eq_one_or D c with hc | hc <;> rw [ha, hb, hc] at hne ⊢ <;>
    first
      | exact absurd ⟨rfl, rfl⟩ hne
      | ring

/-- The indicator function of the three corners of a triangle. -/
noncomputable def triInd (D : PD) (a b c : D.Dart) : D.Dart → ℝ :=
  Function.extend (triDart D a b c) (fun p => if p.2 = 1 then 1 else 0) 0

/-- The indicator of the triangle face at a dart of the triangle. -/
theorem triInd_triDart (hτ : Function.Injective (triDart D a b c)) (p : Fin 3 × ZMod 4) :
    triInd D a b c (triDart D a b c p) = if p.2 = 1 then 1 else 0 :=
  hτ.extend_apply _ _ p

/-- The indicator of the triangle face away from the triangle. -/
theorem triInd_of_notMem {v : D.Dart} (hv : v ∉ Set.range (triDart D a b c)) :
    triInd D a b c v = 0 :=
  Function.extend_apply' _ _ _ (by rintro ⟨p, hp⟩; exact hv ⟨p, hp⟩)

/-- The indicator function of the corners of a triangle vanishes at the quarter turn of a dart
that is not on a side of the triangle. -/
theorem triInd_rot_eq_zero (hτ : Function.Injective (triDart D a b c)) {q : D.Dart}
    (hq : ∀ p : Fin 3 × ZMod 4, p.2 = 0 ∨ p.2 = 1 → q ≠ triDart D a b c p) :
    triInd D a b c (D.rot q) = 0 := by
  by_cases hq' : q ∈ Set.range (triDart D a b c)
  · obtain ⟨p, rfl⟩ := hq'
    rw [rot_triDart, triInd_triDart hτ, if_neg]
    intro h
    have h0 : p.2 = 0 := by
      have h' : p.2 + 1 = 1 := h
      simpa using h'
    exact hq p (Or.inl h0) rfl
  · exact triInd_of_notMem (rot_notMem_range hq')

/-- The indicator function of the corners of a triangle is constant around the faces. -/
theorem triInd_mem_invSpace (hτ : Function.Injective (triDart D a b c))
    {e : D.Dart → D.Dart} (he : ∀ d, e (e d) = d) (h1 : e (D.rot a) = b)
    (h2 : e (D.rot b) = c) (h3 : e (D.rot c) = a) :
    triInd D a b c ∈ invSpace fun d => D.rot (e d) := by
  intro v
  change triInd D a b c (D.rot (e v)) = triInd D a b c v
  by_cases hv : ∃ p : Fin 3 × ZMod 4, (p.2 = 0 ∨ p.2 = 1) ∧ v = triDart D a b c p
  · obtain ⟨p, hp, rfl⟩ := hv
    rw [pair_triDart he h1 h2 h3 p hp, rot_triDart, triInd_triDart hτ, triInd_triDart hτ]
    by_cases h : p.2 = 1
    · rw [if_pos h, if_pos ((triEdge_snd_add_one p hp).2 h)]
    · rw [if_neg h, if_neg fun h' => h ((triEdge_snd_add_one p hp).1 h')]
  · have hv' : ∀ p : Fin 3 × ZMod 4, p.2 = 0 ∨ p.2 = 1 → v ≠ triDart D a b c p :=
      fun p hp h => hv ⟨p, hp, h⟩
    rw [triInd_rot_eq_zero hτ (pair_ne_triDart he h1 h2 h3 hv')]
    by_cases hv'' : v ∈ Set.range (triDart D a b c)
    · obtain ⟨p, rfl⟩ := hv''
      rw [triInd_triDart hτ, if_neg]
      exact fun h => hv' p (Or.inr h) rfl
    · rw [triInd_of_notMem hv'']

/-- The corner form of a function that is constant around the faces changes in a known way when
a multiple of the indicator function of the corners of a triangle is added. -/
theorem cornerForm_add_smul_triInd (hτ : Function.Injective (triDart D a b c))
    {e : D.Dart → D.Dart} (he : ∀ d, e (e d) = d) (h1 : e (D.rot a) = b)
    (h2 : e (D.rot b) = c) (h3 : e (D.rot c) = a)
    (hov : ¬ (D.isOver a = D.isOver b ∧ D.isOver b = D.isOver c))
    {x : D.Dart → ℝ} (hx : x ∈ invSpace fun d => D.rot (e d)) (t : ℝ) :
    cornerForm D (x + t • triInd D a b c) -
        2 * triSign D a b c * (triLin D a b c x + t) ^ 2 =
      cornerForm D x - 2 * triSign D a b c * triLin D a b c x ^ 2 := by
  have f1 : x (triDart D a b c (1, 1)) = x (triDart D a b c (0, 1)) :=
    apply_triDart_of_mem he h1 h2 h3 hx (0, 1) (Or.inr rfl)
  have f2 : x (triDart D a b c (2, 1)) = x (triDart D a b c (0, 1)) :=
    (apply_triDart_of_mem he h1 h2 h3 hx (1, 1) (Or.inr rfl)).trans f1
  have hne : ¬ (wt D a = wt D b ∧ wt D b = wt D c) := fun h =>
    hov ⟨isOver_eq_of_wt_eq h.1, isOver_eq_of_wt_eq h.2⟩
  have i0 : ∀ j : Fin 3, triInd D a b c (triDart D a b c (j, 0)) = 0 := fun j => by
    rw [triInd_triDart hτ]; rfl
  have i1 : ∀ j : Fin 3, triInd D a b c (triDart D a b c (j, 1)) = 1 := fun j => by
    rw [triInd_triDart hτ]; rfl
  have i2 : ∀ j : Fin 3, triInd D a b c (triDart D a b c (j, 2)) = 0 := fun j => by
    rw [triInd_triDart hτ]; rfl
  have i3 : ∀ j : Fin 3, triInd D a b c (triDart D a b c (j, 3)) = 0 := fun j => by
    rw [triInd_triDart hτ]; rfl
  rw [cornerForm_eq_tri hτ (x + t • triInd D a b c), cornerForm_eq_tri hτ x,
    sum_rest_congr (x := x) (y := x + t • triInd D a b c)
      (fun d hd => by simp [triInd_of_notMem hd]), sum_tri_eq, sum_tri_eq, triLin_apply]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, i0, i1, i2, i3, f1, f2]
  unfold triSign
  rcases wt_eq_one_or D a with ha | ha <;> rcases wt_eq_one_or D b with hb | hb <;>
    rcases wt_eq_one_or D c with hc | hc <;> rw [ha, hb, hc] at hne ⊢ <;>
    first
      | exact absurd ⟨rfl, rfl⟩ hne
      | ring

/-- Flipping a triangle does not decrease the largest dimensions of subspaces on which the
corner form, restricted to the functions constant around the faces, is positive or negative
definite.  The faces are those cut out by an arbitrary pairing `e` of the darts. -/
theorem sigPos_sigNeg_le_flip (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1)
    {e : D.Dart → D.Dart} (he : ∀ d, e (e d) = d) (h1 : e (D.rot a) = b)
    (h2 : e (D.rot b) = c) (h3 : e (D.rot c) = a)
    (hov : ¬ (D.isOver a = D.isOver b ∧ D.isOver b = D.isOver c)) :
    sigPos ((cornerForm D).restrict (invSpace fun d => D.rot (e d))) ≤
        sigPos ((cornerForm D).restrict (invSpace fun d =>
          D.rot (D.trianglePerm a b c (e ((D.trianglePerm a b c).symm d))))) ∧
      sigNeg ((cornerForm D).restrict (invSpace fun d => D.rot (e d))) ≤
        sigNeg ((cornerForm D).restrict (invSpace fun d =>
          D.rot (D.trianglePerm a b c (e ((D.trianglePerm a b c).symm d))))) := by
  have hτ := triDart_injective hab hbc hac
  let κ : (D.Dart → ℝ) →ₗ[ℝ] (D.Dart → ℝ) := LinearMap.funLeft ℝ ℝ (triPull D a b c)
  let Q : QuadraticForm ℝ (invSpace fun d => D.rot (e d)) :=
    (cornerForm D).restrict (invSpace fun d => D.rot (e d))
  let Q' : QuadraticForm ℝ (invSpace fun d => D.rot (e d)) :=
    ((cornerForm D).comp κ).restrict (invSpace fun d => D.rot (e d))
  let l : (invSpace fun d => D.rot (e d)) →ₗ[ℝ] ℝ := (triLin D a b c).domRestrict _
  let l' : (invSpace fun d => D.rot (e d)) →ₗ[ℝ] ℝ := (triLin' D a b c).domRestrict _
  let P : QuadraticForm ℝ (invSpace fun d => D.rot (e d)) :=
    Q - (2 * triSign D a b c) • linMulLin l l
  let bvec : invSpace fun d => D.rot (e d) :=
    ⟨triInd D a b c, triInd_mem_invSpace hτ he h1 h2 h3⟩
  have i0 : ∀ j : Fin 3, triInd D a b c (triDart D a b c (j, 0)) = 0 := fun j => by
    rw [triInd_triDart hτ]; rfl
  have i1 : ∀ j : Fin 3, triInd D a b c (triDart D a b c (j, 1)) = 1 := fun j => by
    rw [triInd_triDart hτ]; rfl
  have i3 : ∀ j : Fin 3, triInd D a b c (triDart D a b c (j, 3)) = 0 := fun j => by
    rw [triInd_triDart hτ]; rfl
  have hl : l bvec = 1 := by
    change triLin D a b c (triInd D a b c) = 1
    rw [triLin_apply, i1, i3, i3, i3]
    ring
  have hl' : l' bvec = 1 := by
    change triLin' D a b c (triInd D a b c) = 1
    rw [triLin'_apply, i1, i0, i0, i0]
    ring
  have hP : ∀ (v : invSpace fun d => D.rot (e d)) (t : ℝ), P (v + t • bvec) = P v := by
    intro v t
    have h := cornerForm_add_smul_triInd hτ he h1 h2 h3 hov v.2 t
    have hlin : l (v + t • bvec) = triLin D a b c v + t := by
      rw [map_add, map_smul, hl, smul_eq_mul, mul_one]
      rfl
    change cornerForm D ((v : D.Dart → ℝ) + t • triInd D a b c) -
        (2 * triSign D a b c) • (l (v + t • bvec) * l (v + t • bvec)) =
      cornerForm D v - (2 * triSign D a b c) • (triLin D a b c v * triLin D a b c v)
    rw [hlin, smul_eq_mul, smul_eq_mul]
    linear_combination h
  have hQ : ∀ v, Q v = P v + 2 * triSign D a b c * l v ^ 2 := by
    intro v
    change Q v = Q v - (2 * triSign D a b c) • (l v * l v) + 2 * triSign D a b c * l v ^ 2
    rw [smul_eq_mul]
    ring
  have hQ' : ∀ v, Q' v = P v + 2 * triSign D a b c * l' v ^ 2 := by
    intro v
    have h := cornerForm_comp_triPull hτ he h1 h2 h3 hov v.2
    change cornerForm D ((v : D.Dart → ℝ) ∘ triPull D a b c) =
      cornerForm D v - (2 * triSign D a b c) • (triLin D a b c v * triLin D a b c v) +
        2 * triSign D a b c * triLin' D a b c v ^ 2
    rw [h, smul_eq_mul]
    ring
  have hE : Equivalent Q Q' :=
    equivalent_add_sq Q Q' P l l' bvec (by rw [hl]; exact one_ne_zero)
      (by rw [hl']; exact one_ne_zero) hP (2 * triSign D a b c) hQ hQ'
  have hmap : ∀ x ∈ invSpace fun d => D.rot (e d), κ x ∈ invSpace fun d =>
      D.rot (D.trianglePerm a b c (e ((D.trianglePerm a b c).symm d))) :=
    fun x hx => comp_triPull_mem_invSpace hτ he h1 h2 h3 hx
  exact ⟨hE.sigPos_eq.trans_le (sigPos_restrict_comp_le (cornerForm D) κ _ _ hmap),
    hE.sigNeg_eq.trans_le (sigNeg_restrict_comp_le (cornerForm D) κ _ _ hmap)⟩

/-- The positions of the twelve darts of a triangle, listed from the darts across the crossings
from the three given ones. -/
theorem triDart_opp (D : PD) (a b c : D.Dart) (p : Fin 3 × ZMod 4) :
    triDart D (D.opp a) (D.opp b) (D.opp c) p = triDart D a b c (p.1, p.2 + 2) := by
  obtain ⟨j, m⟩ := p
  fin_cases j
  · exact Prod.ext rfl (show a.2 + 2 + m = a.2 + (m + 2) by ring)
  · exact Prod.ext rfl (show b.2 + 2 + m = b.2 + (m + 2) by ring)
  · exact Prod.ext rfl (show c.2 + 2 + m = c.2 + (m + 2) by ring)

/-- The exchange of passages at a triangle is the same when the triangle is given by the darts
across the crossings. -/
theorem trianglePerm_opp (hτ : Function.Injective (triDart D a b c)) (v : D.Dart) :
    D.trianglePerm (D.opp a) (D.opp b) (D.opp c) v = D.trianglePerm a b c v := by
  have hτ' : Function.Injective (triDart D (D.opp a) (D.opp b) (D.opp c)) := by
    intro p q h
    rw [triDart_opp, triDart_opp] at h
    have h' := hτ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h'
    exact Prod.ext h1 (add_right_cancel h2)
  by_cases hv : v ∈ Set.range (triDart D a b c)
  · obtain ⟨p, rfl⟩ := hv
    have hp : triDart D a b c p = triDart D (D.opp a) (D.opp b) (D.opp c) (p.1, p.2 + 2) := by
      rw [triDart_opp]
      have h4 : ∀ i : ZMod 4, i + 2 + 2 = i := by decide
      exact congrArg _ (Prod.ext rfl (h4 p.2).symm)
    rw [trianglePerm_triDart hτ, hp, trianglePerm_triDart hτ', triDart_opp, triSwap_shift]
    have h4 : ∀ q : Fin 3 × ZMod 4, ((q.1, q.2 + 2 + 2) : Fin 3 × ZMod 4) = q := by decide
    exact congrArg (triDart D a b c) (h4 (triSwap p))
  · have hv' : v ∉ Set.range (triDart D (D.opp a) (D.opp b) (D.opp c)) := by
      rintro ⟨p, hp⟩
      exact hv ⟨_, (triDart_opp D a b c p).symm.trans hp⟩
    rw [trianglePerm_of_notMem hv, trianglePerm_of_notMem hv']

/-- **Invariance under the third Reidemeister move.**  The signature of the corner form on the
functions constant around the faces does not change when a triangle whose three strands lie in
three layers is flipped.  The faces are those cut out by an arbitrary pairing `e` of the darts. -/
theorem sig_restrict_flip (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1)
    {e : D.Dart → D.Dart} (he : ∀ d, e (e d) = d) (h1 : e (D.rot a) = b)
    (h2 : e (D.rot b) = c) (h3 : e (D.rot c) = a)
    (hov : ¬ (D.isOver a = D.isOver b ∧ D.isOver b = D.isOver c)) :
    sig ((cornerForm D).restrict (invSpace fun d =>
        D.rot (D.trianglePerm a b c (e ((D.trianglePerm a b c).symm d))))) =
      sig ((cornerForm D).restrict (invSpace fun d => D.rot (e d))) := by
  have hτ := triDart_injective hab hbc hac
  obtain ⟨hp, hn⟩ := sigPos_sigNeg_le_flip hab hbc hac he h1 h2 h3 hov
  -- the flipped pairing and the triangle seen from the other side
  have he' : ∀ d, D.trianglePerm a b c (e ((D.trianglePerm a b c).symm
      (D.trianglePerm a b c (e ((D.trianglePerm a b c).symm d))))) = d := by
    intro d
    rw [Equiv.symm_apply_apply, he, Equiv.apply_symm_apply]
  have hr : ∀ j : Fin 3, D.trianglePerm a b c (e ((D.trianglePerm a b c).symm
      (triDart D a b c (j, 3)))) = triDart D a b c (j + 1, 2) := by
    intro j
    have hin : (triSwap (j, 3)).2 = 0 ∨ (triSwap (j, 3)).2 = 1 := by
      revert j; decide
    rw [trianglePerm_symm_apply hτ, trianglePerm_triDart hτ, pair_triDart he h1 h2 h3 _ hin,
      trianglePerm_triDart hτ, triSwap_triEdge_triSwap]
  have e3 : ∀ d : D.Dart, D.rot (D.opp d) = (d.1, d.2 + 3) := by
    intro d
    have h : ∀ i : ZMod 4, i + 2 + 1 = i + 3 := by decide
    exact Prod.ext rfl (h d.2)
  have hov' : ¬ (D.isOver (D.opp a) = D.isOver (D.opp b) ∧
      D.isOver (D.opp b) = D.isOver (D.opp c)) := by
    have ha := isOver_eq_of_wt_eq (wt_opp D a)
    have hb := isOver_eq_of_wt_eq (wt_opp D b)
    have hc := isOver_eq_of_wt_eq (wt_opp D c)
    rw [ha, hb, hc]
    exact hov
  have h1' : D.trianglePerm a b c (e ((D.trianglePerm a b c).symm (D.rot (D.opp a)))) =
      D.opp b := by
    rw [e3]
    exact hr 0
  have h2' : D.trianglePerm a b c (e ((D.trianglePerm a b c).symm (D.rot (D.opp b)))) =
      D.opp c := by
    rw [e3]
    exact hr 1
  have h3' : D.trianglePerm a b c (e ((D.trianglePerm a b c).symm (D.rot (D.opp c)))) =
      D.opp a := by
    rw [e3]
    exact hr 2
  obtain ⟨hp', hn'⟩ := sigPos_sigNeg_le_flip (D := D) (a := D.opp a) (b := D.opp b) (c := D.opp c)
    (e := fun d => D.trianglePerm a b c (e ((D.trianglePerm a b c).symm d)))
    hab hbc hac he' h1' h2' h3' hov'
  have hfun : (fun d => D.rot (D.trianglePerm (D.opp a) (D.opp b) (D.opp c)
      (D.trianglePerm a b c (e ((D.trianglePerm a b c).symm
        ((D.trianglePerm (D.opp a) (D.opp b) (D.opp c)).symm d)))))) = fun d => D.rot (e d) := by
    funext d
    have hsymm : (D.trianglePerm (D.opp a) (D.opp b) (D.opp c)).symm d =
        D.trianglePerm a b c d := by
      rw [Equiv.symm_apply_eq, trianglePerm_opp hτ, trianglePerm_trianglePerm hτ]
    rw [hsymm, Equiv.symm_apply_apply, trianglePerm_opp hτ, trianglePerm_trianglePerm hτ]
  rw [hfun] at hp' hn'
  unfold sig
  omega

end Tri

section Relabel

variable {D D' : PD}

/-- The bijection of darts given by a bijection `e` of the crossings and a rotation `r` of the
dart labels at each crossing. -/
def relabel (e : D.Crossing ≃ D'.Crossing) (r : D.Crossing → ZMod 4) : D.Dart ≃ D'.Dart where
  toFun d := (e d.1, d.2 + r d.1)
  invFun d' := (e.symm d'.1, d'.2 - r (e.symm d'.1))
  left_inv d := by simp
  right_inv d' := by simp

/-- The value of a relabelling at a dart. -/
theorem relabel_apply (e : D.Crossing ≃ D'.Crossing) (r : D.Crossing → ZMod 4) (d : D.Dart) :
    relabel e r d = (e d.1, d.2 + r d.1) :=
  rfl

/-- A relabelling commutes with the quarter turn. -/
theorem relabel_rot (e : D.Crossing ≃ D'.Crossing) (r : D.Crossing → ZMod 4) (d : D.Dart) :
    relabel e r (D.rot d) = D'.rot (relabel e r d) :=
  Prod.ext rfl (add_right_comm _ _ _)

/-- A relabelling commutes with the passage across a crossing. -/
theorem relabel_opp (e : D.Crossing ≃ D'.Crossing) (r : D.Crossing → ZMod 4) (d : D.Dart) :
    relabel e r (D.opp d) = D'.opp (relabel e r d) :=
  Prod.ext rfl (add_right_comm _ _ _)

/-- The signature of the corner form of a code `D'` that is a relabelling of a code `D` with its
arcs replaced by a pairing `e₁` of the darts: it is the signature of the corner form of `D` on the
functions that are constant around the faces cut out by `e₁`. -/
theorem cornerSig_eq_of_relabel (e₁ : D.Dart → D.Dart) (e : D.Crossing ≃ D'.Crossing)
    (r : D.Crossing → ZMod 4)
    (hedge : ∀ x i, D'.edge (e x, i + r x) =
      (e (e₁ (x, i)).1, (e₁ (x, i)).2 + r (e₁ (x, i)).1))
    (hover : ∀ x i, D'.isOver (e x, i + r x) = D.isOver (x, i)) :
    cornerSig D' = sig ((cornerForm D).restrict (invSpace fun d => D.rot (e₁ d))) := by
  have hE : ∀ d, D'.edge (relabel e r d) = relabel e r (e₁ d) := fun d => hedge d.1 d.2
  have hW : ∀ d, wt D' (relabel e r d) = wt D d := by
    intro d
    unfold wt
    rw [relabel_apply, hover d.1 d.2]
  let f : (D'.Dart → ℝ) →ₗ[ℝ] (D.Dart → ℝ) := LinearMap.funLeft ℝ ℝ (relabel e r)
  have hform : (cornerForm D).comp f = cornerForm D' := by
    ext x
    change cornerForm D (x ∘ relabel e r) = cornerForm D' x
    rw [cornerForm_apply, cornerForm_apply, ← Equiv.sum_comp (relabel e r)]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Function.comp_apply, Function.comp_apply, relabel_opp, hW]
  have hmem : ∀ x ∈ faceSpace D', f x ∈ invSpace fun d => D.rot (e₁ d) := by
    intro x hx d
    change x (relabel e r (D.rot (e₁ d))) = x (relabel e r d)
    rw [relabel_rot, ← hE]
    exact hx _
  have hsurj : ∀ y ∈ invSpace fun d => D.rot (e₁ d), ∃ x ∈ faceSpace D', f x = y := by
    intro y hy
    refine ⟨y ∘ (relabel e r).symm, ?_, ?_⟩
    · intro d'
      obtain ⟨d, rfl⟩ := (relabel e r).surjective d'
      change y ((relabel e r).symm (D'.rot (D'.edge (relabel e r d)))) =
        y ((relabel e r).symm (relabel e r d))
      rw [hE, ← relabel_rot, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact hy d
    · funext d
      change y ((relabel e r).symm (relabel e r d)) = y d
      rw [Equiv.symm_apply_apply]
  unfold cornerSig
  rw [← hform]
  exact sig_restrict_comp_of_surjOn (cornerForm D) f (faceSpace D') _ hmem hsurj

/-- **Invariance under the third Reidemeister move.**  Moving a strand across a crossing keeps
the signature of the corner form. -/
theorem cornerSig_of_flipsTriangle (h : D.FlipsTriangle D') : cornerSig D' = cornerSig D := by
  obtain ⟨a, b, c, hab, hbc, hac, h1, h2, h3, hov, -, e, r, hedge, hover⟩ := h
  rw [cornerSig_eq_of_relabel
    (fun d => D.trianglePerm a b c (D.edge ((D.trianglePerm a b c).symm d))) e r hedge hover]
  exact sig_restrict_flip hab hbc hac D.edge_edge h1 h2 h3 hov

/-- Two diagrams that differ by a third Reidemeister move have the same signature of the corner
form. -/
theorem cornerSig_of_isOmega3 (h : D.IsOmega3 D') : cornerSig D' = cornerSig D := by
  rcases h with h | h
  · exact cornerSig_of_flipsTriangle h
  · exact (cornerSig_of_flipsTriangle h).symm

end Relabel

end Goeritz
