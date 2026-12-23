/-
Closed curves with whose help strings are laid along given corners.
-/
import Canon.Lemmas.CombinatorialMap.PlaquetteSystem
import Canon.Lemmas.FurtherNotions.BoundaryStrings.EdgePath.Corners
import Mathlib.Tactic.FinCases

/-!
# Curves along given corners

On the boundary of the thickened trivalent graph, choose a sheet for every edge and a corner at
every vertex. Two parallel strands run round this corner, from the one leg beside it to the other,
each in the sheet of its edge, so they cross the corner if the sheets differ. Strands that come to
another middle of an edge turn back. These strands form disjoint closed curves.

## Main definitions

* `FurtherNotions.BoundaryStrings.EdgePath.Point`: the points of these curves on the hexagons.
* `FurtherNotions.BoundaryStrings.EdgePath.other`: the other end of the chord at a point.
* `FurtherNotions.BoundaryStrings.EdgePath.point`: a point on the middle of an edge, in its sheet.

## Main results

* `FurtherNotions.BoundaryStrings.EdgePath.exists_start`: chords form closed curves.
* `FurtherNotions.BoundaryStrings.EdgePath.noncrossing`: the chords do not cross.
* `FurtherNotions.BoundaryStrings.EdgePath.joinPoint_other_point`: a strand that stays in its sheet.
* `FurtherNotions.BoundaryStrings.EdgePath.joinPoint_other_point_of_ne`: a strand that changes sheets.
-/

open CombinatorialMapB

namespace FurtherNotions.BoundaryStrings.EdgePath

universe u

variable {D : Type u} {V E F : Type*} [Finite D] {Γ : CombinatorialMapB D V E F}

section

variable {mid : E → Bool → ℕ} {corner : D → ℕ}

/-- A point is given by its side and its number there. -/
private theorem sidePoint_ext {x y : Γ.SidePoint mid corner} (h₁ : x.1 = y.1) (h₂ : x.2.1 = y.2.1)
    (h₃ : x.2.2.1 = y.2.2.1) (h₄ : (x.2.2.2 : ℕ) = y.2.2.2) : x = y := by
  obtain ⟨d, k, t, i⟩ := x
  obtain ⟨d', k', t', i'⟩ := y
  obtain rfl : d = d' := h₁
  obtain rfl : k = k' := h₂
  obtain rfl : t = t' := h₃
  obtain rfl : i = i' := Fin.ext h₄
  rfl

/-- **Chords form closed curves.** If no chord joins two corners, then every curve runs along an
edge, and a start can be chosen there. -/
theorem exists_start (chord : Equiv.Perm (Γ.SidePoint mid corner))
    (hchord : ∀ x, chord (chord x) = x) (h : ∀ x, x.2.1 = true → (chord x).2.1 = false) :
    ∃ (Q : Type u) (start : Q → Γ.SidePoint mid corner), (∀ q, (start q).2.1 = false) ∧
      ∀ x, ∃! q, ∃ n, (fun y => joinPoint (chord y))^[n] (start q) = x ∨
        (fun y => joinPoint (chord y))^[n] (start q) = chord x := by
  let join : Equiv.Perm (Γ.SidePoint mid corner) :=
    Function.Involutive.toPerm joinPoint joinPoint_joinPoint
  let σ := join * chord
  have hσ (n : ℕ) (x) : (fun y => joinPoint (chord y))^[n] x = (σ ^ n) x := by
    rw [← Equiv.Perm.iterate_eq_pow]
    rfl
  have hinv : chord⁻¹ = chord := Equiv.ext fun x => by
    rw [Equiv.Perm.inv_eq_iff_eq, hchord]
  have hconj : chord * σ * chord⁻¹ = σ⁻¹ := by
    have hj : join⁻¹ = join := rfl
    rw [mul_assoc, mul_assoc, mul_inv_cancel, mul_one, mul_inv_rev, hj, hinv]
  have hcyc (x y) : σ.SameCycle (chord x) (chord y) ↔ σ.SameCycle x y := by
    rw [← Equiv.Perm.sameCycle_inv, ← hconj, Equiv.Perm.sameCycle_conj, hinv, hchord, hchord]
  have hcyc' (x y) : σ.SameCycle (chord x) y ↔ σ.SameCycle x (chord y) := by
    rw [← hcyc, hchord]
  let S : Setoid (Γ.SidePoint mid corner) :=
    ⟨fun x y => σ.SameCycle x y ∨ σ.SameCycle x (chord y), fun x => .inl (.refl _ _),
      fun {x y} h => h.imp .symm fun h => (hcyc' _ _).1 h.symm, fun {x y z} => by
        rintro (h | h) (h' | h')
        · exact .inl (h.trans h')
        · exact .inr (h.trans h')
        · exact .inr (h.trans ((hcyc _ _).2 h'))
        · exact .inl (h.trans ((hcyc' _ _).2 h'))⟩
  have hS (q : Quotient S) : ∃ x, x.2.1 = false ∧ ⟦x⟧ = q := by
    induction q using Quotient.inductionOn with | h x
    cases hx : x.2.1
    · exact ⟨x, hx, rfl⟩
    · exact ⟨chord x, h x hx, Quotient.sound (.inr (.refl _ _))⟩
  choose start h₁ h₂ using hS
  refine ⟨Quotient S, start, h₁, fun x => ?_⟩
  have key (q) : (∃ n, (fun y => joinPoint (chord y))^[n] (start q) = x ∨
      (fun y => joinPoint (chord y))^[n] (start q) = chord x) ↔ q = ⟦x⟧ := by
    rw [← h₂ q, Quotient.eq, h₂]
    simp only [hσ, exists_or]
    exact or_congr ⟨fun ⟨n, hn⟩ => ⟨n, hn⟩, fun h => h.exists_nat_pow_eq⟩
      ⟨fun ⟨n, hn⟩ => ⟨n, hn⟩, fun h => h.exists_nat_pow_eq⟩
  simp only [key]
  exact ⟨_, rfl, fun _ => id⟩

end

/-! ### The chords of one hexagon

The legs of a vertex are numbered from the dart before the chosen corner on, so this is the corner
after the leg `0`. A side of a hexagon is a leg with a truth value, which says that the side is the
corner after the leg. -/

/-- The side to which the strands on a side run, in the sheet `t`. The sheets of the edges of the
legs `0` and `1` are `u` and `w`. -/
private def partner (u w t : Bool) : Fin 3 × Bool → Fin 3 × Bool
  | (0, false) => if t = u then if t = w then (1, false) else (0, true) else (0, false)
  | (1, false) => if t = w then if t = u then (0, false) else (0, true) else (1, false)
  | (0, true) => if t = u then (0, false) else (1, false)
  | x => x

/-- The position of the second point on the boundary of the hexagon, counted from the first. -/
private def place (x y : (Fin 3 × Bool) × ℕ) : ℕ ×ₗ (Bool ×ₗ ℕ) :=
  toLex (if x.1.1 = y.1.1 then if toLex (y.1.2, y.2) < toLex (x.1.2, x.2) then 3 else 0
    else if x.1.1 + 1 = y.1.1 then 1 else 2, toLex (y.1.2, y.2))

private theorem partner_partner : ∀ (u w t : Bool) (x : Fin 3 × Bool),
    (x.2 = true → x.1 = 0 ∧ u ≠ w) → partner u w t (partner u w t x) = x := by
  decide

private theorem of_partner_eq_true : ∀ (u w t : Bool) (x : Fin 3 × Bool),
    (x.2 = true → x.1 = 0 ∧ u ≠ w) → (partner u w t x).2 = true →
      (partner u w t x).1 = 0 ∧ u ≠ w := by
  decide

private theorem partner_eq_false : ∀ (u w t : Bool) (x : Fin 3 × Bool),
    (x.2 = true → x.1 = 0 ∧ u ≠ w) → x.2 = true → (partner u w t x).2 = false := by
  decide

private theorem place_lt : ∀ (u w t : Bool) (x z : Fin 3 × Bool) (i j : Fin 2),
    (x.2 = true → x.1 = 0 ∧ u ≠ w) → (z.2 = true → z.1 = 0 ∧ u ≠ w) → (z, j) ≠ (x, i) →
    place (x, i) (z, j) < place (x, i) (partner u w t x, 1 - i) →
    place (x, i) (partner u w t z, 1 - j) < place (x, i) (partner u w t x, 1 - i) := by
  decide +kernel

/-! ### The legs of a vertex -/

/-- The legs of a vertex, numbered from the dart `a` on. -/
private def dart (Γ : CombinatorialMapB D V E F) (a : D) : Fin 3 → D
  | 0 => a
  | 1 => Γ.rot a
  | 2 => Γ.rot (Γ.rot a)

private theorem vert_dart (a : D) (j : Fin 3) : Γ.vert (dart Γ a j) = Γ.vert a := by
  fin_cases j
  · rfl
  · exact Γ.vert_rot_apply a
  · exact (Γ.vert_rot_apply _).trans (Γ.vert_rot_apply a)

private theorem rot_dart (hΓ : Γ.IsTrivalent) (a : D) (j : Fin 3) :
    Γ.rot (dart Γ a j) = dart Γ a (j + 1) := by
  fin_cases j
  · rfl
  · rfl
  · exact hΓ.rot_rot_rot a

variable [DecidableEq D]

/-- The number of a leg, counted from the dart `a` on. -/
private def leg (Γ : CombinatorialMapB D V E F) (a d : D) : Fin 3 :=
  if d = a then 0 else if d = Γ.rot a then 1 else 2

private theorem leg_dart (hΓ : Γ.IsTrivalent) (a : D) (j : Fin 3) : leg Γ a (dart Γ a j) = j := by
  fin_cases j <;> simp [leg, dart, hΓ.rot_ne, hΓ.rot_rot_ne]

private theorem dart_leg (hΓ : Γ.IsTrivalent) {a d : D} (h : Γ.vert d = Γ.vert a) :
    dart Γ a (leg Γ a d) = d := by
  obtain ⟨j, rfl⟩ : ∃ j, d = dart Γ a j := by
    rcases hΓ.eq_or_eq_or_eq_of_vert_eq h with h | h | h
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]
  rw [leg_dart hΓ]

private theorem leg_inj (hΓ : Γ.IsTrivalent) {a d e : D} (hd : Γ.vert d = Γ.vert a)
    (he : Γ.vert e = Γ.vert a) : leg Γ a d = leg Γ a e ↔ d = e :=
  ⟨fun h => by rw [← dart_leg hΓ hd, h, dart_leg hΓ he], congrArg _⟩

private theorem leg_rot (hΓ : Γ.IsTrivalent) {a d : D} (hd : Γ.vert d = Γ.vert a) :
    leg Γ a (Γ.rot d) = leg Γ a d + 1 := by
  conv_lhs => rw [← dart_leg hΓ hd, rot_dart hΓ, leg_dart hΓ]

/-! ### The points and chords of the curves -/

/-- The number of points on the corner after a dart: two if it is the corner `c` of its vertex and
the edges on its two sides have different sheets. -/
def crossings (Γ : CombinatorialMapB D V E F) (c : V → D) (s : E → Bool) (d : D) : ℕ :=
  if d = c (Γ.vert d) ∧ s (Γ.edge d) ≠ s (Γ.edge (Γ.rot d)) then 2 else 0

/-- The points of the curves for the corners `c` and the sheets `s`: there are two on the middle of
each edge in each sheet. -/
abbrev Point (Γ : CombinatorialMapB D V E F) (c : V → D) (s : E → Bool) : Type u :=
  Γ.SidePoint (fun _ _ => 2) (crossings Γ c s)

variable {c : V → D} {s : E → Bool}

private theorem sidePoints_eq {d : D} {k t : Bool}
    (h : k = true → d = c (Γ.vert d) ∧ s (Γ.edge d) ≠ s (Γ.edge (Γ.rot d))) :
    Γ.sidePoints (fun _ _ => 2) (crossings Γ c s) d k t = 2 := by
  cases k
  · rfl
  · exact if_pos (h rfl)

private theorem of_corner (x : Point Γ c s) (h : x.2.1 = true) :
    x.1 = c (Γ.vert x.1) ∧ s (Γ.edge x.1) ≠ s (Γ.edge (Γ.rot x.1)) := by
  obtain ⟨d, k, t, i⟩ := x
  obtain rfl : k = true := h
  by_contra hx
  have h0 : Γ.sidePoints (fun _ _ => 2) (crossings Γ c s) d true t = 0 := if_neg hx
  exact (h0 ▸ i).elim0

private theorem val_lt (x : Point Γ c s) : (x.2.2.2 : ℕ) < 2 :=
  x.2.2.2.2.trans_eq (sidePoints_eq (of_corner x))

/-- The side of its hexagon on which a point lies. -/
private def side (x : Point Γ c s) : Fin 3 × Bool :=
  (leg Γ (c (Γ.vert x.1)) x.1, x.2.1)

/-- The side on which the other end of the chord at a point lies. -/
private def otherSide (x : Point Γ c s) : Fin 3 × Bool :=
  partner (s (Γ.edge (c (Γ.vert x.1)))) (s (Γ.edge (Γ.rot (c (Γ.vert x.1))))) x.2.2.1 (side x)

private theorem of_side (x : Point Γ c s) (h : (side x).2 = true) : (side x).1 = 0 ∧
    s (Γ.edge (c (Γ.vert x.1))) ≠ s (Γ.edge (Γ.rot (c (Γ.vert x.1)))) := by
  obtain ⟨h1, h2⟩ := of_corner x h
  rw [← h1]
  exact ⟨if_pos h1, h2⟩

/-- The other end of the chord at a point. -/
def other (hc : ∀ v, Γ.vert (c v) = v) (x : Point Γ c s) : Point Γ c s :=
  ⟨dart Γ (c (Γ.vert x.1)) (otherSide x).1, (otherSide x).2, x.2.2.1, ⟨1 - x.2.2.2,
    (show 1 - (x.2.2.2 : ℕ) < 2 by omega).trans_eq (sidePoints_eq fun h => by
      obtain ⟨h1, h2⟩ := of_partner_eq_true _ _ _ _ (of_side x) h
      rw [otherSide, h1]
      exact ⟨congrArg c (hc _).symm, h2⟩).symm⟩⟩

variable (hΓ : Γ.IsTrivalent) (hc : ∀ v, Γ.vert (c v) = v)

/-- A chord stays in its hexagon. -/
theorem vert_other (x : Point Γ c s) : Γ.vert (other hc x).1 = Γ.vert x.1 :=
  (vert_dart _ _).trans (hc _)

/-- No chord joins two corners. -/
theorem other_eq_false (x : Point Γ c s) (h : x.2.1 = true) : (other hc x).2.1 = false :=
  partner_eq_false _ _ _ _ (of_side x) h

include hΓ in
private theorem side_other (x : Point Γ c s) : side (other hc x) = otherSide x := by
  refine Prod.ext ?_ rfl
  simp only [side, vert_other hc x]
  exact leg_dart hΓ _ _

include hΓ in
/-- A chord has two ends. -/
theorem other_other (x : Point Γ c s) : other hc (other hc x) = x := by
  have h : otherSide (other hc x) = side x := by
    simp only [otherSide, side_other hΓ hc, vert_other hc x]
    exact partner_partner _ _ _ _ (of_side x)
  refine sidePoint_ext ?_ (congrArg Prod.snd h) rfl ?_
  · simp only [other, vert_dart, hc] at h ⊢
    rw [h]
    exact dart_leg hΓ (hc _).symm
  · have := val_lt x
    simp only [other]
    omega

/-- The ends of a chord are different. -/
theorem other_ne (x : Point Γ c s) : other hc x ≠ x := fun h => by
  have h1 := congrArg (fun y : Point Γ c s => (y.2.2.2 : ℕ)) h
  have := val_lt x
  simp only [other] at h1
  omega

include hΓ hc in
private theorem arcPosition_eq {x y : Point Γ c s} (h : Γ.vert y.1 = Γ.vert x.1) :
    arcPosition x y = place (side x, x.2.2.2) (side y, y.2.2.2) := by
  have hx := (hc (Γ.vert x.1)).symm
  have h1 : x.1 = y.1 ↔ (side x).1 = (side y).1 := by
    simp only [side, h]
    exact (leg_inj hΓ hx (h.trans hx)).symm
  have h2 : Γ.rot x.1 = y.1 ↔ (side x).1 + 1 = (side y).1 := by
    simp only [side, h]
    rw [← leg_rot hΓ hx, leg_inj hΓ ((Γ.vert_rot_apply _).trans hx) (h.trans hx)]
  simp only [arcPosition, legsPassed, place, h1, h2]
  rfl

include hΓ in
/-- The chords do not cross. -/
theorem noncrossing {x z : Point Γ c s} (hv : Γ.vert z.1 = Γ.vert x.1)
    (ht : z.2.2.1 = x.2.2.1) (hne : z ≠ x) (h : arcPosition x z < arcPosition x (other hc x)) :
    arcPosition x (other hc z) < arcPosition x (other hc x) := by
  rw [arcPosition_eq hΓ hc (vert_other hc x), side_other hΓ hc] at h ⊢
  rw [arcPosition_eq hΓ hc hv] at h
  rw [arcPosition_eq hΓ hc ((vert_other hc z).trans hv), side_other hΓ hc]
  have h1 := of_side z
  simp only [otherSide, hv, ht] at h h1 ⊢
  refine place_lt _ _ _ (side x) (side z) ⟨_, val_lt x⟩ ⟨_, val_lt z⟩ (of_side x) h1
    (fun h' => hne ?_) h
  obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h'
  obtain ⟨h4, h5⟩ := Prod.ext_iff.1 h2
  refine sidePoint_ext ?_ h5 ht (congrArg Fin.val h3)
  have hx := (hc (Γ.vert x.1)).symm
  refine (leg_inj hΓ (hv.trans hx) hx).1 ?_
  simpa only [side, hv] using h4

/-! ### The strands round the corners -/

/-- A point on the middle of the edge of the dart `d`, in the sheet of this edge. -/
def point (d : D) : Point Γ c s :=
  ⟨d, false, s (Γ.edge d), ⟨(s (Γ.edge d)).toNat, Bool.toNat_lt _⟩⟩

private theorem joinPoint_of_mid {x : Point Γ c s} (h : x.2.1 = false) :
    (joinPoint x).2.2.1 = x.2.2.1 ∧ ((joinPoint x).2.2.2 : ℕ) = 1 - x.2.2.2 := by
  have hx := val_lt x
  obtain ⟨d, k, t, i⟩ := x
  obtain rfl : k = false := h
  refine ⟨rfl, ?_⟩
  simp only [joinPoint, Fin.val_cast, Fin.val_rev, cond_false]
  omega

private theorem joinPoint_of_corner {x : Point Γ c s} (h : x.2.1 = true) :
    (joinPoint x).2.2.1 = !x.2.2.1 ∧ ((joinPoint x).2.2.2 : ℕ) = x.2.2.2 := by
  obtain ⟨d, k, t, i⟩ := x
  obtain rfl : k = true := h
  exact ⟨rfl, rfl⟩

private theorem otherSide_point {d : D} (hd : d = c (Γ.vert d)) :
    otherSide (point d : Point Γ c s) =
      if s (Γ.edge d) = s (Γ.edge (Γ.rot d)) then (1, false) else (0, true) := by
  simp [otherSide, side, point, partner, leg, ← hd]

private theorem otherSide_point_rot (hΓ : Γ.IsTrivalent) {d : D} (hd : d = c (Γ.vert d)) :
    otherSide (point (Γ.rot d) : Point Γ c s) =
      if s (Γ.edge d) = s (Γ.edge (Γ.rot d)) then (0, false) else (0, true) := by
  simp [otherSide, side, point, partner, leg, Γ.vert_rot_apply, ← hd, hΓ.rot_ne, eq_comm]

include hΓ in
/-- If the edges of a path on the two sides of a vertex have the same sheet, then the strand on the
middle of the first runs on to the middle of the second. -/
theorem joinPoint_other_point {d f : D} (h : TurnsAt Γ c d f) (hs : s (Γ.edge d) = s (Γ.edge f)) :
    joinPoint (other hc (point d)) = (point f : Point Γ c s) := by
  have ho : (other hc (point d : Point Γ c s)).1 = Γ.flip f ∧
      (other hc (point d : Point Γ c s)).2.1 = false := by
    change dart Γ (c (Γ.vert d)) (otherSide (point d : Point Γ c s)).1 = Γ.flip f ∧
      (otherSide (point d : Point Γ c s)).2 = false
    rw [← Γ.edge_flip_apply f] at hs
    rcases h with ⟨h1, h2⟩ | ⟨h1, rfl⟩
    · rw [h2] at hs ⊢
      rw [otherSide_point h1, if_pos hs, ← h1]
      exact ⟨rfl, rfl⟩
    · rw [otherSide_point_rot hΓ h1, if_pos hs.symm, Γ.vert_rot_apply, ← h1]
      exact ⟨rfl, rfl⟩
  obtain ⟨h3, h4⟩ := joinPoint_of_mid ho.2
  refine sidePoint_ext ?_ ((joinPoint_side _).trans ho.2) ?_ ?_
  · rw [joinPoint_dart_of_mid ho.2, ho.1, Γ.flip_flip]
    rfl
  · rw [h3]
    exact hs
  · rw [h4]
    simp only [other, point, hs]
    cases s (Γ.edge f) <;> rfl

include hΓ in
/-- If the edges of a path on the two sides of a vertex have different sheets, then the strand on
the middle of the first runs over the corner to the middle of the second. -/
theorem joinPoint_other_point_of_ne {d f : D} (h : TurnsAt Γ c d f)
    (hs : s (Γ.edge d) ≠ s (Γ.edge f)) :
    (other hc (point d : Point Γ c s)).2.1 = true ∧
      joinPoint (other hc (joinPoint (other hc (point d)))) = (point f : Point Γ c s) := by
  have hs' := hs
  rw [← Γ.edge_flip_apply f] at hs'
  have ho : (other hc (point d : Point Γ c s)).1 = c (Γ.vert d) ∧
      (other hc (point d : Point Γ c s)).2.1 = true := by
    change dart Γ (c (Γ.vert d)) (otherSide (point d : Point Γ c s)).1 = c (Γ.vert d) ∧
      (otherSide (point d : Point Γ c s)).2 = true
    rcases h with ⟨h1, h2⟩ | ⟨h1, rfl⟩
    · rw [h2] at hs'
      rw [otherSide_point h1, if_neg hs', ← h1]
      exact ⟨rfl, rfl⟩
    · rw [otherSide_point_rot hΓ h1, if_neg hs'.symm, Γ.vert_rot_apply, ← h1]
      exact ⟨rfl, rfl⟩
  refine ⟨ho.2, ?_⟩
  have h1 := (joinPoint_dart_of_corner ho.2).trans ho.1
  have h2 := (joinPoint_side _).trans ho.2
  obtain ⟨h3, h4⟩ := joinPoint_of_corner ho.2
  replace h3 : (joinPoint (other hc (point d : Point Γ c s))).2.2.1 = s (Γ.edge f) :=
    h3.trans (Bool.eq_not_of_ne hs.symm).symm
  replace h4 : ((joinPoint (other hc (point d : Point Γ c s))).2.2.2 : ℕ) =
      (s (Γ.edge f)).toNat := by
    rw [h4, Bool.eq_not_of_ne hs.symm]
    simp only [other, point]
    cases s (Γ.edge d) <;> rfl
  generalize joinPoint (other hc (point d : Point Γ c s)) = y at h1 h2 h3 h4
  have hy : (other hc y).1 = Γ.flip f ∧ (other hc y).2.1 = false := by
    change dart Γ (c (Γ.vert y.1)) (otherSide y).1 = Γ.flip f ∧ (otherSide y).2 = false
    simp only [otherSide, side, h1, h2, h3, hc]
    rw [← Γ.edge_flip_apply f]
    rcases h with ⟨h5, h6⟩ | ⟨h5, rfl⟩
    · rw [h6] at hs' ⊢
      rw [← h5]
      simp [leg, partner, hs'.symm, dart]
    · rw [Γ.vert_rot_apply, ← h5]
      simp [leg, partner, dart]
  obtain ⟨h7, h8⟩ := joinPoint_of_mid hy.2
  refine sidePoint_ext ?_ ((joinPoint_side _).trans hy.2) ?_ ?_
  · rw [joinPoint_dart_of_mid hy.2, hy.1, Γ.flip_flip]
    rfl
  · rw [h7]
    exact h3
  · rw [h8]
    simp only [other, point, h4]
    cases s (Γ.edge f) <;> rfl

end FurtherNotions.BoundaryStrings.EdgePath
