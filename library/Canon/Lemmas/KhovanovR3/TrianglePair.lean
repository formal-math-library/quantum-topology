import Canon.Lemmas.KhovanovR3.TriangleZigzag

section

/-
The signs of a cube with a triangle: exchange of two crossings and the rescaling sign.
-/

/-!
# Signs of the edges of a cube and the exchange of two crossings

The comparison of the two cubes of a third Reidemeister move
(`Canon.Lemmas.KhovanovR3.TriangleReduced`) reads the signs of the edges of the second cube
through the exchange of the two crossings `k₁`, `k₂` of the triangle, and rescales the
generators over the states `(k₁, k₂, k₃) = (0, 1, b₃)` by a sign.  This file collects the facts
about states and signs that it needs:

* states with the resolutions of `k₁` and `k₂` exchanged (`KhovanovR3.comp_swap_of_kept`, ...);
* `KhovanovR3.IsSignSystem`: signs with square one that anticommute around every square of the
  cube, and their stability under the exchange (`KhovanovR3.IsSignSystem.swap`);
* `KhovanovR3.triGauge`: the rescaling sign, with the identities for the signs of the edges at
  outer crossings (`KhovanovR3.sgn_swap_of_kept`) and at `k₁`, `k₂`
  (`KhovanovR3.triGauge_of_false`, `KhovanovR3.triGauge_of_true`).
-/

namespace KhovanovR3

open Function

variable {Λ : Type*} [CommRing Λ]

section States

variable {ι : Type*} [DecidableEq ι] {k₁ k₂ k₃ : ι}

/-- Exchanging the resolutions of two crossings twice gives the state back. -/
theorem comp_swap_comp_swap (k₁ k₂ : ι) (s : ι → Bool) :
    (s ∘ Equiv.swap k₁ k₂) ∘ Equiv.swap k₁ k₂ = s := by
  funext k
  simp

/-- Changing a resolution and exchanging two crossings. -/
theorem update_comp_swap (k₁ k₂ : ι) (s : ι → Bool) (c : ι) (v : Bool) :
    update s c v ∘ Equiv.swap k₁ k₂ = update (s ∘ Equiv.swap k₁ k₂) (Equiv.swap k₁ k₂ c) v := by
  rw [update_comp_equiv, Equiv.symm_swap]

/-- The value at `k₁` of a state with `k₁` and `k₂` exchanged. -/
theorem comp_swap_left (k₁ k₂ : ι) (s : ι → Bool) : (s ∘ Equiv.swap k₁ k₂) k₁ = s k₂ := by
  simp

/-- The value at `k₂` of a state with `k₁` and `k₂` exchanged. -/
theorem comp_swap_right (k₁ k₂ : ι) (s : ι → Bool) : (s ∘ Equiv.swap k₁ k₂) k₂ = s k₁ := by
  simp

/-- The value at another crossing of a state with `k₁` and `k₂` exchanged. -/
theorem comp_swap_of_ne (s : ι → Bool) {c : ι} (h1 : c ≠ k₁) (h2 : c ≠ k₂) :
    (s ∘ Equiv.swap k₁ k₂) c = s c := by
  rw [comp_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- A state resolving `(k₁, k₂)` by `(0, 1)`, with the two exchanged. -/
theorem comp_swap_of_kept (h12 : k₁ ≠ k₂) {s : ι → Bool} (h1 : s k₁ = false)
    (h2 : s k₂ = true) : s ∘ Equiv.swap k₁ k₂ = update (update s k₁ true) k₂ false := by
  funext k
  by_cases hk1 : k = k₁
  · subst hk1
    rw [comp_swap_left, update_of_ne h12, update_self, h2]
  · by_cases hk2 : k = k₂
    · subst hk2
      rw [comp_swap_right, update_self, h1]
    · rw [comp_swap_of_ne s hk1 hk2, update_of_ne hk2, update_of_ne hk1]

/-- A state resolving `k₁` and `k₂` in the same way is not changed by their exchange. -/
theorem comp_swap_of_eq {s : ι → Bool} (h : s k₁ = s k₂) : s ∘ Equiv.swap k₁ k₂ = s := by
  funext k
  by_cases hk1 : k = k₁
  · subst hk1
    rw [comp_swap_left, h]
  · by_cases hk2 : k = k₂
    · subst hk2
      rw [comp_swap_right, h]
    · rw [comp_swap_of_ne s hk1 hk2]

end States

section Signs

variable {ι : Type*} [DecidableEq ι] {k₁ k₂ k₃ : ι} {b₃ : Bool}

/-- The signs of the edges of a cube have square one and anticommute around every square. -/
structure IsSignSystem (sgn : (ι → Bool) → ι → Λ) : Prop where
  sq : ∀ s c, sgn s c * sgn s c = 1
  anti : ∀ s c c', c ≠ c' → s c = false → s c' = false →
    sgn s c * sgn (update s c true) c' = -(sgn s c' * sgn (update s c' true) c)

/-- The signs read through the exchange of two crossings form a sign system again. -/
theorem IsSignSystem.swap {sgn sgn' : (ι → Bool) → ι → Λ} (h : IsSignSystem sgn) (k₁ k₂ : ι)
    (hs : ∀ s c, sgn' s c = sgn (s ∘ Equiv.swap k₁ k₂) (Equiv.swap k₁ k₂ c)) :
    IsSignSystem sgn' where
  sq s c := by
    rw [hs]
    exact h.sq _ _
  anti s c c' hne hc hc' := by
    rw [hs, hs, hs, hs, update_comp_swap, update_comp_swap]
    refine h.anti _ _ _ (fun e => hne ((Equiv.swap k₁ k₂).injective e)) ?_ ?_
    · rw [comp_apply, Equiv.swap_apply_self, hc]
    · rw [comp_apply, Equiv.swap_apply_self, hc']

omit [CommRing Λ] in
/-- Reading the signs twice through the exchange of two crossings gives them back. -/
theorem swap_swap_sign {sgn sgn' : (ι → Bool) → ι → Λ} (k₁ k₂ : ι)
    (hs : ∀ s c, sgn' s c = sgn (s ∘ Equiv.swap k₁ k₂) (Equiv.swap k₁ k₂ c)) (s : ι → Bool)
    (c : ι) : sgn s c = sgn' (s ∘ Equiv.swap k₁ k₂) (Equiv.swap k₁ k₂ c) := by
  rw [hs, comp_swap_comp_swap, Equiv.swap_apply_self]

/-- A sign is its own inverse. -/
theorem IsSignSystem.mul_cancel {sgn : (ι → Bool) → ι → Λ} (h : IsSignSystem sgn)
    (s : ι → Bool) (c : ι) (z : Λ) : sgn s c * (sgn s c * z) = z := by
  rw [← mul_assoc, h.sq, one_mul]

/-- The sign by which the generators over a state `(0, 1, b₃)` are rescaled in the comparison
of the two cubes of a triangle: up to the sign `-1` for `b₃ = true`, the product of the signs
of the edges at `k₁` and at `k₂` out of the state with `k₂` resolved by `0` instead. -/
def triGauge (sgn : (ι → Bool) → ι → Λ) (k₁ k₂ k₃ : ι) (b₃ : Bool) (s : ι → Bool) : Λ :=
  if s k₃ = b₃ then
    (if b₃ = true then -1 else 1) * sgn (update s k₂ false) k₁ * sgn (update s k₂ false) k₂
  else 1

/-- The rescaling sign has square one. -/
theorem triGauge_mul_self {sgn : (ι → Bool) → ι → Λ} (h : IsSignSystem sgn) (k₁ k₂ k₃ : ι)
    (b₃ : Bool) (s : ι → Bool) :
    triGauge sgn k₁ k₂ k₃ b₃ s * triGauge sgn k₁ k₂ k₃ b₃ s = 1 := by
  unfold triGauge
  split_ifs
  · have e1 := h.sq (update s k₂ false) k₁
    have e2 := h.sq (update s k₂ false) k₂
    calc -1 * sgn (update s k₂ false) k₁ * sgn (update s k₂ false) k₂ *
          (-1 * sgn (update s k₂ false) k₁ * sgn (update s k₂ false) k₂)
        = (sgn (update s k₂ false) k₁ * sgn (update s k₂ false) k₁) *
          (sgn (update s k₂ false) k₂ * sgn (update s k₂ false) k₂) := by ring
      _ = 1 := by rw [e1, e2, mul_one]
  · have e1 := h.sq (update s k₂ false) k₁
    have e2 := h.sq (update s k₂ false) k₂
    calc 1 * sgn (update s k₂ false) k₁ * sgn (update s k₂ false) k₂ *
          (1 * sgn (update s k₂ false) k₁ * sgn (update s k₂ false) k₂)
        = (sgn (update s k₂ false) k₁ * sgn (update s k₂ false) k₁) *
          (sgn (update s k₂ false) k₂ * sgn (update s k₂ false) k₂) := by ring
      _ = 1 := by rw [e1, e2, mul_one]
  · exact one_mul 1

/-- Integer signs with square one that anticommute around every square do so in every ring. -/
theorem IsSignSystem.intCast {Λ : Type*} [CommRing Λ] {sgn : (ι → Bool) → ι → ℤ}
    (h : IsSignSystem sgn) : IsSignSystem fun s c => (sgn s c : Λ) where
  sq s c := by rw [← Int.cast_mul, h.sq, Int.cast_one]
  anti s c c' hne hc hc' := by
    rw [← Int.cast_mul, ← Int.cast_mul, ← Int.cast_neg, h.anti s c c' hne hc hc']

/-- The rescaling sign of integer signs, read in a ring, is that of the signs read in the ring. -/
theorem triGauge_intCast {Λ : Type*} [CommRing Λ] (sgn : (ι → Bool) → ι → ℤ) (k₁ k₂ k₃ : ι)
    (b₃ : Bool) (s : ι → Bool) :
    ((triGauge sgn k₁ k₂ k₃ b₃ s : ℤ) : Λ) =
      triGauge (fun s c => (sgn s c : Λ)) k₁ k₂ k₃ b₃ s := by
  unfold triGauge
  split_ifs <;> push_cast <;> rfl

/-- The rescaling sign is one off the states that resolve `k₃` by `b₃`. -/
theorem triGauge_of_ne {sgn : (ι → Bool) → ι → Λ} {s : ι → Bool} (h : s k₃ ≠ b₃) :
    triGauge sgn k₁ k₂ k₃ b₃ s = 1 := if_neg h

end Signs

section Signs

variable {ι : Type*} [DecidableEq ι] {k₁ k₂ k₃ : ι} {b₃ : Bool}
  {sgn sgn' : (ι → Bool) → ι → Λ}

/-- The squares at a state that resolves `k₁` and `k₂` by `0`, for an outer crossing `c`. -/
theorem sgn_square_outer (h : IsSignSystem sgn) {N : ι → Bool} {c : ι} (κ : Λ)
    (hκ : κ * κ = 1) (hN1 : N k₁ = false) (hN2 : N k₂ = false) (hNc : N c = false)
    (hc1 : c ≠ k₁) (hc2 : c ≠ k₂) :
    sgn (update N k₁ true) c = κ * sgn N k₁ * sgn N k₂ *
      (κ * sgn (update N c true) k₁ * sgn (update N c true) k₂) * sgn (update N k₂ true) c := by
  have hA := h.anti _ k₁ c (Ne.symm hc1) hN1 hNc
  have hB := h.anti _ k₂ c (Ne.symm hc2) hN2 hNc
  have hX : sgn (update N k₁ true) c =
      -(sgn N k₁ * sgn N c * sgn (update N c true) k₁) := by
    rw [← h.mul_cancel N k₁ (sgn (update N k₁ true) c), hA]
    ring
  have hY : sgn (update N k₂ true) c =
      -(sgn N k₂ * sgn N c * sgn (update N c true) k₂) := by
    rw [← h.mul_cancel N k₂ (sgn (update N k₂ true) c), hB]
    ring
  have s1 := h.sq N k₂
  have s2 := h.sq (update N c true) k₂
  rw [hX, hY]
  calc -(sgn N k₁ * sgn N c * sgn (update N c true) k₁)
      = -(sgn N k₁ * sgn N c * sgn (update N c true) k₁) * 1 * 1 * 1 := by ring
    _ = -(sgn N k₁ * sgn N c * sgn (update N c true) k₁) * (κ * κ) *
        (sgn N k₂ * sgn N k₂) * (sgn (update N c true) k₂ * sgn (update N c true) k₂) := by
      rw [hκ, s1, s2]
    _ = _ := by ring

/-- The square of the edges at `k₁` and `k₂` at a state that resolves both by `0`. -/
theorem sgn_square_inner (h : IsSignSystem sgn) (h12 : k₁ ≠ k₂) {N : ι → Bool}
    (hN1 : N k₁ = false) (hN2 : N k₂ = false) :
    sgn N k₁ * sgn N k₂ = -(sgn (update N k₂ true) k₁ * sgn (update N k₁ true) k₂) := by
  have hA := h.anti _ k₁ k₂ h12 hN1 hN2
  have s1 := h.sq (update N k₁ true) k₂
  calc sgn N k₁ * sgn N k₂
      = sgn N k₂ * (sgn N k₁ * 1) := by ring
    _ = sgn N k₂ * (sgn N k₁ * (sgn (update N k₁ true) k₂ * sgn (update N k₁ true) k₂)) := by
      rw [s1]
    _ = sgn N k₂ * ((sgn N k₁ * sgn (update N k₁ true) k₂) * sgn (update N k₁ true) k₂) := by
      ring
    _ = sgn N k₂ * (-(sgn N k₂ * sgn (update N k₂ true) k₁) * sgn (update N k₁ true) k₂) := by
      rw [hA]
    _ = -((sgn N k₂ * sgn N k₂) * sgn (update N k₂ true) k₁ * sgn (update N k₁ true) k₂) := by
      ring
    _ = _ := by rw [h.sq, one_mul]

/-- **The signs of the outer edges at the states `(0, 1, b₃)`.**  The sign of an edge at an
outer crossing out of the state with `k₁` and `k₂` exchanged is the sign of the edge out of the
state itself, rescaled at its two ends. -/
theorem sgn_swap_of_kept (h : IsSignSystem sgn) (h12 : k₁ ≠ k₂) {s : ι → Bool} {c : ι}
    (h1 : s k₁ = false) (h2 : s k₂ = true) (h3 : s k₃ = b₃) (hc1 : c ≠ k₁) (hc2 : c ≠ k₂)
    (hc3 : c ≠ k₃) (hc : s c = false) :
    sgn (s ∘ Equiv.swap k₁ k₂) c =
      triGauge sgn k₁ k₂ k₃ b₃ s * triGauge sgn k₁ k₂ k₃ b₃ (update s c true) * sgn s c := by
  have hN1 : update s k₂ false k₁ = false := by rw [update_of_ne h12, h1]
  have hN2 : update s k₂ false k₂ = false := update_self k₂ false s
  have hNc : update s k₂ false c = false := by rw [update_of_ne hc2, hc]
  have e1 : s ∘ Equiv.swap k₁ k₂ = update (update s k₂ false) k₁ true := by
    rw [comp_swap_of_kept h12 h1 h2, update_comm h12]
  have e3 : update (update s c true) k₂ false = update (update s k₂ false) c true :=
    update_comm hc2 _ _ _
  have g1 : triGauge sgn k₁ k₂ k₃ b₃ s = (if b₃ = true then -1 else 1) *
      sgn (update s k₂ false) k₁ * sgn (update s k₂ false) k₂ := if_pos h3
  have g2 : triGauge sgn k₁ k₂ k₃ b₃ (update s c true) = (if b₃ = true then -1 else 1) *
      sgn (update (update s k₂ false) c true) k₁ *
      sgn (update (update s k₂ false) c true) k₂ := by
    unfold triGauge
    rw [if_pos (by rw [update_of_ne (Ne.symm hc3), h3]), e3]
  have hκ : (if b₃ = true then (-1 : Λ) else 1) * (if b₃ = true then (-1 : Λ) else 1) = 1 := by
    split_ifs <;> norm_num
  have key := sgn_square_outer h _ hκ hN1 hN2 hNc hc1 hc2
  rw [update_update_of_eq h2 false] at key
  rw [g1, g2, e1]
  exact key

/-- The rescaling sign of a state `(0, 1, 0)`, for `b₃ = false`, from the square of the edges at
`k₁` and `k₂`. -/
theorem triGauge_of_false (h : IsSignSystem sgn) (h12 : k₁ ≠ k₂) {s : ι → Bool}
    (h1 : s k₁ = false) (h2 : s k₂ = true) (h3 : s k₃ = false) :
    triGauge sgn k₁ k₂ k₃ false s = -(sgn s k₁ * sgn (s ∘ Equiv.swap k₁ k₂) k₂) := by
  have hN1 : update s k₂ false k₁ = false := by rw [update_of_ne h12, h1]
  have hN2 : update s k₂ false k₂ = false := update_self k₂ false s
  have e1 : s ∘ Equiv.swap k₁ k₂ = update (update s k₂ false) k₁ true := by
    rw [comp_swap_of_kept h12 h1 h2, update_comm h12]
  have g1 : triGauge sgn k₁ k₂ k₃ false s = (if false = true then -1 else 1) *
      sgn (update s k₂ false) k₁ * sgn (update s k₂ false) k₂ := if_pos h3
  have key := sgn_square_inner h h12 hN1 hN2
  rw [update_update_of_eq h2 false] at key
  rw [g1, e1, if_neg (by decide), one_mul]
  exact key

/-- The rescaling sign of a state `(0, 1, 1)`, for `b₃ = true`. -/
theorem triGauge_of_true {s : ι → Bool} (h3 : s k₃ = true) :
    triGauge sgn k₁ k₂ k₃ true s =
      -(sgn (update s k₂ false) k₁ * sgn (update s k₂ false) k₂) := by
  unfold triGauge
  rw [if_pos h3, if_pos rfl]
  ring

/-- The rescaling sign of a state `(0, 1, b₃)` or of a state resolving `k₃` by `!b₃` is the
same for the signs read through the exchange of `k₁` and `k₂`. -/
theorem triGauge_swap (h12 : k₁ ≠ k₂)
    (hs : ∀ s c, sgn' s c = sgn (s ∘ Equiv.swap k₁ k₂) (Equiv.swap k₁ k₂ c)) {s : ι → Bool}
    (hr : RestState k₁ k₂ k₃ b₃ s) :
    triGauge sgn' k₁ k₂ k₃ b₃ s = triGauge sgn k₁ k₂ k₃ b₃ s := by
  unfold triGauge
  by_cases h3 : s k₃ = b₃
  · rw [if_pos h3, if_pos h3]
    have h1 : s k₁ = false := by
      rcases hr with hr | hr
      · exact absurd h3 hr
      · exact hr.1
    have hN : update s k₂ false ∘ Equiv.swap k₁ k₂ = update s k₂ false :=
      comp_swap_of_eq (by rw [update_of_ne h12, h1, update_self])
    rw [hs, hs, hN, Equiv.swap_apply_left, Equiv.swap_apply_right]
    ring
  · rw [if_neg h3, if_neg h3]

end Signs

end KhovanovR3


end

section

/-
Two cubes of circles with a triangle, related as the two sides of the third Reidemeister move.
-/

/-!
# Two cubes with a triangle whose circles match off the triangle

The two diagrams of a third Reidemeister move have the same crossings; the three crossings of
the triangle, `k₁`, `k₂`, `k₃`, are such that the three sides of the triangle form a circle in
the states that resolve them by `(1, 0, b₃)`, in both diagrams.  Away from the triangle the two
diagrams agree, and the circles of their states are compared along the common points: the
states that resolve `k₃` by `!b₃` of the first diagram have the circles of the states of the
second diagram with the resolutions of `k₁` and `k₂` exchanged, and the states `(0, 1, b₃)` have
the same circles in the two diagrams.  `KhovanovR3.IsTrianglePair` records these facts for two
cubes of circles.
-/

namespace KhovanovR3

open Function ReidemeisterII KhovanovB KhovanovB.CubeCommutes KhovanovB.CubeFace

variable {Λ : Type*} [CommRing Λ]

variable {ι X X' Y : Type*} [DecidableEq ι] {Circ Circ' : (ι → Bool) → Type*}

/-- Two cubes of circles on the same crossings have a triangle at the crossings `k₁`, `k₂`,
`k₃`, with inner points `W` and `W'` (`KhovanovR3.IsTriangleCube`), and agree off the triangle
along the common points `φ`, `φ'`, which are the points off `W` and off `W'`: over a state with
`(k₁, k₂, k₃)` resolved by `(0, 1, b₃)` the circles of the two cubes match, and over a state
with `k₃` resolved by `!b₃` the circles of the first cube match the circles of the second cube
over the state with the resolutions of `k₁` and `k₂` exchanged. -/
structure IsTrianglePair (circ : ∀ s, X → Circ s) (p q : ι → X) (circ' : ∀ s, X' → Circ' s)
    (p' q' : ι → X') (k₁ k₂ k₃ : ι) (b₃ : Bool) (W : Set X) (W' : Set X') (φ : Y → X)
    (φ' : Y → X') : Prop where
  tri : IsTriangleCube circ p q k₁ k₂ k₃ b₃ W
  tri' : IsTriangleCube circ' p' q' k₁ k₂ k₃ b₃ W'
  notMem : ∀ y, φ y ∉ W
  notMem' : ∀ y, φ' y ∉ W'
  surj : ∀ x, x ∉ W → ∃ y, φ y = x
  surj' : ∀ x, x ∉ W' → ∃ y, φ' y = x
  kept : ∀ s, s k₁ = false → s k₂ = true → s k₃ = b₃ → Matches φ φ' (circ s) (circ' s)
  layer : ∀ s, s k₃ ≠ b₃ → Matches φ φ' (circ s) (circ' (s ∘ Equiv.swap k₁ k₂))

section Absorb

variable {X Y α β γ : Type*}

/-- Every circle of a map that absorbs a small circle passes through a point off the small
circle. -/
theorem Absorbs.cover {fine : X → α} {coarse : X → β} {W : Set X} {φ : Y → X}
    (h : Absorbs fine coarse W) (hsurj : ∀ x, x ∉ W → ∃ y, φ y = x) (x : X) :
    ∃ y, coarse x = coarse (φ y) := by
  classical
  by_cases hx : x ∈ W
  · obtain ⟨Z, hZ, hZa⟩ := h.absorb
    obtain ⟨y, hy⟩ := hsurj Z hZ
    exact ⟨y, by rw [hy]; exact hZa x hx⟩
  · obtain ⟨y, hy⟩ := hsurj x hx
    exact ⟨y, by rw [hy]⟩

/-- Two maps that absorb the same small circle of a third map match along the points off the
small circle. -/
theorem Absorbs.matches {fine : X → α} {coarse : X → β} {coarse' : X → γ} {W : Set X}
    {φ : Y → X} (h : Absorbs fine coarse W) (h' : Absorbs fine coarse' W)
    (hφ : ∀ y, φ y ∉ W) (hsurj : ∀ x, x ∉ W → ∃ y, φ y = x) : Matches φ φ coarse coarse' :=
  ⟨h.cover hsurj, h'.cover hsurj, fun y₁ y₂ =>
    (h.same _ (hφ y₁) _ (hφ y₂)).trans (h'.same _ (hφ y₁) _ (hφ y₂)).symm⟩

end Absorb

section Cube

variable {ι ι' X X' Y : Type*} [DecidableEq ι] [DecidableEq ι'] [Fintype X] [Fintype X']
  {Circ : (ι → Bool) → Type*} {Circ' : (ι' → Bool) → Type*}
  [∀ s, DecidableEq (Circ s)] [∀ s, DecidableEq (Circ' s)]
  {circ : ∀ s, X → Circ s} {p q : ι → X} {circ' : ∀ s, X' → Circ' s} {p' q' : ι' → X'}
  {m Δ : Bool → Bool → Bool → Λ} {sgn : (ι → Bool) → ι → Λ} {sgn' : (ι' → Bool) → ι' → Λ}
  {inc : Gen Circ → Gen Circ → Λ} {inc' : Gen Circ' → Gen Circ' → Λ}
  {φ : Y → X} {φ' : Y → X'}

/-- **Comparison of the incidence numbers of two edges, up to sign.**  As
`KhovanovR3.inc_eq_of_genMatches`, for two edges whose signs differ by the factor `z`. -/
theorem inc_eq_mul_of_genMatches (hI : IsCubeIncidence circ p q m Δ sgn inc)
    (hI' : IsCubeIncidence circ' p' q' m Δ sgn' inc')
    (hm : ∀ a b c, m a b c = m b a c) (hΔ : ∀ a b c, Δ a b c = Δ a c b)
    {x y : Gen Circ} {x' y' : Gen Circ'} {c : ι} {c' : ι'}
    (hc : x.1 c = false) (hy : y.1 = update x.1 c true)
    (hc' : x'.1 c' = false) (hy' : y'.1 = update x'.1 c' true)
    (hms : MergeOrSplit (circ x.1) (circ (update x.1 c true)) (p c) (q c))
    (hms' : MergeOrSplit (circ' x'.1) (circ' (update x'.1 c' true)) (p' c') (q' c'))
    (hx : GenMatches φ φ' circ circ' x x') (hyy : GenMatches φ φ' circ circ' y y') {z : Λ}
    (hsgn : sgn' x'.1 c' = z * sgn x.1 c) : inc' x' y' = z * inc x y := by
  rw [eq_edgeValue hI hc hy, eq_edgeValue hI' hc' hy', hsgn, mul_assoc]
  obtain ⟨sy, ly⟩ := y
  obtain ⟨sy', ly'⟩ := y'
  dsimp only at hy hy'
  subst hy
  subst hy'
  congr 2
  exact edgeValue_eq_of_matches hms hms' hx.1 hyy.1 hm hΔ hx.2 hyy.2

end Cube

section Pair

variable {ι X X' Y : Type*} [DecidableEq ι] {Circ Circ' : (ι → Bool) → Type*}
  {circ : ∀ s, X → Circ s} {p q : ι → X} {circ' : ∀ s, X' → Circ' s} {p' q' : ι → X'}
  {k₁ k₂ k₃ : ι} {b₃ : Bool} {W : Set X} {W' : Set X'} {φ : Y → X} {φ' : Y → X'}

/-- The relation between two cubes with a triangle is symmetric. -/
theorem IsTrianglePair.symm (h : IsTrianglePair circ p q circ' p' q' k₁ k₂ k₃ b₃ W W' φ φ') :
    IsTrianglePair circ' p' q' circ p q k₁ k₂ k₃ b₃ W' W φ' φ where
  tri := h.tri'
  tri' := h.tri
  notMem := h.notMem'
  notMem' := h.notMem
  surj := h.surj'
  surj' := h.surj
  kept s h1 h2 h3 := (h.kept s h1 h2 h3).symm
  layer s h3 := by
    have h3' : (s ∘ Equiv.swap k₁ k₂) k₃ ≠ b₃ := by
      rw [comp_swap_of_ne s h.tri.ne₁₃.symm h.tri.ne₂₃.symm]
      exact h3
    have key := h.layer _ h3'
    rw [comp_swap_comp_swap] at key
    exact key.symm

/-- The state of the second cube that corresponds to a state of the first cube left over by the
matchings: the same state if it resolves `k₃` by `b₃`, and the state with the resolutions of `k₁`
and `k₂` exchanged otherwise. -/
def partnerState (k₁ k₂ k₃ : ι) (b₃ : Bool) (s : ι → Bool) : ι → Bool :=
  if s k₃ = b₃ then s else s ∘ Equiv.swap k₁ k₂

/-- The corresponding state resolves `k₃` in the same way. -/
theorem partnerState_apply₃ (h13 : k₁ ≠ k₃) (h23 : k₂ ≠ k₃) (s : ι → Bool) :
    partnerState k₁ k₂ k₃ b₃ s k₃ = s k₃ := by
  unfold partnerState
  split_ifs
  · rfl
  · exact comp_swap_of_ne s h13.symm h23.symm

/-- Correspondence of states is an involution. -/
theorem partnerState_partnerState (h13 : k₁ ≠ k₃) (h23 : k₂ ≠ k₃) (s : ι → Bool) :
    partnerState k₁ k₂ k₃ b₃ (partnerState k₁ k₂ k₃ b₃ s) = s := by
  have h3 := partnerState_apply₃ (b₃ := b₃) h13 h23 s
  by_cases h : s k₃ = b₃
  · have e : partnerState k₁ k₂ k₃ b₃ s = s := if_pos h
    rw [e, e]
  · have e : partnerState k₁ k₂ k₃ b₃ s = s ∘ Equiv.swap k₁ k₂ := if_neg h
    have h' : (s ∘ Equiv.swap k₁ k₂) k₃ ≠ b₃ := by
      rw [← e, h3]
      exact h
    rw [e]
    unfold partnerState
    rw [if_neg h', comp_swap_comp_swap]

/-- The state corresponding to a state left over by the matchings is left over by the
matchings. -/
theorem RestState.partnerState (h13 : k₁ ≠ k₃) (h23 : k₂ ≠ k₃) {s : ι → Bool}
    (h : RestState k₁ k₂ k₃ b₃ s) :
    RestState k₁ k₂ k₃ b₃ (partnerState k₁ k₂ k₃ b₃ s) := by
  by_cases h3 : s k₃ = b₃
  · have e : KhovanovR3.partnerState k₁ k₂ k₃ b₃ s = s := if_pos h3
    rw [e]
    exact h
  · left
    rw [partnerState_apply₃ h13 h23]
    exact h3

/-- The circles of a state left over by the matchings match the circles of the corresponding
state of the second cube. -/
theorem IsTrianglePair.matches_partnerState
    (h : IsTrianglePair circ p q circ' p' q' k₁ k₂ k₃ b₃ W W' φ φ') {s : ι → Bool}
    (hs : RestState k₁ k₂ k₃ b₃ s) :
    Matches φ φ' (circ s) (circ' (partnerState k₁ k₂ k₃ b₃ s)) := by
  unfold partnerState
  by_cases h3 : s k₃ = b₃
  · rw [if_pos h3]
    rcases hs with hs | hs
    · exact absurd h3 hs
    · exact h.kept s hs.1 hs.2 h3
  · rw [if_neg h3]
    exact h.layer s h3

end Pair

end KhovanovR3


end
