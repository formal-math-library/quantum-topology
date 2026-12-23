/-
The position of the third Reidemeister move in which Lee's proof is carried out.
-/
import Canon.Khovanov.LabelAt
import Canon.Lemmas.KhovanovR3.FlipCube
import Canon.Lemmas.KhovanovR3.FlipPair
import Canon.Lemmas.KhovanovR3.SwapSign
import Canon.Lemmas.KhovanovR3.TriangleChains
import Canon.Lemmas.KhovanovR3.TriangleReduced

/-!
# The third Reidemeister move in Lee's position

Lee's proof of the invariance of Khovanov homology under the third Reidemeister move is carried
out for a diagram whose last three crossings `a`, `b`, `c` are the crossings of the triangle, with
the corner at `b` on the over strand, and for the diagram with a strand moved across the triangle
whose crossings are numbered in the same way except that `a` and `b` are exchanged.  This file
brings a move given in this way, by a bijection `e` of the crossings and turns `r` of the darts of
the crossings, into the form of the general theory of the two cubes of a triangle.

## Main definitions and results

* `KhovanovR3.dartEquiv`: the bijection of the darts `(k, i) ↦ (e k, i + r k)`.
* `KhovanovR3.isTriangle_of_edge`, `KhovanovR3.isFlipVia_dartEquiv`: the triangle and the move in
  the form of `KhovanovR3.IsTriangle` and `KhovanovR3.IsFlipVia`.
* `KhovanovR3.isTrianglePair_of_dartEquiv`: the cubes of circles of the two diagrams form a pair
  in the sense of `KhovanovR3.IsTrianglePair`, with `k₁ = b`, `k₂ = a`, `k₃ = c` and `b₃ = false`.
* `KhovanovR3.edgeSign_comp_symm_eq_swap`: the standard signs of the second diagram, read through
  `e`, are the standard signs with `a` and `b` exchanged.
* `KhovanovR3.triGauge_edgeSign_of_succ`: for consecutive `a`, `b` the rescaling signs of
  `KhovanovR3.redMatrix_partner` are all `1`.
* `KhovanovR3.IsLeePosition`: the hypotheses on the two diagrams, bundled;
  `KhovanovR3.isLeePosition_of_swaps` obtains them in the form in which the invariance of
  Khovanov homology under the third move states them.
* `KhovanovR3.IsLeePosition.isTrianglePair`, `KhovanovR3.IsLeePosition.isTriangle'` and the
  lemmas after it: the pair of cubes, and the triangle of the second diagram with the places of
  its corners.
* `KhovanovR3.Partner.push_fst`, `KhovanovR3.Partner.height_push`,
  `KhovanovR3.Partner.qDegree_push`: the state, the height and the degree of the generator of the
  second diagram that corresponds to a generator of the first.
* `KhovanovR3.IsLeePosition.isTriangleCube'`: the triangle of the cube of circles of the second
  diagram, with its own crossings.
* `KhovanovR3.IsLeePosition.exists_partnerEquiv`: the bijection of the remaining enhanced states
  of the two diagrams, each to its partner, with its states and its bidegrees.
* `KhovanovR3.IsLeePosition.labelAt_inl_of_partner`,
  `KhovanovR3.IsLeePosition.labelAt_inr_of_partner`: partners have the same labels at the darts
  off the sides of the triangle and on the components without crossings.
-/

namespace KhovanovR3

open Diagram Function Finset ReidemeisterII KhovanovB.CubeCommutes

open KhovanovB hiding edgeSign

section Signs

variable {n n' : ℕ}

/-- The standard sign of an edge read through a bijection of the crossings counts the crossings
with the 1-smoothing whose image lies before the image of the crossing of the edge. -/
theorem edgeSign_comp_symm (e : Fin n ≃ Fin n') (s : Fin n → Bool) (c : Fin n) :
    edgeSign (s ∘ e.symm) (e c) =
      (-1) ^ (univ.filter fun k : Fin n => e k < e c ∧ s k = true).card := by
  unfold edgeSign
  congr 1
  refine (Finset.card_bij (fun k _ => e k) ?_ ?_ ?_).symm
  · intro k hk
    rw [mem_filter] at hk ⊢
    refine ⟨mem_univ _, hk.2.1, ?_⟩
    rw [comp_apply, Equiv.symm_apply_apply]
    exact hk.2.2
  · intro k _ k' _ h
    exact e.injective h
  · intro k' hk'
    rw [mem_filter] at hk'
    refine ⟨e.symm k', ?_, e.apply_symm_apply k'⟩
    rw [mem_filter, Equiv.apply_symm_apply]
    exact ⟨mem_univ _, hk'.2.1, hk'.2.2⟩

/-- Two bijections of the crossings that put the crossings in the same order give the same
signs. -/
theorem edgeSign_comp_symm_congr {n'' : ℕ} (e : Fin n ≃ Fin n') (e' : Fin n ≃ Fin n'')
    (h : ∀ k, (e k : ℕ) = (e' k : ℕ)) (s : Fin n → Bool) (c : Fin n) :
    edgeSign (s ∘ e.symm) (e c) = edgeSign (s ∘ e'.symm) (e' c) := by
  rw [edgeSign_comp_symm, edgeSign_comp_symm]
  congr 2
  refine Finset.filter_congr fun k _ => ?_
  rw [Fin.lt_def, Fin.lt_def, h k, h c]

/-- **The signs of the second diagram.**  If the bijection `e` of the crossings keeps their order
except that it exchanges `a` and `b`, then the standard signs read through `e` are the standard
signs with `a` and `b` exchanged. -/
theorem edgeSign_comp_symm_eq_swap (e : Fin n ≃ Fin n') {a b : Fin n}
    (he : ∀ k, (e k : ℕ) = if k = a then (b : ℕ) else if k = b then (a : ℕ) else (k : ℕ))
    (s : Fin n → Bool) (c : Fin n) :
    edgeSign (s ∘ e.symm) (e c) = edgeSign (s ∘ Equiv.swap b a) (Equiv.swap b a c) := by
  have h := edgeSign_comp_symm_congr e (Equiv.swap b a) (fun k => by
    rw [he k, Equiv.swap_apply_def]
    by_cases hb : k = b
    · subst hb
      by_cases ha : k = a
      · subst ha
        rw [if_pos rfl, if_pos rfl]
      · rw [if_neg ha, if_pos rfl, if_pos rfl]
    · by_cases ha : k = a
      · rw [if_pos ha, if_neg hb, if_pos ha]
      · rw [if_neg ha, if_neg hb, if_neg hb, if_neg ha]) s c
  rw [h, Equiv.symm_swap]

/-- The same, as an equality of systems of signs. -/
theorem edgeSign_comp_symm_eq_swap' (e : Fin n ≃ Fin n') {a b : Fin n}
    (he : ∀ k, (e k : ℕ) = if k = a then (b : ℕ) else if k = b then (a : ℕ) else (k : ℕ)) :
    (fun (s : Fin n → Bool) (c : Fin n) => edgeSign (s ∘ e.symm) (e c)) =
      fun s c => edgeSign (s ∘ Equiv.swap b a) (Equiv.swap b a c) :=
  funext fun s => funext fun c => edgeSign_comp_symm_eq_swap e he s c

/-- **The rescaling signs are trivial for consecutive crossings.**  If `b` is the crossing after
`a`, then the standard signs of the edges at `a` and at `b` out of a state that resolves `a` by
`0` agree, so the rescaling sign of the comparison of the two cubes of a triangle with `k₁ = b`,
`k₂ = a` and `b₃ = false` is `1`. -/
theorem triGauge_edgeSign_of_succ {a b : Fin n} (hab : (b : ℕ) = a + 1) (c : Fin n)
    (s : Fin n → Bool) : triGauge edgeSign b a c false s = 1 := by
  have key : edgeSign (update s a false) b = edgeSign (update s a false) a := by
    unfold edgeSign
    congr 2
    refine Finset.filter_congr fun k _ => ?_
    by_cases hk : k = a
    · subst hk
      simp
    · have h1 : k < b ↔ k < a := by
        rw [Fin.lt_def, Fin.lt_def, hab]
        have : (k : ℕ) ≠ a := fun h => hk (Fin.ext h)
        omega
      rw [h1]
  unfold triGauge
  by_cases h : s c = false
  · rw [if_pos h, if_neg Bool.false_ne_true, one_mul, key]
    exact CubeRelabel.edgeSign_mul_self _ _
  · rw [if_neg h]

end Signs

section Diagrams

variable {D D' : PD}

/-- The bijection of the darts that carries the crossings by `e` and turns the darts of the
crossing `k` by `r k`. -/
def dartEquiv (e : D.Crossing ≃ D'.Crossing) (r : D.Crossing → ZMod 4) : D.Dart ≃ D'.Dart where
  toFun u := (e u.1, u.2 + r u.1)
  invFun v := (e.symm v.1, v.2 - r (e.symm v.1))
  left_inv u := by simp
  right_inv v := by simp

/-- Three darts at three different crossings such that the arc leaving each crossing at the next
dart ends at the following one are the corner darts of a triangle. -/
theorem isTriangle_of_edge {x y z : D.Dart} (hxy : x.1 ≠ y.1) (hyz : y.1 ≠ z.1)
    (hxz : x.1 ≠ z.1) (h1 : D.edge (x.1, x.2 + 1) = y) (h2 : D.edge (y.1, y.2 + 1) = z)
    (h3 : D.edge (z.1, z.2 + 1) = x) : IsTriangle D x y z :=
  ⟨hxy, hyz, hxz, h1, h2, h3⟩

/-- The exchange of passages at a triangle, as the product of six exchanges of darts. -/
theorem trianglePerm_eq_swaps (D : PD) (x y z : D.Dart) :
    D.trianglePerm x y z =
      Equiv.swap (x.1, x.2 + 1) (y.1, y.2 + 2) * Equiv.swap (x.1, x.2 + 1 + 2) y *
        Equiv.swap (y.1, y.2 + 1) (z.1, z.2 + 2) * Equiv.swap (y.1, y.2 + 1 + 2) z *
        Equiv.swap (z.1, z.2 + 1) (x.1, x.2 + 2) * Equiv.swap (z.1, z.2 + 1 + 2) x :=
  rfl

/-- **The move in the form of `KhovanovR3.IsFlipVia`.**  A bijection of the darts of the form
`(k, i) ↦ (e k, i + r k)` that carries the arcs of `D`, with the passages exchanged, to the arcs of
`D'`, and over strands to over strands, exhibits `D'` as the diagram `D` with a strand moved
across the triangle. -/
theorem isFlipVia_dartEquiv {x y z : D.Dart} (e : D.Crossing ≃ D'.Crossing)
    (r : D.Crossing → ZMod 4)
    (hedge : ∀ u, D'.edge (dartEquiv e r u) =
      dartEquiv e r (D.trianglePerm x y z (D.edge (D.trianglePerm x y z u))))
    (hover : ∀ u, D'.isOver (dartEquiv e r u) = D.isOver u) :
    IsFlipVia D D' x y z e (dartEquiv e r) where
  fst := fun _ => rfl
  rot := fun d => by
    show ((e d.1, d.2 + r d.1 + 1) : D'.Dart) = (e d.1, d.2 + 1 + r d.1)
    rw [add_right_comm]
  edge := hedge
  isOver := hover

/-- **The cubes of circles of the two diagrams in Lee's position.**  Let `x`, `y`, `z` be the
corner darts of a triangle of the planar diagram `D`, with `x` at the crossing `b` on the over
strand and `y`, `z` at the crossings `a` and `c`, in either order, on the under strands, and let
the planar diagram `D'` be `D` with a strand moved across the triangle, by the bijection
`(k, i) ↦ (e k, i + r k)` of the darts.  Then the cube of circles of `D` and the cube of circles
of `D'`, with its crossings named by the crossings of `D`, form a pair in the sense of
`KhovanovR3.IsTrianglePair` with `k₁ = b`, `k₂ = a`, `k₃ = c` and `b₃ = false`. -/
theorem isTrianglePair_of_dartEquiv (hD : D.IsPlanar) (hD' : D'.IsPlanar) {a b c : D.Crossing}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {x y z : D.Dart} (hx : x.1 = b)
    (hyz : y.1 = a ∧ z.1 = c ∨ y.1 = c ∧ z.1 = a) (h1 : D.edge (x.1, x.2 + 1) = y)
    (h2 : D.edge (y.1, y.2 + 1) = z) (h3 : D.edge (z.1, z.2 + 1) = x)
    (hox : D.isOver x = true) (hoy : D.isOver y = false) (hoz : D.isOver z = false)
    (e : D.Crossing ≃ D'.Crossing) (r : D.Crossing → ZMod 4)
    (hedge : ∀ u, D'.edge (dartEquiv e r u) =
      dartEquiv e r (D.trianglePerm x y z (D.edge (D.trianglePerm x y z u))))
    (hover : ∀ u, D'.isOver (dartEquiv e r u) = D.isOver u) (hl : D.loops = D'.loops) :
    IsTrianglePair D.circleOf (fun k => D.edgeOf (k, 0)) (fun k => D.edgeOf (k, 2))
      (pullCircle e D'.circleOf) ((fun k => D'.edgeOf (k, 0)) ∘ e)
      ((fun k => D'.edgeOf (k, 2)) ∘ e) b a c false (innerEdges D x y z)
      (innerEdges D' (dartEquiv e r (D.opp x)) (dartEquiv e r (D.opp y))
        (dartEquiv e r (D.opp z))) (outerEdge D x y z) (flipOuterEdge (dartEquiv e r) hl) := by
  have hF := isFlipVia_dartEquiv e r hedge hover
  rcases hyz with ⟨hy, hz⟩ | ⟨hy, hz⟩
  · have hT : IsTriangle D x y z := isTriangle_of_edge (by rw [hx, hy]; exact hab.symm)
      (by rw [hy, hz]; exact hac) (by rw [hx, hz]; exact hbc) h1 h2 h3
    have h := isTrianglePair_of_isFlipVia hT hF hl hD hD' (x₁ := 0) (x₂ := 1) (x₃ := 2)
      (by decide) (by decide) (by decide) hox hoy
    have e1 : (corner x y z 0).1 = b := hx
    have e2 : (corner x y z 1).1 = a := hy
    have e3 : (corner x y z 2).1 = c := hz
    have e4 : D.isOver (corner x y z 2) = false := hoz
    rw [e1, e2, e3, e4] at h
    exact h
  · have hT : IsTriangle D x y z := isTriangle_of_edge (by rw [hx, hy]; exact hbc)
      (by rw [hy, hz]; exact hac.symm) (by rw [hx, hz]; exact hab.symm) h1 h2 h3
    have h := isTrianglePair_of_isFlipVia hT hF hl hD hD' (x₁ := 0) (x₂ := 2) (x₃ := 1)
      (by decide) (by decide) (by decide) hox hoz
    have e1 : (corner x y z 0).1 = b := hx
    have e2 : (corner x y z 2).1 = a := hz
    have e3 : (corner x y z 1).1 = c := hy
    have e4 : D.isOver (corner x y z 1) = false := hoy
    rw [e1, e2, e3, e4] at h
    exact h

end Diagrams

section Position

variable {D D' : PD}

/-- The standard signs of a cube have square one, and their two products around every square are
opposite. -/
theorem isSignSystem_edgeSign {n : ℕ} :
    IsSignSystem (edgeSign : (Fin n → Bool) → Fin n → ℤ) :=
  ⟨CubeRelabel.edgeSign_mul_self, fun s _ _ hne hc hc' => edgeSign_antisymm s hne hc hc'⟩

/-- **Lee's position of the third Reidemeister move.**  The crossings `a`, `b`, `c` are the last
three crossings of the planar diagram `D`; the darts `x`, `y`, `z` are the corner darts of a
triangle, `x` at `b` on the over strand and `y`, `z` at `a` and `c`, in either order, on the
under strands; the planar diagram `D'` is `D` with a strand moved across the triangle, by the
bijection `(k, i) ↦ (e k, i + r k)` of the darts, where `e` keeps the order of the crossings
except that it exchanges `a` and `b`. -/
structure IsLeePosition (D D' : PD) (a b c : D.Crossing) (x y z : D.Dart)
    (e : D.Crossing ≃ D'.Crossing) (r : D.Crossing → ZMod 4) : Prop where
  planar : D.IsPlanar
  planar' : D'.IsPlanar
  pos_a : (a : ℕ) + 3 = D.numCrossings
  pos_b : (b : ℕ) + 2 = D.numCrossings
  pos_c : (c : ℕ) + 1 = D.numCrossings
  fst_x : x.1 = b
  fst_yz : y.1 = a ∧ z.1 = c ∨ y.1 = c ∧ z.1 = a
  edge_x : D.edge (x.1, x.2 + 1) = y
  edge_y : D.edge (y.1, y.2 + 1) = z
  edge_z : D.edge (z.1, z.2 + 1) = x
  over_x : D.isOver x = true
  over_y : D.isOver y = false
  over_z : D.isOver z = false
  order : ∀ k, (e k : ℕ) = if k = a then (b : ℕ) else if k = b then (a : ℕ) else (k : ℕ)
  edge : ∀ u, D'.edge (dartEquiv e r u) =
    dartEquiv e r (D.trianglePerm x y z (D.edge (D.trianglePerm x y z u)))
  isOver : ∀ u, D'.isOver (dartEquiv e r u) = D.isOver u
  loops : D'.loops = D.loops

/-- Lee's position, from the move given by a map `Φ` of the darts of the form
`(k, i) ↦ (e k, i + r k)` and the exchange of passages `τ` written as a product of six exchanges
of darts. -/
theorem isLeePosition_of_swaps (hD : D.IsPlanar) (hD' : D'.IsPlanar) {a b c : D.Crossing}
    (ha : (a : ℕ) + 3 = D.numCrossings) (hb : (b : ℕ) + 2 = D.numCrossings)
    (hc : (c : ℕ) + 1 = D.numCrossings) {x y z : D.Dart} (hx : x.1 = b)
    (hyz : y.1 = a ∧ z.1 = c ∨ y.1 = c ∧ z.1 = a) (h1 : D.edge (x.1, x.2 + 1) = y)
    (h2 : D.edge (y.1, y.2 + 1) = z) (h3 : D.edge (z.1, z.2 + 1) = x)
    (hox : D.isOver x = true) (hoy : D.isOver y = false) (hoz : D.isOver z = false)
    {e : D.Crossing ≃ D'.Crossing}
    (he : ∀ k, (e k : ℕ) = if k = a then (b : ℕ) else if k = b then (a : ℕ) else (k : ℕ))
    {r : D.Crossing → ZMod 4} {Φ : D.Dart → D'.Dart} (hΦ : ∀ u, Φ u = (e u.1, u.2 + r u.1))
    {τ : Equiv.Perm D.Dart}
    (hτ : τ = Equiv.swap (x.1, x.2 + 1) (y.1, y.2 + 2) * Equiv.swap (x.1, x.2 + 1 + 2) y *
      Equiv.swap (y.1, y.2 + 1) (z.1, z.2 + 2) * Equiv.swap (y.1, y.2 + 1 + 2) z *
      Equiv.swap (z.1, z.2 + 1) (x.1, x.2 + 2) * Equiv.swap (z.1, z.2 + 1 + 2) x)
    (hedge : ∀ u, D'.edge (Φ u) = Φ (τ (D.edge (τ u))))
    (hover : ∀ u, D'.isOver (Φ u) = D.isOver u) (hl : D'.loops = D.loops) :
    IsLeePosition D D' a b c x y z e r := by
  obtain rfl : Φ = dartEquiv e r := funext hΦ
  rw [← trianglePerm_eq_swaps] at hτ
  subst hτ
  exact ⟨hD, hD', ha, hb, hc, hx, hyz, h1, h2, h3, hox, hoy, hoz, he, hedge, hover, hl⟩

namespace IsLeePosition

variable {a b c : D.Crossing} {x y z : D.Dart} {e : D.Crossing ≃ D'.Crossing}
  {r : D.Crossing → ZMod 4}

theorem ne_ab (h : IsLeePosition D D' a b c x y z e r) : a ≠ b := fun hab => by
  have h1 := h.pos_a
  have h2 := h.pos_b
  rw [hab] at h1
  omega

theorem ne_ac (h : IsLeePosition D D' a b c x y z e r) : a ≠ c := fun hac => by
  have h1 := h.pos_a
  have h2 := h.pos_c
  rw [hac] at h1
  omega

theorem ne_bc (h : IsLeePosition D D' a b c x y z e r) : b ≠ c := fun hbc => by
  have h1 := h.pos_b
  have h2 := h.pos_c
  rw [hbc] at h1
  omega

/-- The crossing `b` is the crossing after `a`. -/
theorem succ (h : IsLeePosition D D' a b c x y z e r) : (b : ℕ) = a + 1 := by
  have h1 := h.pos_a
  have h2 := h.pos_b
  omega

/-- The three darts are the corner darts of a triangle. -/
theorem isTriangle (h : IsLeePosition D D' a b c x y z e r) : IsTriangle D x y z := by
  rcases h.fst_yz with ⟨hy, hz⟩ | ⟨hy, hz⟩
  · exact isTriangle_of_edge (by rw [h.fst_x, hy]; exact h.ne_ab.symm)
      (by rw [hy, hz]; exact h.ne_ac) (by rw [h.fst_x, hz]; exact h.ne_bc) h.edge_x h.edge_y
      h.edge_z
  · exact isTriangle_of_edge (by rw [h.fst_x, hy]; exact h.ne_bc)
      (by rw [hy, hz]; exact h.ne_ac.symm) (by rw [h.fst_x, hz]; exact h.ne_ab.symm) h.edge_x
      h.edge_y h.edge_z

/-- The second diagram is the first with a strand moved across the triangle. -/
theorem isFlipVia (h : IsLeePosition D D' a b c x y z e r) :
    IsFlipVia D D' x y z e (dartEquiv e r) :=
  isFlipVia_dartEquiv e r h.edge h.isOver

/-- **The cubes of circles of the two diagrams** form a pair in the sense of
`KhovanovR3.IsTrianglePair`, with `k₁ = b`, `k₂ = a`, `k₃ = c` and `b₃ = false`. -/
theorem isTrianglePair (h : IsLeePosition D D' a b c x y z e r) :
    IsTrianglePair D.circleOf (fun k => D.edgeOf (k, 0)) (fun k => D.edgeOf (k, 2))
      (pullCircle e D'.circleOf) ((fun k => D'.edgeOf (k, 0)) ∘ e)
      ((fun k => D'.edgeOf (k, 2)) ∘ e) b a c false (innerEdges D x y z)
      (innerEdges D' (dartEquiv e r (D.opp x)) (dartEquiv e r (D.opp y))
        (dartEquiv e r (D.opp z))) (outerEdge D x y z)
      (flipOuterEdge (dartEquiv e r) h.loops.symm) :=
  isTrianglePair_of_dartEquiv h.planar h.planar' h.ne_ab h.ne_ac h.ne_bc h.fst_x h.fst_yz
    h.edge_x h.edge_y h.edge_z h.over_x h.over_y h.over_z e r h.edge h.isOver h.loops.symm

/-- The standard signs of the second diagram, read through `e`, are the standard signs with `a`
and `b` exchanged. -/
theorem sign_eq (h : IsLeePosition D D' a b c x y z e r) :
    (fun (s : D.Crossing → Bool) (k : D.Crossing) => edgeSign (s ∘ e.symm) (e k)) =
      fun s k => edgeSign (s ∘ Equiv.swap b a) (Equiv.swap b a k) :=
  edgeSign_comp_symm_eq_swap' e h.order

/-- The rescaling signs of the comparison of the two cubes are all `1`. -/
theorem triGauge_eq_one (h : IsLeePosition D D' a b c x y z e r) (s : D.Crossing → Bool) :
    triGauge edgeSign b a c false s = 1 :=
  triGauge_edgeSign_of_succ h.succ c s

/-- The two diagrams have the same number of crossings. -/
theorem numCrossings_eq (_h : IsLeePosition D D' a b c x y z e r) :
    D'.numCrossings = D.numCrossings :=
  (Fin.equiv_iff_eq.1 ⟨e⟩).symm

/-- The place of the image of `a`: it is the place of `b`. -/
theorem val_e_a (h : IsLeePosition D D' a b c x y z e r) : (e a : ℕ) = b := by
  rw [h.order a, if_pos rfl]

/-- The place of the image of `b`: it is the place of `a`. -/
theorem val_e_b (h : IsLeePosition D D' a b c x y z e r) : (e b : ℕ) = a := by
  rw [h.order b, if_neg h.ne_ab.symm, if_pos rfl]

/-- The place of the image of `c`: it is the place of `c`. -/
theorem val_e_c (h : IsLeePosition D D' a b c x y z e r) : (e c : ℕ) = c := by
  rw [h.order c, if_neg h.ne_ac.symm, if_neg h.ne_bc.symm]

/-- The image of `b` is the third crossing from the end of the second diagram. -/
theorem pos_e_b (h : IsLeePosition D D' a b c x y z e r) : (e b : ℕ) + 3 = D'.numCrossings := by
  rw [h.val_e_b, h.numCrossings_eq]
  exact h.pos_a

/-- The image of `a` is the second crossing from the end of the second diagram. -/
theorem pos_e_a (h : IsLeePosition D D' a b c x y z e r) : (e a : ℕ) + 2 = D'.numCrossings := by
  rw [h.val_e_a, h.numCrossings_eq]
  exact h.pos_b

/-- The image of `c` is the last crossing of the second diagram. -/
theorem pos_e_c (h : IsLeePosition D D' a b c x y z e r) : (e c : ℕ) + 1 = D'.numCrossings := by
  rw [h.val_e_c, h.numCrossings_eq]
  exact h.pos_c

/-- **The triangle of the second diagram**: its corner darts are the images of the darts opposite
to the corner darts of the triangle of the first diagram. -/
theorem isTriangle' (h : IsLeePosition D D' a b c x y z e r) :
    IsTriangle D' (dartEquiv e r (D.opp x)) (dartEquiv e r (D.opp y))
      (dartEquiv e r (D.opp z)) :=
  h.isFlipVia.isTriangle h.isTriangle

/-- The first corner of the triangle of the second diagram is at the image of `b`. -/
theorem fst_x' (h : IsLeePosition D D' a b c x y z e r) : (dartEquiv e r (D.opp x)).1 = e b :=
  congrArg e h.fst_x

/-- The other two corners of the triangle of the second diagram are at the images of `a` and
`c`, in the order of the corners of the first. -/
theorem fst_yz' (h : IsLeePosition D D' a b c x y z e r) :
    (dartEquiv e r (D.opp y)).1 = e a ∧ (dartEquiv e r (D.opp z)).1 = e c ∨
      (dartEquiv e r (D.opp y)).1 = e c ∧ (dartEquiv e r (D.opp z)).1 = e a := by
  rcases h.fst_yz with ⟨hy, hz⟩ | ⟨hy, hz⟩
  · exact Or.inl ⟨congrArg e hy, congrArg e hz⟩
  · exact Or.inr ⟨congrArg e hy, congrArg e hz⟩

/-- The first corner dart of the triangle of the second diagram lies on the over strand. -/
theorem over_x' (h : IsLeePosition D D' a b c x y z e r) :
    D'.isOver (dartEquiv e r (D.opp x)) = true := by
  rw [h.isOver, isOver_opp, h.over_x]

/-- The second corner dart of the triangle of the second diagram lies on the under strand. -/
theorem over_y' (h : IsLeePosition D D' a b c x y z e r) :
    D'.isOver (dartEquiv e r (D.opp y)) = false := by
  rw [h.isOver, isOver_opp, h.over_y]

/-- The third corner dart of the triangle of the second diagram lies on the under strand. -/
theorem over_z' (h : IsLeePosition D D' a b c x y z e r) :
    D'.isOver (dartEquiv e r (D.opp z)) = false := by
  rw [h.isOver, isOver_opp, h.over_z]

end IsLeePosition

end Position

section Partners

variable {n n' : ℕ} {X X' Y : Type*} {Circ : (Fin n → Bool) → Type*}
  {Circ' : (Fin n' → Bool) → Type*} {circ : ∀ s, X → Circ s} {circ' : ∀ s, X' → Circ' s}
  {φ : Y → X} {φ' : Y → X'} {k₁ k₂ k₃ : Fin n} {b₃ : Bool} {e : Fin n ≃ Fin n'}
  {w : Gen Circ} {x : Gen (pullCirc e Circ')}

/-- The state of the generator of the second cube, with its own names of the crossings, that
corresponds to a generator of the first cube. -/
theorem Partner.push_fst (h : Partner φ φ' circ (pullCircle e circ') k₁ k₂ k₃ b₃ w x) :
    (push e Circ' x).1 = partnerState k₁ k₂ k₃ b₃ w.1 ∘ e.symm := by
  rw [KhovanovR3.push_fst, h.2]

/-- Over a state that resolves `k₃` by `b₃`, corresponding generators lie over the same state. -/
theorem Partner.push_apply_of_eq (h : Partner φ φ' circ (pullCircle e circ') k₁ k₂ k₃ b₃ w x)
    (h3 : w.1 k₃ = b₃) (k : Fin n) : (push e Circ' x).1 (e k) = w.1 k := by
  have e1 : partnerState k₁ k₂ k₃ b₃ w.1 = w.1 := if_pos h3
  rw [h.push_fst, comp_apply, Equiv.symm_apply_apply, e1]

/-- Over a state that does not resolve `k₃` by `b₃`, corresponding generators lie over states
that differ by the exchange of the resolutions of `k₁` and `k₂`. -/
theorem Partner.push_apply_of_ne (h : Partner φ φ' circ (pullCircle e circ') k₁ k₂ k₃ b₃ w x)
    (h3 : w.1 k₃ ≠ b₃) (k : Fin n) :
    (push e Circ' x).1 (e k) = w.1 (Equiv.swap k₁ k₂ k) := by
  have e1 : partnerState k₁ k₂ k₃ b₃ w.1 = w.1 ∘ Equiv.swap k₁ k₂ := if_neg h3
  rw [h.push_fst, comp_apply, Equiv.symm_apply_apply, e1, comp_apply]

/-- Corresponding generators have the same number of crossings resolved by `1`. -/
theorem Partner.height_push (h : Partner φ φ' circ (pullCircle e circ') k₁ k₂ k₃ b₃ w x) :
    CubeDegree.height (push e Circ' x) = CubeDegree.height w := by
  rw [KhovanovR3.height_push]
  by_cases h3 : w.1 k₃ = b₃
  · have e1 : x.1 = w.1 := h.2.trans (if_pos h3)
    unfold CubeDegree.height
    rw [e1]
  · exact height_eq_of_comp_swap k₁ k₂ (h.2.trans (if_neg h3))

/-- Corresponding generators have the same degree. -/
theorem Partner.qDegree_push [∀ s, Fintype (Circ s)] [∀ s, Fintype (Circ' s)]
    (h : Partner φ φ' circ (pullCircle e circ') k₁ k₂ k₃ b₃ w x)
    (hsurj : ∀ s, Surjective (circ s)) (hsurj' : ∀ s, Surjective (circ' s)) :
    CubeDegree.qDegree (push e Circ' x) = CubeDegree.qDegree w := by
  rw [KhovanovR3.qDegree_push]
  refine GenMatches.qDegree_eq hsurj (surjective_pullCircle e hsurj') h.1 ?_
  rw [← KhovanovR3.height_push e x]
  exact h.height_push

end Partners

section LeePartner

variable {D D' : PD} {a b c : D.Crossing} {x y z : D.Dart} {e : D.Crossing ≃ D'.Crossing}
  {r : D.Crossing → ZMod 4}

namespace IsLeePosition

/-- The triangle of the cube of circles of the second diagram, with its own names of the
crossings. -/
theorem isTriangleCube' (h : IsLeePosition D D' a b c x y z e r) :
    IsTriangleCube D'.circleOf (fun k => D'.edgeOf (k, 0)) (fun k => D'.edgeOf (k, 2)) (e b)
      (e a) (e c) false (innerEdges D' (dartEquiv e r (D.opp x)) (dartEquiv e r (D.opp y))
        (dartEquiv e r (D.opp z))) := by
  rcases h.fst_yz' with ⟨hy, hz⟩ | ⟨hy, hz⟩
  · have hT := isTriangleCube_of_isTriangle h.isTriangle' h.planar' (x₁ := 0) (x₂ := 1)
      (x₃ := 2) (by decide) (by decide) (by decide) h.over_x' h.over_y'
    have e1 : (corner (dartEquiv e r (D.opp x)) (dartEquiv e r (D.opp y))
      (dartEquiv e r (D.opp z)) 0).1 = e b := h.fst_x'
    have e2 : (corner (dartEquiv e r (D.opp x)) (dartEquiv e r (D.opp y))
      (dartEquiv e r (D.opp z)) 1).1 = e a := hy
    have e3 : (corner (dartEquiv e r (D.opp x)) (dartEquiv e r (D.opp y))
      (dartEquiv e r (D.opp z)) 2).1 = e c := hz
    have e4 : D'.isOver (corner (dartEquiv e r (D.opp x)) (dartEquiv e r (D.opp y))
      (dartEquiv e r (D.opp z)) 2) = false := h.over_z'
    rw [e1, e2, e3, e4] at hT
    exact hT
  · have hT := isTriangleCube_of_isTriangle h.isTriangle' h.planar' (x₁ := 0) (x₂ := 2)
      (x₃ := 1) (by decide) (by decide) (by decide) h.over_x' h.over_z'
    have e1 : (corner (dartEquiv e r (D.opp x)) (dartEquiv e r (D.opp y))
      (dartEquiv e r (D.opp z)) 0).1 = e b := h.fst_x'
    have e2 : (corner (dartEquiv e r (D.opp x)) (dartEquiv e r (D.opp y))
      (dartEquiv e r (D.opp z)) 2).1 = e a := hz
    have e3 : (corner (dartEquiv e r (D.opp x)) (dartEquiv e r (D.opp y))
      (dartEquiv e r (D.opp z)) 1).1 = e c := hy
    have e4 : D'.isOver (corner (dartEquiv e r (D.opp x)) (dartEquiv e r (D.opp y))
      (dartEquiv e r (D.opp z)) 1) = false := h.over_y'
    rw [e1, e2, e3, e4] at hT
    exact hT

/-- In the second diagram the image of `a` is the crossing after the image of `b`. -/
theorem succ' (h : IsLeePosition D D' a b c x y z e r) : (e a : ℕ) = e b + 1 := by
  rw [h.val_e_a, h.val_e_b]
  exact h.succ

/-- The arc of the corner dart `x` is a side of the triangle. -/
theorem edgeOf_mem (_h : IsLeePosition D D' a b c x y z e r) :
    D.edgeOf x ∈ innerEdges D x y z :=
  ⟨x, ⟨(0, 0), by decide, by simp [chart, corner]⟩, rfl⟩

/-- The arc of the first corner dart of the triangle of the second diagram is a side of that
triangle. -/
theorem edgeOf_mem' (_h : IsLeePosition D D' a b c x y z e r) :
    D'.edgeOf (dartEquiv e r (D.opp x)) ∈ innerEdges D' (dartEquiv e r (D.opp x))
      (dartEquiv e r (D.opp y)) (dartEquiv e r (D.opp z)) :=
  ⟨_, ⟨(0, 0), by decide, by simp [chart, corner]⟩, rfl⟩

/-- **The enhanced states left over in Lee's position correspond.**  The enhanced states that
the matchings of the two triangles leave over correspond bijectively, each to its partner:
corresponding enhanced states lie over the same state when `c` is resolved by `0` and over
states that differ by the exchange of the resolutions of `a` and `b` when `c` is resolved by
`1`, and they have the same bidegree. -/
theorem exists_partnerEquiv (h : IsLeePosition D D' a b c x y z e r) :
    ∃ β : {S : EnhancedState D // RestState b a c false S.state} ≃
        {S' : EnhancedState D' // RestState (e b) (e a) (e c) false S'.state},
      (∀ S k, (β S).1.state (e k) =
        S.1.state (if S.1.state c = true then Equiv.swap a b k else k)) ∧
      (∀ S, (β S).1.height = S.1.height ∧ (β S).1.qDegree = S.1.qDegree) ∧
      (∀ S, ∃ X : Gen (pullCirc e D'.Circle),
        Partner (outerEdge D x y z) (flipOuterEdge (dartEquiv e r) h.loops.symm) D.circleOf
          (pullCircle e D'.circleOf) b a c false (EnhancedState.equivSigma D S.1) X ∧
          (β S).1 = (EnhancedState.equivSigma D').symm (push e D'.Circle X)) ∧
      ∀ (w : Gen D.Circle) (hw : RestState b a c false w.1) (X : Gen (pullCirc e D'.Circle)),
        Partner (outerEdge D x y z) (flipOuterEdge (dartEquiv e r) h.loops.symm) D.circleOf
          (pullCircle e D'.circleOf) b a c false w X →
          (β ⟨(EnhancedState.equivSigma D).symm w, hw⟩).1 =
            (EnhancedState.equivSigma D').symm (push e D'.Circle X) := by
  obtain ⟨β, hβ, hβ'⟩ := exists_partner_enhancedState h.isTrianglePair
  refine ⟨β, fun S k => ?_, fun S => ?_, hβ, hβ'⟩
  · obtain ⟨X, hX, hXe⟩ := hβ S
    have e1 : (β S).1.state (e k) = (push e D'.Circle X).1 (e k) := by
      rw [hXe]
      rfl
    rw [e1]
    by_cases hc : S.1.state c = true
    · have h3 : (EnhancedState.equivSigma D S.1).1 c ≠ false := fun h0 => by
        have : S.1.state c = false := h0
        rw [hc] at this
        exact Bool.noConfusion this
      rw [if_pos hc, hX.push_apply_of_ne h3, Equiv.swap_comm]
      rfl
    · have h3 : (EnhancedState.equivSigma D S.1).1 c = false := by
        show S.1.state c = false
        exact Bool.eq_false_iff.2 hc
      rw [if_neg hc, hX.push_apply_of_eq h3]
      rfl
  · obtain ⟨X, hX, hXe⟩ := hβ S
    refine ⟨?_, ?_⟩
    · rw [height_eq_cube, hXe, Equiv.apply_symm_apply, hX.height_push]
      rfl
    · rw [qDegree_eq_cube, hXe, Equiv.apply_symm_apply,
        hX.qDegree_push D.circleOf_surjective D'.circleOf_surjective, qDegree_eq_cube]

end IsLeePosition

end LeePartner

section LeeLabels

variable {D D' : PD} {a b c : D.Crossing} {x y z : D.Dart} {e : D.Crossing ≃ D'.Crossing}
  {r : D.Crossing → ZMod 4}

namespace IsLeePosition

/-- A dart that is not a corner dart of the triangle and whose arc does not end at a corner dart
is not on a side of the triangle. -/
theorem not_isInner (h : IsLeePosition D D' a b c x y z e r) {u : D.Dart} (h1 : u ≠ x)
    (h2 : u ≠ y) (h3 : u ≠ z) (h4 : D.edge u ≠ x) (h5 : D.edge u ≠ y) (h6 : D.edge u ≠ z) :
    ¬ IsInner x y z u := by
  rintro ⟨⟨k, j⟩, hj, rfl⟩
  have key : ∀ (k : Fin 3) (j : ZMod 4), LDart.inner (k, j) = true → j = 0 ∨ j = 1 := by decide
  rcases key k j hj with rfl | rfl
  · fin_cases k
    · exact h1 (by simp [chart, corner])
    · exact h2 (by simp [chart, corner])
    · exact h3 (by simp [chart, corner])
  · fin_cases k
    · exact h5 h.edge_x
    · exact h6 h.edge_y
    · exact h4 h.edge_z

/-- **Partners have the same labels outside the triangle.**  The enhanced state of the second
diagram given by the partner of the generator of an enhanced state `S` of the first labels the
circle through the image of a dart `u` off the sides of the triangle as `S` labels the circle
through `u`. -/
theorem labelAt_inl_of_partner (h : IsLeePosition D D' a b c x y z e r) {S : EnhancedState D}
    {X : Gen (pullCirc e D'.Circle)}
    (hX : Partner (outerEdge D x y z) (flipOuterEdge (dartEquiv e r) h.loops.symm) D.circleOf
      (pullCircle e D'.circleOf) b a c false (EnhancedState.equivSigma D S) X)
    {u : D.Dart} (h1 : u ≠ x) (h2 : u ≠ y) (h3 : u ≠ z) (h4 : D.edge u ≠ x)
    (h5 : D.edge u ≠ y) (h6 : D.edge u ≠ z) :
    ((EnhancedState.equivSigma D').symm (push e D'.Circle X)).labelAt
        (Sum.inl (dartEquiv e r (D.trianglePerm x y z u))) = S.labelAt (Sum.inl u) :=
  hX.1.2 (Sum.inl ⟨u, h.not_isInner h1 h2 h3 h4 h5 h6⟩)

/-- **Partners have the same labels on the components without crossings.** -/
theorem labelAt_inr_of_partner (h : IsLeePosition D D' a b c x y z e r) {S : EnhancedState D}
    {X : Gen (pullCirc e D'.Circle)}
    (hX : Partner (outerEdge D x y z) (flipOuterEdge (dartEquiv e r) h.loops.symm) D.circleOf
      (pullCircle e D'.circleOf) b a c false (EnhancedState.equivSigma D S) X)
    (l : Fin D.loops) (l' : Fin D'.loops) (hl : (l' : ℕ) = l) :
    ((EnhancedState.equivSigma D').symm (push e D'.Circle X)).labelAt (Sum.inr l') =
      S.labelAt (Sum.inr l) := by
  have e1 : l' = Fin.cast h.loops.symm l := Fin.ext hl
  rw [e1]
  exact hX.1.2 (Sum.inr l)

end IsLeePosition

end LeeLabels

end KhovanovR3
