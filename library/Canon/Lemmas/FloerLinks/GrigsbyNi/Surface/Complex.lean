/-
Lemmas only: surfaces of signed lattice squares with all vertices on their boundary curve.
-/
import Canon.Lemmas.FloerLinks.Detection.Refinement.Curve
import Canon.Lemmas.FloerLinks.GrigsbyNi.Surface.LevelSurface

/-!
# Complexes of squares along a curve

A *square complex* is a surface of signed squares bounded by a lattice curve through all their
vertices.  The four corners of a square are numbered along its oriented boundary, so each of its
sides has the sign one; a side is on the curve or is a side of one other square, in the opposite
direction.

In the lattice refined three times the surface shrinks to the squares one step inside, joined
across every inner side by a band of width one.  Its boundary, the *rim*, runs through the inner
points of the corners and turns across every inner side at the points one step from its ends.

## Main definitions

* `FloerLinks.GrigsbyNi.SquareComplex`, `SquareComplex.corner`, `SquareComplex.partner`
* `FloerLinks.GrigsbyNi.SquareComplex.rim`, `SquareComplex.rimNext`: the rim.
* `FloerLinks.GrigsbyNi.IsLevelSurface.complex`: the first level of a state, all vertices
  being on the curve.

## Main results

* `FloerLinks.GrigsbyNi.SquareComplex.isCurve_rim`: the rim is a curve.
* `FloerLinks.GrigsbyNi.SquareComplex.card_closed`: the sides on the curve are as many as its
  vertices.
-/

open Grid.Cubical

namespace FloerLinks.GrigsbyNi

open FloerLinks.Detection

/-- Signed squares forming a surface bounded by a curve through all their vertices. -/
structure SquareComplex (κ : Type*) where
  /-- The squares. -/
  sq : κ → Square
  /-- Their signs. -/
  sgn : κ → ℤˣ
  /-- The vertices of the curve. -/
  S : Finset Vertex
  /-- Its successor. -/
  next : Equiv.Perm Vertex
  /-- The squares are different. -/
  injective : Function.Injective sq
  /-- The curve is one. -/
  curve : IsCurve S next
  /-- Every vertex of a square is on the curve. -/
  mem : ∀ t, squareVertices (sq t) ⊆ S
  /-- An edge of the curve has one square, along it. -/
  one : ∀ x y, curveChain S next x y ≠ 0 → ∃ t, edgeSign sq sgn t x y = curveChain S next x y ∧
    ∀ r, edgeSign sq sgn r x y ≠ 0 → r = t
  /-- An edge off the curve has none or two, of opposite signs. -/
  two : ∀ x y t, curveChain S next x y = 0 → edgeSign sq sgn t x y ≠ 0 →
    ∃ r, r ≠ t ∧ edgeSign sq sgn r x y = -edgeSign sq sgn t x y ∧
      ∀ e, edgeSign sq sgn e x y ≠ 0 → e = t ∨ e = r
  /-- The squares at a vertex hold no loop. -/
  loopFree : ∀ (v : Vertex) (B : Finset κ), B.Nonempty → (∀ t ∈ B, v ∈ squareVertices (sq t)) →
    ∃ t ∈ B, ∃ w, (sq t).boundary v w ≠ 0 ∧ ∀ r ∈ B, (sq r).boundary v w ≠ 0 → r = t

/-- The corners of a signed square along its oriented boundary, from the lowest vertex. -/
def signedCorner (s : Square) (τ : ℤˣ) : Fin 4 → Vertex :=
  if τ = 1 then ![s.base, s.middle₁, s.top, s.middle₂] else ![s.base, s.middle₂, s.top, s.middle₁]

/-- A signed square runs once along each of its sides. -/
theorem sign_mul_boundary_signedCorner (s : Square) (τ : ℤˣ) (k : Fin 4) :
    (τ : ℤ) * s.boundary (signedCorner s τ k) (signedCorner s τ (k + 1)) = 1 := by
  obtain ⟨⟨x, y, z⟩, p⟩ := s
  rcases Int.units_eq_one_or τ with rfl | rfl <;> fin_cases k <;> cases p <;>
    simp [signedCorner, Square.boundary, edgeChain, Square.middle₁, Square.middle₂, Square.top,
      Vertex.ext_iff]

/-- The oriented boundary of a signed square consists of its four sides. -/
theorem exists_side_of_sign_mul_boundary_eq_one {s : Square} {τ : ℤˣ} {u v : Vertex}
    (h : (τ : ℤ) * s.boundary u v = 1) :
    ∃ k, u = signedCorner s τ k ∧ v = signedCorner s τ (k + 1) := by
  have hne : s.boundary u v ≠ 0 := fun e => by simp [e] at h
  have hside : (u = s.base ∧ v = s.middle₁) ∨ (u = s.middle₁ ∧ v = s.top) ∨
      (u = s.top ∧ v = s.middle₂) ∨ (u = s.middle₂ ∧ v = s.base) ∨
      (v = s.base ∧ u = s.middle₁) ∨ (v = s.middle₁ ∧ u = s.top) ∨
      (v = s.top ∧ u = s.middle₂) ∨ (v = s.middle₂ ∧ u = s.base) := by
    by_contra hc
    simp only [not_or] at hc
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := hc
    rw [and_comm] at h₅ h₆ h₇ h₈
    exact hne (by simp [Square.boundary, edgeChain, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈])
  obtain ⟨⟨x, y, z⟩, p⟩ := s
  rcases Int.units_eq_one_or τ with rfl | rfl <;>
    rcases hside with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    cases p <;> revert h <;>
    simp [signedCorner, Square.boundary, edgeChain, Square.middle₁, Square.middle₂, Square.top,
      Vertex.ext_iff, Fin.exists_fin_succ]

/-- Opposite sides of a square are equal. -/
theorem signedCorner_add_two (s : Square) (τ : ℤˣ) (k : Fin 4) :
    (signedCorner s τ (k + 2)).x + (signedCorner s τ k).x =
        (signedCorner s τ (k + 1)).x + (signedCorner s τ (k + 3)).x ∧
      (signedCorner s τ (k + 2)).y + (signedCorner s τ k).y =
        (signedCorner s τ (k + 1)).y + (signedCorner s τ (k + 3)).y ∧
      (signedCorner s τ (k + 2)).z + (signedCorner s τ k).z =
        (signedCorner s τ (k + 1)).z + (signedCorner s τ (k + 3)).z := by
  obtain ⟨⟨x, y, z⟩, p⟩ := s
  rcases Int.units_eq_one_or τ with rfl | rfl <;> fin_cases k <;> cases p <;>
    simp [signedCorner, Square.middle₁, Square.middle₂, Square.top] <;> omega

/-- Neighbouring corners are neighbours. -/
theorem adjacent_signedCorner (s : Square) (τ : ℤˣ) (k : Fin 4) :
    Adjacent (signedCorner s τ k) (signedCorner s τ (k + 1)) := by
  obtain ⟨⟨x, y, z⟩, p⟩ := s
  rcases Int.units_eq_one_or τ with rfl | rfl <;> fin_cases k <;> cases p <;>
    simp [signedCorner, Adjacent, Square.middle₁, Square.middle₂, Square.top]

/-- The sum of a corner and its two neighbours: three times the corner and a step into the square
along both sides. -/
def innerPoint (s : Square) (τ : ℤˣ) (k : Fin 4) : Vertex :=
  ⟨(signedCorner s τ k).x + (signedCorner s τ (k + 1)).x + (signedCorner s τ (k + 3)).x,
    (signedCorner s τ k).y + (signedCorner s τ (k + 1)).y + (signedCorner s τ (k + 3)).y,
    (signedCorner s τ k).z + (signedCorner s τ (k + 1)).z + (signedCorner s τ (k + 3)).z⟩

/-- The square around a point of the lattice refined three times that lies inside one. -/
def cellSquare (w : Vertex) : Square :=
  ⟨⟨w.x / 3, w.y / 3, w.z / 3⟩,
    if w.z % 3 = 0 then .xy else if w.y % 3 = 0 then .xz else .yz⟩

/-- The square around an inner point of a corner is its square. -/
theorem cellSquare_innerPoint (s : Square) (τ : ℤˣ) (k : Fin 4) :
    cellSquare (innerPoint s τ k) = s := by
  obtain ⟨⟨x, y, z⟩, p⟩ := s
  rcases Int.units_eq_one_or τ with rfl | rfl <;> fin_cases k <;> cases p <;>
    simp [cellSquare, innerPoint, signedCorner, Square.middle₁, Square.middle₂, Square.top,
      Square.ext_iff, Vertex.ext_iff] <;> (repeat' constructor) <;> first | omega | split_ifs <;>
    first | rfl | omega

/-- The inner points of the four corners are different. -/
theorem innerPoint_injective (s : Square) (τ : ℤˣ) : Function.Injective (innerPoint s τ) := by
  obtain ⟨⟨x, y, z⟩, p⟩ := s
  rcases Int.units_eq_one_or τ with rfl | rfl <;> intro a b <;> fin_cases a <;> fin_cases b <;>
    cases p <;>
    simp [innerPoint, signedCorner, Square.middle₁, Square.middle₂, Square.top, Vertex.ext_iff] <;>
    omega

/-- A point inside a square is on no edge. -/
theorem innerPoint_ne (s : Square) (τ : ℤˣ) (k : Fin 4) {a b : Vertex} (h : Adjacent a b) :
    innerPoint s τ k ≠ ⟨a.x + b.x + a.x, a.y + b.y + a.y, a.z + b.z + a.z⟩ := by
  obtain ⟨⟨x, y, z⟩, p⟩ := s
  unfold Adjacent at h
  intro e
  simp only [Vertex.ext_iff] at e
  rcases Int.units_eq_one_or τ with rfl | rfl <;> fin_cases k <;> cases p <;>
    simp [innerPoint, signedCorner, Square.middle₁, Square.middle₂, Square.top] at e <;> omega

/-- A point one step from the first end of an edge determines it. -/
theorem eq_of_third_eq {a b a' b' : Vertex} (h : Adjacent a b) (h' : Adjacent a' b')
    (e : (⟨a.x + b.x + a.x, a.y + b.y + a.y, a.z + b.z + a.z⟩ : Vertex) =
      ⟨a'.x + b'.x + a'.x, a'.y + b'.y + a'.y, a'.z + b'.z + a'.z⟩) : a = a' ∧ b = b' := by
  unfold Adjacent at h h'
  simp only [Vertex.ext_iff] at e ⊢
  omega

/-- The corners are the vertices. -/
theorem signedCorner_injective (s : Square) (τ : ℤˣ) : Function.Injective (signedCorner s τ) := by
  obtain ⟨⟨x, y, z⟩, p⟩ := s
  rcases Int.units_eq_one_or τ with rfl | rfl <;> intro a b <;> fin_cases a <;> fin_cases b <;>
    cases p <;>
    simp [signedCorner, Square.middle₁, Square.middle₂, Square.top, Vertex.ext_iff]

/-- A corner is a vertex of the square. -/
theorem mem_squareVertices_signedCorner (s : Square) (τ : ℤˣ) (k : Fin 4) :
    signedCorner s τ k ∈ squareVertices s := by
  rcases Int.units_eq_one_or τ with rfl | rfl <;> fin_cases k <;>
    simp [signedCorner, mem_squareVertices]

/-- Every vertex of a square is one of its corners. -/
theorem exists_signedCorner_eq {s : Square} {τ : ℤˣ} {v : Vertex} (h : v ∈ squareVertices s) :
    ∃ k, signedCorner s τ k = v := by
  rcases Int.units_eq_one_or τ with rfl | rfl <;>
    rcases mem_squareVertices.1 h with rfl | rfl | rfl | rfl <;>
    simp [signedCorner, Fin.exists_fin_succ]

namespace SquareComplex

variable {κ : Type*} (C : SquareComplex κ)

/-- The corner `k` of the square `t` along its oriented boundary. -/
def corner (t : κ) (k : Fin 4) : Vertex := signedCorner (C.sq t) (C.sgn t) k

/-- A side has the sign one. -/
theorem edgeSign_side (t : κ) (k : Fin 4) :
    edgeSign C.sq C.sgn t (C.corner t k) (C.corner t (k + 1)) = 1 :=
  sign_mul_boundary_signedCorner _ _ k

/-- An edge with the sign one is a side. -/
theorem exists_side {t : κ} {u v : Vertex} (h : edgeSign C.sq C.sgn t u v = 1) :
    ∃ k, u = C.corner t k ∧ v = C.corner t (k + 1) :=
  exists_side_of_sign_mul_boundary_eq_one h

/-- The corners lie on the curve. -/
theorem corner_mem (t : κ) (k : Fin 4) : C.corner t k ∈ C.S :=
  C.mem t (mem_squareVertices_signedCorner _ _ k)

/-- The corners of one square are different. -/
theorem corner_injective (t : κ) : Function.Injective (C.corner t) := signedCorner_injective _ _

/-- The side `k` of the square `t` is off the curve. -/
def IsInner (t : κ) (k : Fin 4) : Prop :=
  curveChain C.S C.next (C.corner t k) (C.corner t (k + 1)) = 0

instance (t : κ) (k : Fin 4) : Decidable (C.IsInner t k) := inferInstanceAs (Decidable (_ = _))

/-- A side on the curve runs along it. -/
theorem next_corner {t : κ} {k : Fin 4} (h : ¬C.IsInner t k) :
    C.next (C.corner t k) = C.corner t (k + 1) := by
  obtain ⟨r, hr, huniq⟩ := C.one _ _ h
  have hrt : t = r := huniq t (by simp [C.edgeSign_side])
  rw [← hrt, C.edgeSign_side, curveChain] at hr
  by_contra hne
  rw [if_neg fun e => hne e.2] at hr
  split_ifs at hr <;> simp at hr

/-- Only one square has a given side. -/
theorem eq_of_side_eq {t r : κ} {k l : Fin 4} (h₁ : C.corner t k = C.corner r l)
    (h₂ : C.corner t (k + 1) = C.corner r (l + 1)) : t = r ∧ k = l := by
  have hr := C.edgeSign_side r l
  rw [← h₁, ← h₂] at hr
  have ht := C.edgeSign_side t k
  suffices t = r by
    subst this
    exact ⟨rfl, C.corner_injective t h₁⟩
  by_cases hc : C.IsInner t k
  · obtain ⟨e, -, hee, huniq⟩ := C.two _ _ t hc (by rw [ht]; norm_num)
    rcases huniq r (by rw [hr]; norm_num) with h | h
    · exact h.symm
    · rw [← h, hr, ht] at hee; norm_num at hee
  · obtain ⟨e, -, huniq⟩ := C.one _ _ hc
    exact (huniq t (by rw [ht]; norm_num)).trans (huniq r (by rw [hr]; norm_num)).symm

/-- An inner side is a side of another square, backwards. -/
theorem exists_partner {t : κ} {k : Fin 4} (h : C.IsInner t k) :
    ∃ p : κ × Fin 4, p.1 ≠ t ∧ C.corner p.1 p.2 = C.corner t (k + 1) ∧
      C.corner p.1 (p.2 + 1) = C.corner t k := by
  obtain ⟨r, hrt, hrs, -⟩ := C.two _ _ t h (by rw [C.edgeSign_side]; norm_num)
  rw [C.edgeSign_side] at hrs
  obtain ⟨l, h₁, h₂⟩ := C.exists_side (t := r) (u := C.corner t (k + 1)) (v := C.corner t k)
    (by rw [edgeSign_swap, hrs]; norm_num)
  exact ⟨(r, l), hrt, h₁.symm, h₂.symm⟩

open Classical in
/-- The square and side across an inner side. -/
noncomputable def partner (t : κ) (k : Fin 4) : κ × Fin 4 :=
  if h : C.IsInner t k then (C.exists_partner h).choose else (t, k)

/-- The side across runs backwards along the side, in another square. -/
theorem partner_spec {t : κ} {k : Fin 4} (h : C.IsInner t k) :
    (C.partner t k).1 ≠ t ∧ C.corner (C.partner t k).1 (C.partner t k).2 = C.corner t (k + 1) ∧
      C.corner (C.partner t k).1 ((C.partner t k).2 + 1) = C.corner t k := by
  rw [partner, dif_pos h]
  exact (C.exists_partner h).choose_spec

/-- The side across is inner. -/
theorem isInner_partner {t : κ} {k : Fin 4} (h : C.IsInner t k) :
    C.IsInner (C.partner t k).1 (C.partner t k).2 := by
  obtain ⟨-, h₁, h₂⟩ := C.partner_spec h
  rw [IsInner, h₁, h₂, curveChain_swap C.S C.next (C.corner t k), h, neg_zero]

/-- The side across the side across is the side. -/
theorem partner_partner {t : κ} {k : Fin 4} (h : C.IsInner t k) :
    C.partner (C.partner t k).1 (C.partner t k).2 = (t, k) := by
  obtain ⟨-, h₁, h₂⟩ := C.partner_spec h
  obtain ⟨-, e₁, e₂⟩ := C.partner_spec (C.isInner_partner h)
  obtain ⟨f₁, f₂⟩ := C.eq_of_side_eq (e₁.trans h₂) (e₂.trans h₁)
  exact Prod.ext f₁ f₂

/-- The states of the rim: the inner point of a corner, or the point after it across an inner
side. -/
def RimState : Type _ := {p : κ × Fin 4 × Bool // p.2.2 = true → C.IsInner p.1 p.2.1}

instance [Finite κ] : Finite C.RimState := inferInstanceAs (Finite {_p // _})

/-- The point of a state in the lattice refined three times: `3c + i + j` at a corner `c` with the
sides `i` and `j`, and `3c + i` across the side `i`. -/
def rimPoint (p : C.RimState) : Vertex :=
  let a := C.corner p.1.1 p.1.2.1
  let b := C.corner p.1.1 (p.1.2.1 + 1)
  let c := if p.1.2.2 then a else C.corner p.1.1 (p.1.2.1 + 3)
  ⟨a.x + b.x + c.x, a.y + b.y + c.y, a.z + b.z + c.z⟩

/-- The next state of the rim. -/
noncomputable def rimStep (p : C.RimState) : C.RimState :=
  if h : p.1.2.2 = true then
    ⟨((C.partner p.1.1 p.1.2.1).1, (C.partner p.1.1 p.1.2.1).2 + 1, false), by simp⟩
  else if hi : C.IsInner p.1.1 p.1.2.1 then ⟨(p.1.1, p.1.2.1, true), fun _ => hi⟩
  else ⟨(p.1.1, p.1.2.1 + 1, false), by simp⟩

/-- Two steps of a rim never go back. -/
theorem rimStep_rimStep_ne (p : C.RimState) : C.rimStep (C.rimStep p) ≠ p := by
  obtain ⟨⟨t, k, b⟩, hb⟩ := p
  intro e
  cases b
  · by_cases hi : C.IsInner t k
    · have := congrArg (fun q : C.RimState => q.1.1) e
      simp [rimStep, hi] at this
      exact (C.partner_spec hi).1 this
    · by_cases hi' : C.IsInner t (k + 1)
      · have := congrArg (fun q : C.RimState => q.1.2.2) e
        simp [rimStep, hi, hi'] at this
      · have := congrArg (fun q : C.RimState => q.1.2.1) e
        simp [rimStep, hi, hi'] at this
        revert this
        fin_cases k <;> decide
  · by_cases hi' : C.IsInner (C.partner t k).1 ((C.partner t k).2 + 1)
    · have := congrArg (fun q : C.RimState => q.1.1) e
      simp [rimStep, hi'] at this
      exact (C.partner_spec (hb rfl)).1 this
    · have := congrArg (fun q : C.RimState => q.1.2.2) e
      simp [rimStep, hi'] at this

/-- Different states have different successors. -/
theorem rimStep_injective : Function.Injective C.rimStep := by
  rintro ⟨⟨t, k, b⟩, hb⟩ ⟨⟨t', k', b'⟩, hb'⟩ e
  replace e := congrArg Subtype.val e
  refine Subtype.ext ?_
  have cross : ∀ t k t' k', C.IsInner t k → ¬C.IsInner t' k' →
      ((C.partner t k).1, (C.partner t k).2 + 1, false) ≠ (t', k' + 1, false) := by
    intro t k t' k' hi hi' e
    simp only [Prod.mk.injEq, add_left_inj, and_true] at e
    exact hi' (e.1 ▸ e.2 ▸ C.isInner_partner hi)
  cases b <;> cases b'
  · by_cases hi : C.IsInner t k <;> by_cases hi' : C.IsInner t' k' <;>
      simp [rimStep, hi, hi'] at e ⊢ <;> exact e
  · by_cases hi : C.IsInner t k
    · simp [rimStep, hi] at e
    · simp [rimStep, hi] at e
      exact absurd (by simp [e.1, e.2]) (cross t' k' t k (hb' rfl) hi)
  · by_cases hi : C.IsInner t' k'
    · simp [rimStep, hi] at e
    · simp [rimStep, hi] at e
      exact absurd (by simp [e.1, e.2]) (cross t k t' k' (hb rfl) hi)
  · simp [rimStep] at e
    have h : C.partner t k = C.partner t' k' := Prod.ext e.1 e.2
    have h₁ := C.partner_partner (hb rfl)
    rw [h, C.partner_partner (hb' rfl)] at h₁
    simp only [Prod.mk.injEq] at h₁
    simp [h₁.1, h₁.2]

/-- The point of a state at a corner. -/
theorem rimPoint_false (t : κ) (k : Fin 4) (h) :
    C.rimPoint ⟨(t, k, false), h⟩ = innerPoint (C.sq t) (C.sgn t) k := by
  simp [rimPoint, innerPoint, corner]

/-- The point of a state across an inner side. -/
theorem rimPoint_true (t : κ) (k : Fin 4) (h) :
    C.rimPoint ⟨(t, k, true), h⟩ =
      ⟨(C.corner t k).x + (C.corner t (k + 1)).x + (C.corner t k).x,
        (C.corner t k).y + (C.corner t (k + 1)).y + (C.corner t k).y,
        (C.corner t k).z + (C.corner t (k + 1)).z + (C.corner t k).z⟩ := by
  simp [rimPoint]

/-- The points of different states are different. -/
theorem rimPoint_injective : Function.Injective C.rimPoint := by
  rintro ⟨⟨t, k, b⟩, hb⟩ ⟨⟨t', k', b'⟩, hb'⟩ e
  have hadj : ∀ t k, Adjacent (C.corner t k) (C.corner t (k + 1)) :=
    fun t k => adjacent_signedCorner _ _ k
  cases b <;> cases b'
  · rw [C.rimPoint_false, C.rimPoint_false] at e
    obtain rfl := C.injective
      ((cellSquare_innerPoint _ _ _).symm.trans ((congrArg cellSquare e).trans
        (cellSquare_innerPoint _ _ _)))
    obtain rfl := innerPoint_injective _ _ e
    rfl
  · rw [C.rimPoint_false, C.rimPoint_true] at e
    exact absurd e (innerPoint_ne _ _ _ (hadj _ _))
  · rw [C.rimPoint_false, C.rimPoint_true] at e
    exact absurd e.symm (innerPoint_ne _ _ _ (hadj _ _))
  · rw [C.rimPoint_true, C.rimPoint_true] at e
    obtain ⟨e₁, e₂⟩ := eq_of_third_eq (hadj _ _) (hadj _ _) e
    obtain ⟨rfl, rfl⟩ := C.eq_of_side_eq e₁ e₂
    rfl

/-- Consecutive points of the rim are neighbours. -/
theorem adjacent_rimPoint (p : C.RimState) :
    Adjacent (C.rimPoint p) (C.rimPoint (C.rimStep p)) := by
  obtain ⟨⟨t, k, b⟩, hb⟩ := p
  have hadj : ∀ t k, Adjacent (C.corner t k) (C.corner t (k + 1)) :=
    fun t k => adjacent_signedCorner _ _ k
  cases b
  · by_cases hi : C.IsInner t k
    · have h := hadj t (k + 3)
      rw [show k + 3 + 1 = k from by rw [add_assoc]; simp] at h
      simp [rimStep, hi, rimPoint, Adjacent] at h ⊢
      omega
    · have h := hadj t k
      have h₂ := signedCorner_add_two (C.sq t) (C.sgn t) k
      have e₁ : k + 1 + 1 = k + 2 := by rw [add_assoc]; rfl
      have e₃ : k + 1 + 3 = k := by rw [add_assoc]; simp
      simp [rimStep, hi, rimPoint, Adjacent, e₁, e₃] at h ⊢
      simp only [show ∀ i, signedCorner (C.sq t) (C.sgn t) i = C.corner t i from fun _ => rfl] at h₂
      omega
  · obtain ⟨-, h₁, h₂⟩ := C.partner_spec (hb rfl)
    rcases hp : C.partner t k with ⟨r, l⟩
    rw [hp] at h₁ h₂
    have e₃ : l + 1 + 3 = l := by rw [add_assoc]; simp
    have h := hadj r (l + 1)
    simp [rimStep, hp, rimPoint, Adjacent, e₃, h₁, h₂] at h ⊢
    omega

variable [Fintype κ]

/-- The vertices of the rim. -/
noncomputable def rim : Finset Vertex := by
  classical
  exact (Set.finite_range C.rimPoint).toFinset

/-- The vertices of the rim are the points of the states. -/
theorem mem_rim {v : Vertex} : v ∈ C.rim ↔ ∃ p, C.rimPoint p = v := by
  simp [rim]

/-- The successor along the rim. -/
noncomputable def rimNext : Equiv.Perm Vertex :=
  Equiv.Perm.viaEmbedding
    (Equiv.ofBijective C.rimStep (Finite.injective_iff_bijective.1 C.rimStep_injective))
    ⟨C.rimPoint, C.rimPoint_injective⟩

/-- The rim follows the steps of the states. -/
theorem rimNext_rimPoint (p : C.RimState) : C.rimNext (C.rimPoint p) = C.rimPoint (C.rimStep p) :=
  Equiv.Perm.viaEmbedding_apply _ ⟨C.rimPoint, C.rimPoint_injective⟩ p

/-- **The rim is a curve.** -/
theorem isCurve_rim : IsCurve C.rim C.rimNext := by
  refine ⟨fun v => ⟨?_, fun hv => ?_⟩, fun v hv => ?_, fun v hv => ?_⟩
  · intro hv
    obtain ⟨p, rfl⟩ := C.mem_rim.1 hv
    exact C.mem_rim.2 ⟨_, (C.rimNext_rimPoint p).symm⟩
  · by_contra hn
    have : C.rimNext v = v := Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ fun ⟨p, e⟩ =>
      hn (C.mem_rim.2 ⟨p, e⟩)
    exact hn (this ▸ hv)
  · obtain ⟨p, rfl⟩ := C.mem_rim.1 hv
    rw [C.rimNext_rimPoint]
    exact C.adjacent_rimPoint p
  · obtain ⟨p, rfl⟩ := C.mem_rim.1 hv
    rw [C.rimNext_rimPoint, C.rimNext_rimPoint]
    exact fun e => C.rimStep_rimStep_ne p (C.rimPoint_injective e)

omit [Fintype κ] in
/-- Every vertex of the curve starts one side on it. -/
theorem existsUnique_closed {v : Vertex} (hv : v ∈ C.S) :
    ∃! p : κ × Fin 4, ¬C.IsInner p.1 p.2 ∧ C.corner p.1 p.2 = v := by
  have hne : C.next (C.next v) ≠ v := C.curve.not_back v hv
  have hc : curveChain C.S C.next v (C.next v) = 1 := by
    simp [curveChain, hv, hne]
  obtain ⟨t, ht, huniq⟩ := C.one v (C.next v) (by omega)
  obtain ⟨k, h₁, h₂⟩ := C.exists_side (ht.trans hc)
  refine ⟨(t, k), ⟨by rw [IsInner, ← h₁, ← h₂, hc]; norm_num, h₁.symm⟩, fun p hp => ?_⟩
  obtain ⟨e₁, e₂⟩ := C.eq_of_side_eq (hp.2.trans h₁)
    (by rw [← C.next_corner hp.1, hp.2, h₂])
  exact Prod.ext e₁ e₂

open Classical in
/-- **The sides on the curve are as many as its vertices.** -/
theorem card_closed :
    (Finset.univ.filter fun p : κ × Fin 4 => ¬C.IsInner p.1 p.2).card = C.S.card := by
  refine Finset.card_bij (fun p _ => C.corner p.1 p.2) (fun p _ => C.corner_mem _ _)
    (fun p hp q hq e => ?_) fun v hv => ?_
  · exact (C.existsUnique_closed (C.corner_mem p.1 p.2)).unique
      ⟨(Finset.mem_filter.1 hp).2, rfl⟩ ⟨(Finset.mem_filter.1 hq).2, e.symm⟩
  · obtain ⟨p, ⟨hp, he⟩, -⟩ := C.existsUnique_closed hv
    exact ⟨p, by simpa using hp, he⟩

end SquareComplex

/-- The squares of level `0` of a state with every vertex on the curve. -/
def IsLevelSurface.complex {ι : Type*} {sq : ι → Square} {b : TongueState ι}
    (h : IsLevelSurface sq b) (hsq : Function.Injective sq) (hc : IsCurve b.S b.next)
    (hall : ∀ t, b.lev t = 0 → squareVertices (sq t) ⊆ b.S) :
    SquareComplex {t // b.lev t = 0} where
  sq t := sq t
  sgn t := b.τ t
  S := b.S
  next := b.next
  injective := hsq.comp Subtype.val_injective
  curve := hc
  mem t := hall t t.2
  one x y hxy := by
    obtain ⟨t, ht, hts, huniq⟩ := h.one x y hxy
    exact ⟨⟨t, ht⟩, hts, fun r hr => Subtype.ext (huniq r r.2 hr)⟩
  two x y t hxy ht := by
    obtain ⟨r, hrt, hr, hrs, huniq⟩ := h.two x y t hxy t.2 ht
    exact ⟨⟨r, hr⟩, fun e => hrt (congrArg Subtype.val e), hrs,
      fun e he => (huniq e e.2 he).imp Subtype.ext Subtype.ext⟩
  loopFree v B hB hv := by
    classical
    obtain ⟨t, ht⟩ := id hB
    obtain ⟨s, hs, w, hw, huniq⟩ := h.loopFree v (B.image Subtype.val) (hB.image _)
      (fun r hr => by
        obtain ⟨r, hr', rfl⟩ := Finset.mem_image.1 hr
        exact ⟨r.2, hv r hr'⟩) (.inl (hall t t.2 (hv t ht)))
    obtain ⟨s, hs', rfl⟩ := Finset.mem_image.1 hs
    exact ⟨s, hs', w, hw, fun r hr hrw =>
      Subtype.ext (huniq r (Finset.mem_image_of_mem _ hr) hrw)⟩

end FloerLinks.GrigsbyNi
