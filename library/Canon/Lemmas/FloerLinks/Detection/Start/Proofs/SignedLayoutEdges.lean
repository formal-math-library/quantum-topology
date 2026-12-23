/-
Lemmas only: the boundary squares of a two-sided set of cubes at an edge, with signs.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.RefineBalanced
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.LayeredSigns
import Canon.Lemmas.FloerLinks.Detection.Tongue.BothSigns
import Canon.Lemmas.FloerLinks.Detection.Tongue.Sector

/-!
# The squares of a two-sided interface at an edge

A two-sided set of cubes has no pinch, so an edge of its boundary squares has exactly two of them.
In the layout of signed boundary squares these enter the edge with opposite values if they have
one sign and with one value if they have two.

## Main definitions

* `FloerLinks.Lattice.signedValue`: the value of a signed boundary square on an edge.

## Main results

* `FloerLinks.Lattice.IsTwoSided.exists_other_face`: the other square at an edge.
-/

open Grid.Cubical
open FloerLinks.Detection (outerFaces mem_outerFaces coboundary edgeCube edgeSquare sidePlane
  backStep cubeOn_edgeSquare orientation_mul_boundary_edgeSquare exists_edgeSquare faceEdgeSign
  exists_axis_of_adjacent adjacent_of_boundary_ne_zero boundary_swap boundary_octantFace_edgeEnd
  coboundary_indicator_eq)

namespace FloerLinks.Lattice

variable {P : Finset Vertex} {σ : Square → Bool} {v w : Vertex} {o : Octant} {p : Plane}

/-- An octant reaches a boundary square exactly where membership changes. -/
theorem isExposed_outerFaces_iff :
    IsExposed (↑(outerFaces P) : Set Square) v o p ↔
      ¬(octantCube v (o.flip p) ∈ P ↔ octantCube v o ∈ P) := by
  rw [IsExposed, Finset.mem_coe, mem_outerFaces, ← cubeOn_octantFace v o p,
    ← cubeOn_octantFace_not v o p]
  cases o.side p <;> simp only [Bool.not_true, Bool.not_false]
  exact not_congr Iff.comm

/-- The value of a signed boundary square on an edge. -/
def signedValue (P : Finset Vertex) (σ : Square → Bool) (s : Square) (u v : Vertex) : ℤ :=
  ((signedLayout P σ).orientation s : ℤ) * s.boundary u v

/-- The value is turned round with the edge. -/
theorem signedValue_swap (s : Square) (u v : Vertex) :
    signedValue P σ s v u = -signedValue P σ s u v := by
  rw [signedValue, signedValue, boundary_swap, mul_neg]

/-- The sign of a boundary square is the change of the side that shows it as the positive one. -/
theorem orientation_signedLayout {s : Square} (hs : s ∈ outerFaces P) :
    ((signedLayout P σ).orientation s : ℤ) =
      coboundary (fun c => if (σ s).xor (decide (c ∈ P)) then 1 else 0) s := by
  have h := mem_outerFaces.1 hs
  refine (coboundary_indicator_eq ?_ ?_).symm <;>
    rw [Layout.negSide_orientation] <;>
    have hn : (signedLayout P σ).neg s = (σ s == decide (s.cubeOn true ∈ P)) := rfl <;>
    revert hn <;> generalize (signedLayout P σ).neg s = n <;> intro hn <;> subst hn <;>
    cases σ s <;> by_cases ht : s.cubeOn true ∈ P <;> simp_all

/-- The cubes round an edge are cubes of octants at its first end. -/
theorem exists_octant_edgeCube (q : Plane) (a : Vertex) (i j : Bool) :
    ∃ o : Octant, octantCube a o = edgeCube q a i j ∧ o.side (sidePlane q true) = !i ∧
      octantCube a (o.flip (sidePlane q true)) = edgeCube q a (!i) j := by
  refine ⟨(if i then (fun o => Octant.flip o (sidePlane q true)) else id)
    ((if j then (fun o => Octant.flip o (sidePlane q false)) else id) (true, true, true)), ?_⟩
  obtain ⟨x, y, z⟩ := a
  cases q <;> cases i <;> cases j <;>
    simp [octantCube, edgeCube, backStep, sidePlane, Plane.normal, Octant.flip, Octant.side]

/-- Round an edge a two-sided set has no pinch. -/
theorem IsTwoSided.no_pinch (h : IsTwoSided P) (q : Plane) (a : Vertex)
    (h₁ : edgeCube q a false false ∈ P ↔ edgeCube q a true true ∈ P)
    (h₂ : edgeCube q a false true ∈ P ↔ edgeCube q a true false ∈ P) :
    edgeCube q a false false ∈ P ↔ edgeCube q a false true ∈ P := by
  by_contra hne
  obtain ⟨o, ho, hos, hof⟩ := exists_octant_edgeCube q a false false
  obtain ⟨o', ho', hos', hof'⟩ := exists_octant_edgeCube q a true true
  have hs : SameSector (↑(outerFaces P) : Set Square) a o o' :=
    (h.sameSector a o o').2 (by rw [ho, ho']; exact h₁)
  have he : IsExposed (↑(outerFaces P) : Set Square) a o (sidePlane q true) := by
    rw [isExposed_outerFaces_iff, ho, hof, Bool.not_false]
    tauto
  have he' : IsExposed (↑(outerFaces P) : Set Square) a o' (sidePlane q true) := by
    rw [isExposed_outerFaces_iff, ho', hof', Bool.not_true]
    tauto
  have := h.acute a o o' _ hs he he'
  simp [hos, hos'] at this

/-- The squares between changing cubes round an edge without pinch come in one pair. -/
theorem exists_other_of_changes : ∀ d₀₀ d₀₁ d₁₀ d₁₁ q b : Bool,
    (d₀₀ = d₁₁ → d₀₁ = d₁₀ → d₀₀ = d₀₁) →
    let d := fun i j : Bool => if i then (if j then d₁₁ else d₁₀) else (if j then d₀₁ else d₀₀)
    let side := fun q b up : Bool => if q then d (!up) b else d b (!up)
    let val := fun q b e : Bool => (if q = b then 1 else -1 : ℤ) *
      ((if e.xor (side q b true) then 1 else 0) - if e.xor (side q b false) then 1 else 0)
    side q b true ≠ side q b false → ∃ q' b', (q', b') ≠ (q, b) ∧
      side q' b' true ≠ side q' b' false ∧
      (∀ q'' b'', side q'' b'' true ≠ side q'' b'' false →
        (q'', b'') = (q, b) ∨ (q'', b'') = (q', b')) ∧
      ∀ e e', val q' b' e' = if e' = e then -val q b e else val q b e := by
  decide +kernel

/-- **The other square at an edge.**  At an edge of a boundary square of a two-sided set there is
exactly one more, with the opposite value if it has the same sign and the same value otherwise. -/
theorem IsTwoSided.exists_other_face (h : IsTwoSided P) (σ : Square → Bool) {s : Square}
    (hs : s ∈ outerFaces P) {u v : Vertex} (hb : s.boundary u v ≠ 0) :
    ∃ s' ∈ outerFaces P, s' ≠ s ∧ s'.boundary u v ≠ 0 ∧
      (∀ r ∈ outerFaces P, r.boundary u v ≠ 0 → r = s ∨ r = s') ∧
      signedValue P σ s' u v =
        if σ s' = σ s then -signedValue P σ s u v else signedValue P σ s u v := by
  have key : ∀ (p : Plane) (a : Vertex), s.boundary a (p.normal.translate a) ≠ 0 →
      ∃ s' ∈ outerFaces P, s' ≠ s ∧ s'.boundary a (p.normal.translate a) ≠ 0 ∧
      (∀ r ∈ outerFaces P, r.boundary a (p.normal.translate a) ≠ 0 → r = s ∨ r = s') ∧
      signedValue P σ s' a (p.normal.translate a) =
        if σ s' = σ s then -signedValue P σ s a (p.normal.translate a)
        else signedValue P σ s a (p.normal.translate a) := by
    intro p a hb
    obtain ⟨q, b, rfl⟩ := exists_edgeSquare hb
    let D := fun i j => decide (edgeCube p a i j ∈ P)
    have hside : ∀ q b up, decide ((edgeSquare p a q b).cubeOn up ∈ P) =
        if q then D (!up) b else D b (!up) := fun q b up => by
      rw [cubeOn_edgeSquare]
      cases q <;> rfl
    have hmem : ∀ q b, edgeSquare p a q b ∈ outerFaces P ↔
        (if q then D (!true) b else D b (!true)) ≠ if q then D (!false) b else D b (!false) :=
      fun q b => by rw [mem_outerFaces, ← hside, ← hside, ne_eq, decide_eq_decide]
    obtain ⟨q', b', hne, hch, honly, hval⟩ := exists_other_of_changes (D false false)
      (D false true) (D true false) (D true true) q b
      (fun e₁ e₂ => decide_eq_decide.2
        (h.no_pinch p a (decide_eq_decide.1 e₁) (decide_eq_decide.1 e₂)))
      (by
        have h' := (hmem q b).1 hs
        revert h'
        cases q <;> cases b <;> exact id)
    have hd : ∀ q b up : Bool, (if q then D (!up) b else D b (!up)) =
        let d := fun i j : Bool => if i then (if j then D true true else D true false)
          else (if j then D false true else D false false)
        if q then d (!up) b else d b (!up) := fun q b up => by
      cases q <;> cases b <;> cases up <;> rfl
    have hvalue : ∀ q b, edgeSquare p a q b ∈ outerFaces P →
        signedValue P σ (edgeSquare p a q b) a (p.normal.translate a) =
          (if q = b then 1 else -1) *
            ((if (σ (edgeSquare p a q b)).xor (if q then D (!true) b else D b (!true))
              then 1 else 0) -
            if (σ (edgeSquare p a q b)).xor (if q then D (!false) b else D b (!false))
              then 1 else 0) := fun q b hm => by
      rw [signedValue, orientation_signedLayout hm, coboundary,
        ← orientation_mul_boundary_edgeSquare p a q b, hside, hside]
      ring
    refine ⟨edgeSquare p a q' b', ?_, fun e => hne ?_, ?_, fun r hr hrb => ?_, ?_⟩
    · rw [hmem, hd, hd]
      exact hch
    · exact FloerLinks.Detection.edgeSquare_injective (a₁ := (q', b')) (a₂ := (q, b)) e
    · rw [boundary_edgeSquare]
      cases p <;> cases q' <;> cases b' <;> simp [sidePlane, Plane.orientation]
    · obtain ⟨q'', b'', rfl⟩ := exists_edgeSquare hrb
      rw [hmem, hd, hd] at hr
      rcases honly q'' b'' hr with e | e <;> simp only [Prod.mk.injEq] at e <;>
        obtain ⟨rfl, rfl⟩ := e <;> simp
    · rw [hvalue q b hs, hvalue q' b' (by rw [hmem, hd, hd]; exact hch), hd, hd q b, hd q' b',
        hd q b]
      exact hval _ _
  obtain ⟨p, rfl | rfl⟩ := exists_axis_of_adjacent (adjacent_of_boundary_ne_zero hb)
  · exact key p u hb
  · obtain ⟨s', hs', hne, hb', honly, hval⟩ := key p v (by rwa [boundary_swap, neg_ne_zero] at hb)
    refine ⟨s', hs', hne, by rwa [boundary_swap, neg_ne_zero],
      fun r hr hrb => honly r hr (by rwa [boundary_swap, neg_ne_zero] at hrb), ?_⟩
    simp only [signedValue_swap _ v (p.normal.translate v), hval]
    split_ifs <;> simp

/-- A square at an edge is a face of an octant at the first end, across from another axis. -/
theorem exists_face_of_boundary {s : Square} (h : s.boundary v w ≠ 0) :
    ∃ (o : Octant) (a : Plane), a ≠ s.plane ∧ octantFace v o s.plane = s ∧ w = edgeEnd v o a := by
  obtain ⟨q, rfl | rfl⟩ := exists_axis_of_adjacent (adjacent_of_boundary_ne_zero h)
  · obtain ⟨k, b, rfl⟩ := exists_edgeSquare h
    refine ⟨edgeOctant q k b, q, ?_, ?_, ?_⟩
    · cases q <;> cases k <;> simp [edgeSquare, sidePlane]
    · exact (edgeSquare_eq_octantFace q v k b).symm
    · obtain ⟨x, y, z⟩ := v
      cases q <;> cases k <;> cases b <;>
        simp [edgeEnd, edgeOctant, sidePlane, Octant.flip, Plane.normal, Vertex.translate]
  · rw [boundary_swap, neg_ne_zero] at h
    obtain ⟨k, b, rfl⟩ := exists_edgeSquare h
    refine ⟨(edgeOctant q k b).flip q, q, ?_, ?_, ?_⟩
    · cases q <;> cases k <;> simp [edgeSquare, sidePlane]
    · obtain ⟨x, y, z⟩ := w
      cases q <;> cases k <;> cases b <;>
        simp [edgeSquare, edgeOctant, sidePlane, backStep, octantFace, Octant.flip, Plane.normal,
          Vertex.translate]
    · obtain ⟨x, y, z⟩ := w
      cases q <;> cases k <;> cases b <;>
        simp [edgeEnd, edgeOctant, sidePlane, Octant.flip, Plane.normal, Vertex.translate]

/-- A face has boundary on its two edges at the vertex. -/
theorem boundary_face_ne_zero (v : Vertex) (o : Octant) {a : Plane} (ha : a ≠ p) :
    (octantFace v o p).boundary v (edgeEnd v o a) ≠ 0 := by
  rw [boundary_octantFace_edgeEnd]
  exact FloerLinks.Detection.faceEdgeSign_ne_zero o ha

/-- At a vertex the two edges of a face have opposite values. -/
theorem signedValue_other_edge (v : Vertex) (o : Octant) {a a' : Plane} (ha : a ≠ p)
    (ha' : a' ≠ p) (hne : a ≠ a') :
    signedValue P σ (octantFace v o p) v (edgeEnd v o a') =
      -signedValue P σ (octantFace v o p) v (edgeEnd v o a) := by
  rw [signedValue, signedValue, boundary_octantFace_edgeEnd, boundary_octantFace_edgeEnd,
    ← mul_neg]
  congr 1
  obtain ⟨i, j, k⟩ := o
  cases p <;> cases a <;> cases a' <;> first
    | exact absurd rfl ha
    | exact absurd rfl ha'
    | exact absurd rfl hne
    | (revert i j k; decide)

end FloerLinks.Lattice
