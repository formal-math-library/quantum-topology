/-
Lemmas only: the edges of the curve of sampled signs and their places in space.
-/
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.CurveWindow
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.Fine.Subdivision
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.SignedLayoutRegular

/-!
# Edges between sampled signs

At an edge round which the cubes outside are those on one side of one axis only two squares are
on the boundary, one on either side along the other axis, and the boundary of the positive ones
is their difference.  The squares of a subdivided interface lie on the interface, so a vertex of
the boundary of the positive ones is close to a zero there.

## Main results

* `FloerLinks.Lattice.interfaceChain_edge`: the value at such an edge.
* `FloerLinks.Lattice.latticeSpace_mem_interfaceSet`: fine squares lie on the interface.
* `FloerLinks.Lattice.exists_zero_near_of_interfaceChain_ne_zero`: the curve is near the zeros.
-/

noncomputable section

open Set Grid Grid.Cubical
open FloerLinks.Detection (outerFaces mem_outerFaces coboundary edgeCube edgeSquare sidePlane
  backStep cubeOn_edgeSquare orientation_mul_boundary_edgeSquare sum_boundary_axis)
open FloerLinks.Sampling (point vertexVector)

namespace FloerLinks.Lattice

variable {N M : ℕ} {P Q : Finset Vertex} {σ : Square → Bool} {g : Space → ℝ}

/-- The coordinates of a cube round an edge. -/
theorem normalCoord_edgeCube (p : Plane) (a : Vertex) (i j : Bool) (q : Plane) :
    normalCoord q (edgeCube p a i j) = normalCoord q a -
      (if q = sidePlane p true ∧ i = true then 1 else 0) -
      (if q = sidePlane p false ∧ j = true then 1 else 0) := by
  cases p <;> cases q <;> cases i <;> cases j <;>
    simp [edgeCube, sidePlane, backStep, normalCoord, Plane.normal]

/-- An axis across another is one of its side planes. -/
theorem exists_eq_sidePlane {p q r : Plane} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ∃ k, q = sidePlane p k ∧ r = sidePlane p (!k) := by
  cases p <;> cases q <;> cases r <;> simp [sidePlane, Bool.exists_bool] at hpq hpr hqr ⊢

/-- The turn from an axis to its side planes. -/
theorem axisTurn_sidePlane (p : Plane) (k : Bool) :
    axisTurn p (sidePlane p k) = if k then -1 else 1 := by
  cases p <;> cases k <;> simp [axisTurn, sidePlane, axisIndex]

/-- Where all cubes round an edge are on one side no boundary square is at it. -/
theorem interfaceChain_eq_zero_of_const {p : Plane} {a : Vertex}
    (h : ∀ i j i' j', edgeCube p a i j ∈ Q ↔ edgeCube p a i' j' ∈ Q) :
    interfaceChain Q σ a (p.normal.translate a) = 0 := by
  refine Finset.sum_eq_zero fun s hs => ?_
  by_contra hne
  obtain ⟨q, b, rfl⟩ := FloerLinks.Detection.exists_edgeSquare (p := p) (a := a) (s := s)
    fun e => hne (by rw [signedValue, e, mul_zero])
  refine mem_outerFaces.1 (Finset.mem_filter.1 hs).1 ?_
  rw [cubeOn_edgeSquare, cubeOn_edgeSquare]
  cases q <;> simp only [Bool.false_eq_true, if_false, if_true] <;> exact h _ _ _ _

/-- **The value at an edge with the outside on one side of one axis**: the difference of the signs
of the squares on the two sides along the other. -/
theorem interfaceChain_edge {p : Plane} {a : Vertex} {k t : Bool}
    (h : ∀ i j, edgeCube p a i j ∉ Q ↔ (!(if k then i else j)) = t) :
    interfaceChain Q σ a (p.normal.translate a) =
      ((if σ (edgeSquare p a k false) = true then 1 else 0) -
        (if σ (edgeSquare p a k true) = true then 1 else 0)) *
        ((if k then -1 else 1) * (if t then 1 else -1)) := by
  classical
  let z : Square → ℤ := fun s =>
    if s ∈ outerFaces Q ∧ σ s = true then ((signedLayout Q σ).orientation s : ℤ) else 0
  have hF : ∀ s, z s * s.boundary a (p.normal.translate a) ≠ 0 →
      s ∈ (outerFaces Q).filter fun s => σ s = true := fun s hs => by
    rw [Finset.mem_filter]
    by_contra hn
    simp [z, hn] at hs
  have e : interfaceChain Q σ a (p.normal.translate a) =
      ∑ s ∈ (outerFaces Q).filter (fun s => σ s = true),
        z s * s.boundary a (p.normal.translate a) :=
    Finset.sum_congr rfl fun s hs => by simp [z, Finset.mem_filter.1 hs, signedValue]
  rw [e, sum_boundary_axis z p a hF]
  have hD : ∀ i j, decide (edgeCube p a i j ∈ Q) = !((!(if k then i else j)) == t) :=
    fun i j => by
    have := h i j
    cases hb : (!(if k then i else j)) == t <;> simp_all
  have hval : ∀ q b, z (edgeSquare p a q b) *
      (edgeSquare p a q b).boundary a (p.normal.translate a) =
      if q = k then (if σ (edgeSquare p a q b) = true then
        (if q = b then 1 else -1) * (if t then 1 else -1) else 0) else 0 := by
    intro q b
    have hs : ∀ up, decide ((edgeSquare p a q b).cubeOn up ∈ Q) =
        !((!(if k = q then !up else b)) == t) := fun up => by
      rw [cubeOn_edgeSquare]
      cases q <;> cases k <;> simp only [Bool.false_eq_true, if_false, if_true, reduceCtorEq, hD]
    have hm : edgeSquare p a q b ∈ outerFaces Q ↔ q = k := by
      rw [mem_outerFaces, ← decide_eq_decide (p := (edgeSquare p a q b).cubeOn true ∈ Q),
        hs, hs]
      cases q <;> cases k <;> cases b <;> cases t <;> simp
    by_cases hq : q = k
    swap
    · simp [z, hm, hq]
    subst hq
    by_cases hσ : σ (edgeSquare p a q b) = true
    swap
    · simp [z, hσ]
    rw [if_pos rfl, if_pos hσ]
    simp only [z, hm, hσ, and_self, if_true]
    rw [orientation_signedLayout (hm.2 rfl), coboundary,
      ← orientation_mul_boundary_edgeSquare p a q b, hs, hs, hσ]
    cases t <;> cases q <;> cases b <;> simp
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, hval]
  cases k <;> cases σ (edgeSquare p a true false) <;> cases σ (edgeSquare p a true true) <;>
    cases σ (edgeSquare p a false false) <;> cases σ (edgeSquare p a false true) <;>
    cases t <;> simp

/-- The centre of a square at an edge. -/
theorem latticeSpace_squareCentre (n : ℕ) (p : Plane) (a : Vertex) (k b : Bool) :
    latticeSpace n (squareCentre (edgeSquare p a k b)) = vertexPoint n a +
      (1 / (2 * n) : ℝ) • (EuclideanSpace.single (axisIndex p) (1 : ℝ) +
        sideSgn (!b) • EuclideanSpace.single (axisIndex (sidePlane p (!k))) (1 : ℝ)) := by
  ext i
  obtain ⟨q, rfl⟩ : ∃ q, axisIndex q = i := by
    fin_cases i
    exacts [⟨.xz, rfl⟩, ⟨.yz, rfl⟩, ⟨.xy, rfl⟩]
  rw [latticeSpace_apply, PiLp.add_apply, vertexPoint_apply_axisIndex]
  have e : pointCoord q (squareCentre (edgeSquare p a k b)) =
      ((normalCoord q ((edgeSquare p a k b).cubeOn true) : ℝ) +
        normalCoord q ((edgeSquare p a k b).cubeOn false)) / 2 + 1 / 2 := by
    cases q <;> simp [squareCentre, pointCoord, point, centre, normalCoord] <;> ring
  rw [e, cubeOn_edgeSquare, cubeOn_edgeSquare]
  cases p <;> cases q <;> cases k <;> cases b <;>
    simp [normalCoord_edgeCube, sidePlane, axisIndex, sideSgn] <;> ring

/-- A point of a fine cube is in its coarse cube. -/
theorem latticeCoords_mem_closedCube (hN : 0 < N) (hM : 0 < M) {c : Vertex} {x : ℝ × ℝ × ℝ}
    (hc : x ∈ closedCube c) :
    latticeCoords N (latticeSpace (N * M) x) ∈ closedCube (coarseCube M c) := fun q => by
  obtain ⟨k₁, k₂⟩ := hc q
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hMz : (0 : ℤ) < M := by exact_mod_cast hM
  rw [pointCoord_latticeCoords, latticeSpace_apply, normalCoord_coarseCube, Nat.cast_mul,
    show pointCoord q x / (↑N * ↑M) * ↑N = pointCoord q x / M by field_simp,
    le_div_iff₀ hM', div_le_iff₀ hM']
  have a₁ : ((M : ℤ) : ℝ) * ((normalCoord q c / M : ℤ) : ℝ) ≤ normalCoord q c := by
    exact_mod_cast Int.mul_ediv_self_le hMz.ne'
  have a₂ : (normalCoord q c : ℝ) + 1 ≤ (M : ℤ) * ((normalCoord q c / M : ℤ) : ℝ) + M := by
    exact_mod_cast Int.lt_mul_ediv_self_add hMz
  push_cast at a₁ a₂
  constructor <;> nlinarith

/-- A point in two cubes, one of the subdivided set and one not, is on the interface. -/
theorem latticeSpace_mem_interfaceSet (hN : 0 < N) (hM : 0 < M) {s : Square}
    (hs : s ∈ outerFaces (fineCubes M P)) {x : ℝ × ℝ × ℝ} (h₁ : x ∈ closedCube (s.cubeOn true))
    (h₂ : x ∈ closedCube (s.cubeOn false)) :
    latticeSpace (N * M) x ∈ interfaceSet N P := by
  have key := fun {c} (hc : x ∈ closedCube c) => latticeCoords_mem_closedCube (c := c) hN hM hc
  rw [mem_outerFaces, mem_fineCubes hM, mem_fineCubes hM] at hs
  by_cases h : coarseCube M (s.cubeOn true) ∈ P
  · exact ⟨⟨_, h, key h₁⟩, _, fun h' => hs (iff_of_true h h'), key h₂⟩
  · exact ⟨⟨_, by tauto, key h₂⟩, _, h, key h₁⟩

/-- A point with coordinates within half a step of the lowest vertex of a cube and its opposite. -/
theorem squareCentre_mem_closedCube (s : Square) (up : Bool) :
    squareCentre s ∈ closedCube (s.cubeOn up) := fun q => by
  obtain ⟨⟨x, y, z⟩, p⟩ := s
  cases p <;> cases q <;> cases up <;>
    simp [squareCentre, Square.cubeOn, pointCoord, point, centre, normalCoord,
      Plane.normal] <;> constructor <;> linarith

/-- A vertex of a square is a corner of its cubes. -/
theorem vertexVector_mem_closedCube_cubeOn {s : Square} {v w : Vertex} (h : s.boundary v w ≠ 0)
    (up : Bool) : vertexVector v ∈ closedCube (s.cubeOn up) := fun q => by
  have hv := FloerLinks.Detection.mem_squareVertices_of_boundary_ne_zero h
  rw [FloerLinks.Detection.mem_squareVertices] at hv
  obtain ⟨⟨x, y, z⟩, p⟩ := s
  rcases hv with rfl | rfl | rfl | rfl <;> cases p <;> cases q <;> cases up <;>
    simp [Square.cubeOn, Square.top, Square.middle₁, Square.middle₂, pointCoord,
      vertexVector, normalCoord, Plane.normal]

/-- Points in one cube are close. -/
theorem dist_latticeSpace_le {n : ℕ} {c : Vertex} {x x' : ℝ × ℝ × ℝ} (h : x ∈ closedCube c)
    (h' : x' ∈ closedCube c) : dist (latticeSpace n x) (latticeSpace n x') ≤ 2 / n := by
  rw [dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_three]
  have key : ∀ q, ((latticeSpace n x - latticeSpace n x') (axisIndex q)) ^ 2 ≤ (1 / n : ℝ) ^ 2 :=
    fun q => by
    rw [PiLp.sub_apply, latticeSpace_apply, latticeSpace_apply, ← sub_div, div_pow, div_pow]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    obtain ⟨a₁, a₂⟩ := h q
    obtain ⟨b₁, b₂⟩ := h' q
    nlinarith
  have h₀ := key .xz
  have h₁ := key .yz
  have h₂ := key .xy
  simp only [axisIndex] at h₀ h₁ h₂
  simp only [Real.norm_eq_abs, sq_abs]
  have e : (2 / n : ℝ) ^ 2 = 4 * (1 / n) ^ 2 := by ring
  linarith [sq_nonneg (1 / n : ℝ)]

/-- A fine vertex in the coordinates of its lattice. -/
theorem vertexPoint_eq_latticeSpace (n : ℕ) (v : Vertex) :
    vertexPoint n v = latticeSpace n (vertexVector v) := by
  ext i
  fin_cases i <;>
    simp [vertexPoint, latticeSpace, Grid.Cubical.latticePoint, vertexVector, div_eq_inv_mul]

/-- An edge starts at a corner of the cubes round it. -/
theorem vertexVector_mem_edgeCube (p : Plane) (a : Vertex) (i j : Bool) :
    vertexVector a ∈ closedCube (edgeCube p a i j) := fun q => by
  have e : pointCoord q (vertexVector a) = (normalCoord q a : ℝ) := by cases q <;> rfl
  rw [normalCoord_edgeCube, e]
  cases p <;> cases q <;> cases i <;> cases j <;> simp [sidePlane]

/-- A vertex of the boundary of the positive squares is on the interface. -/
theorem vertexPoint_mem_interfaceSet (h : IsTwoSided P) (hN : 0 < N) (hM : 0 < M) {v w : Vertex}
    (hne : interfaceChain (fineCubes M P) σ v w ≠ 0) :
    vertexPoint (N * M) v ∈ interfaceSet N P := by
  obtain ⟨s, hs, -, hb, -, -⟩ := (h.fineCubes hM).exists_of_interfaceChain_ne_zero hne
  rw [vertexPoint_eq_latticeSpace]
  exact latticeSpace_mem_interfaceSet hN hM hs (vertexVector_mem_closedCube_cubeOn hb true)
    (vertexVector_mem_closedCube_cubeOn hb false)

/-- **A vertex of the boundary of the positive squares is close to a zero on the interface.** -/
theorem exists_zero_near_of_interfaceChain_ne_zero (h : IsTwoSided P) (hN : 0 < N) (hM : 0 < M)
    (hg : Continuous g) {v w : Vertex}
    (hne : interfaceChain (fineCubes M P) (sampledSign (N * M) g) v w ≠ 0) :
    ∃ z ∈ interfaceSet N P, g z = 0 ∧ dist (vertexPoint (N * M) v) z ≤ 2 / (N * M : ℕ) := by
  have hQ := h.fineCubes hM
  obtain ⟨s, hs, hσs, hb, -, -⟩ := hQ.exists_of_interfaceChain_ne_zero hne
  obtain ⟨s', hs', hs'ne, hb', -, -⟩ :=
    hQ.exists_other_face (sampledSign (N * M) g) hs hb
  have hσ' : sampledSign (N * M) g s' = false := by
    by_contra hh
    refine hne ?_
    rw [hQ.interfaceChain_eq hs hs' hs'ne hb hb',
      if_pos ((Bool.eq_true_of_not_eq_false hh).trans hσs.symm)]
  have e := vertexPoint_eq_latticeSpace (N * M) v
  have key : ∀ {s : Square}, s ∈ outerFaces (fineCubes M P) → s.boundary v w ≠ 0 →
      ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
        let x := (1 - t) • vertexVector v + t • squareCentre s
        latticeSpace (N * M) x ∈ interfaceSet N P ∧
          dist (vertexPoint (N * M) v) (latticeSpace (N * M) x) ≤ 2 / (N * M : ℕ) := by
    intro s hs hb t ht
    have hmem : ∀ up, (1 - t) • vertexVector v + t • squareCentre s ∈
        closedCube (s.cubeOn up) := fun up q => by
      obtain ⟨a₁, a₂⟩ := vertexVector_mem_closedCube_cubeOn hb up q
      obtain ⟨b₁, b₂⟩ := squareCentre_mem_closedCube s up q
      have e : pointCoord q ((1 - t) • vertexVector v + t • squareCentre s) =
          (1 - t) * pointCoord q (vertexVector v) + t * pointCoord q (squareCentre s) := by
        cases q <;> simp [pointCoord]
      rw [e]
      constructor <;> nlinarith [ht.1, ht.2]
    refine ⟨latticeSpace_mem_interfaceSet hN hM hs (hmem true) (hmem false), ?_⟩
    rw [e]
    exact dist_latticeSpace_le (vertexVector_mem_closedCube_cubeOn hb true) (hmem true)
  have hc : ∀ s : Square, Continuous fun t : ℝ =>
      g (latticeSpace (N * M) ((1 - t) • vertexVector v + t • squareCentre s)) := fun s =>
    hg.comp (contDiff_latticeSpace.continuous.comp (by fun_prop))
  simp only [sampledSign, decide_eq_true_eq, decide_eq_false_iff_not, not_lt] at hσs hσ'
  rcases le_or_gt (g (vertexPoint (N * M) v)) 0 with hv | hv
  · obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc zero_le_one (hc s).continuousOn
      (show (0 : ℝ) ∈ Icc _ _ from ⟨by simpa [← e] using hv, by simpa using hσs.le⟩)
    exact ⟨_, (key hs hb ht).1, ht0, (key hs hb ht).2⟩
  · obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' zero_le_one (hc s').continuousOn
      (show (0 : ℝ) ∈ Icc _ _ from ⟨by simpa using hσ', by simpa [← e] using hv.le⟩)
    exact ⟨_, (key hs' hb' ht).1, ht0, (key hs' hb' ht).2⟩

end FloerLinks.Lattice

end
