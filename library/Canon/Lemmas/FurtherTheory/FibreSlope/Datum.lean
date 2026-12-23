/-
A Neumann–Zagier datum all of whose solutions are degenerate.
-/
import Canon.KnotResurgence.NeumannZagier
import Canon.Lemmas.KnotResurgence.FigureEightCusp
import Canon.Lemmas.KnotResurgence.SimpleLoops
import Canon.Lemmas.ThreeDIndex.EdgeEnds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# A curve whose equation is constant on the gluing variety

Two tetrahedra whose faces with equal numbers are glued by transpositions make a one-cusped
triangulation with edges of valence two and ten.  A loop through all eight truncation triangles
has, on the whole gluing variety `(z₀ - 1) (z₁ - 1) = 1`, constant holonomy, so the two rows of its
Neumann–Zagier matrices define the same curve and the one-loop invariant vanishes along it.

## Main results

* `FurtherTheory.FibreSlope.attached`: the matrices come from the triangulation and the loop.
* `FurtherTheory.FibreSlope.datum`: the datum at the shapes `2, 2`, with `det B ≠ 0`.
* `FurtherTheory.FibreSlope.det_eq_zero`: the determinant of the one-loop invariant vanishes at
  every solution.
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra
open TuraevViro.GluedTetrahedra.FigureEightCusp (ofValues)

namespace FurtherTheory.FibreSlope

/-- The sides: the face `f` is opposite to the vertex `f` in both tetrahedra. -/
@[reducible] def side : Fin 4 × Bool ≃ Bool × Fin 4 :=
  Equiv.prodComm _ _

/-- The gluing maps, each a transposition that fixes the vertex opposite to its face. -/
@[reducible] def perm : Fin 4 → Perm (Fin 4) :=
  ![Equiv.swap 2 3, Equiv.swap 0 2, Equiv.swap 1 3, Equiv.swap 0 2]

/-- The triangulation. -/
abbrev gluing : GluedTetrahedra (GluedSpace side perm fun _ _ => True) where
  Tet := Bool
  Face := Fin 4
  side := side
  perm := perm
  perm_apex := by decide
  ideal _ _ := True
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

/-- An edge of the second tetrahedron is glued to its images in the first. -/
theorem edge_true (s : TetEdge) (f : Fin 4) (h : f ∉ s.1) :
    gluing.edge true s =
      gluing.edge false ⟨s.1.image (perm f),
        (Finset.card_image_of_injective _ (Equiv.injective _)).trans s.2⟩ := by
  have e : ∀ (s : TetEdge) (f : Fin 4), f ∉ s.1 →
      f ∉ s.1.image (perm f) ∧ s.1 = (s.1.image (perm f)).image (perm f) := by
    decide +kernel
  exact (Quot.sound ⟨f, rfl, (e s f h).1, rfl, (e s f h).2⟩ : gluing.edge false
    ⟨s.1.image (perm f), _⟩ = gluing.edge true s).symm

/-- Two edges of the first tetrahedron with one image are glued. -/
theorem edge_false_eq (s a b : TetEdge) (f g : Fin 4)
    (h : f ∉ s.1 ∧ g ∉ s.1 ∧ s.1.image (perm f) = a.1 ∧ s.1.image (perm g) = b.1) :
    gluing.edge false a = gluing.edge false b := by
  obtain ⟨hf, hg, ha, hb⟩ := h
  rw [show a = ⟨s.1.image (perm f), ha ▸ a.2⟩ from Subtype.ext ha.symm,
    show b = ⟨s.1.image (perm g), hb ▸ b.2⟩ from Subtype.ext hb.symm,
    ← edge_true s f hf, ← edge_true s g hg]

/-- The two edges: `{0, 2}` in either tetrahedron, and the ten others. -/
theorem edge_eq_iff (t t' : Bool) (s s' : TetEdge) :
    gluing.edge t s = gluing.edge t' s' ↔ (s.1 = {0, 2} ↔ s'.1 = {0, 2}) := by
  constructor
  · intro h
    have hc : ∀ x y : Bool × TetEdge, gluing.EdgeStep x y →
        decide (x.2.1 = {0, 2}) = decide (y.2.1 = {0, 2}) := by
      unfold GluedTetrahedra.EdgeStep
      decide +kernel
    exact decide_eq_decide.1
        (congrArg (Quot.lift (fun x : Bool × TetEdge => decide (x.2.1 = {0, 2})) hc) h)
  · intro h
    have e23 : gluing.edge false ⟨{2, 3}, rfl⟩ = gluing.edge false ⟨{0, 1}, rfl⟩ :=
      edge_false_eq ⟨{0, 3}, rfl⟩ _ _ 1 2 (by decide +kernel)
    have e13 : gluing.edge false ⟨{1, 3}, rfl⟩ = gluing.edge false ⟨{0, 1}, rfl⟩ :=
      edge_false_eq ⟨{1, 2}, rfl⟩ _ _ 0 3 (by decide +kernel)
    have e03 : gluing.edge false ⟨{0, 3}, rfl⟩ = gluing.edge false ⟨{0, 1}, rfl⟩ :=
      (edge_false_eq ⟨{2, 3}, rfl⟩ _ _ 1 0 (by decide +kernel)).trans e23
    have e12 : gluing.edge false ⟨{1, 2}, rfl⟩ = gluing.edge false ⟨{0, 1}, rfl⟩ :=
      (edge_false_eq ⟨{1, 3}, rfl⟩ _ _ 0 2 (by decide +kernel)).trans e13
    have hf : ∀ s : TetEdge, gluing.edge false s =
        if s.1 = {0, 2} then gluing.edge false ⟨{0, 2}, rfl⟩
        else gluing.edge false ⟨{0, 1}, rfl⟩ := by
      intro s
      have hs : ∀ s : TetEdge, s.1 = {0, 2} ∨ s.1 = {0, 1} ∨ s.1 = {2, 3} ∨ s.1 = {1, 3} ∨
          s.1 = {0, 3} ∨ s.1 = {1, 2} := by decide +kernel
      rcases hs s with e | e | e | e | e | e <;>
        rw [show s = ⟨_, e ▸ s.2⟩ from Subtype.ext e] <;> simp +decide [e23, e13, e03, e12]
    have key : ∀ (t : Bool) (s : TetEdge), gluing.edge t s =
        if s.1 = {0, 2} then gluing.edge false ⟨{0, 2}, rfl⟩
        else gluing.edge false ⟨{0, 1}, rfl⟩ := by
      intro t s
      cases t
      · exact hf s
      · have hex : ∀ s : TetEdge, ∃ f, f ∉ s.1 ∧
            (s.1.image (perm f) = {0, 2} ↔ s.1 = {0, 2}) := by decide +kernel
        obtain ⟨f, h1, h2⟩ := hex s
        rw [edge_true s f h1, hf]
        simp only [h2]
    rw [key t s, key t' s']
    simp only [h]

/-- The edges listed by the two rows: the ten-valent one is replaced by the loop. -/
def edgeRows : Fin 2 ≃ gluing.Edge :=
  Equiv.ofBijective
    ![gluing.edge false ⟨{0, 1}, rfl⟩, gluing.edge false ⟨{0, 2}, rfl⟩] <| by
    constructor
    · intro i j h
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | exact absurd ((edge_eq_iff _ _ _ _).1 h) (by decide)
    · intro e
      induction e using Quot.ind with
      | _ x =>
        by_cases h : x.2.1 = {0, 2}
        · exact ⟨1, (edge_eq_iff _ _ _ _).2 (by simp [h])⟩
        · exact ⟨0, (edge_eq_iff _ _ _ _).2 (by simp +decide [h])⟩

/-- One vertex of the first tetrahedron glued to all others. -/
theorem isOneCusped : gluing.IsOneCusped := by
  have ho : gluing.IsOrientedIdeal := ⟨fun _ _ => trivial, by decide⟩
  have hp : ∀ (f b : Fin 4), f ≠ b → perm f b ≠ f ∧ perm f (perm f b) = b := by decide
  have hs : ∀ f b : Fin 4, f ≠ b →
      Relation.EqvGen gluing.VertexStep (false, perm f b) (true, b) :=
    fun f b h => Relation.EqvGen.rel _ _
      ⟨f, rfl, (hp f b h).1, Prod.ext rfl (hp f b h).2.symm⟩
  have h02 : Relation.EqvGen gluing.VertexStep (false, 0) (false, 2) :=
    (hs 2 0 (by decide)).trans _ _ _ ((hs 1 0 (by decide)).symm _ _)
  have h21 : Relation.EqvGen gluing.VertexStep (false, 2) (false, 1) :=
    (hs 0 3 (by decide)).trans _ _ _ ((hs 2 3 (by decide)).symm _ _)
  have h23 : Relation.EqvGen gluing.VertexStep (false, 2) (false, 3) :=
    (hs 0 3 (by decide)).trans _ _ _ ((hs 1 3 (by decide)).symm _ _)
  have hf : ∀ b : Fin 4, Relation.EqvGen gluing.VertexStep (false, 0) (false, b) := by
    intro b
    fin_cases b
    exacts [Relation.EqvGen.refl _, h02.trans _ _ _ h21, h02, h02.trans _ _ _ h23]
  refine ⟨ho, ⟨(false, 0), ?_⟩, ?_, ho.not_hasReversedEdge⟩
  · rintro ⟨t, b⟩
    cases t
    · exact hf b
    · obtain ⟨f, h⟩ := exists_ne b
      exact (hf (perm f b)).trans _ _ _ (hs f b h)
  · rw [← Fintype.card_congr edgeRows]
    rfl

/-- The loop through all eight truncation triangles. -/
@[reducible] def loop : gluing.CuspLoop where
  n := 7
  step := ![(false, 1),
    (true, ofValues ![2, 1, 3, 0] ![3, 1, 0, 2] (by decide) (by decide)),
    (false, ofValues ![3, 1, 0, 2] ![2, 1, 3, 0] (by decide) (by decide)),
    (true, ofValues ![1, 3, 2, 0] ![3, 0, 2, 1] (by decide) (by decide)),
    (false, ofValues ![1, 3, 0, 2] ![2, 0, 3, 1] (by decide) (by decide)),
    (true, ofValues ![3, 1, 2, 0] ![3, 1, 2, 0] (by decide) (by decide)),
    (false, ofValues ![2, 1, 0, 3] ![2, 1, 0, 3] (by decide) (by decide)),
    (true, ofValues ![0, 1, 3, 2] ![0, 1, 3, 2] (by decide) (by decide))]
  ideal_step _ := trivial
  tet_step_succ := by decide +kernel
  vertex_step_succ := by decide +kernel

/-- A boundary on the cusp has no flux through the side from a cusp vertex to itself. -/
theorem flux_eq_zero {φ : Bool → Fin 4 → Fin 4 → ℤ} (h : φ ∈ gluing.peripheralBoundaries) :
    φ false 1 2 = 0 := by
  obtain ⟨u, rfl⟩ := h
  have e₀ : gluing.vertexAt ⟨(false, 1, 0), by decide⟩ =
      gluing.vertexAt ⟨(true, 1, 2), by decide⟩ :=
    Quot.sound ⟨3, rfl, by decide, by decide, rfl⟩
  have e₁ : gluing.vertexAt ⟨(false, 1, 3), by decide⟩ =
      gluing.vertexAt ⟨(true, 1, 2), by decide⟩ :=
    Quot.sound ⟨0, rfl, by decide, by decide, rfl⟩
  have hone : ∀ π : Perm (Fin 4), Perm.sign π = 1 → π 0 = 1 → π 1 = 2 → π 2 = 0 ∧ π 3 = 3 := by
    decide +kernel
  refine Finset.sum_eq_zero fun π hπ => ?_
  obtain ⟨-, hs, h0, h1⟩ := Finset.mem_filter.1 hπ
  obtain ⟨h2, h3⟩ := hone π hs h0 h1
  simp +decide [GluedTetrahedra.vertexWeight, h2, h3, e₀, e₁]

/-- The loop is a peripheral simple closed curve. -/
theorem isPeripheralCurve_loop : loop.IsPeripheralCurve := by
  obtain ⟨x, γ, hγ⟩ := loop.exists_isRealization
  refine ⟨⟨x, γ, CuspLoop.isSimpleRealization_of_injective (by decide +kernel) hγ⟩, fun h => ?_⟩
  have := flux_eq_zero h
  simp +decide [CuspLoop.flux, Fin.sum_univ_succ] at this

/-- The corner counts of the loop. -/
theorem cornerCount_loop (t : Bool) (j : Fin 3) :
    loop.cornerCount t j = if t then ![1, 0, -1] j else ![-1, 0, 1] j := by
  revert t j
  simp only [CuspLoop.cornerCount]
  intro t j
  fin_cases t <;> fin_cases j <;> simp +decide

/-- The incidence numbers of the two-valent edge. -/
theorem edgeCount_two (t : Bool) (j : Fin 3) :
    gluing.edgeCount (gluing.edge false ⟨{0, 2}, rfl⟩) t j = ![0, 1, 0] j := by
  simp only [edgeCount, edge_eq_iff]
  revert t j
  decide +kernel

/-- The matrices are read off from the triangulation and the loop. -/
theorem attached : IsAttachedToTriangulation (!![-1, 1; -1, -1] : Matrix (Fin 2) (Fin 2) ℤ)
    !![1, -1; -1, -1] ![0, 0] := by
  refine ⟨_, inferInstance, gluing, finTwoEquiv, loop, isOneCusped, isPeripheralCurve_loop,
    edgeRows, 0, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
  · obtain rfl : i = 1 := Fin.eq_one_of_ne_zero i hi
    have he : edgeRows 1 = gluing.edge false ⟨{0, 2}, rfl⟩ := rfl
    simp only [he, edgeCount_two]
    refine ⟨fun j => by fin_cases j <;> simp, ?_⟩
    simp
  · subst hi
    simp only [cornerCount_loop]
    refine ⟨fun j => by fin_cases j <;> simp +decide, ?_⟩
    simp

/-- The datum at the shapes `2, 2`. -/
def datum : NeumannZagierDatum (Fin 2) where
  A := !![-1, 1; -1, -1]
  B := !![1, -1; -1, -1]
  ν := ![0, 0]
  z _ := 2
  f := 0
  f'' := 0
  attached := attached
  z_ne _ := ⟨two_ne_zero, by norm_num⟩
  equation i := by fin_cases i <;> norm_num [Fin.prod_univ_two]
  flattening := by decide

/-- The matrix `B` is invertible, as the state integral requires. -/
theorem det_B_ne_zero : datum.B.det ≠ 0 := by
  simp [datum, Matrix.det_fin_two]

/-- On the curve `(z₀ - 1) (z₁ - 1) = 1` both equations hold and the determinant of the one-loop
invariant vanishes. -/
theorem det_eq_zero {z : Fin 2 → ℂ} (hz : ∀ j, z j ≠ 0 ∧ z j ≠ 1)
    (h : ∀ i, (∏ j, z j ^ datum.A i j * (1 - 1 / z j) ^ datum.B i j) = (-1 : ℂ) ^ datum.ν i) :
    (z 0 - 1) * (z 1 - 1) = 1 ∧
      (datum.A.map (Int.cast : ℤ → ℂ) * Matrix.diagonal (fun j => 1 - 1 / z j) +
        datum.B.map (Int.cast : ℤ → ℂ) * Matrix.diagonal (fun j => (z j)⁻¹)).det = 0 := by
  have h0 := (hz 0).1
  have h1 := (hz 1).1
  have h0' := sub_ne_zero.2 (hz 0).2
  have h1' := sub_ne_zero.2 (hz 1).2
  have e := h 1
  simp [datum, Fin.prod_univ_two] at e
  field_simp at e
  have hp : (z 0 - 1) * (z 1 - 1) = 1 := by linear_combination -e
  refine ⟨hp, ?_⟩
  simp [datum, Matrix.det_fin_two, Matrix.add_apply, Matrix.map_apply]
  field_simp
  linear_combination 2 * hp

/-- The logarithms `log 2` and `-log 2` of the shape `2` and of `1 - 1/2` satisfy both linear
equations. -/
theorem logs : ∃ Z Z'' : Fin 2 → ℂ,
    (∀ j, Complex.exp (Z j) = datum.z j ∧ Complex.exp (Z'' j) = 1 - 1 / datum.z j) ∧
      ∀ i, ∑ j, ((datum.A i j : ℂ) * Z j + (datum.B i j : ℂ) * Z'' j) =
        Real.pi * Complex.I * datum.ν i := by
  refine ⟨fun _ => (Real.log 2 : ℂ), fun _ => ((-Real.log 2 : ℝ) : ℂ), fun j => ⟨?_, ?_⟩,
    fun i => ?_⟩
  · show Complex.exp (Real.log 2 : ℂ) = 2
    rw [← Complex.ofReal_exp, Real.exp_log two_pos]
    norm_num
  · show Complex.exp ((-Real.log 2 : ℝ) : ℂ) = 1 - 1 / 2
    rw [← Complex.ofReal_exp, Real.exp_neg, Real.exp_log two_pos]
    norm_num
  · fin_cases i <;> simp [datum, Fin.sum_univ_two]

end FurtherTheory.FibreSlope

end
