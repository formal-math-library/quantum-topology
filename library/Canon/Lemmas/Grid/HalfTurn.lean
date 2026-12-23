/-
A planar grid diagram seen after a half turn about the diagonal presents the same link.
-/
import Canon.Grid.Link
import Canon.Lemmas.Grid.Diagram
import Canon.Lemmas.Grid.StandardCurve
import Canon.Lemmas.Knot.LinearIsotopy
import Canon.Lemmas.Knot.Reparam
import Canon.Lemmas.Knot.Rotation
import Canon.Lemmas.Knot.Sphere

/-!
# The half turn of a grid diagram

The half turn of `ℝ³` about the diagonal of the plane of a grid diagram, `(x, y, z) ↦ (y, x, -z)`,
exchanges the rows with the columns and the two sides of the plane.  It carries the picture of a
planar grid diagram `G`, with its vertical segments above the horizontal ones, to the picture of
another grid diagram: the vertical segments become horizontal and pass below, and, as they run
from an `X` to an `O`, the names of the decorations have to be exchanged.  This is the diagram
`Grid.Diagram.halfTurn G`: its column `j` is the row `j` of `G`, its `O` the `X` of that row and
its `X` the `O` of that row.  A half turn of space is isotopic to the identity, so the two
diagrams present the same oriented link, with the same numbering of its components.

* `Grid.Diagram.halfTurn`: the diagram after the half turn;
* `Grid.Diagram.IsGridCurve.halfTurn`: the half turn of a curve that draws a component of `G`,
  with its parameter shifted by half a step, draws a component of `G.halfTurn`;
* `Grid.Diagram.IsGridLink.exists_halfTurn`, `Grid.Diagram.PresentsAt.halfTurn`: the two
  diagrams present the same link.
-/

open scoped Manifold ContDiff
open Real

namespace Grid

namespace Diagram

variable {n : ℕ}

/-- The grid diagram seen after a half turn of space about the diagonal of its plane: the
transposed diagram with the names of the decorations exchanged.  Its column `j` is the row `j` of
`G`; its `O` is the `X` of that row of `G` and its `X` is the `O` of that row. -/
def halfTurn (G : Diagram n) : Diagram n where
  O := G.X⁻¹
  X := G.O⁻¹
  O_ne_X i h := G.O_ne_X (G.O.symm i) (by
    have h' : G.X.symm i = G.O.symm i := h
    rw [Equiv.apply_symm_apply, ← h', Equiv.apply_symm_apply])

/-- In the turned diagram the `O` of the column through the `O` of the column `c` of `G` lies in
the row given by the next column of `G`. -/
theorem halfTurn_O_apply (G : Diagram n) (c : Fin n) : G.halfTurn.O (G.O c) = G.next c := rfl

/-- In the turned diagram the `X` of the column through the `O` of the column `c` of `G` lies in
the row given by the column `c`. -/
theorem halfTurn_X_apply (G : Diagram n) (c : Fin n) : G.halfTurn.X (G.O c) = c :=
  G.O.symm_apply_apply c

/-- The link of the turned diagram passes through its columns as the link of `G` does, each
column `c` of `G` being replaced by the row of its `O`. -/
theorem halfTurn_next (G : Diagram n) : G.halfTurn.next = G.O * G.next * G.O⁻¹ := by
  change (G.O⁻¹)⁻¹ * G.X⁻¹ = G.O * (G.X⁻¹ * G.O) * G.O⁻¹
  group

/-- The `q`-th column after the row of the `O` of a column `c`, in the turned diagram, is the row
of the `O` of the `q`-th column after `c`. -/
theorem halfTurn_next_zpow_apply (G : Diagram n) (q : ℤ) (c : Fin n) :
    (G.halfTurn.next ^ q) (G.O c) = G.O ((G.next ^ q) c) := by
  rw [halfTurn_next, conj_zpow]
  simp

/-- The components of the turned diagram have as many columns as those of `G`. -/
theorem minimalPeriod_halfTurn_next (G : Diagram n) (c : Fin n) :
    Function.minimalPeriod G.halfTurn.next (G.O c) = Function.minimalPeriod G.next c := by
  rw [Function.minimalPeriod_eq_minimalPeriod_iff]
  intro k
  have h := G.halfTurn_next_zpow_apply (k : ℤ) c
  rw [zpow_natCast, zpow_natCast] at h
  rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow, h,
    Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow]
  exact G.O.injective.eq_iff

/-- Two columns of the turned diagram, the rows of the `O`s of the columns `a` and `b` of `G`, lie
on one component exactly when `a` and `b` do. -/
theorem halfTurn_comp_eq_iff (G : Diagram n) {a b : Fin n} :
    G.halfTurn.comp (G.O a) = G.halfTurn.comp (G.O b) ↔ G.comp a = G.comp b := by
  rw [comp_eq_comp_iff, comp_eq_comp_iff, halfTurn_next, Equiv.Perm.sameCycle_conj]
  simp

/-- Columns that single out one column on each component of `G` give, through the rows of their
`O`s, columns that single out one column on each component of the turned diagram. -/
theorem bijective_halfTurn_comp (G : Diagram n) {l : ℕ} {start : Fin l → Fin n}
    (h : Function.Bijective (G.comp ∘ start)) :
    Function.Bijective (G.halfTurn.comp ∘ fun k => G.O (start k)) := by
  refine ⟨fun k k' hk => h.1 (G.halfTurn_comp_eq_iff.1 hk), fun C => ?_⟩
  obtain ⟨j, rfl⟩ := G.halfTurn.comp_surjective C
  obtain ⟨k, hk⟩ := h.2 (G.comp (G.O.symm j))
  refine ⟨k, ?_⟩
  have h1 : G.halfTurn.comp (G.O (start k)) = G.halfTurn.comp (G.O (G.O.symm j)) :=
    G.halfTurn_comp_eq_iff.2 hk
  rwa [Equiv.apply_symm_apply] at h1

/-- The half turn of `ℝ³` about the diagonal of the plane of the first two coordinates,
`(x, y, z) ↦ (y, x, -z)`, is a quarter turn about the third axis followed by a half turn about
the first. -/
theorem rotX_pi_rotZ (p : EuclideanSpace ℝ (Fin 3)) :
    Knot.rotX π (Knot.rotZ (-(π / 2)) p) = !₂[p 1, p 0, -p 2] := by
  ext i
  fin_cases i <;> simp [Knot.rotX_apply, Knot.rotZ_apply]

/-- **The half turn of a grid curve.**  If the closed curve `c` draws the component of the column
`i` of the grid diagram `G`, then its image under the half turn `(x, y, z) ↦ (y, x, -z)`, with
the parameter shifted by half a step, draws the component of the column `G.O i` of the turned
diagram: the horizontal segments of `c`, below the plane, become the vertical segments, above
it, and the vertical segments become the horizontal ones. -/
theorem IsGridCurve.halfTurn {G : Diagram n} {i : Fin n} {c : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hc : G.IsGridCurve i c) :
    G.halfTurn.IsGridCurve (G.O i) fun s =>
      !₂[c (s + π / Function.minimalPeriod G.next i) 1,
        c (s + π / Function.minimalPeriod G.next i) 0,
        -c (s + π / Function.minimalPeriod G.next i) 2] := by
  intro q
  rw [minimalPeriod_halfTurn_next]
  set δ : ℝ := π / Function.minimalPeriod G.next i with hδ
  have hnext : ∀ q : ℤ, (G.halfTurn.next ^ q) (G.O i) = G.O ((G.next ^ q) i) :=
    fun q => G.halfTurn_next_zpow_apply q i
  obtain ⟨-, -, h3, h4⟩ := hc q
  obtain ⟨h1, h2, -, -⟩ := hc (q + 1)
  have hsucc : (G.next ^ (q + 1)) i = G.next ((G.next ^ q) i) := by
    rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
  have hd0 : ∀ s : ℝ, deriv (fun t => (!₂[c (t + δ) 1, c (t + δ) 0, -c (t + δ) 2] :
      EuclideanSpace ℝ (Fin 3)) 1) s = deriv (fun t => c t 0) (s + δ) := fun s =>
    deriv_comp_add_const (fun t => c t 0) δ s
  have hd1 : ∀ s : ℝ, deriv (fun t => (!₂[c (t + δ) 1, c (t + δ) 0, -c (t + δ) 2] :
      EuclideanSpace ℝ (Fin 3)) 0) s = deriv (fun t => c t 1) (s + δ) := fun s =>
    deriv_comp_add_const (fun t => c t 1) δ s
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · -- a vertical segment of the turned diagram is a horizontal segment of `G`
    have hs' : s + δ ∈ Set.Icc ((2 * q + 1) * δ) ((2 * q + 2) * δ) :=
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [hnext]
    exact h3 _ hs'
  · have hs' : s + δ ∈ Set.Ioo ((2 * q + 1) * δ) ((2 * q + 2) * δ) :=
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    obtain ⟨h5, h6⟩ := h4 _ hs'
    rw [hnext, halfTurn_O_apply, halfTurn_X_apply, hd0, ← hsucc]
    refine ⟨h5, ?_⟩
    change 0 < -c (s + δ) 2
    linarith
  · -- a horizontal segment of the turned diagram is a vertical segment of `G`
    have hs' : s + δ ∈ Set.Icc (2 * ((q + 1 : ℤ) : ℝ) * δ) ((2 * ((q + 1 : ℤ) : ℝ) + 1) * δ) := by
      push_cast
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [hnext, halfTurn_O_apply, ← hsucc]
    exact h1 _ hs'
  · have hs' : s + δ ∈ Set.Ioo (2 * ((q + 1 : ℤ) : ℝ) * δ) ((2 * ((q + 1 : ℤ) : ℝ) + 1) * δ) := by
      push_cast
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    obtain ⟨h5, h6⟩ := h2 _ hs'
    rw [hnext, hnext, hd1]
    rw [hsucc, X_next, ← hsucc] at h5
    refine ⟨h5, ?_⟩
    change -c (s + δ) 2 < 0
    linarith

/-- **A grid diagram and its half turn carry isotopic links.**  A link in grid position for the
grid diagram `G` is isotopic to a link in grid position for the turned diagram, the component
through the column `start k` of `G` going to the component through the column `G.O (start k)`:
the half turn of space about the diagonal, a quarter turn about the third axis followed by a half
turn about the first, with the parameters of the components shifted by half a step. -/
theorem IsGridLink.exists_halfTurn {G : Diagram n} {l : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l} {start : Fin l → Fin n}
    (h : G.IsGridLink L start) :
    ∃ L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l,
      G.halfTurn.IsGridLink L' (fun k => G.O (start k)) ∧ L.IsotopicB L' := by
  set δ : Fin l → ℝ := fun k => π / Function.minimalPeriod G.next (start k) with hδ
  have hφ : ∀ k, ContDiff ℝ ∞ fun t : ℝ => t + δ k := fun k => contDiff_id.add contDiff_const
  have hpos : ∀ k (t : ℝ), 0 < deriv (fun t : ℝ => t + δ k) t := fun k t => by
    rw [deriv_add_const, deriv_id'']
    exact one_pos
  have hper : ∀ k (t : ℝ), t + 2 * π + δ k = t + δ k + 2 * π := fun k t => by ring
  set L₁ := ((L.rotZ (-(π / 2))).mapEquiv (Knot.rotX π)) with hL₁
  refine ⟨L₁.reparam (fun k t => t + δ k) hφ hpos hper,
    ⟨G.bijective_halfTurn_comp h.1, fun k => ?_⟩,
    ((L.isotopic_rotZ (-(π / 2))).trans
      ((L.rotZ (-(π / 2))).isotopic_mapEquiv_rotX π)).trans
      (L₁.isotopic_reparam (fun k t => t + δ k) hφ hpos hper)⟩
  have hcurve : (fun s => (L₁.reparam (fun k t => t + δ k) hφ hpos hper) k s) = fun s =>
      !₂[L k (s + δ k) 1, L k (s + δ k) 0, -L k (s + δ k) 2] := by
    funext s
    rw [Knot.Link.reparam_apply, hL₁, Knot.Link.mapEquiv_apply, Knot.Link.rotZ_apply,
      rotX_pi_rotZ]
  change G.halfTurn.IsGridCurve (G.O (start k))
    (fun s => (L₁.reparam (fun k t => t + δ k) hφ hpos hper) k s)
  rw [hcurve]
  exact (h.2 k).halfTurn

/-- **The half turn of a grid presentation with marked columns.**  If the grid diagram `G`
presents the link `K` of the 3-sphere, the `O` of the column `marked k` lying on the `k`-th
component of `K`, then the turned diagram presents `K` as well, the `O` of its column
`G.O (marked k)` lying on the `k`-th component. -/
theorem PresentsAt.halfTurn {G : Diagram n} {l : ℕ} {marked : Fin l → Fin n}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (h : G.PresentsAt marked K) : G.halfTurn.PresentsAt (fun k => G.O (marked k)) K := by
  obtain ⟨L, hL, hK⟩ := h
  obtain ⟨L', hL', hiso⟩ := hL.exists_halfTurn
  exact ⟨L', hL', hiso.symm.toSphere.trans hK⟩

end Diagram

end Grid
