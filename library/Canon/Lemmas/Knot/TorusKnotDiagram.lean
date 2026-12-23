/-
The positive closed braid diagram of a torus knot.
-/
import Canon.Diagram.Positive
import Canon.Lemmas.Braid.ClosedBraid.TorusKnot
import Canon.Lemmas.Braid.ClosedBraid.WellDefined
import Canon.Lemmas.Braid.ClosureDiagram.SeifertCircles
import Canon.Lemmas.Braid.PositiveSubmonoid
import Canon.Lemmas.Diagram.PresentsComponents

/-!
# The positive diagram of a torus knot

For `p ≥ 1` and `q ≥ 2` coprime, the torus knot `T(p, q)` of the three-sphere is the closure of
the torus braid `(σ₁ σ₂ ⋯ σ_{q-1}) ^ p` on `q` strands (`Braid.exists_isClosure_torusBraid`).
Hence the closure diagram of this positive braid word, directed along the braid, is a diagram of
the knot: a positive planar diagram with `(q - 1) p` crossings whose oriented smoothing, the
state without `B`-smoothings, has `q` circles (`Braid.numCircles_closureDiagram_not`).

* `Knot.isDiagramOfSphere_closureDiagram_torusKnot`: the closure diagram of the positive word of
  the torus braid is a diagram of `T(p, q)`.
* `Knot.exists_isDiagramOfSphere_torusKnot_isPositive`: the positive diagram of `T(p, q)`, with
  its numbers of crossings and of Seifert circles.
-/

open scoped Manifold

namespace Knot

/-- **The closed braid diagram of a torus knot.**  For `p ≥ 1` and `q ≥ 2` coprime, the closure
diagram of the positive braid word `(σ₁ σ₂ ⋯ σ_{q-1}) ^ p` on `q` strands, directed along the
braid, is a diagram of the torus knot `T(p, q)` of the three-sphere. -/
theorem isDiagramOfSphere_closureDiagram_torusKnot {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q)
    (h : Int.gcd (p : ℤ) (q : ℤ) = 1) :
    Diagram.PD.IsDiagramOfSphere
      (Braid.closureDiagram
        (List.replicate p ((List.finRange (q - 1)).map fun i => (i, true))).flatten)
      (Braid.closureOrientation _) (Knot.torusKnot (p : ℤ) (q : ℤ) h) := by
  -- the positive word of the torus braid
  obtain ⟨w, hw⟩ : ∃ w : List (Fin (q - 1) × Bool),
      w = (List.replicate p ((List.finRange (q - 1)).map fun i => (i, true))).flatten := ⟨_, rfl⟩
  rw [← hw]
  have hmk : Braid.BraidGroup.mk q (FreeGroup.mk w) = Braid.torusBraid q p := by
    rw [hw, Braid.ClosedBraid.mk_flatten_replicate, Braid.mk_map_true_eq_prod,
      Braid.torusBraid_natCast]
  -- the torus knot is the image in the sphere of a closed braid of this word
  obtain ⟨K₀, ⟨w₀, L', hw₀, hL', hiso⟩, hK₀⟩ := Braid.exists_isClosure_torusBraid q p hq hp h
  obtain ⟨L'', hL'', hiso'⟩ := hL'.exists_isotopic_of_mk_eq (w' := w) (hw₀.trans hmk.symm)
  obtain ⟨D, hP, L₃, h1, h2⟩ := hL''.isDiagramOf
  rw [← hK₀]
  exact ⟨K₀, Link.IsotopicB.refl _, D, hP, L₃, (hiso.symm.trans hiso').trans h1, h2⟩

/-- **The torus knot `T(p, q)` has a positive diagram with `(q - 1) p` crossings and `q` Seifert
circles**, for `p ≥ 1` and `q ≥ 2` coprime: the closure diagram of the positive braid word
`(σ₁ σ₂ ⋯ σ_{q-1}) ^ p` on `q` strands, directed along the braid.  The diagram is planar, it has
one component, and its state without `B`-smoothings, the oriented smoothing, has `q` circles. -/
theorem exists_isDiagramOfSphere_torusKnot_isPositive {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q)
    (h : Int.gcd (p : ℤ) (q : ℤ) = 1) :
    ∃ (P : Diagram.PD) (o : P.Orientation),
      P.IsDiagramOfSphere o (Knot.torusKnot (p : ℤ) (q : ℤ) h) ∧ P.IsPlanar ∧
        P.numComponentsB = 1 ∧ P.IsPositive o ∧ P.numCrossings = (q - 1) * p ∧
        P.numCircles (fun _ => false) = q := by
  have hd := isDiagramOfSphere_closureDiagram_torusKnot hp hq h
  obtain ⟨w, hw⟩ : ∃ w : List (Fin (q - 1) × Bool),
      w = (List.replicate p ((List.finRange (q - 1)).map fun i => (i, true))).flatten := ⟨_, rfl⟩
  rw [← hw] at hd
  have hpos : ∀ a ∈ w, a.2 = true := by
    intro a ha
    rw [hw] at ha
    obtain ⟨l, hl, hal⟩ := List.mem_flatten.1 ha
    rw [List.eq_of_mem_replicate hl] at hal
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hal
    rfl
  have hlen : w.length = (q - 1) * p := by
    rw [hw, List.length_flatten, List.map_replicate, List.sum_replicate, List.length_map,
      List.length_finRange, smul_eq_mul, mul_comm]
  refine ⟨Braid.closureDiagram w, Braid.closureOrientation w, hd,
    Braid.isPlanar_closureDiagram w, hd.numComponents_eq, fun c => ?_, hlen,
    Braid.numCircles_closureDiagram_of_forall_eq_true hpos⟩
  exact (Braid.sign_closureOrientation w c).trans (if_pos (hpos _ (List.get_mem w c)))

end Knot
