import Canon.Lemmas.FurtherProofs.HTriangulationLimit.NoLimit
import Canon.Lemmas.FurtherProofs.HTriangulationLimit.Proofs.FigureEight
import Canon.Lemmas.FurtherProofs.HTriangulationLimit.Proofs.FiveTwo
import Canon.Lemmas.FurtherProofs.PrintedClaims.AndersenKashaev

/-!
# The conjecture of Andersen and Kashaev for `4₁` and `5₂`: a counterexample to our formal reading

Conjecture 1 of Andersen and Kashaev's paper on a TQFT from quantum Teichmüller theory gives a
hyperbolic knot `K` a function `J(ℏ, x)` with three properties.  By the second one, for every
one-vertex H-triangulation of the pair the partition function `Z`, multiplied by
`Φ_b((π - ω(K)) / (2πi√ℏ))` and a phase, tends to `exp (-iπ/12) J(ℏ, 0)` as the weights `ω` tend to
`0` on the knot and to `2π` on all other edges.  Theorem 5 says that the conjecture is true for the
knots `4₁` and `5₂` in the 3-sphere.  **Our formalisation of it fails in Lean for both of them**; no mathematician has checked this: the second property, as we formalise it, fails in Lean,
whatever the function `J`.

**The witness** is a one-vertex H-triangulation by 14 tetrahedra for `4₁`, and by 15 for `5₂`.  Two
of its tetrahedra, of opposite signs, have the angles `α` and `β` at the knot, and the delta factors
of the integral for `Z` force the variables of their quantum dilogarithms to be equal.  As `α` and
`β` tend to zero, the poles of the two dilogarithms pinch the line of integration, and `Z` grows
like `1 / (α + β)`.  The factor `Φ_b` vanishes only as fast as the weight of the knot, which is the
sum of `α`, `β` and further angles.  So the product is unbounded near the limit, for every `b > 0`.

The paper computes `Z` on one H-triangulation of each knot and appeals to the invariance of `Z`.
But `Z` is invariant under moves through positive angles only, and close to the limit such moves do
not join all H-triangulations.  For the triangulations of the paper the three properties are true:
`StateIntegral.figureEight_volume_asymptotics_proved`,
`QuantumTeichmuller.semiclassicalLimit_fiveTwoTriangulation`.

## Main results

* `FurtherProofs.AndersenKashaev.exists_unbounded`: the witness.
* `FurtherProofs.AndersenKashaev.not_isHTriangulationLimit`: our formalisation of property (2) fails in Lean for every `J`.
* `FurtherProofs.AndersenKashaev.not_printedConjecture`: **The printed claim, as the library states it, fails in Lean.**
-/

noncomputable section

open Filter QuantisationTheory.FiveTwo QuantumTeichmuller TuraevViro
open FurtherProofs.HTriangulationLimit
open scoped Manifold Real Topology

namespace FurtherProofs.AndersenKashaev

variable {o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

open Classical in
/-- **Pinched H-triangulations have no limit.**  Let `X` be pinched, and let some angles that may be
zero give the weight `0` to one edge and `2π` to the others.  If `X` or its reverse is a one-vertex
H-triangulation with this edge for the knot, then its partition functions, multiplied by the factor
of the weight of the knot, are unbounded as the weights tend to these values. -/
theorem exists_unbounded_of_isPinched {X : OrderedTriangulation} {c c' : X.Tet} {w : X.Face → ℝ}
    (h : IsPinched X c c' w) {t₀ : X.Tet} {s₀ : TetEdge} (h₀ : t₀ ≠ c) (h₀' : t₀ ≠ c')
    (ha : ∃ a : X.Tet → Fin 3 → ℝ, (∀ t j, 0 ≤ a t j) ∧ (∀ t, ∑ j, a t j = π) ∧ a c 0 = 0 ∧
      a c' 0 = 0 ∧ angleWeight a = Function.update (fun _ : X.Edge => 2 * π) (X.edge t₀ s₀) 0)
    (hX : X.IsOneVertexHTriangulation o K (X.edge t₀ s₀) ∨
      X.reverse.IsOneVertexHTriangulation o K (X.edge t₀ s₀)) :
    ∃ (Y : OrderedTriangulation) (e : Y.Edge), Y.IsOneVertexHTriangulation o K e ∧
      ∀ b : ℝ, 0 < b → (∀ α : Y.Shape, ∃ z, α.HasPartitionValue b z) ∧
        ∀ Z : Y.Shape → ℂ, (∀ᶠ α in knotLimit Y e, α.HasPartitionValue b (Z α)) →
          ∀ C : ℝ, ∃ᶠ α in knotLimit Y e, C < ‖knotFactor b (α.weight e) * Z α‖ := by
  rcases hX with hX | hX
  · refine ⟨X, _, hX, fun b hb => ⟨fun α => ?_, fun Z => h.frequently_lt_norm ha rfl h₀ h₀' hb⟩⟩
    obtain ⟨r, L, C, -, -, -, -, hL⟩ := h.exists_hasPartitionValue
    exact ⟨_, hL (isParameter_ofReal hb) α⟩
  · refine ⟨X.reverse, _, hX, fun b hb => ⟨fun α => ?_, fun Z =>
      h.reverse.frequently_lt_norm ha rfl h₀ h₀' hb⟩⟩
    obtain ⟨r, L, C, -, -, -, -, hL⟩ := h.reverse.exists_hasPartitionValue
    exact ⟨_, hL (isParameter_ofReal hb) α⟩

/-- **The witness.**  For the figure-eight knot and for the knot `5₂` in the oriented 3-sphere there
is a one-vertex H-triangulation `Y` with partition functions for all shapes and all real `b > 0`, on
which `Φ_b((π - ω(K)) / (2πi√ℏ)) Z` is unbounded as the weights tend to `0` on the knot and to `2π`
on the other edges. -/
theorem exists_unbounded (hK : K.IsotopicB Knot.figureEight.toSphere ∨ Knot.IsFiveTwo K) :
    ∃ (Y : OrderedTriangulation) (e : Y.Edge), Y.IsOneVertexHTriangulation o K e ∧
      ∀ b : ℝ, 0 < b → (∀ α : Y.Shape, ∃ z, α.HasPartitionValue b z) ∧
        ∀ Z : Y.Shape → ℂ, (∀ᶠ α in knotLimit Y e, α.HasPartitionValue b (Z α)) →
          ∀ C : ℝ, ∃ᶠ α in knotLimit Y e, C < ‖knotFactor b (α.weight e) * Z α‖ := by
  rcases hK with hK | hK
  · obtain ⟨w, hw⟩ := exists_isPinched_figureEight
    exact exists_unbounded_of_isPinched hw (t₀ := (0 : Fin 14))
      (show (0 : Fin 14) ≠ 2 by decide) (show (0 : Fin 14) ≠ 3 by decide)
      exists_angleWeight_figureEight (isOneVertexHTriangulation_figureEight hK o)
  · obtain ⟨w, hw⟩ := exists_isPinched_fiveTwo
    exact exists_unbounded_of_isPinched hw (t₀ := (0 : Fin 15))
      (show (0 : Fin 15) ≠ 2 by decide) (show (0 : Fin 15) ≠ 3 by decide)
      exists_angleWeight_fiveTwo (isOneVertexHTriangulation_fiveTwo hK o)

/-- **Our formalisation of property (2) fails in Lean** for the figure-eight knot and for the knot `5₂`, whatever the function
`J`. -/
theorem not_isHTriangulationLimit
    (hK : K.IsotopicB Knot.figureEight.toSphere ∨ Knot.IsFiveTwo K) (J : ℝ → ℝ → ℂ) :
    ¬ IsHTriangulationLimit o K J := by
  intro h
  obtain ⟨Y, e, hY, hb⟩ := exists_unbounded (o := o) hK
  obtain ⟨p, -, hp⟩ := h Y e hY
  obtain ⟨Z, hZ, hlim⟩ := hp (1 : ℝ) (by simp) (by simp)
  obtain ⟨α, h1, h2⟩ := (((hb 1 one_pos).2 Z hZ _).and_eventually
    (hlim.norm.eventually_lt_const (lt_add_one _))).exists
  have h3 : ∀ r s : ℝ, ‖Complex.exp (-(Complex.I * r) / s)‖ = 1 := fun r s => by
    rw [show -(Complex.I * r) / s = ((-r / s : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, h3, mul_one] at h2
  exact lt_asymm h1 h2

/-- **The conjecture as printed, in our formal reading, fails in Lean** for the figure-eight knot and
for the knot `5₂`, with either orientation of the 3-sphere. -/
theorem not_printedConjecture
    (hK : K.IsotopicB Knot.figureEight.toSphere ∨ Knot.IsFiveTwo K) : ¬ PrintedConjecture o K :=
  fun ⟨J, _, _, h, _⟩ => not_isHTriangulationLimit hK J h

end FurtherProofs.AndersenKashaev

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
