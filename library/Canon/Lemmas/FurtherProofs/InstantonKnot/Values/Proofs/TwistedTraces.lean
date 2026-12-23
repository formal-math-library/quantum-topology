/-
The values of twisted products of genus two from limits of traces.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Twisted.Generators
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.ActionLaw
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Proofs.Bounds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.TorusValue
import Canon.Lemmas.FurtherProofs.SurgeryFrame.Proofs.OrientedFrame

/-!
# The values of twisted products of genus two

The numbers of closed four-manifolds are traces on the homology of twisted products.  The limits of
such numbers determine the values of the surface and of the point for genus two.

## Main result

* `FurtherProofs.InstantonKnot.Values.exists_hasValues_of_tendsto`: the values.
-/

open Module Filter InstantonFloer.Admissible
open scoped Topology

noncomputable section

namespace FurtherProofs.InstantonKnot

attribute [local instance] Marked.finiteDimensional_homology

/-- The traces are the same for all twisted products of one genus. -/
theorem AreTwistedTraces.hasTraces {g : ℕ} {p q : ℝ} (h : AreTwistedTraces g p q) (B : BasicLaws)
    {A : Marked} (hA : A.IsTwistedProduct g) {a : FloerData A.orientation A.curve}
    (d : OrientationData a) : HasTraces (d.muOfMap A.surface) d.muPoint p q := by
  obtain ⟨A', a', d', hA', h⟩ := h
  obtain ⟨e, h1, h2⟩ := B.exists_equiv (hA'.isSimilar hA) d' d
  exact h.of_equiv e h1 h2

/-- **The values of twisted products** of genus two from the limits of numbers which are traces. -/
theorem Values.exists_hasValues_of_tendsto (V : Values) (L : OperatorLaws)
    {p₁ q₁ p₂ q₂ p₃ q₃ : ℕ → ℝ} (h₁ : ∀ᶠ n in atTop, AreTwistedTraces 1 (p₁ n) (q₁ n))
    (h₂ : ∀ᶠ n in atTop, AreTwistedTraces 1 (p₂ n) (q₂ n))
    (h₃ : ∀ᶠ n in atTop, AreTwistedTraces 2 (p₃ n) (q₃ n))
    (hp₃ : Tendsto (fun n => |p₃ n|) atTop (𝓝 32))
    (hq : Tendsto (fun n => q₃ n / p₃ n - (q₁ n / p₁ n + q₂ n / p₂ n)) atTop (𝓝 1)) :
    ∃ (A : Marked) (a : FloerData A.orientation A.curve) (d : OrientationData a),
      A.IsTwistedProduct 2 ∧ HasValues (d.muOfMap A.surface) d.muPoint 2 ∧
        finrank ℂ ↥(topEigenspace (d.muOfMap A.surface) d.muPoint (2 : ℕ)) = 1 := by
  have B : BasicLaws := V.basicLaws L fun A => SurgeryFrame.nonempty_orientedFrame A.orientation
  obtain ⟨A, b, hA', h⟩ := Marked.exists_isTwistedProduct_finrank_le
  obtain ⟨f⟩ := SurgeryFrame.nonempty_orientedFrame A.orientation
  obtain ⟨e⟩ := nonempty_orientationData f b
  obtain ⟨h8, hker, -⟩ := h e
  obtain ⟨_, hδ⟩ := e.exists_degree_eq_sub A.isTransverseCurve
  obtain ⟨T, hT, hT', -⟩ := e.exists_turn hδ
  have hP (x : e.homology) : e.muPoint (e.muPoint x) = (4 : ℂ) • x := by
    obtain ⟨-, -, -, τ, hτ, -⟩ := hA'
    obtain ⟨P, b', d', m, y, hP, h5, -, h6⟩ :=
      V.exists_action (A := hτ.marked A.orientation) hτ ⟨f⟩ e
    exact apply_apply_eq_of_action h5 h6 (hP.hasValues_one d').2.2.1 x
  have hq₃ : Tendsto (fun n => q₃ n / p₃ n) atTop (𝓝 1) := hq.congr' <| by
    filter_upwards [h₁, h₂] with n h h'
    rw [h.eq_zero, h'.eq_zero, zero_div, zero_div, add_zero, sub_zero]
  obtain ⟨h5, h6⟩ := trace_eq_of_tendsto hP h8 hp₃ hq₃ (h₃.mono fun n h => h.hasTraces B hA' e)
  exact ⟨A, b, e, hA', hasValues_two (L.commute_muPoint e A.isCircleMap_surface) hP (hT _) hT' h8
    (hker h5 _) h6⟩

end FurtherProofs.InstantonKnot
