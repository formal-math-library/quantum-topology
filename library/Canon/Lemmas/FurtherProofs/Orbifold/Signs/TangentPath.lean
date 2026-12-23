/-
The complex structure of a vector field tangent to a link.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.TangentField
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.UnitForms

/-!
# The complex structure of a field tangent to a link

The trajectories of singular connections are oriented with the complex structure of a vector field
tangent to the link.  It is not smooth over the orbifold, but it is joined to a smooth one by a path
of complex structures.

## Main result

* `FurtherProofs.Orbifold.SliceDatum.exists_unitForm_readField`: the path.
-/

open scoped Manifold NNReal Quaternion
open Set SingularInstanton

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- **The complex structure of a field tangent to the link** is joined to one which is smooth. -/
theorem SliceDatum.exists_unitForm_readField {N : SliceDatum (𝓡 3)} {n : ℕ}
    {Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {ζ : SimpleFunction}
    {j : OpenPartialHomeomorph N.Slice (ConeSphere ζ)} {G R : Gram} {A₀ : Form}
    (hζ : IsDefiningFunction Γ ζ.toFun)
    (hj : ∀ x, ∃ e, IsLift (I := 𝓡 3) (I' := 𝓡 3) j x e)
    (h : IsSphere Γ.complement G A₀ R N.bundle fun x => (j x).1) (J : TangentField Γ.link) :
    ∃ f : Icc (0 : ℝ) 1 → N.UnitForm, (f ⟨0, by simp⟩).IsSmooth ∧
      (∀ x, (j x).1 ∈ Γ.complement →
        (f ⟨1, by simp⟩).toFun x = -readField G R (fun x => (j x).1) (unitField G J.toFun) x) ∧
      Continuous (fun s => (f s).product) ∧ Continuous (fun s => (f s).commutator) ∧
        Continuous fun s => (f s).jetStructure := by
  have h1 : ∃ (w w' : N.Slice → PiLp 2 fun _ : Fin 3 => ℝ) (C : ℝ≥0),
      (MetricBundle.trivial N.frame ℝ).forms.IsSmooth w ∧ (∀ x, ‖w x‖ = 1) ∧
      N.frame.IsRoughForm {x | (j x).1 ∉ Γ.complement} C w ∧
      N.frame.IsRoughForm {x | (j x).1 ∉ Γ.complement} C w' ∧ (∀ x, ‖w' x‖ = 1) ∧
      (∀ x ∉ {x | (j x).1 ∉ Γ.complement},
        w' x = -readField G R (fun x => (j x).1) (unitField G J.toFun) x) ∧
      ∀ x, 1 ≤ ‖w x + w' x‖ := by
    obtain ⟨w, hw, hw1, c, hc, hwc⟩ := exists_isSmooth_inner_readField_ge hζ hj h J
    obtain ⟨hJ1, C, hC⟩ := exists_isRoughForm_readField hζ hj h J
    have hw1' (x : N.Slice) : ‖-w x‖ = 1 := (norm_neg _).trans (hw1 x)
    obtain ⟨w', C', h1⟩ := hC.neg.exists_extension h.isClosed (fun x hx =>
      (norm_neg _).trans (hJ1 x (not_not.1 hx))) hw.neg hw1' fun x hx => by
        rw [inner_neg_neg]
        exact hc.le.trans (hwc x (not_not.1 hx))
    exact ⟨_, w', C', hw.neg, hw1', h1⟩
  obtain ⟨w, w', C, hw, hw1, hwC, hwC', hw1', hwu, hww⟩ := h1
  obtain ⟨v, rfl⟩ := SliceDatum.exists_unitForm_of_isSmooth hw hw1
  obtain ⟨v', rfl⟩ := SliceDatum.exists_unitForm h.isThin hwC' hw1'
  obtain ⟨f, h0, h1, h2⟩ := SliceDatum.exists_unitForm_path h.isThin hwC hwC' one_pos hww
  exact ⟨f, h0 ▸ hw, fun x hx => h1 ▸ hwu x (not_not.2 hx), h2⟩

end FurtherProofs.Orbifold
