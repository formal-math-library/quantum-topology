/-
The connection over the cylinder that joins two singular connections, as a path over the orbifold.
-/
import Canon.Lemmas.InstantonFloer.SobolevSections.CylinderModuli
import Canon.Lemmas.FurtherNotions.ProductSolutions.Sections
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceFieldSum
import Canon.Lemmas.FurtherProofs.SingularForms.SphereSections

/-!
# Joining connections over the orbifold of a link

The connection over the cylinder which joins two singular connections of the three-sphere is a
smooth path of connections over the orbifold of the link.  It is constant for large times.

## Main result

* `FurtherProofs.Orbifold.IsSphere.exists_isConnectionPath_joining`
-/

open scoped ContDiff Quaternion
open SingularInstanton
open FurtherProofs.InstantonKnot (pathForm readForm readPath readPath_productGram)

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X]
  [CompactSpace (OrbifoldSpace.Cover I X)] {T : MetricFrame I X 3} {F : QuaternionBundle T}
  {V : Set ℍ[ℝ]} {G R : Gram} {A₀ α β : Form} {r : X → ℍ[ℝ]}

/-- **The joining connection** is a smooth path over the orbifold, constant for large times. -/
theorem IsSphere.exists_isConnectionPath_joining (h : IsSphere V G A₀ R F r)
    (hα : α ∈ configurationSpace V G A₀) (hβ : β ∈ configurationSpace V G A₀) :
    ∃ b : ℝ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ], F.IsConnectionPath b ∧
      (∀ t ≤ -2, b t = toForm V R r F (α - A₀)) ∧ (∀ t, 2 ≤ t → b t = toForm V R r F (β - A₀)) ∧
        ∀ p : ℝ × X, r p.2 ∈ V → pathForm b p = readPath (fun _ x => productGram (R x))
          (Prod.map id r) (joiningConnection A₀ α β - fun _ => (0, A₀)) p := by
  have key {θ : Form} (hθ : θ ∈ configurationSpace V G A₀) {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) :
      F.IsConnectionPath fun t => σ t • toForm V R r F (θ - A₀) :=
    ⟨(h.isConnection_toForm hθ).path.isSmooth.smul (φ := fun p : ℝ × X => σ p.1)
      (hσ.comp_contMDiff contMDiff_fst), fun t x i => by simp [(h.isConnection_toForm hθ).2]⟩
  have h1 : ContDiff ℝ ∞ fun t : ℝ => Real.smoothTransition (t - 1) :=
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  refine ⟨_, (key hα (Real.smoothTransition.contDiff.comp contDiff_neg)).add (key hβ h1),
    fun t ht => ?_, fun t ht => ?_, fun p hp => ?_⟩
  · simp [Real.smoothTransition.one_of_one_le (show 1 ≤ -t by linarith),
      Real.smoothTransition.zero_of_nonpos (show t - 1 ≤ 0 by linarith)]
  · simp [Real.smoothTransition.one_of_one_le (show 1 ≤ t - 1 by linarith),
      Real.smoothTransition.zero_of_nonpos (show -t ≤ 0 by linarith)]
  · rw [readPath_productGram]
    have h2 : (joiningConnection A₀ α β - (fun _ => (0, A₀) : PairPath)) p.1 =
        (0, Real.smoothTransition (-p.1) • (α - A₀) + Real.smoothTransition (p.1 - 1) • (β - A₀)) :=
      add_sub_cancel_left _ _
    rw [h2]
    refine PiLp.ext (Fin.cases rfl fun i => ?_)
    show Real.smoothTransition (-p.1) • toForm V R r F (α - A₀) p.2 i +
      Real.smoothTransition (p.1 - 1) • toForm V R r F (β - A₀) p.2 i = ∑ a, R (r p.2) i a •
        (Real.smoothTransition (-p.1) • (α - A₀) a (r p.2) +
          Real.smoothTransition (p.1 - 1) • (β - A₀) a (r p.2))
    simp only [toForm_apply _ hp, readForm, Finset.smul_sum, smul_add, Finset.sum_add_distrib]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

end FurtherProofs.Orbifold
