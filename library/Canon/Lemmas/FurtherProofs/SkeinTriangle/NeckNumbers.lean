/-
The endomorphisms of a neck computed from any data outside of it.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.EndsMap
import Canon.Lemmas.FurtherProofs.SkeinTriangle.CommonCoefficients

/-!
# Numbers of solutions outside a neck

The maps made inside a neck have the same coefficients for all slices which contain the neck.  The
endomorphisms which count solutions outside the neck can be computed from any data with unique
continuation there.

## Main result

* `FurtherProofs.SkeinTriangle.isNeckAction_number`
-/

open Function Manifold Set
open scoped ContDiff

noncomputable section

namespace FurtherProofs.SkeinTriangle

open Orbifold Bordism

variable {N J : FloerSlice} {M : Type} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] [T2Space M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T}
  {W : F.Ends (slice (Sum.elim (fun _ : Unit => N) fun _ : Unit => J)
    (Sum.elim (fun _ : Unit => N) noSlice)) (endSign (Unit ⊕ Unit) (Unit ⊕ Empty))}
  {Q : Perturbation F}

/-- **The endomorphisms of a neck** can be computed from any data outside of it. -/
theorem isNeckAction_number (hJ : J.IsEven) {u : J.Generator → ℤ}
    {p : J.Generator → J.Generator → J.Generator → ℤ}
    {R : Bordism (Sum.elim (fun _ : Unit => N) fun _ : Unit => J)
      (Sum.elim (fun _ : Unit => N) noSlice)}
    (hR : ∀ {r r' b}, R.IsCount r r' b → IsNeckAction u p N.boundary (neckMap b)) {r r'}
    (hr : Injective r) (hr' : Injective r') (σ : Bordism.SignSystem W Q r r')
    (hM : HasIndexStep (SliceType.indexStep FloerSlice) (𝓘(ℝ, ℝ).prod (𝓡 3)) M)
    (h : ∀ U : Set M, IsClopenOnStrata (𝓘(ℝ, ℝ).prod (𝓡 3)) U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    {i S} (hi : R.IsIsomorphism (W.toBordism hM h) i S)
    {P : Family F Unit} (hP : P.IsOver W Q) {R₀ : ℝ}
    (hPR : ∀ l, (P.metric l, P.term l) ∈ W.continuationData R₀)
    (hreg : ∀ x, (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x} 0) :
    IsNeckAction u p N.boundary (neckMap fun x y => σ.number hP univ (limits x y)) := by
  obtain ⟨b, hb⟩ := R.exists_isCount hr hr'
  obtain ⟨c, hc⟩ := (W.toBordism hM h).exists_isCount hr hr'
  obtain ⟨s, hs⟩ := exists_neckMap_sub_mem hJ
    ((hi.isHomotopic hb hc).trans (σ.isHomotopic_number hM h hP hPR hreg hc))
  exact (hR hb).of_sub_mem hs

end FurtherProofs.SkeinTriangle
