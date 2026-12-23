/-
Maps which carry a Hopf map to positive multiples of another one.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.HopfParts
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.At
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Parts
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Scaled

/-!
# Maps to positive multiples of Hopf maps

A partial diffeomorphism between two oriented manifolds may carry the functions of a Hopf map to
positive multiples of those of another one.  Then it is a map of the orbifolds, and it is covered by
isomorphisms of the bundles.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsHopfOver.isCovered_of_smul`
-/

open scoped Manifold ContDiff Quaternion
open Set TopologicalSpace

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {n : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [OrbifoldSpace I M]
  {ψ : M → ℂ × ℂ} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  [OrbifoldSpace I' M'] {ψ' : M' → ℂ × ℂ} {T : MetricFrame I M n} {T' : MetricFrame I' M' n}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {o : Manifold.Orientation I M}
  {o' : Manifold.Orientation I' M'} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {U' : M' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- **Maps which carry the functions to positive multiples** of those of another Hopf map. -/
theorem QuaternionBundle.IsHopfOver.isCovered_of_smul (hF' : F'.IsHopfOver o' ψ' U')
    (hF : F.IsHopfOver o ψ U) {j : OpenPartialHomeomorph M' M} (hj : ContMDiffOn I' I ∞ j j.source)
    (hj' : ContMDiffOn I I' ∞ j.symm j.target) {c : M' → ℝ × ℝ}
    (hc : ContMDiffOn I' 𝓘(ℝ, ℝ × ℝ) ∞ c j.source) (h0 : ∀ x ∈ j.source, 0 < (c x).1 ∧ 0 < (c x).2)
    (hψ : ∀ x ∈ j.source, ψ (j x) = ((c x).1 • (ψ' x).1, (c x).2 • (ψ' x).2))
    (ho : ∀ x ∈ j.source, (ψ' x).1 ≠ 0 → (ψ' x).2 ≠ 0 → o'.PreservesAt o j x) :
    T'.IsPositive T j ∧ F'.IsCovered F.toMetricBundle j fun x => (U' x).symm.trans (U (j x)) := by
  have h1 : F'.IsCovered F.toMetricBundle j fun x => (U' x).symm.trans (U (j x)) := by
    let O : Opens M' := ⟨j.source, j.open_source⟩
    refine .of_forall fun x₀ hx₀ => ?_
    let i := O.openPartialHomeomorphSubtypeCoe ⟨⟨x₀, hx₀⟩⟩
    have hi : ContMDiffOn I' I' ∞ i.symm i.target :=
      Manifold.contMDiffOn_symm_of_isLocalDiffeomorphAt fun x _ =>
        Manifold.isLocalDiffeomorph_subtype_val O x
    have h1 : (F'.onPart O).IsHopfBy (fun x => ψ' x) fun x => U' x :=
      ⟨fun x => hF'.map_mul x, fun x => isHopfAt_onPart_iff.2 (hF'.isHopfAt x)⟩
    have h2 := hF'.isHopfSpace.onPart O
    have hc' : ContMDiff I' 𝓘(ℝ, ℝ × ℝ) ∞ fun x : O => c x :=
      hc.comp_contMDiff contMDiff_subtype_val fun x => x.2
    have h3 := (h1.smul (hc'.comp h2.contMDiff_proj) fun x => h0 x x.2).isCovered hF.isHopfMap
      hF.isHopfSpace (h2.smul hc' fun x => h0 x x.2) hF.toIsHopfBy (j := i.trans j)
      (hj.comp' contMDiff_subtype_val.contMDiffOn) (hi.comp' hj') fun x _ => hψ x x.2
    have h4 {x : M'} (hx : x ∈ j.source) : (i.symm x : M') = x :=
      i.right_inv ((O.openPartialHomeomorphSubtypeCoe_target _).ge hx)
    refine ⟨_, ?_, _, ?_, ?_,
      (F'.isIdentification_onPart (j := i) fun _ _ => rfl).isCovered.symm.trans h3⟩
    · filter_upwards [j.open_source.mem_nhds hx₀] with x hx
      show (U' (i.symm x)).symm.trans (U (j (i.symm x))) = _
      rw [h4 hx]
    · exact ⟨(O.openPartialHomeomorphSubtypeCoe_target _).ge hx₀, mem_univ _,
        (i.symm x₀).2⟩
    · filter_upwards [j.open_source.mem_nhds hx₀] with x hx using congrArg j (h4 hx)
  refine ⟨hF'.isOver.isPositive_of_isLift hF.isOver
    (fun y _ => hF'.isHopfSpace.contMDiff_proj.mdifferentiableAt (by simp))
    (fun y _ => hF.isHopfSpace.contMDiff_proj.mdifferentiableAt (by simp)) (fun y hy hyj =>
      ⟨(hj.contMDiffAt (j.open_source.mem_nhds hyj)).mdifferentiableAt (by simp), ?_⟩)
    fun x hx => (h1 x hx).imp fun e ⟨_, he⟩ => he.toIsLift, h1⟩
  exact ho _ hyj (hF'.isHopfSpace.mem_regular_iff.1 hy).1 (hF'.isHopfSpace.mem_regular_iff.1 hy).2

end FurtherProofs.Orbifold
