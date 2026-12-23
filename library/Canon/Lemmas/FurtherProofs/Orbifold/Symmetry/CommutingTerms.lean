/-
Perturbations over orbifolds with ends which commute with automorphisms of the bundle.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Slicewise
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Ample

/-!
# Terms which commute with automorphisms

Terms of the slices at the ends of a four-dimensional orbifold give perturbations.  If these terms
commute with symmetries of the slices then the perturbations commute with all automorphisms of the
bundle whose slices are such symmetries.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.mem_commutingData_of_isWeightedTerm`: the terms
  which belong to the slices.
* `FurtherProofs.Orbifold.Perturbation.IsPathClosed.inter_commutingData`: paths of such data.
-/

open scoped Manifold Quaternion
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {Q : Perturbation F}

/-- **Data which commute with automorphisms** are joined by paths of such data. -/
theorem Perturbation.IsPathClosed.inter_commutingData
    {𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))} (hQ : Q.IsPathClosed 𝒟)
    {𝒰 : Subgroup (M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} (hQ' : (1, Q.toFun) ∈ F.commutingData 𝒰) :
    Q.IsPathClosed (𝒟 ∩ F.commutingData 𝒰) := by
  have h1 : F.commutingData 𝒰 = QuaternionBundle.keptData
      (h := fun z : {z : _ × _ // z.1 ∈ 𝒰 ∧ F.IsTurn F z.1 z.2} => z.2.2) :=
    Set.ext fun τ => ⟨fun h z => h _ z.2.1 _ z.2.2, fun h U hU b hb => h ⟨(U, b), hU, hb⟩⟩
  exact h1 ▸ hQ.inter_keptData fun z => hQ' _ z.2.1 _ z.2.2

/-- **The terms of the slices** on the ends commute with the automorphisms. -/
theorem QuaternionBundle.Ends.mem_commutingData_of_isWeightedTerm [I.Boundaryless] {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
    [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    [J.Boundaryless] {κ : Type} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
    {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} (hG : ∀ k, (N k).IsSymmetryGroup (G k))
    (h0 : ∀ x ∈ Q.support, 1 < W.time x)
    (hQ : ∀ k, ∃ φ, (W.toEnd k).IsWeightedTerm (N k).term φ {t | 0 < ε k * t} Q.toFun)
    (g : T.Stretch) : (g, Q.toFun) ∈ F.commutingData (W.symmetries G) :=
  (isSlicewise_of_isWeightedTerm (fun _ hx => Q.eq_zero fun h =>
    (one_pos.trans (h0 _ h)).not_ge hx) hQ fun k _ hu _ h =>
      ((hG k).isFreeSymmetry h hu).keeps).mem_commutingData (fun k => (hG k).le_automorphisms)
        (fun k => (hG k).innerAutomorphisms_le) g

end FurtherProofs.Orbifold
