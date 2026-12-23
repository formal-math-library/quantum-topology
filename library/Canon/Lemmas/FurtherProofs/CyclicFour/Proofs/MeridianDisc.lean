/-
A disc for a meridian in a spin open set.
-/
import Canon.Lemmas.FurtherProofs.CyclicFour.Proofs.BoundingModel
import Canon.Lemmas.SimplyConnectedFour.Proofs.Whitney.CliffordMeridian

/-!
# Discs bounded by the meridian circle of a Clifford torus

In coordinates `(p, q)` with two sheets `p = 0` and `q = 0` the circle `p = -1, |q| = 1` links the
second sheet.  If the coordinates lie in a spin open set and their circles are contractible off
the sheets, that circle bounds off the sheets a model of the whole disc which agrees with the
coordinates near the circle.

## Main results

* `FurtherProofs.CyclicFour.exists_meridianDisc`: the disc.
-/

open Set Function Filter Topology Metric Module Canon HandleCalculus.Wall SimplyConnectedFour
open scoped Manifold ContDiff

open private nearMinusOne isLocalDiffeomorph_nearMinusOne nearMinusOne_fst_ne_zero
  injective_nearMinusOne preserves_nearMinusOne exists_small_embedding isCircleTube_comp from
  Canon.Lemmas.SimplyConnectedFour.Proofs.Whitney.CliffordMeridian

noncomputable section

namespace FurtherProofs.CyclicFour

variable {X : ClosedFour} {S O : Set X.carrier}

/-- **A disc for the meridian.** -/
theorem exists_meridianDisc (hS : IsOpen S) [PathConnectedSpace ↥S] (hSO : S ⊆ O)
    {v : singularHomology 1 ↥(framesOn X.orientation O) →+ ZMod 2} (hv : IsTurnOdd v)
    {e : ℂ × ℂ → X.carrier} (he : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ e)
    (hei : Injective e) (hmem : ∀ z, e z ∈ S ↔ z.1 ≠ 0 ∧ z.2 ≠ 0) (heO : ∀ z, e z ∈ O)
    (hnull : IsContracted S e univ) :
    ∃ (E : ℂ × ℂ → X.carrier) (W : Set (ℂ × ℂ)),
      IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ E ∧ Injective E ∧ range E ⊆ S ∧
      IsOpen W ∧ (∀ θ : Circle, ((-1 : ℂ), (θ : ℂ)) ∈ W) ∧ EqOn E e W := by
  let ν := nearMinusOne
  have hνl := isLocalDiffeomorph_nearMinusOne
  have hν1 := nearMinusOne_fst_ne_zero
  have hνi := injective_nearMinusOne
  let c : ℂ × ℂ → X.carrier := e ∘ ν
  have hc : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ c := fun z =>
    IsLocalDiffeomorphAt.comp _ _ (hνl z) (he _)
  have hci : Injective c := hei.comp hνi
  have hcS : ∀ z, c z ∈ S ↔ z.2 ≠ 0 := fun z => (hmem _).trans (and_iff_right (hν1 z))
  obtain ⟨o, ho⟩ := exists_orientation_preserves hc
  obtain ⟨P, hP, hPi, hPo, hP0⟩ := exists_planesTube o
  obtain ⟨κ, hκ, hκi, hκo, hκ2⟩ := exists_small_embedding o
  -- the small model, in the coordinates of the chart
  let j : ℂ × ℂ → X.carrier := c ∘ κ
  have hj : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ j := fun z =>
    IsLocalDiffeomorphAt.comp _ _ (hκ z) (hc _)
  have hjS : range j ⊆ S := range_subset_iff.2 fun z => (hcS _).2 (hκ2 z)
  let Q : CircleModel → ℂ × ℂ := ν ∘ P
  have hQ : IsLocalDiffeomorph ((𝓡 3).prod (𝓡 1)) 𝓘(ℝ, ℂ × ℂ) ∞ Q := fun x =>
    IsLocalDiffeomorphAt.comp _ _ (hP x) (hνl _)
  have hQ0 : ∀ θ : Circle, Q (0, θ) = ((-1 : ℂ), (θ : ℂ)) := fun θ => by
    simp [Q, ν, nearMinusOne, hP0, squash]
  have hU : IsCircleTube X (c ∘ P) :=
    isCircleTube_comp hc hci ho hP hPi hPo
  -- the embedding of the planes between the two
  have hκν : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (κ ∘ ν) := fun z =>
    IsLocalDiffeomorphAt.comp _ _ (hνl z) (hκ _)
  have hνo := preserves_nearMinusOne o
  have hκνo : (planesOrientation o).Preserves (planesOrientation o) (κ ∘ ν) := fun z =>
    Manifold.Orientation.PreservesAt.comp (hκo _) (hνo z)
      (hκ.contMDiff.mdifferentiableAt (by simp)) (hνl.contMDiff.mdifferentiableAt (by simp))
  have hjo : (planesOrientation o).Preserves X.orientation j := fun z =>
    Manifold.Orientation.PreservesAt.comp (ho _) (hκo z)
      (hc.contMDiff.mdifferentiableAt (by simp)) (hκ.contMDiff.mdifferentiableAt (by simp))
  have hUS : ∀ θ, (c ∘ P) (0, θ) ∈ S := fun θ => (hcS _).2 (by simp [hP0])
  have hV : IsCircleTube X (j ∘ Q) := isCircleTube_comp (P := (κ ∘ ν) ∘ P) hc hci ho
    (fun x => IsLocalDiffeomorphAt.comp _ _ (hP x) (hκν _)) ((hκi.comp hνi).comp hPi) fun x =>
      Manifold.Orientation.PreservesAt.comp (hκνo _) (hPo x)
        (hκν.contMDiff.mdifferentiableAt (by simp)) (hP.contMDiff.mdifferentiableAt (by simp))
  have hVS : ∀ θ, (j ∘ Q) (0, θ) ∈ S := fun θ => hjS (mem_range_self _)
  have hQc : Continuous fun θ : Circle => Q (0, θ) :=
    hQ.contMDiff.continuous.comp (continuous_const.prodMk continuous_id)
  have hPc : Continuous fun θ : Circle => P (0, θ) :=
    hP.contMDiff.continuous.comp (continuous_const.prodMk continuous_id)
  have hval := apply_frameLoop_planes hv hc ho (fun z => heO _) hκν hκνo hP hPo hU hV
  obtain ⟨E, W, hE, hEi, -, hES, hW, hQW, hEW⟩ := exists_bounding_extension (o := o) (Θ := e) hS
    hQ hj (hci.comp hκi) hjo hjS hU hUS hV hVS
    (homotopic_of_nullhomotopic
      (hnull _ ⟨⟨fun θ => Q (0, θ), hQc⟩, fun θ => ⟨mem_univ _, rfl⟩⟩)
      (hnull _ ⟨⟨fun θ => ν (κ (Q (0, θ))), hνl.contMDiff.continuous.comp
        (hκ.contMDiff.continuous.comp hQc)⟩, fun θ => ⟨mem_univ _, rfl⟩⟩))
    (hv.restrictHom hSO) (by
      rw [restrictHom_closedCurveClass, restrictHom_closedCurveClass]
      exact hval)
  exact ⟨E, W, hE, hEi, hES, hW, fun θ => hQ0 θ ▸ hQW θ, hEW⟩

end FurtherProofs.CyclicFour
