/-
Maps of the strip with a pole of small residue, from maps without it.
-/
import Canon.Lemmas.Manifold.SubmersionChart
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.BlowDown

/-!
# Adding a pole to a map of the strip

Near a point of the exceptional set the coordinates of a blow-down are not coordinates of the
manifold, but become so when the second one is replaced by the slope.  A map of the strip that
crosses the exceptional set there is given a pole by adding a small number to the second coordinate,
near the crossing.

## Main definitions

* `SeidelSmith.BlowDown.IsChart`: the coordinates with the slope.
* `SeidelSmith.BlowDown.IsPoleChange`: a map of the strip with a pole, and the one without it.

## Main results

* `SeidelSmith.BlowDown.bijective_derivAt`: off the centre the blow-down is a local diffeomorphism.
* `SeidelSmith.BlowDown.exists_isChart`: the coordinates with the slope exist.
-/

open Set HeegaardFloer SymplecticKhovanov
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith.BlowDown

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {O : Set X} {f : X → ℂ} {e : X}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (B : BlowDown J O f e F)

/-- Coordinates of the manifold in which the slope replaces the second coordinate of the
blow-down. -/
structure IsChart (Θ : OpenPartialHomeomorph X F) : Prop where
  subset : Θ.source ⊆ B.finite
  apply_eq : ∀ x ∈ Θ.source, Θ x = B.toFun x + (B.slope x - B.snd (B.toFun x)) • B.vector
  contMDiffOn : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, F) ∞ Θ Θ.source
  contMDiffOn_symm : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, Fin d → ℂ) ∞ Θ.symm Θ.target

include B in
/-- The coordinates have values in a space of finite dimension. -/
theorem finiteDimensional : FiniteDimensional ℝ F := by
  let L : (Fin d → ℂ) →ₗ[ℝ] F := (derivAt (E := Fin d → ℂ)
    (fun x => B.toFun x + (B.slope x - B.snd (B.toFun x)) • B.vector) e).toLinearMap
  exact Module.Finite.of_surjective L B.bijective.2

/-- Off the centre the coordinates have an invertible derivative. -/
theorem bijective_derivAt {x : X} (hx : x ∈ B.source)
    (h0 : B.fst (B.toFun x) ≠ 0 ∨ B.snd (B.toFun x) ≠ 0) :
    Function.Bijective (derivAt (E := Fin d → ℂ) B.toFun x) := by
  set N : Set F := {y | B.fst y ≠ 0 ∨ B.snd y ≠ 0} with hN
  have hNo : IsOpen N := (isOpen_ne_fun B.fst.continuous continuous_const).union
    (isOpen_ne_fun B.snd.continuous continuous_const)
  have hU : IsOpen (B.source ∩ B.toFun ⁻¹' N) :=
    B.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage B.isOpen_source hNo
  have h1 := ((B.contMDiffOn_toFun.contMDiffAt (B.isOpen_source.mem_nhds hx)).mdifferentiableAt
    (by simp)).hasMFDerivAt
  have h2 := ((B.contMDiffOn_inverse.contMDiffAt ((B.isOpen_target.inter hNo).mem_nhds
    ⟨B.mapsTo hx, h0⟩)).mdifferentiableAt (by simp)).hasMFDerivAt
  have h3 := hasMFDerivAt_unique ((h2.comp x h1).congr_of_eventuallyEq (f₁ := id) (by
    filter_upwards [hU.mem_nhds ⟨hx, h0⟩] with y hy
    exact (B.inverse_toFun y hy.1 hy.2).symm)) (hasMFDerivAt_id x)
  have hinv : B.inverse (B.toFun x) = x := B.inverse_toFun x hx h0
  have h1' : HasMFDerivAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, F) B.toFun (B.inverse (B.toFun x))
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, F) B.toFun (B.inverse (B.toFun x))) := by
    rw [hinv]
    exact h1
  have h4 := hasMFDerivAt_unique ((h1'.comp (B.toFun x) h2).congr_of_eventuallyEq (f₁ := id) (by
    filter_upwards [(B.isOpen_target.inter hNo).mem_nhds ⟨B.mapsTo hx, h0⟩] with y hy
    exact (B.inverse_mem y hy.1 hy.2).2.symm)) (hasMFDerivAt_id (B.toFun x))
  refine ⟨Function.LeftInverse.injective (g := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, Fin d → ℂ) B.inverse
    (B.toFun x)) fun v => ContinuousLinearMap.ext_iff.1 h3 v, fun v => ?_⟩
  rw [hinv] at h4
  exact ⟨_, ContinuousLinearMap.ext_iff.1 h4 v⟩

/-- **Coordinates with the slope** near the point `e`, in any neighbourhood. -/
theorem exists_isChart [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {U : Set X} (hU : IsOpen U) (he : e ∈ U) :
    ∃ Θ : OpenPartialHomeomorph X F, B.IsChart Θ ∧ e ∈ Θ.source ∧ Θ.source ⊆ U := by
  set g : X → F := fun x => B.toFun x + (B.slope x - B.snd (B.toFun x)) • B.vector with hg
  have := B.finiteDimensional
  have hgs : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, F) ∞ g B.finite := by
    have h1 := B.contMDiffOn_toFun.mono B.finite_subset
    have h2 : ContDiff ℝ ∞ fun p : F × ℂ => p.1 + (p.2 - B.snd p.1) • B.vector :=
      contDiff_fst.add ((contDiff_snd.sub
        ((B.snd.restrictScalars ℝ).contDiff.comp contDiff_fst)).smul contDiff_const)
    exact h2.contMDiff.comp_contMDiffOn (h1.prodMk_space B.contMDiffOn_slope)
  have hge : ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, F) ∞ g e :=
    hgs.contMDiffAt (B.isOpen_finite.mem_nhds B.mem_finite)
  obtain ⟨Θ, h1, h2, h3, h4, h5⟩ := Manifold.exists_openPartialHomeomorph_of_bijective_fderiv
    (J := 𝓘(ℝ, Fin d → ℂ)) (f := g) (p := e) (B.isOpen_finite.inter hU) ⟨B.mem_finite, he⟩
    (hgs.mono inter_subset_left) (by
      have h6 := (hge.mdifferentiableAt (by simp)).mfderiv
      simp only [writtenInExtChartAt, mfld_simps, fderivWithin_univ] at h6
      have h7 := B.bijective
      rw [derivAt, h6] at h7
      simp only [chartAt_self_eq, mfld_simps] at h7 ⊢
      exact h7)
  exact ⟨Θ, ⟨fun x hx => (h2 hx).1.1, h3, h4, h5⟩, h1, fun x hx => (h2 hx).1.2⟩

/-- The map `u` of the strip is the map `w` with a pole: in the disc of radius `3 r` about `c` the
second coordinate of the blow-down is changed by the number `s`, with the cut-off `κ`. -/
structure IsPoleChange (Θ : OpenPartialHomeomorph X F) (c : ℝ × ℝ) (r : ℝ) (κ : ℝ × ℝ → ℝ) (s : ℂ)
    (w u : ℝ × ℝ → X) : Prop where
  isChart : B.IsChart Θ
  radius_pos : 0 < r
  interior : ∀ q, StripRep.distFrom c q ≤ 3 * r → q.1 ∈ Ioo (0 : ℝ) 1
  mem_times : ∀ q, StripRep.distFrom c q ≤ 3 * r → q.1 ∈ B.times
  contDiff : ContDiff ℝ ∞ κ
  eq_one : ∀ q, StripRep.distFrom c q ≤ r → κ q = 1
  eq_zero : ∀ q, 2 * r ≤ StripRep.distFrom c q → κ q = 0
  eq_outside : ∀ q ∈ HeegaardFloer.strip, 2 * r ≤ StripRep.distFrom c q → u q = w q
  mem_chart : ∀ q, StripRep.distFrom c q ≤ 3 * r → w q ∈ Θ.source
  mem_source : ∀ q, StripRep.distFrom c q ≤ 3 * r → u q ∈ B.source
  toFun_eq : ∀ q, StripRep.distFrom c q ≤ 3 * r →
    B.toFun (u q) = B.toFun (w q) + (κ q * s) • B.vector
  fst_ne_zero : ∀ q, r ≤ StripRep.distFrom c q → StripRep.distFrom c q ≤ 3 * r →
    B.fst (B.toFun (w q)) ≠ 0
  ne_zero : s ≠ 0

end SeidelSmith.BlowDown
