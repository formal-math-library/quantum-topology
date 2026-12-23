/-
The data of symplectic Khovanov cohomology for the unknot as a braid on one strand.
-/
import Canon.Lemmas.FurtherNotions.KahlerFloer.SphereCohomology
import Canon.Lemmas.SymplecticKhovanov.BraidLoops
import Canon.SymplecticKhovanov.Invariant.Data

/-!
# One strand

Along the constant loop, which represents the trivial braid, transport fixes the sphere of Hermitian
matrices.  So the Floer data of this sphere with itself give data of the symplectic Khovanov
cohomology on one strand.

## Main results

* `KhovanovStudies.SymplecticKhovanov.exists_standing_transport`
* `KhovanovStudies.SymplecticKhovanov.exists_invariantData_one`
-/

open Set EmbeddedKahler SymplecticKhovanov Braid SeidelSmith.Transport FurtherNotions.KahlerFloer
open FurtherNotions.AbouzaidSmith.Sphere FurtherTheory.SymplecticKhovanov
open HeegaardFloer (CoherentOrientation)

namespace KhovanovStudies.SymplecticKhovanov

/-- Standing still is a loop of the trivial braid. -/
theorem isBraidLoop_const {m : ℕ} {t : Fin m → ℝ} (ht : StrictMono t) (h0 : ∑ k, t k = 0) :
    IsBraidLoop t 1 fun _ k => (t k : ℂ) := by
  have hinj : Function.Injective fun k => (t k : ℂ) := Complex.ofReal_injective.comp ht.injective
  refine ⟨⟨contDiff_const, rfl, rfl, fun _ _ => ⟨hinj, by simpa using congrArg Complex.ofReal h0⟩⟩,
    _, Path.refl _, BraidLoops.segmentPath ht, [], ⟨continuousOn_const, fun _ => ⟨hinj, rfl⟩⟩,
    ⟨by fun_prop, fun s => ⟨BraidLoops.segment_injective ht s, rfl⟩⟩, map_one _, ?_⟩
  exact ⟨(Path.Homotopy.reflTransSymm _).trans
    ((Path.Homotopy.transRefl _).symm.hcomp (Path.Homotopy.refl _))⟩

/-- **Transport along constant points fixes the sphere** of one arc. -/
theorem exists_standing_transport {t : Fin (2 * 1) → ℝ} (ht : StrictMono t) {L : Set (Slice 1)}
    (hL : IsNestedMatchingLagrangian 1 t L) : ∃ (c σ : ℝ) (U : Slice 1 → ℝ → Slice 1),
      IsRescaledTransport (fun _ => fibre 1 fun k => (t k : ℂ)) c σ U ∧ (∀ y ∈ L, ‖y‖ ^ 2 / 4 ≤ c) ∧
        ∀ s ∈ Icc 0 (1 + σ), ∀ y ∈ L, U y s = y := by
  have hlt : t 0 < t 1 := ht (by decide)
  have hr : 0 < (t 0 - t 1) ^ 2 / 2 :=
    div_pos (pow_two_pos_of_ne_zero (sub_ne_zero.2 hlt.ne)) two_pos
  have hF : fibre 1 (fun k => (t k : ℂ)) =
      quadric (E := Slice 1) adjointMap (((t 0 - t 1) ^ 2 / 2 : ℝ) : ℂ) := by
    refine (fibre_one _).trans (congrArg (quadric (E := Slice 1) adjointMap) ?_)
    push_cast
    ring
  have hP := isExactPath_of_isNested hL
  have hLF : L ⊆ fibre 1 fun k => (t k : ℂ) := hP.mapsTo 0 (left_mem_Icc.2 zero_le_one)
  obtain ⟨c, σ, U, -, hU, hc, -⟩ := (isTameFamily_fibreEquation le_rfl).exists_transport
    (β := fun _ k => (t k : ℂ)) contDiff_const
    (fun _ _ => Complex.ofReal_injective.comp ht.injective) hP.isCompact
    (hLF.trans_eq (level_fibreEquation le_rfl _).symm)
  simp only [level_fibreEquation le_rfl] at hU
  exact ⟨c, σ, U, hU, hc, fun s hs y hy => eq_self_of_isRescaledTransport hr
    (by simpa only [hF] using hU) ((isNestedMatchingLagrangian_one_iff hlt _).1 hL ▸ hy)
    (hc y hy) s hs⟩

/-- **There are data on one strand** with the Floer cohomology of a two-sphere, over every
commutative ring and for all systems of orientations. -/
theorem exists_invariantData_one : ∃ D : InvariantData 1 (1 : BraidGroup 1),
    ∀ (R : Type) [CommRing R]
      (o : CoherentOrientation {D.floer.J} D.floer.firstSet D.floer.secondSet) (k : ℤ),
      (k = 0 ∨ k = 2 → Nonempty (D.floer.cohomologyOver R o k ≃ₗ[R] R)) ∧
        (k ≠ 0 → k ≠ 2 → Subsingleton (D.floer.cohomologyOver R o k)) := by
  obtain ⟨θ₀, F, -, hF⟩ := exists_floerData_cohomology
  have ht := strictMono_symmetricPoints 1
  have hL := isNestedMatchingLagrangian_roundSphere
  obtain ⟨c, σ, U, hU, hc, hs⟩ := exists_standing_transport ht hL
  have hθ := F.isGradedLagrangian_fst.2.2.2.2
  have him : ∀ s ∈ Icc 0 (1 + σ), (fun y => U y s) '' roundSphere = roundSphere := fun s h =>
    (image_congr (hs s h)).trans (image_id' _)
  have h1 : 1 + σ ∈ Icc 0 (1 + σ) := right_mem_Icc.2 (by linarith [hU.rescaling_pos])
  obtain ⟨F', hF'⟩ : ∃ F' : FloerData sphereFibre (fibreVolume 1) roundSphere (fun _ => θ₀)
      ((fun y => U y (1 + σ)) '' roundSphere) fun _ => θ₀,
      ∀ (R : Type) [CommRing R] (o : CoherentOrientation {F'.J} F'.firstSet F'.secondSet) (k : ℤ),
        (k = 0 ∨ k = 2 → Nonempty (F'.cohomologyOver R o k ≃ₗ[R] R)) ∧
          (k ≠ 0 → k ≠ 2 → Subsingleton (F'.cohomologyOver R o k)) := by
    rw [him _ h1]
    exact ⟨F, hF⟩
  exact ⟨{
    points := symmetricPoints 1
    strictMono := ht
    sum_eq_zero := sum_symmetricPoints 1
    lagrangian := roundSphere
    isNestedMatchingLagrangian := hL
    grading := fun _ => θ₀
    isGrading := hθ
    loop := fun _ k => (symmetricPoints 1 k : ℂ)
    isBraidLoop := by
      rw [map_one]
      exact isBraidLoop_const ht (sum_symmetricPoints 1)
    radius := c
    rescaling := σ
    transport := U
    isRescaledTransport := hU
    norm_sq_le_radius := hc
    transportedGrading := fun _ _ => θ₀
    continuousOn_transportedGrading := continuousOn_const
    transportedGrading_zero := fun _ _ => rfl
    hasSquaredPhase := fun y hy s h => by
      rw [him s h, hs s h y hy]
      exact hθ.2 y hy
    imageGrading := fun _ => θ₀
    imageGrading_eq := fun _ _ => rfl
    floer := F' }, hF'⟩

end KhovanovStudies.SymplecticKhovanov
