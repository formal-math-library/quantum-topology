/-
Equivariant maps of the half-plane and their derivatives in terms of one derivative.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.HodgeDecomposition

/-!
# Equivariant maps from their derivative

For a unitary representation without invariant vectors an equivariant map `f` and its derivative
`∂̄f` depend on `∂f` in a linear way that is continuous in square mean.

## Main results

* `FurtherTheory.Faithful.IsCutoff.exists_jetOperators`: square means over the cut-off.
* `FurtherTheory.Faithful.IsCutoff.exists_restriction`: square means over a compact set.
-/

open Complex MeasureTheory Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff ENNReal NNReal MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

section Hilbert

variable {E H H₁ : Type*} [AddCommGroup E] [Module ℂ E] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup H₁] [NormedSpace ℂ H₁]
  [CompleteSpace H₁]

/-- A linear map bounded by another one is the composite with a bounded operator. -/
theorem exists_apply_eq (D : E →ₗ[ℂ] H) (P : E →ₗ[ℂ] H₁) {C : ℝ} (h : ∀ x, ‖P x‖ ≤ C * ‖D x‖) :
    ∃ Q : H →L[ℂ] H₁, ∀ x, Q (D x) = P x := by
  set K := (LinearMap.range D).topologicalClosure
  have : CompleteSpace K := (LinearMap.range D).isClosed_topologicalClosure.completeSpace_coe
  let e : E →ₗ[ℂ] K := D.codRestrict K fun x =>
    (LinearMap.range D).le_topologicalClosure (LinearMap.mem_range_self D x)
  have he : DenseRange e := Subtype.dense_iff.2 fun x hx => by
    have hr : Subtype.val '' range e = (LinearMap.range D : Set H) := by
      ext y
      constructor
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x, rfl⟩
      · rintro ⟨x, rfl⟩; exact ⟨_, ⟨x, rfl⟩, rfl⟩
    have hx' : x ∈ closure (LinearMap.range D : Set H) := hx
    rwa [← hr] at hx'
  refine ⟨P.extendOfNorm e ∘L K.orthogonalProjectionOnto, fun x => ?_⟩
  have h1 : K.orthogonalProjectionOnto (D x) = e x :=
    K.orthogonalProjectionOnto_mem_subspace_eq_self (e x)
  rw [ContinuousLinearMap.comp_apply, h1, LinearMap.extendOfNorm_eq he ⟨C, fun x => h x⟩]

end Hilbert

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] {R : Γ →* (V ≃ₗᵢ[ℂ] V)} {χ : ℂ → ℝ}

/-- The values of the derivative. -/
theorem IsCutoff.coeFn_dzLp (hχ : IsCutoff ι χ) (f : equivariantMaps ι R) :
    hχ.dzLp R f =ᵐ[cutoffMeasure χ] dz f :=
  MemLp.coeFn_toLp (hχ.memLp (continuousOn_dz isOpen_upperHalfPlaneSet
    (f.2.2.of_le (by norm_num))).1)

variable [FiniteDimensional ℂ V] (hχ : IsCutoff ι χ) (h : IsProperCocompact ι)
  (hR : ∀ v, (∀ γ, R γ v = v) → v = 0)

include h hR

/-- An equivariant map and its derivative `∂̄`, over the cut-off, from its derivative `∂`. -/
theorem IsCutoff.exists_jetOperators :
    ∃ P P' : Lp V 2 (cutoffMeasure χ) →L[ℂ] Lp V 2 (cutoffMeasure χ),
      ∀ f : equivariantMaps ι R, P (hχ.dzLp R f) =ᵐ[cutoffMeasure χ] f ∧
        P' (hχ.dzLp R f) =ᵐ[cutoffMeasure χ] dzbar f := by
  have := FiniteDimensional.complete ℂ V
  have hd : ∀ f ∈ equivariantMaps ι R, ∀ z ∈ upperHalfPlaneSet, DifferentiableAt ℝ f z :=
    fun f hf z hz => (hf.2.differentiableOn (by simp)).differentiableAt
      (isOpen_upperHalfPlaneSet.mem_nhds hz)
  have hc : ∀ f ∈ equivariantMaps ι R, ContinuousOn (dz f) upperHalfPlaneSet ∧
      ContinuousOn (dzbar f) upperHalfPlaneSet := fun f hf =>
    continuousOn_dz isOpen_upperHalfPlaneSet (hf.2.of_le (by norm_num))
  let J := hχ.toLp (R := R) id (fun f hf => hf.2.continuousOn) (fun _ _ _ _ _ _ => rfl)
    fun _ _ _ _ _ => rfl
  let J' := hχ.toLp (R := R) dzbar (fun f hf => (hc f hf).2)
    (fun f hf f' hf' z hz => (dz_add (hd f hf z hz) (hd f' hf' z hz)).2)
    (fun c f hf z hz => (dz_const_smul c (hd f hf z hz)).2)
  obtain ⟨C, hC, hle⟩ := hχ.exists_lintegral_sub_le h R
  obtain ⟨P, hP⟩ := exists_apply_eq (hχ.dzLp R) J fun f => norm_toLp_le
    (hχ.memLp f.2.2.continuousOn) (hχ.memLp (hc f f.2).1) hC (by
      obtain ⟨v, hv, hv'⟩ := hle f f.2.1 f.2.2
      simpa only [hR v hv, sub_zero] using hv')
  obtain ⟨P', hP'⟩ := exists_apply_eq (hχ.dzLp R) J' fun f => norm_toLp_le
    (hχ.memLp (hc f f.2).2) (hχ.memLp (hc f f.2).1) ENNReal.one_ne_top
    (by rw [one_mul]; exact (hχ.lintegral_dzbar_eq h f.2.1 f.2.2).le)
  refine ⟨P, P', fun f => ⟨?_, ?_⟩⟩
  · exact (hP f).symm ▸ (hχ.memLp f.2.2.continuousOn).coeFn_toLp
  · exact (hP' f).symm ▸ (hχ.memLp (hc f f.2).2).coeFn_toLp

/-- An equivariant map, over a compact set, from its derivative `∂`. -/
theorem IsCutoff.exists_restriction {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ upperHalfPlaneSet) :
    ∃ P : Lp V 2 (cutoffMeasure χ) →L[ℂ] Lp V 2 (volume.restrict L),
      ∀ f : equivariantMaps ι R, P (hχ.dzLp R f) =ᵐ[volume.restrict L] f := by
  have := FiniteDimensional.complete ℂ V
  have : IsFiniteMeasure (volume.restrict L) := ⟨by simpa using hL.measure_lt_top⟩
  have hm : ∀ f : equivariantMaps ι R, MemLp (f : ℂ → V) 2 (volume.restrict L) := fun f => by
    have hf := f.2.2.continuousOn.mono hLU
    obtain ⟨C, hC⟩ := hL.exists_bound_of_continuousOn hf
    exact MemLp.of_bound (hf.aestronglyMeasurable hL.measurableSet) C
      ((ae_restrict_iff' hL.measurableSet).2 (Eventually.of_forall hC))
  let J : equivariantMaps ι R →ₗ[ℂ] Lp V 2 (volume.restrict L) :=
    { toFun := fun f => (hm f).toLp _
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl }
  obtain ⟨C, hC, hle⟩ := hχ.exists_integral_jet_le h hR hL hLU
  obtain ⟨P, hP⟩ := exists_apply_eq (hχ.dzLp R) J (C := √C) fun f => by
    have hd := continuousOn_dz isOpen_upperHalfPlaneSet (f.2.2.of_le (by norm_num))
    have e1 : ‖J f‖ ^ 2 = ∫ z in L, ‖(f : ℂ → V) z‖ ^ 2 := Faithful.norm_toLp_sq (hm f)
    have e2 : ‖hχ.dzLp R f‖ ^ 2 = ∫ z, χ z * ‖dz (f : ℂ → V) z‖ ^ 2 := hχ.norm_toLp_sq hd.1
    have h1 := hle f f.2.1 f.2.2
    have hi : ∀ {F : ℂ → V}, ContinuousOn F upperHalfPlaneSet →
        IntegrableOn (fun z => ‖F z‖ ^ 2) L := fun hF =>
      ((hF.mono hLU).norm.pow 2).integrableOn_compact hL
    rw [← hχ.integral_sq_dz_eq h f.2.1 f.2.2, ← e2] at h1
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt hC, e1]
    refine (integral_mono (hi f.2.2.continuousOn) (((hi f.2.2.continuousOn).add (hi hd.1)).add
      (hi hd.2)) fun z => ?_).trans h1
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg ‖dz (f : ℂ → V) z‖, sq_nonneg ‖dzbar (f : ℂ → V) z‖]
  exact ⟨P, fun f => (hP f).symm ▸ (hm f).coeFn_toLp⟩

end FurtherTheory.Faithful
