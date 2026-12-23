/-
Inner products of one-forms of tangent vectors with holomorphic forms as residues.
-/
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.TangentPairing
import Canon.Lemmas.FurtherProofs.LaszloHitchin.Residue.Stokes
import Canon.Lemmas.FurtherProofs.LaszloSection.Periods

/-!
# Inner products of tangent forms as residues

A tangent vector of the moduli space at the class of a representation is a cocycle.  On the
conjugate curve the cocycle has a matrix function with these periods that is holomorphic off the
marked point.  The inner product of the tangent vector with a holomorphic form is the residue of
their pairing at the marked point.

## Main result

* `LaszloHitchin.formInner_eq_neg_residue`: the inner product as a residue.
-/

open Complex MeasureTheory Set Filter Topology FlatConnection QuantumRep.SUn
open FurtherTheory.Faithful LowDimensionalTopology.TwistedHodge FurtherProofs.LaszloSection
open TopologicalRecursion (residue)
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff MatrixGroups Matrix.Norms.L2Operator Real

noncomputable section

namespace LaszloHitchin

/-- The reflection is continuous at its fixed point. -/
theorem tendsto_mirror : Tendsto mirror (𝓝 I) (𝓝 I) := by
  simpa only [mirror_I] using mirror.continuous.tendsto I

/-- The reflected conjugate of an analytic function is analytic. -/
theorem analyticAt_conj_mirror {f : ℂ → ℂ} (hf : AnalyticAt ℂ f I) :
    AnalyticAt ℂ (fun z => conj (f (mirror z))) I := by
  refine analyticAt_iff_eventually_differentiableAt.2 ?_
  filter_upwards [tendsto_mirror.eventually hf.eventually_analyticAt] with z hz
  have h1 : DifferentiableAt ℂ (fun w => f (-w)) (conj z) :=
    DifferentiableAt.comp (conj z) (g := f) hz.differentiableAt differentiableAt_fun_id.neg
  have h2 := h1.conj_conj
  rw [conj_conj] at h2
  exact h2

/-- The reflected conjugate of a meromorphic function has the reflected conjugate residue. -/
theorem residue_conj_mirror {f : ℂ → ℂ} (hf : MeromorphicAt f I) :
    MeromorphicAt (fun z => conj (f (mirror z))) I ∧
      residue (fun z => conj (f (mirror z))) I = -conj (residue f I) := by
  have h1 : ∀ z, conj (mirror z - I) = -1 * (z - I) := fun z => by
    simp [mirror_apply]
    ring
  refine ⟨?_, ?_⟩
  · obtain ⟨n, hn⟩ := hf
    refine ⟨n, ((analyticAt_const (v := (-1) ^ n)).mul (analyticAt_conj_mirror hn)).congr
      (Eventually.of_forall fun z => ?_)⟩
    simp only [Pi.mul_apply, smul_eq_mul, map_mul, map_pow, h1, ← mul_assoc, ← mul_pow]
    norm_num
  obtain ⟨N, c, h, hh, he⟩ := TopologicalRecursion.exists_eq_sum_add_analyticAt hf
  have hm : Tendsto mirror (𝓝[≠] I) (𝓝[≠] I) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_mirror.mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with z hz h
      exact hz (by rw [← mirror_mirror z, show mirror z = I from h, mirror_I]; rfl)⟩
  have e1 := TopologicalRecursion.residue_mul_pow_of_eq_sum_add hh he 0
  have e2 := TopologicalRecursion.residue_mul_pow_of_eq_sum_add (analyticAt_conj_mirror hh)
    (f := fun z => conj (f (mirror z))) (N := N) (c := fun k => conj (c k) * (-1) ^ (k + 1)) (by
      filter_upwards [hm.eventually he] with z hz
      rw [hz, map_add, map_sum]
      refine congrArg (· + _) (Finset.sum_congr rfl fun k _ => ?_)
      rw [map_mul, map_inv₀, map_pow, h1, mul_pow, mul_inv, ← inv_pow, mul_assoc]
      norm_num) 0
  simp only [pow_zero, mul_one] at e1 e2
  rw [e1, e2]
  split_ifs <;> simp


/-- A holomorphic function read on the reflected plane has no derivative `∂`. -/
theorem dz_comp_mirror {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {f : ℂ → V} {z : ℂ}
    (hf : DifferentiableAt ℂ f (mirror z)) : dz (fun z => f (mirror z)) z = 0 :=
  (dz_eq_of_hasFDerivAt (b := -deriv f (mirror z)) ((hf.hasFDerivAt.restrictScalars ℝ).comp z
    mirror.toContinuousLinearEquiv.hasFDerivAt) fun v => by
      simp [mirror_apply, fderiv_eq_smul_deriv]).1

variable {g n : ℕ} {d : ZMod n} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {ρ : IrreducibleRep g n d}
  {χ : ℂ → ℝ} {c : Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ} {ψ P a : ℂ → Matrix (Fin n) (Fin n) ℂ}
  {b : ℂ → Matrix (Fin n) (Fin n) ℂ} {k : ρ.tangentCocycles}
  (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)

include hg hh

/-- The reflected points off the orbit of the marked point. -/
theorem mirror_mem_diff_markedOrbit {z : ℂ} (hz : z ∈ upperHalfPlaneSet)
    (hzI : OffOrbit (markingHom h) I z) :
    mirror z ∈ {z | 0 < z.im} \ markedOrbit (mirrorMarking h) := by
  rw [← offMarked_mirrorHom hg hh]
  refine ⟨mirror_mem.2 hz, fun γ hγ => hzI.symm hz γ (mirror.injective ?_)⟩
  rw [mirror_I, ← hγ, mirrorHom, MonoidHom.comp_apply, moebius_reflectConj, mirror_mirror]

/-- The difference of two matrix functions with the same periods, one of them read on the conjugate
curve, is equivariant. -/
theorem sub_moebius (hP : IsAffineSection h ρ c P)
    (ha : HasPeriods h (fun x => ρ.holonomy (FreeGroup.of x)) c a) (γ : RelatorGroup g) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) (hzI : OffOrbit (markingHom h) I z) :
    toVec (a (mirror (moebius (markingHom h γ) z)) - P (moebius (markingHom h γ) z)) =
      adjointRep ρ γ (toVec (a (mirror z) - P z)) := by
  classical
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  obtain ⟨v, rfl⟩ := PresentedGroup.mk_surjective _ γ
  let Z : ℂ → Matrix (Fin n) (Fin n) ℂ := fun z =>
    if OffOrbit (markingHom h) I z then a (mirror z) - P z else 0
  have hv : (markingHom h).comp (PresentedGroup.mk _) = FreeGroup.lift (markedGenerator h) :=
    FreeGroup.ext_hom _ _ fun x => by
      simpa [PresentedGroup.of] using markingHom_of hg hh x
  have h1 := equivariant_of_generators (ρ := ρ) (h := h) (Z := Z) (fun x w hw => ?_) v hz
  · rw [← hv, MonoidHom.comp_apply] at h1
    simp only [Z, if_pos hzI, if_pos (hzI.moebius_right hI hz _)] at h1
    rw [h1, adjointRep_mk]
  · rw [← markingHom_of hg hh x]
    by_cases hwI : OffOrbit (markingHom h) I w
    · simp only [Z, if_pos hwI, if_pos (hwI.moebius_right hI hw _)]
      have h2 := ha.map_generator x ⟨mirror w, mirror_mem.2 hw⟩
        (mirror_mem_diff_markedOrbit hg hh hw hwI).2
      have h3 : mirror (moebius (markedGenerator h x) w) =
          moebius (markedGenerator (mirrorMarking h) x) (mirror w) := by
        refine Eq.trans ?_ (moebius_reflectConj (markedGenerator h x) (mirror w)).symm
        rw [mirror_mirror]
      rw [← moebius_coe] at h2
      rw [markingHom_of hg hh, hP.apply_moebius x w hw, h3, mul_sub, sub_mul]
      exact (congrArg (· - _) h2).trans (add_sub_add_left_eq_sub _ _ _)
    · have h2 : ¬ OffOrbit (markingHom h) I (moebius (markingHom h (PresentedGroup.of x)) w) :=
        fun hn => hwI (by
          have := hn.moebius_right hI (moebius_mem _ hw) (PresentedGroup.of x)⁻¹
          rwa [map_inv, moebius_inv_moebius _ hw] at this)
      simp only [Z, if_neg hwI, if_neg h2, mul_zero, zero_mul]

/-- The inner product of the derivative `∂P` with a holomorphic form, when a matrix function on the
conjugate curve with a pole at the marked point has the periods of `P`. -/
theorem formInner_dz_eq_residue (hχ : IsCutoff (markingHom h) χ) (hψ : IsAdjointDifferential h ρ ψ)
    (hP : IsAffineSection h ρ c P) (ha : HasPeriods h (fun x => ρ.holonomy (FreeGroup.of x)) c a)
    (hK : MeromorphicAt (fun z => (star (ψ (mirror z)) * a z).trace) I) :
    formInner χ ψ (dz P) = -(π * residue (fun z => (star (ψ (mirror z)) * a z).trace) I) := by
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  have hU := isOpen_upperHalfPlaneSet
  have hpc := isProperCocompact_markingHom hg hh
  have hψd : DifferentiableOn ℂ (fun z => toVec (ψ z)) upperHalfPlaneSet :=
    (toVecCLM n).differentiable.comp_differentiableOn (differentiableOn_of_isAdjointDifferential hψ)
  have hψr : ∀ {z}, z ∈ upperHalfPlaneSet → ContDiffAt ℝ 1 (fun z => toVec (ψ z)) z := fun hz =>
    (hψd.analyticAt (hU.mem_nhds hz)).contDiffAt.restrict_scalars ℝ
  have hPr : ∀ {z}, z ∈ upperHalfPlaneSet → ContDiffAt ℝ 1 (fun z => toVec (P z)) z := fun hz =>
    ((toVecCLM n).restrictScalars ℝ).contDiff.contDiffAt.comp _ ((hP.contDiffAt hz).of_le (by simp))
  have haA : ∀ {z}, z ∈ upperHalfPlaneSet → OffOrbit (markingHom h) I z →
      AnalyticAt ℂ (fun u => toVec (a u)) (mirror z) := fun hz hzI => by
    have hO := isOpen_offMarked (isProperCocompact_mirrorHom hg hh)
    rw [offMarked_mirrorHom hg hh] at hO
    have h1 : DifferentiableOn ℂ (fun u => toVec (a u))
        ({z | 0 < z.im} \ markedOrbit (mirrorMarking h)) :=
      differentiableOn_euclidean.2 fun p => ha.isHolomorphicOffOrbit p.1 p.2
    exact h1.analyticAt (hO.mem_nhds (mirror_mem_diff_markedOrbit hg hh hz hzI))
  have hA : ∀ {z}, z ∈ upperHalfPlaneSet → OffOrbit (markingHom h) I z →
      ContDiffAt ℝ 1 (fun z => toVec (a (mirror z))) z := fun {z} hz hzI =>
    ((haA hz hzI).contDiffAt.restrict_scalars ℝ).comp z mirror.contDiff.contDiffAt
  have hst := integral_cutoff_eq_residue (p := I)
    (W := fun z => inner ℂ (toVec (a (mirror z)) - toVec (P z)) (toVec (ψ z)))
    (G := fun z => -inner ℂ (toVec (dz P z)) (toVec (ψ z)))
    (E := fun z => -inner ℂ (toVec (P z)) (toVec (ψ z))) hpc hχ hI
    (fun γ hγ => eq_one_of_moebius_eq_self hpc (fun _ => isOfFinOrder_relatorGroup hg) hI hγ)
    (fun z hz hzI => ((hA hz hzI).sub (hPr hz)).inner ℂ (hψr hz)) (fun γ z hz hzI => ?_) ?_
    (fun z hz hzI => ?_) ((hPr hI).inner ℂ (hψr hI)).neg (residue_conj_mirror hK).1
    (Eventually.of_forall fun z => ?_)
  · rw [(residue_conj_mirror hK).2] at hst
    have h1 : formInner χ (dz P) ψ = -(π * conj (residue (fun z =>
        (star (ψ (mirror z)) * a z).trace) I)) := by
      rw [mul_neg, neg_neg] at hst
      rw [← hst, formInner, ← integral_neg]
      simp only [← Complex.coe_smul, inner_smul_right, smul_eq_mul, mul_neg, neg_neg]
    rw [← conj_formInner, h1]
    simp
  · have h1 := sub_moebius hg hh hP ha γ hz hzI
    have h2 := toVec_smul_moebius (markingHom_of hg hh) hψ γ z hz
    rw [map_sub, map_sub] at h1
    rw [mul_comm, ← inner_smul_right, h1, h2, LinearIsometryEquiv.inner_map_map]
  · exact (((toVecCLM n).continuous.comp_continuousOn (continuousOn_dz hU
      (hP.contDiffOn.of_le (by simp))).1).inner hψd.continuousOn).neg
  · have hPd := hP.differentiableAt hz
    have hAd := (hA hz hzI).differentiableAt one_ne_zero
    have hPv := (hPr hz).differentiableAt one_ne_zero
    rw [dzbar_eq_wirtingerBar, (wirtinger_inner (hAd.fun_sub hPv)
      ((hψr hz).differentiableAt one_ne_zero)).2,
      (dzbar_eq_zero_of_differentiableOn hψd).2 z hz, inner_zero_right, add_zero,
      dz_sub hAd hPv, dz_comp_mirror (haA hz hzI).differentiableAt, zero_sub, inner_neg_left]
    exact congrArg (fun v => -inner ℂ v _) (dz_clm (toVecCLM n) hPd).1
  · rw [inner_sub_left, mirror_mirror, ← inner_toVec, inner_conj_symm]
    ring

variable [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]
  {L : ρ.tangentCocycles →ₗ[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n))}

omit hg hh in
/-- A form of a tangent vector is the derivative of a matrix function whose periods are any given
cocycle of the vector. -/
theorem exists_isAffineSection (hL : IsTangentMap ρ L) (hb : IsTangentForm h ρ (L k) b) :
    ∃ P, IsAffineSection h ρ (fun x => k.1 (FreeGroup.of x)) P ∧
      EqOn b (dz P) upperHalfPlaneSet := by
  obtain ⟨L', k', P, hL', hk, hP, hd⟩ := hb
  obtain rfl := hL'.unique hL
  obtain ⟨X, -, -, hX⟩ := (hL'.eq_zero_iff (k - k')).1 (by rw [map_sub, hk, sub_self])
  refine ⟨fun z => P z + X, ⟨hP.contDiffOn.add contDiffOn_const, fun x z hz => ?_⟩, fun z hz => ?_⟩
  · have h1 : k.1 (FreeGroup.of x) = k'.1 (FreeGroup.of x) + (k - k').1 (FreeGroup.of x) :=
      (add_sub_cancel _ _).symm
    rw [hP.apply_moebius x z hz, h1, hX, mul_add, add_mul]
    abel
  · rw [← hd z hz, dz, dz, fderiv_add_const]

/-- **Inner products of tangent vectors as residues.**  A matrix function on the conjugate curve has
a pole at the marked point and a cocycle of a tangent vector as periods.  The inner product of the
vector with a holomorphic form is the residue of their pairing. -/
theorem formInner_eq_neg_residue (hχ : IsCutoff (markingHom h) χ) (hψ : IsAdjointDifferential h ρ ψ)
    (hL : IsTangentMap ρ L) (hb : IsTangentForm h ρ (L k) b)
    (ha : HasPeriods h (fun x => ρ.holonomy (FreeGroup.of x)) (fun x => k.1 (FreeGroup.of x)) a)
    (hK : MeromorphicAt (fun z => (star (ψ (mirror z)) * a z).trace) I) :
    formInner χ ψ b = -(π * residue (fun z => (star (ψ (mirror z)) * a z).trace) I) := by
  obtain ⟨P, hP, hbP⟩ := exists_isAffineSection hL hb
  rw [hχ.formInner_congr hbP, formInner_dz_eq_residue hg hh hχ hψ hP ha hK]

end LaszloHitchin
