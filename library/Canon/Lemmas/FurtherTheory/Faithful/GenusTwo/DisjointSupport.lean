/-
Affine sections whose antiholomorphic derivatives have disjoint supports.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.FormSumFamily
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Singular
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.TangentPairing

/-!
# Classes of the adjoint bundle with small support

Over a marked surface, every tangent vector of the irreducible locus has a form that is zero off a
given open part of the surface, since no holomorphic form vanishes there.  So two tangent cocycles
are the translation parts of smooth matrix functions whose antiholomorphic derivatives have disjoint
supports.

## Main results

* `FurtherTheory.Faithful.exists_isTangentForm_support`: forms with small support.
* `FurtherTheory.Faithful.exists_isAffineSection_disjoint`: two functions with disjoint supports.
-/

open Complex Matrix MeasureTheory Set Filter Topology FlatConnection QuantumRep.SUn
open LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {ρ : IrreducibleRep g n d}
  {ι : RelatorGroup g →* SL(2, ℝ)} {D : Set ℂ}

section Charted

variable [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]
  {L : ρ.tangentCocycles →ₗ[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n))}

/-- **Forms with small support**: every tangent vector has a form that is zero off the orbits of a
given set with interior points. -/
theorem exists_isTangentForm_support (hL : IsTangentMap ρ L) (hg : 2 ≤ g)
    (hh : IsTeichmullerPoint h) (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x)
    (hpc : IsProperCocompact ι) (hDU : D ⊆ upperHalfPlaneSet) (hD : (interior D).Nonempty)
    (v : EuclideanSpace ℝ (Fin (moduliDim g n))) : ∃ b, IsTangentForm h ρ v b ∧
      ∀ z, (∀ γ, moebius (ι γ) z ∉ D) → b z = 0 := by
  obtain ⟨χ, hχ⟩ := exists_isCutoff hpc
  have h0 : IsTangentForm h ρ 0 fun _ => 0 := ⟨L, 0, fun _ => 0, hL, map_zero L,
    ⟨contDiffOn_const, fun x z _ => by simp⟩, fun z _ => by simp [dz]⟩
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin (moduliDim g n))) :=
    { carrier := {v | ∃ b, IsTangentForm h ρ v b ∧ ∀ z, (∀ γ, moebius (ι γ) z ∉ D) → b z = 0}
      add_mem' := by
        rintro v v' ⟨b, hb, hb0⟩ ⟨b', hb', hb0'⟩
        exact ⟨_, by simpa only [one_smul] using hb.add_smul hb' 1, fun z hz => by
          simp [hb0 z hz, hb0' z hz]⟩
      zero_mem' := ⟨_, h0, fun _ _ => rfl⟩
      smul_mem' := by
        rintro r v ⟨b, hb, hb0⟩
        exact ⟨_, by simpa only [zero_add] using h0.add_smul hb r, fun z hz => by
          simp [hb0 z hz]⟩ }
  suffices hW : W = ⊤ from (hW ▸ Submodule.mem_top : v ∈ W)
  by_contra hW
  obtain ⟨ℓ, hℓ, hWℓ⟩ := W.exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 hW)
  obtain ⟨ψ, hψ, hψℓ⟩ := exists_formInner_eq hι hpc hχ hg hh hL ℓ
  obtain ⟨x, hx⟩ := hD
  obtain ⟨φ, hφD, hφc, hφ, hφ01, hφx⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (isOpen_interior.mem_nhds hx)
  have hU := isOpen_upperHalfPlaneSet
  have hψd := differentiableOn_of_isAdjointDifferential hψ
  have hφ0 : ∀ z, 0 ≤ φ z := fun z => (hφ01 ⟨z, rfl⟩).1
  have hφU : tsupport φ ⊆ upperHalfPlaneSet := hφD.trans (interior_subset.trans hDU)
  let F : ℂ → EuclideanSpace ℂ (Fin n × Fin n) := fun z => φ z • toVec (ψ z)
  have hFφ : ∀ z, z ∉ tsupport φ → F z = 0 := fun z hz => by
    simp [F, image_eq_zero_of_notMem_tsupport hz]
  have hFs : Function.support F ⊆ tsupport φ := fun z hz => by_contra fun h0 => hz (hFφ z h0)
  have hψs : ContDiffOn ℝ ∞ (fun z => toVec (ψ z)) upperHalfPlaneSet :=
    ((toVecCLM n).restrictScalars ℝ).contDiff.comp_contDiffOn
      ((hψd.contDiffOn hU).restrict_scalars ℝ)
  have hF : ContDiff ℝ ∞ F := contDiff_iff_contDiffAt.2 fun w => by
    by_cases hw : w ∈ upperHalfPlaneSet
    · exact hφ.contDiffAt.smul (hψs.contDiffAt (hU.mem_nhds hw))
    · exact contDiffAt_const (c := 0).congr_of_eventuallyEq
        ((notMem_tsupport_iff_eventuallyEq.1 fun hm => hw (hφU hm)).mono fun z hz => by
          simp [F, hz])
  have hFc : HasCompactSupport F := hφc.smul_right
  let T : EuclideanSpace ℂ (Fin n × Fin n) →L[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    LinearMap.toContinuousLinearMap toVec.symm.toLinearMap
  obtain ⟨v, hv⟩ := exists_isTangentForm (b := fun z => toVec.symm (formSum ι (adjointRep ρ) F z))
    hL hg hh hι hpc (fun z hz => by
      have h1 := contDiffAt_formSum (P := ℝ) (R := fun _ => adjointRep ρ) (F := fun _ => F) (q := 0)
        hpc hφc.isCompact hφU (fun γ => contDiffAt_const)
        (fun w _ => hF.contDiffAt.comp (0, w) contDiffAt_snd) (fun _ => hFs) hz
      exact (T.restrictScalars ℝ).contDiff.contDiffAt.comp_contDiffWithinAt z
        (h1.comp z (f := fun z : ℂ => (0, z)) (by fun_prop)).contDiffWithinAt) (fun z hz => by
      refine finsum_induction (fun v : EuclideanSpace ℂ (Fin n × Fin n) => (toVec.symm v).trace = 0)
        (by simp) (fun v w hv hw => by rw [map_add, trace_add, hv, hw, add_zero]) fun γ => ?_
      obtain ⟨w, hw⟩ := PresentedGroup.mk_surjective _ γ⁻¹
      have h1 : ∀ y, (ψ y).trace = 0 ∨ φ y = 0 := fun y => by
        by_cases hy : y ∈ upperHalfPlaneSet
        · exact Or.inl (hψ.2.1 ⟨y, hy⟩)
        · exact Or.inr (image_eq_zero_of_notMem_tsupport fun hn => hy (hφU hn))
      rw [map_smul, trace_smul, ← hw]
      have h2 : F (moebius (ι γ) z) = toVec ((φ (moebius (ι γ) z) : ℂ) • ψ (moebius (ι γ) z)) := by
        rw [map_smul, Complex.coe_smul]
      rw [h2, adjointRep_mk, LinearEquiv.symm_apply_apply, trace_mul_cycle,
        mul_eq_one_comm.1 (ρ.holonomy_mul_star w), one_mul, trace_smul]
      rcases h1 (moebius (ι γ) z) with h3 | h3 <;> simp [h3]) (by
      simp only [LinearEquiv.apply_symm_apply]
      exact isEquivariantForm_formSum hpc hφc.isCompact hφU hFs)
  have h1 : ℓ v = 0 := hWℓ ⟨_, hv, fun z hz => by
    rw [formSum, finsum_eq_zero_of_forall_eq_zero fun γ => by
      rw [hFφ _ fun hn => hz γ (interior_subset (hφD hn)), map_zero, smul_zero], map_zero]⟩
  have hψe : IsEquivariantForm ι (adjointRep ρ) fun z => toVec (ψ z) := toVec_smul_moebius hι hψ
  rw [hψℓ v _ hv, formInner] at h1
  simp only [LinearEquiv.apply_symm_apply] at h1
  rw [hχ.integral_inner_formSum hpc hφc.isCompact hφU hψe hψs.continuousOn
    (hF.continuous.integrable_of_hasCompactSupport hFc) hFs] at h1
  have h2 : ∀ z, inner ℂ (toVec (ψ z)) (F z) = ((φ z * ‖toVec (ψ z)‖ ^ 2 : ℝ) : ℂ) := fun z => by
    simp only [F, ← Complex.coe_smul, inner_smul_right, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  simp only [h2] at h1
  rw [integral_complex_ofReal, ofReal_re] at h1
  have h3 : Continuous fun z => φ z * ‖toVec (ψ z)‖ ^ 2 :=
    ContinuousOn.continuous_of_tsupport_subset
      (hφ.continuous.continuousOn.mul (hψs.continuousOn.norm.pow 2)) hU
        ((tsupport_mul_subset_left (f := φ)).trans hφU)
  have h4 := (h3.ae_eq_iff_eq volume continuous_zero).1 ((integral_eq_zero_iff_of_nonneg
    (fun z => mul_nonneg (hφ0 z) (sq_nonneg _))
      (h3.integrable_of_hasCompactSupport hφc.mul_right)).1 h1)
  have h5 : ψ =ᶠ[𝓝 x] 0 := by
    filter_upwards [hφ.continuous.continuousAt.eventually_ne (hφx.trans_ne one_ne_zero)] with z hz
    have h6 := (mul_eq_zero.1 (congrFun h4 z)).resolve_left hz
    simpa using h6
  have h6 := (hψd.analyticOnNhd hU).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_halfSpace_im_gt 0).isPreconnected (hDU (interior_subset hx)) h5
  refine hℓ (LinearMap.ext fun w => ?_)
  obtain ⟨J, hJ⟩ := exists_isRotationBy hg hL hh
  obtain ⟨f, -, hf, -⟩ := IsTangentForm.exists_holomorphic hL hg hh hJ
  rw [hψℓ w _ (hf w), ← conj_formInner, hχ.formInner_congr h6]
  simp [formInner]

end Charted

/-- Every tangent cocycle is the translation part of a smooth matrix function that is holomorphic
off the orbits of a given set with interior points. -/
theorem exists_isAffineSection_support (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x) (hpc : IsProperCocompact ι)
    (hDU : D ⊆ upperHalfPlaneSet) (hD : (interior D).Nonempty) (c : ρ.tangentCocycles) :
    ∃ p, IsAffineSection h ρ (fun x => c.1 (FreeGroup.of x)) p ∧
      ∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (ι γ) z ∉ D) → dzbar p z = 0 := by
  obtain ⟨_, _, hA⟩ := exists_isModuliAtlas (g := g) (by omega) n d
  obtain ⟨L, hL⟩ := hA.exists_isTangentMap (by omega) ρ
  obtain ⟨b, ⟨L', c', P, hL', hc, hP, hPd⟩, hb⟩ :=
    exists_isTangentForm_support hL hg hh hι hpc hDU hD (L c)
  obtain rfl := hL.unique hL'
  obtain ⟨X, hX, -, hX'⟩ := (hL.eq_zero_iff (c - c')).1 (by rw [map_sub, hc, sub_self])
  let S : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    (starL' ℝ : Matrix (Fin n) (Fin n) ℂ ≃L[ℝ] _).toContinuousLinearMap
  refine ⟨fun z => X - S (P z), ⟨contDiffOn_const.sub (S.contDiff.comp_contDiffOn hP.contDiffOn),
    fun x z hz => ?_⟩, fun z hz hzD => ?_⟩
  · have h1 : star (c'.1 (FreeGroup.of x)) = -c'.1 (FreeGroup.of x) := (c'.2.1 _).1
    have h2 : c.1 (FreeGroup.of x) = c'.1 (FreeGroup.of x) + (X - ρ.holonomy (FreeGroup.of x) * X *
        star (ρ.holonomy (FreeGroup.of x))) := by
      rw [← hX', ← Pi.add_apply, Submodule.coe_sub, add_sub_cancel]
    change X - star _ = _ + _ * (X - star (P z)) * _
    rw [hP.apply_moebius x z hz, star_add, h1, star_mul, star_mul, star_star, h2, mul_sub, sub_mul,
      mul_assoc _ (star (P z))]
    abel
  · have h1 : ∀ v, fderiv ℝ (fun z => X - S (P z)) z v = -star (fderiv ℝ P z v) := fun v =>
      congrArg (fun A : ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ => A v)
        ((S.hasFDerivAt.comp z (hP.differentiableAt hz).hasFDerivAt).const_sub X).fderiv
    have h2 : dzbar (fun z => X - S (P z)) z = -star (dz P z) := by
      rw [dz, dzbar, h1, h1, star_smul, star_sub, star_smul, show star (2⁻¹ : ℂ) = 2⁻¹ by simp,
        show star I = -I by simp]
      module
    rw [h2, hPd z hz, hb z hzD, star_zero, neg_zero]

/-- **Two tangent cocycles with disjoint supports**: they are the translation parts of smooth matrix
functions, one of which is holomorphic near every point of the half-plane. -/
theorem exists_isAffineSection_disjoint (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (c c' : ρ.tangentCocycles) : ∃ p p', IsAffineSection h ρ (fun x => c.1 (FreeGroup.of x)) p ∧
      IsAffineSection h ρ (fun x => c'.1 (FreeGroup.of x)) p' ∧
      ∀ z ∈ upperHalfPlaneSet, dzbar p =ᶠ[𝓝 z] 0 ∨ dzbar p' =ᶠ[𝓝 z] 0 := by
  obtain ⟨ι, hι, hpc⟩ := exists_surfaceHom hg hh
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  have hU := isOpen_upperHalfPlaneSet
  obtain ⟨w, hIw, hw⟩ := ((eventually_offOrbit hpc hI hI).and
    (nhdsWithin_le_nhds (hU.mem_nhds hI))).exists
  obtain ⟨U, U', hUo, hIU, hUo', hwU', hUU'⟩ := mem_nhds_prod_iff'.1 (hIw.eventually_prod hpc hI hw)
  obtain ⟨K, hK, hIK, hKU⟩ := exists_compact_between isCompact_singleton hUo
    (singleton_subset_iff.2 hIU)
  have hUU : ∀ y ∈ U, ∀ y' ∈ U', y ∈ upperHalfPlaneSet ∧ y' ∈ upperHalfPlaneSet ∧ OffOrbit ι y y' :=
    fun y hy y' hy' => hUU' (a := (y, y')) ⟨hy, hy'⟩
  have hKH : K ⊆ upperHalfPlaneSet := fun y hy => (hUU y (hKU hy) w hwU').1
  obtain ⟨p, hp, hp0⟩ := exists_isAffineSection_support hg hh hι hpc hKH ⟨I, hIK rfl⟩ c
  obtain ⟨p', hp', hp0'⟩ := exists_isAffineSection_support hg hh hι hpc (D := U')
    (fun y hy => (hUU I hIU y hy).2.1) ⟨w, by rwa [hUo'.interior_eq]⟩ c'
  refine ⟨p, p', hp, hp', fun z hz => ?_⟩
  have hm : ∀ γ, ContinuousAt (moebius (ι γ)) z := fun γ =>
    ((contDiffOn_moebius _).contDiffAt (hU.mem_nhds hz)).continuousAt
  by_cases hzK : ∃ γ, moebius (ι γ) z ∈ K
  · obtain ⟨γ, hγ⟩ := hzK
    right
    filter_upwards [hU.mem_nhds hz, (hm γ).eventually_mem (hUo.mem_nhds (hKU hγ))] with y hy hyU
    refine hp0' y hy fun δ hδ => (hUU _ hyU _ hδ).2.2 (δ * γ⁻¹) ?_
    rw [← moebius_mul _ _ hy, ← map_mul, inv_mul_cancel_right]
  · left
    obtain ⟨S, hS⟩ := exists_finset_nhds hpc hK hKH hz
    filter_upwards [hU.mem_nhds hz, hS, (Finset.eventually_all S).2 fun γ _ => (hm γ).eventually_mem
      (hK.isClosed.isOpen_compl.mem_nhds fun h => hzK ⟨γ, h⟩)] with y hy hyS hyK
    exact hp0 y hy fun γ hγ => hyK γ (hyS γ hγ) hγ

end FurtherTheory.Faithful
