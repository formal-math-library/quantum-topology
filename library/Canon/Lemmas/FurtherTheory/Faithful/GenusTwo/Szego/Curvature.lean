/-
The curvature of the one-form of the Szegő kernels.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.DisjointSupport
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.GaugePairing
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.GaugeVariation
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.HiggsFrame
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.HiggsValue
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.ModuliFamily

/-!
# The curvature of the one-form of the Szegő kernels

The constant terms of the Szegő kernels on the diagonal are twisted holomorphic forms, and so a
one-form on the part of the moduli space without spinors.  By the variation formula for the Szegő
kernel its exterior derivative is the curvature of the prequantum line bundle.

## Main results

* `FurtherTheory.Faithful.IsSzegoFamily.integral_trace_eq`: the density of the exterior derivative.
* `FurtherTheory.Faithful.hasBundleCurvature_szegoDiagonal`: the curvature.
-/

open Complex Filter FlatConnection MeasureTheory QuantumRep.SUn Set Topology
open LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator Real

noncomputable section

namespace FurtherTheory.Faithful

section Density

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {χ : ℂ → ℝ} {n : ℕ}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {q₀ u v : P} {z : ℂ}

/-- Where `∂̄p` is zero near a point, it is zero near its translates. -/
theorem IsGaugeVariation.dzbar_eventuallyEq {F : P → Γ →* Matrix.specialUnitaryGroup (Fin n) ℂ}
    {p : ℂ → Matrix (Fin n) (Fin n) ℂ} (hp : IsGaugeVariation ι F q₀ v p)
    (hz : z ∈ upperHalfPlaneSet) (h0 : dzbar p =ᶠ[𝓝 z] 0) (γ : Γ) :
    dzbar p =ᶠ[𝓝 (moebius (ι γ) z)] 0 := by
  have hU := isOpen_upperHalfPlaneSet
  have hd : ∀ x ∈ upperHalfPlaneSet, DifferentiableAt ℝ p x := fun x hx =>
    (hp.contDiffOn.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have h1 : ∀ᶠ x in 𝓝 z, dzbar p (moebius (ι γ) x) = 0 := by
    filter_upwards [h0, hU.mem_nhds hz] with x hx hxU
    have h2 := (dz_comp (hd _ (moebius_mem (ι γ) hxU)) (differentiableAt_moebius (ι γ) hxU)).2
    have h3 : DifferentiableAt ℝ (p ∘ moebius (ι γ)) x := (hd _ (moebius_mem (ι γ) hxU)).comp x
      ((differentiableAt_moebius (ι γ) hxU).restrictScalars ℝ)
    have h4 := (dz_mul h3 (differentiableAt_const (F q₀ γ).1)).2
    have h5 : (fun w => (p ∘ moebius (ι γ)) w * (F q₀ γ).1) =ᶠ[𝓝 x]
        (fun _ => fderiv ℝ (fun q => (F q γ).1) q₀ v) + fun w => (F q₀ γ).1 * p w :=
      eventually_of_mem (hU.mem_nhds hxU) fun w hw => hp.apply_moebius γ w hw
    have h6 : ∀ c : Matrix (Fin n) (Fin n) ℂ, dzbar (fun _ : ℂ => c) x = 0 := fun c =>
      dzbar_eq_zero_of_differentiableAt (differentiableAt_const c)
    rw [(dz_congr h5).2, (dz_add (differentiableAt_const _) ((hd x hxU).const_mul _)).2, h6,
      (dz_mul (differentiableAt_const _) (hd x hxU)).2, h6, hx, h2] at h4
    simp only [Pi.zero_apply, mul_zero, zero_mul, add_zero, smul_mul_assoc] at h4
    have h7 := (smul_eq_zero.1 h4.symm).resolve_left
      ((map_ne_zero _).2 (by
        rw [deriv_moebius_eq _ hxU]
        exact inv_ne_zero (pow_ne_zero 2 (automorphyFactor_ne_zero (ι γ) hxU))))
    have h8 : (F q₀ γ).1 * star (F q₀ γ).1 = 1 :=
      Matrix.mem_unitaryGroup_iff.1 (Matrix.mem_specialUnitaryGroup_iff.1 (F q₀ γ).2).1
    rw [← mul_one (dzbar p _), ← h8, ← mul_assoc, h7, zero_mul]
  have h2 : Tendsto (moebius (ι γ⁻¹)) (𝓝 (moebius (ι γ) z)) (𝓝 z) := by
    have := (differentiableAt_moebius (ι γ⁻¹) (moebius_mem (ι γ) hz)).continuousAt.tendsto
    rwa [← moebius_mul _ _ hz, ← map_mul, inv_mul_cancel, map_one, moebius_one hz] at this
  filter_upwards [h2.eventually h1, hU.mem_nhds (moebius_mem (ι γ) hz)] with w hw hwU
  rwa [← moebius_mul _ _ hwU, ← map_mul, mul_inv_cancel, map_one, moebius_one hwU] at hw

theorem IsSzegoFamily.integral_trace_eq {F : P → Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ}
    {S : P → ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ} {r r' : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hS : IsSzegoFamily (fun _ => ι) F S q₀) (h : IsProperCocompact ι) (hχ : IsCutoff ι χ)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (hF : ∀ γ, DifferentiableAt ℝ (fun q => (F q γ).1) q₀)
    (hr : IsGaugeVariation ι F q₀ u r) (hr' : IsGaugeVariation ι F q₀ v r')
    (hd : ∀ z ∈ upperHalfPlaneSet, dzbar r =ᶠ[𝓝 z] 0 ∨ dzbar r' =ᶠ[𝓝 z] 0) :
    ∫ z, χ z • ((fderiv ℝ (fun q => szegoDiagonal (S q) z) q₀ u -
        (r z * szegoDiagonal (S q₀) z - szegoDiagonal (S q₀) z * r z)) * dzbar r' z -
      (fderiv ℝ (fun q => szegoDiagonal (S q) z) q₀ v -
        (r' z * szegoDiagonal (S q₀) z - szegoDiagonal (S q₀) z * r' z)) * dzbar r z).trace =
      ∫ z, χ z • (dz r z * dzbar r' z - dz r' z * dzbar r z).trace := by
  have hU := isOpen_upperHalfPlaneSet
  set b := szegoDiagonal (S q₀) with hb
  let K : ℂ × ℂ → ℂ := fun y => χ y.1 • χ y.2 •
    (S q₀ y.1 y.2 * dzbar r y.2 * S q₀ y.2 y.1 * dzbar r' y.1).trace
  have hc : ∀ {r}, ContDiffOn ℝ ∞ r upperHalfPlaneSet → ContinuousOn (dz r) upperHalfPlaneSet ∧
      ContinuousOn (dzbar r : ℂ → Matrix (Fin 2) (Fin 2) ℂ) upperHalfPlaneSet := fun hr =>
    continuousOn_dz hU (hr.of_le (by norm_cast))
  have hSc : ∀ {z x}, z ∈ upperHalfPlaneSet → x ∈ upperHalfPlaneSet →
      (∀ γ, moebius (ι γ) x ≠ z) → ContinuousAt (fun y : ℂ × ℂ => S q₀ y.1 y.2) (z, x) :=
    fun {z x} hz hx hn => (ContDiffAt.comp (g := fun y : P × ℂ × ℂ => S y.1 y.2.1 y.2.2)
      (f := fun y : ℂ × ℂ => (q₀, y)) (z, x) (hS.contDiffAt z hz x hx hn)
        (by fun_prop)).continuousAt
  have hKc : Continuous K := continuous_iff_continuousAt.2 fun ⟨z, x⟩ => by
    have hχc : ∀ z, ContinuousAt χ z := fun z => hχ.contDiff.continuous.continuousAt
    by_cases h1 : z ∈ tsupport χ
    swap
    · refine continuousAt_const.congr (f := fun _ => 0) ?_
      filter_upwards [continuousAt_fst.eventually (notMem_tsupport_iff_eventuallyEq.1 h1)]
        with y hy
      simp [K, hy]
    by_cases h2 : x ∈ tsupport χ
    swap
    · refine continuousAt_const.congr (f := fun _ => 0) ?_
      filter_upwards [continuousAt_snd.eventually (notMem_tsupport_iff_eventuallyEq.1 h2)]
        with y hy
      simp [K, hy]
    have hz := hχ.tsupport_subset h1
    have hx := hχ.tsupport_subset h2
    by_cases hn : ∃ γ, moebius (ι γ) x = z
    · obtain ⟨γ, rfl⟩ := hn
      refine continuousAt_const.congr (f := fun _ => 0) ?_
      rcases hd x hx with h3 | h3
      · filter_upwards [continuousAt_snd.eventually h3] with y hy
        simp [K, hy]
      · filter_upwards [continuousAt_fst.eventually (hr'.dzbar_eventuallyEq hx h3 γ)] with y hy
        simp [K, hy]
    · push Not at hn
      have c1 := hSc hz hx hn
      have c2 : ContinuousAt (fun y : ℂ × ℂ => S q₀ y.2 y.1) (z, x) :=
        ContinuousAt.comp_of_eq (f := fun y : ℂ × ℂ => (y.2, y.1))
          (hSc hx hz (forall_moebius_ne_comm hz hn)) (by fun_prop) rfl
      have c3 : ContinuousAt (fun y : ℂ × ℂ => dzbar r y.2) (z, x) :=
        ContinuousAt.comp_of_eq (g := dzbar r) ((hc hr.contDiffOn).2.continuousAt (hU.mem_nhds hx))
          continuousAt_snd rfl
      have c4 : ContinuousAt (fun y : ℂ × ℂ => dzbar r' y.1) (z, x) :=
        ContinuousAt.comp_of_eq (g := dzbar r')
          ((hc hr'.contDiffOn).2.continuousAt (hU.mem_nhds hz)) continuousAt_fst rfl
      have c5 : ContinuousAt (fun y : ℂ × ℂ => χ y.1) (z, x) :=
        ContinuousAt.comp_of_eq (hχc z) continuousAt_fst rfl
      have c6 : ContinuousAt (fun y : ℂ × ℂ => χ y.2) (z, x) :=
        ContinuousAt.comp_of_eq (hχc x) continuousAt_snd rfl
      exact c5.smul (c6.smul (continuous_id.matrix_trace.continuousAt.comp
        (((c1.mul c3).mul c2).mul c4)))
  have hKs : HasCompactSupport K :=
    HasCompactSupport.intro (hχ.hasCompactSupport.isCompact.prod hχ.hasCompactSupport.isCompact)
      fun y hy => by
        rw [mem_prod, not_and_or] at hy
        rcases hy with hy | hy <;> simp [K, image_eq_zero_of_notMem_tsupport hy]
  have hKi : Integrable K := hKc.integrable_of_hasCompactSupport hKs
  have hgi : Integrable fun z => χ z • (dz r z * dzbar r' z - dz r' z * dzbar r z).trace :=
    integrable_cutoff hχ (continuous_id.matrix_trace.comp_continuousOn
      (((hc hr.contDiffOn).1.mul (hc hr'.contDiffOn).2).sub
        ((hc hr'.contDiffOn).1.mul (hc hr.contDiffOn).2)))
  -- the variation formula for one of the two functions
  have hvar : ∀ {v : P} {r r' : ℂ → Matrix (Fin 2) (Fin 2) ℂ}, IsGaugeVariation ι F q₀ v r →
      ∀ z ∈ upperHalfPlaneSet, dzbar r =ᶠ[𝓝 z] 0 →
      ((fderiv ℝ (fun q => szegoDiagonal (S q) z) q₀ v - (r z * b z - b z * r z)) *
        dzbar r' z).trace = (dz r z * dzbar r' z).trace -
        (π : ℂ)⁻¹ * ∫ x, χ x • (S q₀ z x * dzbar r x * S q₀ x z * dzbar r' z).trace := by
    intro v r r' hr z hz h0
    obtain ⟨h1, h2⟩ := hS.fderiv_szegoDiagonal h hχ hfree hF hr.contDiffOn hr.apply_moebius hz h0
    let L : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
      ((Matrix.traceLinearMap (Fin 2) ℝ ℂ) ∘ₗ LinearMap.mulRight ℝ (dzbar r' z))
    have h3 : ∫ x, χ x • (S q₀ z x * dzbar r x * S q₀ x z * dzbar r' z).trace =
        L (∫ x, χ x • (S q₀ z x * dzbar r x * S q₀ x z)) := by
      rw [← ContinuousLinearMap.integral_comp_comm L h1]
      exact integral_congr_ae (Eventually.of_forall fun x => (map_smul L (χ x) _).symm)
    have h4 : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, L M = (M * dzbar r' z).trace := fun M => rfl
    have h5 : (π : ℂ)⁻¹ * ((∫ x, χ x • (S q₀ z x * dzbar r x * S q₀ x z)) * dzbar r' z).trace =
        ((π : ℂ)⁻¹ • (∫ x, χ x • (S q₀ z x * dzbar r x * S q₀ x z)) * dzbar r' z).trace := by
      rw [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
    rw [h2, h3, h4, h5, ← Matrix.trace_sub, ← sub_mul]
    congr 2
    abel
  have hpt : ∀ z, χ z • ((fderiv ℝ (fun q => szegoDiagonal (S q) z) q₀ u -
        (r z * b z - b z * r z)) * dzbar r' z -
      (fderiv ℝ (fun q => szegoDiagonal (S q) z) q₀ v -
        (r' z * b z - b z * r' z)) * dzbar r z).trace =
      χ z • (dz r z * dzbar r' z - dz r' z * dzbar r z).trace -
        (π : ℂ)⁻¹ * ((∫ x, K (z, x)) - ∫ x, K (x, z)) := by
    intro z
    by_cases h0 : χ z = 0
    · simp [K, h0]
    have hz := hχ.tsupport_subset (subset_tsupport _ h0)
    rw [Matrix.trace_sub, Matrix.trace_sub]
    rcases hd z hz with h1 | h1
    · have h2 : ∫ x, K (x, z) = 0 := integral_eq_zero_of_ae (Eventually.of_forall fun x => by
        simp [K, h1.self_of_nhds])
      have h3 : ∫ x, K (z, x) =
          χ z • ∫ x, χ x • (S q₀ z x * dzbar r x * S q₀ x z * dzbar r' z).trace :=
        (integral_smul (χ z) fun x => χ x • _)
      rw [hvar hr z hz h1, h1.self_of_nhds, h2, h3]
      simp only [Pi.zero_apply, mul_zero, Matrix.trace_zero, sub_zero, Complex.real_smul]
      ring
    · have h2 : ∫ x, K (z, x) = 0 := integral_eq_zero_of_ae (Eventually.of_forall fun x => by
        simp [K, h1.self_of_nhds])
      have h3 : ∫ x, K (x, z) =
          χ z • ∫ x, χ x • (S q₀ z x * dzbar r' x * S q₀ x z * dzbar r z).trace := by
        rw [← integral_smul]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [K]
        rw [smul_comm, mul_assoc, Matrix.trace_mul_comm, ← mul_assoc]
      rw [hvar hr' z hz h1, h1.self_of_nhds, h2, h3]
      simp only [Pi.zero_apply, mul_zero, Matrix.trace_zero, zero_sub, Complex.real_smul]
      ring
  have hi := hKi.integral_prod_left
  have hi' := hKi.integral_prod_right
  have hi2 : Integrable fun z => (π : ℂ)⁻¹ * ((∫ x, K (z, x)) - ∫ x, K (x, z)) :=
    (hi.sub hi').const_mul _
  rw [integral_congr_ae (Eventually.of_forall hpt), integral_sub hgi hi2, integral_const_mul,
    integral_sub hi hi', integral_integral_swap (f := fun z x => K (z, x)) hKi, sub_self, mul_zero,
    sub_zero]

end Density

variable {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {P : Type} [NormedAddCommGroup P]
  [NormedSpace ℝ P] {x v : P}

/-- The representations of the surface group of a smooth family are smooth. -/
theorem contDiffAt_surfaceHom {F : P → IrreducibleRep g 2 0}
    (hF : IsSmoothFamilyAt 𝓘(ℝ, P) F x) (γ : RelatorGroup g) (i k : Fin 2) :
    ContDiffAt ℝ ∞ (fun y => (surfaceHom (F y).1 γ).1 i k) x := by
  obtain ⟨G, hG, h⟩ := exists_contDiff_surfaceHom γ i k
  simp only [h]
  refine hG.contDiffAt.comp x (contDiffAt_pi.2 fun a => contDiffAt_pi.2 fun i =>
    contDiffAt_pi.2 fun j => ?_)
  simpa only [IrreducibleRep.holonomy, FreeGroup.lift_apply_of, entries] using
    (hF a i j).contDiffAt

/-- Maps that are equivariant for the variation of a family are changes of gauge. -/
theorem isGaugeVariation_of_isAffineSection {F : P → IrreducibleRep g 2 0} (hg : 2 ≤ g)
    (hh : IsTeichmullerPoint h) (hF : IsSmoothFamilyAt 𝓘(ℝ, P) F x)
    {p : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hp : IsAffineSection h (F x)
      (fun a => variation (fun y => holonomyHom (F y)) x v (FreeGroup.of a)) p) :
    IsGaugeVariation (markingHom h) (fun y => surfaceHom (F y).1) x v p := by
  have hFd : ∀ γ, DifferentiableAt ℝ (fun y => (surfaceHom (F y).1 γ).1) x := fun γ =>
    (contDiffAt_of_entries (contDiffAt_surfaceHom hF γ)).differentiableAt (by simp)
  refine ⟨hp.contDiffOn, gauge_of_closure (ι := markingHom h) (F := fun y => surfaceHom (F y).1)
    (T := range PresentedGroup.of) (PresentedGroup.closure_range_of _) hFd ?_⟩
  rintro _ ⟨a, rfl⟩ y hy
  have h1 : ∀ y, (surfaceHom (F y).1 (PresentedGroup.of a)).1 = (F y).holonomy (FreeGroup.of a) :=
    fun y => by
      rw [surfaceHom_of]
      exact congrArg Subtype.val (FreeGroup.lift_apply_of (f := fun x => (F y).1.1 (some x))).symm
  have h2 : star ((F x).holonomy (FreeGroup.of a)) * (F x).holonomy (FreeGroup.of a) = 1 :=
    mul_eq_one_comm.1 ((F x).holonomy_mul_star _)
  have h3 : variation (fun y => holonomyHom (F y)) x v (FreeGroup.of a) =
      fderiv ℝ (fun y => (F y).holonomy (FreeGroup.of a)) x v *
        star ((F x).holonomy (FreeGroup.of a)) :=
    congrArg (_ * ·) (holonomy_inv (F x) _)
  simp only [h1]
  rw [markingHom_of hg hh, hp.apply_moebius a y hy, h3, add_mul, mul_assoc, h2, mul_one, mul_assoc,
    h2, mul_one]

/-- The one-form of a field along a smooth family, from a map that is equivariant for its
variation. -/
theorem IsHiggsForm.formAlong_eq {n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d}
    {O : Set (irreducibleModuli g n d)}
    {b : IrreducibleRep g n d → ℂ → Matrix (Fin n) (Fin n) ℂ}
    {β : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ}
    (hβ : IsHiggsForm Q h O b β) (hh : IsTeichmullerPoint h) {F : P → IrreducibleRep g n d}
    (hF : ∀ᶠ y in 𝓝 x, IsSmoothFamilyAt 𝓘(ℝ, P) F y) (hO : (F x).toModuli ∈ O) {χ : ℂ → ℝ}
    (hχ : IsCutoff (markingHom h) χ) {p : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hp : IsAffineSection h (F x)
      (fun a => variation (fun y => holonomyHom (F y)) x v (FreeGroup.of a)) p) :
    formAlong Q β F x v = conj (higgsPairing χ (b (F x)) p) := by
  let := Q.charted
  have := Q.isManifold
  have hg := two_pos.trans_le Q.two_le_genus
  obtain ⟨c, rfl, hcv, hc⟩ := exists_curve_of_isSmoothFamilyAt hF v
  have hvel : ∀ w, velocity (fun t => F (c t)) w =
      variation (fun q => holonomyHom (F q)) (c 0) v w := hF.self_of_nhds.velocity_comp rfl hcv
  obtain ⟨L, hL⟩ := IsModuliAtlas.exists_isTangentMap Q.smooth_iff hg (F (c 0))
  refine (congrArg (β (F (c 0)).toModuli) ?_).trans (hβ (fun t => F (c t)) χ p _ hc hO
    (markingHom_of Q.two_le_genus hh) hχ (by simpa only [hvel] using hp))
  exact (hL.mfderiv_family hF ((IsModuliAtlas.contMDiffAt_toModuli Q.smooth_iff hg
    hF.self_of_nhds).mdifferentiableAt (by simp)) v).trans ((congrArg L (Subtype.ext
      (funext fun w => (hvel w).symm))).trans (hL.mfderiv_eq _ hc rfl).symm)

/-- **The curvature**: off the classes with spinors the one-form of the constant terms of the Szegő
kernels has the curvature of the prequantum line bundle. -/
theorem hasBundleCurvature_szegoDiagonal (Q : QuantumModuli g 2 0) (hh : IsTeichmullerPoint h)
    {β : irreducibleModuli g 2 0 → EuclideanSpace ℝ (Fin (moduliDim g 2)) →L[ℝ] ℂ}
    (hβ : IsHiggsForm Q h (Subtype.val ⁻¹' (spinorLocus h)ᶜ)
      (fun ρ => szegoDiagonal (szegoKernel (markingHom h) (surfaceHom ρ.1))) β)
    {m : irreducibleModuli g 2 0} (hm : m.1 ∉ spinorLocus h) : HasBundleCurvature Q β m := by
  let := Q.charted
  have := Q.isManifold
  rintro F x hF rfl u v
  have hg := Q.two_le_genus
  have hpc := isProperCocompact_markingHom hg hh
  have hfree := eq_one_of_moebius_markingHom hg hh
  obtain ⟨χ, hχ⟩ := exists_isCutoff hpc
  let R : EuclideanSpace ℝ (Fin (moduliDim g 2)) → _ := fun y => surfaceHom (F y).1
  let S := fun y => szegoKernel (markingHom h) (R y)
  have hfam : ∀ y, IsSmoothFamilyAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (moduliDim g 2))) F y →
      IsSpinorFamily univ y (fun _ => markingHom h) R := fun y hy =>
    ⟨mem_univ _, hpc, fun γ i k => ⟨fun _ => _, contDiffAt_const, fun _ _ => rfl⟩,
      fun γ i k => ⟨_, contDiffAt_surfaceHom hy γ i k, fun _ _ => rfl⟩⟩
  have h0 : ∀ᶠ y in 𝓝 x, HasNoSpinor (markingHom h) (R y) := by
    simpa only [nhdsWithin_univ] using
      (hfam x hF.self_of_nhds).eventually_hasNoSpinor (mk_notMem_spinorLocus.1 hm)
  obtain ⟨U, hUe, hU, hxU⟩ := eventually_nhds_iff.1 (hF.and h0)
  have hSz : ∀ y ∈ U, IsSzegoKernel (markingHom h) (R y) (S y) := fun y hy =>
    (hUe y hy).2.isSzegoKernel hpc hfree
  have hSF : ∀ y ∈ U, IsSzegoFamily (fun _ => markingHom h) R S y := fun y hy =>
    (hfam y (hUe y hy).1).isSzegoFamily hfree (eventually_of_mem (hU.mem_nhds hy) hSz)
  have hsf : IsSurfaceFamily (fun _ => h) F U :=
    ⟨hU, fun _ _ => hh, fun _ _ _ _ _ => contDiffAt_const, fun y hy => (hUe y hy).1⟩
  choose Ψ hΨs hΨ using fun e => hsf.exists_harmonicPrimitive_variation hg e
  let p : EuclideanSpace ℝ (Fin (moduliDim g 2)) → EuclideanSpace ℝ (Fin (moduliDim g 2)) → ℂ →
    Matrix (Fin 2) (Fin 2) ℂ := fun e y z => matCLM 2 (Ψ e y z)
  have hps : ∀ e, ContDiffOn ℝ ∞ (Function.uncurry (p e)) (U ×ˢ upperHalfPlaneSet) := fun e =>
    ((matCLM 2).restrictScalars ℝ).contDiff.comp_contDiffOn (hΨs e)
  have hpa : ∀ e, ∀ y ∈ U, IsAffineSection h (F y)
      (fun a => variation (fun y => holonomyHom (F y)) y e (FreeGroup.of a)) (p e y) :=
    fun e y hy => (hΨ e y hy).isAffineSection
  have hform : ∀ e, ∀ y ∈ U,
      formAlong Q β F y e = conj (higgsPairing χ (szegoDiagonal (S y)) (p e y)) := fun e y hy =>
    hβ.formAlong_eq hh (eventually_of_mem (hU.mem_nhds hy) fun y hy => (hUe y hy).1)
      (mk_notMem_spinorLocus.2 (hUe y hy).2) hχ (hpa e y hy)
  have hbs : ContDiffOn ℝ ∞ (Function.uncurry fun y => szegoDiagonal (S y))
      (U ×ˢ upperHalfPlaneSet) := fun y hy =>
    ((hSF y.1 hy.1).contDiffAt_szegoDiagonal hy.2).contDiffWithinAt
  have hsm : ∀ e, ContDiffOn ℝ ∞ (fun y => higgsPairing χ (szegoDiagonal (S y)) (p e y)) U :=
    fun e => contDiffOn_higgsPairing hU hχ.hasCompactSupport.isCompact hχ.tsupport_subset
      (χ := fun _ => χ) (hχ.contDiff.comp contDiff_snd).contDiffOn (fun _ _ => subset_rfl) hbs
      (hps e)
  have hd : DifferentiableAt ℝ (formAlong Q β F) x :=
    ((contDiffOn_clm_apply.2 fun e => (conjCLE.contDiff.comp_contDiffOn (hsm e)).congr
      (hform e)).contDiffAt (hU.mem_nhds hxU)).differentiableAt (n := ∞) (by simp)
  have hfd : ∀ e e', fderiv ℝ (formAlong Q β F) x e e' =
      conj (fderiv ℝ (fun y => higgsPairing χ (szegoDiagonal (S y)) (p e' y)) x e) := fun e e' => by
    have h1 : (fun y => formAlong Q β F y e') =ᶠ[𝓝 x]
        conjCLE ∘ fun y => higgsPairing χ (szegoDiagonal (S y)) (p e' y) :=
      eventually_of_mem (hU.mem_nhds hxU) (hform e')
    have h2 : fderiv ℝ (fun y => formAlong Q β F y e') x e = fderiv ℝ (formAlong Q β F) x e e' := by
      rw [fderiv_clm_apply hd (differentiableAt_const _)]
      simp
    rw [← h2, h1.fderiv_eq, conjCLE.comp_fderiv]
    rfl
  let c : EuclideanSpace ℝ (Fin (moduliDim g 2)) → (F x).tangentCocycles := fun e =>
    ⟨_, variation_mem_tangentCocycles hF e⟩
  obtain ⟨r, r', hr, hr', hrr⟩ := exists_isAffineSection_disjoint hg hh (c u) (c v)
  have hFx := hF.self_of_nhds
  have hga : ∀ e, ∀ y ∈ U, IsGaugeVariation (markingHom h) R y e (p e y) := fun e y hy =>
    isGaugeVariation_of_isAffineSection hg hh (hUe y hy).1 (hpa e y hy)
  have hRs : ∀ γ, ContDiffAt ℝ ∞ (fun y => (R y γ).1) x := fun γ =>
    contDiffAt_of_entries (contDiffAt_surfaceHom hFx γ)
  have hgr := isGaugeVariation_of_isAffineSection hg hh hFx hr
  have hgr' := isGaugeVariation_of_isAffineSection hg hh hFx hr'
  obtain ⟨L, hL⟩ := IsModuliAtlas.exists_isTangentMap Q.smooth_iff (two_pos.trans_le hg) (F x)
  have hmd := hL.mfderiv_family hF ((IsModuliAtlas.contMDiffAt_toModuli Q.smooth_iff
    (two_pos.trans_le hg) hFx).mdifferentiableAt (by simp))
  have hQ := IsAtiyahBottForm.apply_tangentMap hL Q.symplecticForm_eq (c u) (c v)
  rw [hfd, hfd, ← map_sub, fderiv_higgsPairing_sub hpc hχ hRs hU hxU hbs
    (fun y hy z hz => ((hSz y hy).differentiableAt_szegoDiagonal hz).differentiableWithinAt)
    (fun y hy γ z hz => (hSz y hy).szegoDiagonal_moebius γ hz) (hps u) (hga u) (hps v) (hga v)
    hgr hgr', (hSF x hxU).integral_trace_eq hpc hχ hfree (fun γ => (hRs γ).differentiableAt
      (by simp)) hgr hgr' hrr, integral_trace_dz_dzbar hg hh (markingHom_of hg hh) hpc hχ hr hr']
  rw [← hmd, ← hmd] at hQ
  have h1 : (ampleMultiple 2 0 : ℝ) = 1 := by simp [ampleMultiple]
  rw [h1, mul_one] at hQ
  refine Eq.trans ?_ (congrArg (fun r : ℝ => -(2 * π * I) * (r : ℂ)) hQ.symm)
  simp only [map_mul, conj_I, conj_ofReal, map_ofNat, ofReal_mul, ofReal_ofNat]
  ring

end FurtherTheory.Faithful
