/-
The velocity of a path in Teichmüller space against a quadratic differential as a residue.
-/
import Canon.Lemmas.ConformalBlock.Finiteness.Residues
import Canon.Lemmas.FurtherProofs.LaszloHitchin.Residue.PathVelocity
import Canon.Lemmas.FurtherProofs.LaszloHitchin.Residue.Stokes
import Canon.Lemmas.FurtherProofs.LaszloSection.Mirror
import Canon.QuantumRep.SUn.Vacua

/-!
# The velocity of a path in Teichmüller space as a residue

A path in Teichmüller space has a Beltrami velocity, which pairs with the quadratic differentials
of the first curve.  A meromorphic vector field that moves the conjugate curves gives the pairing as
a residue at the marked point.

## Main results

* `LaszloHitchin.integral_beltramiVelocity_eq`: the pairing with a quadratic differential.
* `LaszloHitchin.integral_beltramiVelocity_trace`: the pairing with the trace of the product of two
  twisted holomorphic forms.
-/

open Complex MeasureTheory Set Filter Topology FlatConnection QuantumRep.SUn
open FurtherTheory.Faithful LowDimensionalTopology.TwistedHodge FurtherProofs.LaszloSection
open StableMappingClass.Moduli
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff MatrixGroups Real

noncomputable section

namespace LaszloHitchin

section Series

variable {F : ℂ → ℂ} {a : LaurentSeries ℂ}

/-- The expansion of a function reflected in the line of the imaginary numbers. -/
theorem exists_isExpansionAtZero_mirror (h : a.IsExpansionAtZero F) :
    ∃ b : LaurentSeries ℂ, b.IsExpansionAtZero (fun s => conj (F (mirror s))) ∧
      ∀ k, b.coeff k = (-1) ^ k * conj (a.coeff k) := by
  refine ⟨⟨fun k => (-1) ^ k * conj (a.coeff k), a.isPWO_support.mono fun k hk h0 => hk ?_⟩, ?_,
    fun _ => rfl⟩
  · simp [h0]
  have ht : Tendsto mirror (𝓝[≠] (0 : ℂ)) (𝓝[≠] 0) := by
    have h1 := mirror.continuous.tendsto 0
    rw [map_zero] at h1
    exact tendsto_nhdsWithin_iff.2 ⟨h1.mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun s hs h0 => hs (by simpa using h0)⟩
  filter_upwards [ht.eventually h] with s hs
  refine (hs.map (starRingEnd ℂ) continuous_conj).congr_fun fun k => ?_
  simp only [Function.comp_apply, map_mul, map_zpow₀, mirror_apply, map_neg, conj_conj]
  rw [mul_right_comm, ← mul_zpow, neg_one_mul, mul_comm]

/-- The residue of a function reflected in the line of the imaginary numbers. -/
theorem residue_mirror (h : a.IsExpansionAtZero fun s => F (I + s)) :
    MeromorphicAt (fun z => conj (F (mirror z))) I ∧
      TopologicalRecursion.residue (fun z => conj (F (mirror z))) I = -conj (a.coeff (-1)) := by
  obtain ⟨b, hb, hba⟩ := exists_isExpansionAtZero_mirror h
  have e : (fun s => conj (F (I + mirror s))) = fun s => conj (F (mirror (I + s))) := by
    funext s
    rw [map_add, mirror_I]
  rw [e] at hb
  have hm : MeromorphicAt (fun z => conj (F (mirror z))) I := by
    have h1 := hb.meromorphicAt
    have h2 : AnalyticAt ℂ (fun z : ℂ => z - I) I := by fun_prop
    have h3 := MeromorphicAt.comp_analyticAt (g := fun z : ℂ => z - I) (x := I)
      (by rwa [sub_self]) h2
    simpa [Function.comp_def] using h3
  refine ⟨hm, ?_⟩
  have h2 := TopologicalRecursion.residue_comp_mul_deriv (ψ := fun s => I + s) (b := 0)
    (by fun_prop) (add_zero I) (by simp) hm
  have hd : ∀ w, deriv (fun s : ℂ => I + s) w = 1 := fun w => by simp
  simp only [hd, mul_one] at h2
  rw [← h2, hb.residue_eq, hba]
  simp

end Series

variable {g n : ℕ} {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} {χ : ℂ → ℝ}

/-- A form of type `(1, 0)` off an orbit that is invariant under the generators of the group of a
surface is invariant. -/
theorem mul_deriv_moebius_of_generators {ι : RelatorGroup g →* SL(2, ℝ)} {p : ℂ} {W : ℂ → ℂ}
    (hp : p ∈ upperHalfPlaneSet) (h : ∀ x, ∀ z ∈ upperHalfPlaneSet, OffOrbit ι p z →
      W (moebius (ι (PresentedGroup.of x)) z) * deriv (moebius (ι (PresentedGroup.of x))) z = W z)
    (γ : RelatorGroup g) : ∀ z ∈ upperHalfPlaneSet, OffOrbit ι p z →
      W (moebius (ι γ) z) * deriv (moebius (ι γ)) z = W z := by
  have h1 : ∀ z ∈ upperHalfPlaneSet, deriv (moebius 1) z = 1 := fun z hz => by
    rw [(hasDerivAt_moebius 1 hz).deriv]
    simp
  let H : Subgroup (RelatorGroup g) :=
    { carrier := {γ | ∀ z ∈ upperHalfPlaneSet, OffOrbit ι p z →
        W (moebius (ι γ) z) * deriv (moebius (ι γ)) z = W z}
      one_mem' := fun z hz _ => by rw [map_one, moebius_one hz, h1 z hz, mul_one]
      mul_mem' := fun {γ δ} hγ hδ z hz hzp => by
        rw [map_mul, moebius_mul _ _ hz, deriv_moebius_mul _ _ hz, ← mul_assoc,
          hγ _ (moebius_mem _ hz) (hzp.moebius_right hp hz δ), hδ z hz hzp]
      inv_mem' := fun {γ} hγ z hz hzp => by
        have h2 := hγ _ (moebius_mem _ hz) (hzp.moebius_right hp hz γ⁻¹)
        have h3 := deriv_moebius_mul (ι γ) (ι γ⁻¹) hz
        rw [← map_mul, mul_inv_cancel, map_one, h1 z hz] at h3
        rw [← h2, ← moebius_mul _ _ hz, ← map_mul, mul_inv_cancel, map_one, moebius_one hz,
          mul_assoc, ← h3, mul_one] }
  exact PresentedGroup.generated_by _ H h γ

/-- The points off the orbit of `i` are the reflections of those off the orbit for the conjugate
curve. -/
theorem mirror_mem_of_offOrbit {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hg : 2 ≤ g)
    (hh : IsTeichmullerPoint h) {z : ℂ} (hz : z ∈ upperHalfPlaneSet)
    (hzI : OffOrbit (markingHom h) I z) :
    mirror z ∈ {z | 0 < z.im} \ markedOrbit (mirrorMarking h) := by
  rw [← offMarked_mirrorHom hg hh]
  refine ⟨mirror_mem.2 hz, fun γ hγ => hzI γ⁻¹ ?_⟩
  rw [mirrorHom, MonoidHom.comp_apply, moebius_reflectConj, mirror_mirror] at hγ
  have h1 : moebius (markingHom h γ) z = I := by rw [← mirror_mirror (moebius _ _), hγ, mirror_I]
  rw [← h1, map_inv, moebius_inv_moebius _ hz]

/-- The reflection of a holomorphic function is holomorphic. -/
theorem differentiableAt_mirror {v : ℂ → ℂ} {z : ℂ} (hv : DifferentiableAt ℂ v (mirror z)) :
    DifferentiableAt ℂ (fun z => mirror (v (mirror z))) z := by
  have h1 : DifferentiableAt ℂ (fun w => -v (-w)) (conj z) :=
    (DifferentiableAt.comp (conj z) (g := v) hv differentiableAt_id.neg).neg
  have h2 := h1.conj_conj
  rw [conj_conj] at h2
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
  simp [mirror_apply]

/-- The reflection of a vector field that moves the conjugate curves differentiates the
transformations of the generators. -/
theorem hasDerivAt_moebius_of_isVectorFieldLift {v : ℂ → ℂ} (hg : 2 ≤ g)
    (hc : IsSmoothMarkingCurve c) (hv : IsVectorFieldLift (fun t => mirrorMarking (c t)) 0 v)
    (x : Fin g × Fin 2) {z : ℂ} (hz : z ∈ upperHalfPlaneSet)
    (hzI : OffOrbit (markingHom (c 0)) I z) :
    HasDerivAt (fun t => moebius (markedGenerator (c t) x) z)
      (mirror (v (mirror (moebius (markedGenerator (c 0) x) z))) -
        deriv (moebius (markedGenerator (c 0) x)) z * mirror (v (mirror z))) 0 := by
  have h1 := mirror_mem_of_offOrbit hg (hc.1 0) hz hzI
  have h2 := (mirror.toContinuousLinearEquiv.hasFDerivAt (x := _)).comp_hasDerivAt (0 : ℝ)
    (hv.2 x ⟨mirror z, h1.1⟩ h1.2)
  have e1 : ∀ t, ((markedGenerator (mirrorMarking (c t)) x • (⟨mirror z, h1.1⟩ : UpperHalfPlane) :
      UpperHalfPlane) : ℂ) = mirror (moebius (markedGenerator (c t) x) z) := fun t => by
    rw [← moebius_coe]
    exact (moebius_reflectConj _ _).trans (by rw [mirror_mirror]; rfl)
  have e2 : automorphyFactor (markedGenerator (mirrorMarking (c 0)) x) (mirror z) =
      conj ((markedGenerator (c 0) x 1 0 : ℂ) * z + (markedGenerator (c 0) x 1 1 : ℂ)) := by
    have h3 : ∀ a : SL(2, ℝ), (reflectConj a).1 1 0 = -a 1 0 ∧ (reflectConj a).1 1 1 = a 1 1 :=
      fun a => by
        change (reflection * a.1 * reflection) 1 0 = _ ∧ (reflection * a.1 * reflection) 1 1 = _
        simp [reflection, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    obtain ⟨h4, h5⟩ := h3 (markedGenerator (c 0) x)
    change ((reflectConj (markedGenerator (c 0) x)).1 1 0 : ℂ) * _ +
      ((reflectConj (markedGenerator (c 0) x)).1 1 1 : ℂ) = _
    rw [h4, h5, mirror_apply]
    simp
  simp only [e1] at h2
  refine (h2.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t =>
    (mirror_mirror _).symm)
  change mirror (_ - v (mirror z) / automorphyFactor (markedGenerator (mirrorMarking (c 0)) x)
    (mirror z) ^ 2) = _
  rw [map_sub, e2, (hasDerivAt_moebius _ hz).deriv]
  congr 1
  simp only [mirror_apply, map_div₀, map_pow, conj_conj]
  ring

/-- **The velocity of a path against a quadratic differential.**  The vector field `v` moves the
conjugate curves of the path, and `q` is a quadratic differential of the first curve.  The product
of `q` with the Beltrami velocity has as its integral `π` times the residue of the product of `v`
with the reflection of `q`. -/
theorem integral_beltramiVelocity_eq (hg : 2 ≤ g) (hc : IsSmoothMarkingCurve c)
    (hχ : IsCutoff (markingHom (c 0)) χ) {v q : ℂ → ℂ} {ℓ T : LaurentSeries ℂ}
    (hv : IsVectorFieldLift (fun t => mirrorMarking (c t)) 0 v)
    (hℓ : ℓ.IsExpansionAtZero fun s => v (I + s)) (hq : DifferentiableOn ℂ q upperHalfPlaneSet)
    (hqx : ∀ x, ∀ z ∈ upperHalfPlaneSet, deriv (moebius (markedGenerator (c 0) x)) z ^ 2 *
      q (moebius (markedGenerator (c 0) x) z) = q z)
    (hT : T.IsExpansionAtZero fun s => conj (q (mirror (I + s)))) :
    ∫ z, χ z • (beltramiVelocity c χ z * conj (q z)) = π * (ℓ * T).coeff (-1) := by
  have hU := isOpen_upperHalfPlaneSet
  have hh := hc.1 0
  have hp := isProperCocompact_markingHom hg hh
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  have hqd : ContDiffOn ℝ ∞ q upperHalfPlaneSet := (hq.contDiffOn hU).restrict_scalars ℝ
  have hV := contDiffOn_pathVelocity hg hc hχ
  have hB := contDiffOn_beltramiVelocity hg hc hχ
  have hu : ∀ z ∈ upperHalfPlaneSet, OffOrbit (markingHom (c 0)) I z →
      AnalyticAt ℂ (fun z => mirror (v (mirror z))) z := fun z hz hzI => by
    have hO : IsOpen ({z | 0 < z.im} \ markedOrbit (mirrorMarking (c 0))) := by
      rw [← offMarked_mirrorHom hg hh]
      exact isOpen_offMarked (isProperCocompact_mirrorHom hg hh)
    refine analyticAt_iff_eventually_differentiableAt.2 ?_
    filter_upwards [mirror.continuous.continuousAt.preimage_mem_nhds
      (hO.mem_nhds (mirror_mem_of_offOrbit hg hh hz hzI))] with w hw
    exact differentiableAt_mirror (hv.1.differentiableAt (hO.mem_nhds hw))
  set W : ℂ → ℂ := fun z => (pathVelocity c χ z - mirror (v (mirror z))) * q z with hW
  have hWd : ∀ z ∈ upperHalfPlaneSet, OffOrbit (markingHom (c 0)) I z → ContDiffAt ℝ 1 W z :=
    fun z hz hzI => (((hV.mul hqd).contDiffAt (hU.mem_nhds hz)).of_le (by simp)).sub
      (((hu z hz hzI).contDiffAt.restrict_scalars ℝ).mul
        ((hqd.contDiffAt (hU.mem_nhds hz)).of_le (by simp))) |>.congr_of_eventuallyEq
          (Eventually.of_forall fun w => sub_mul _ _ _)
  have hWγ : ∀ γ, ∀ z ∈ upperHalfPlaneSet, OffOrbit (markingHom (c 0)) I z →
      W (moebius (markingHom (c 0) γ) z) * deriv (moebius (markingHom (c 0) γ)) z = W z :=
    mul_deriv_moebius_of_generators hI fun x z hz hzI => by
      have e1 := (hasDerivAt_moebius_markedGenerator hg hc hχ hz x).unique
        (hasDerivAt_moebius_of_isVectorFieldLift hg hc hv x hz hzI)
      have e2 := hqx x z hz
      rw [markingHom_of hg hh, hW]
      linear_combination deriv (moebius (markedGenerator (c 0) x)) z *
        q (moebius (markedGenerator (c 0) x) z) * e1 +
          (pathVelocity c χ z - mirror (v (mirror z))) * e2
  have hWG : ∀ z ∈ upperHalfPlaneSet, OffOrbit (markingHom (c 0)) I z →
      dzbar W z = conj (beltramiVelocity c χ z) * q z := fun z hz hzI => by
    have h1 := (hV.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    have h2 := (hu z hz hzI).differentiableAt
    have h3 := hq.differentiableAt (hU.mem_nhds hz)
    have h4 := (wirtinger_mul (h1.fun_sub (h2.restrictScalars ℝ)) (h3.restrictScalars ℝ)).2
    rw [(wirtinger_of_differentiableAt h3).2, mul_zero, add_zero] at h4
    rw [dzbar_eq_wirtingerBar, hW, h4, ← dzbar_eq_wirtingerBar,
      dzbar_sub h1 (h2.restrictScalars ℝ), dzbar_pathVelocity hg hc hχ hz,
      dzbar_eq_wirtingerBar (fun z => mirror (v (mirror z))),
      (wirtinger_of_differentiableAt h2).2, sub_zero]
  obtain ⟨hH, hres⟩ := residue_mirror (F := fun w => v w * conj (q (mirror w))) (hℓ.mul_series hT)
  have key := integral_cutoff_eq_residue hp hχ hI (fun γ hγ => eq_one_of_moebius_eq_self hp
    (fun _ => isOfFinOrder_relatorGroup hg) hI hγ) hWd hWγ
    ((continuous_conj.comp_continuousOn hB.continuousOn).mul hq.continuousOn) hWG
    (((hV.mul hqd).contDiffAt (hU.mem_nhds hI)).of_le (by simp)) hH
    (Eventually.of_forall fun z => by
      simp only [hW, mirror_apply, map_mul, map_neg, conj_conj, neg_neg]
      ring)
  rw [hres, mul_neg, neg_neg] at key
  rw [← conj_conj (π * (ℓ * T).coeff (-1)), map_mul, conj_ofReal, ← key, ← integral_conj]
  simp [Complex.real_smul]

/-- **The velocity of a path against two twisted holomorphic forms** of a representation. -/
theorem integral_beltramiVelocity_trace (hg : 2 ≤ g) (hc : IsSmoothMarkingCurve c)
    (hχ : IsCutoff (markingHom (c 0)) χ) {d : ZMod n} {ρ : IrreducibleRep g n d}
    {f f' : ℂ → Matrix (Fin n) (Fin n) ℂ} (hf : IsAdjointDifferential (c 0) ρ f)
    (hf' : IsAdjointDifferential (c 0) ρ f') {v : ℂ → ℂ} {ℓ T : LaurentSeries ℂ}
    (hv : IsVectorFieldLift (fun t => mirrorMarking (c t)) 0 v)
    (hℓ : ℓ.IsExpansionAtZero fun s => v (I + s)) (hT : T.IsExpansionAtZero fun s =>
      (star (f (mirror (I + s))) * star (f' (mirror (I + s)))).trace) :
    ∫ z, χ z • (beltramiVelocity c χ z * conj (f' z * f z).trace) = π * (ℓ * T).coeff (-1) := by
  refine integral_beltramiVelocity_eq hg hc hχ hv hℓ (q := fun z => (f' z * f z).trace) ?_
    (fun x z hz => ?_) ?_
  · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact DifferentiableOn.fun_sum fun i _ => DifferentiableOn.fun_sum fun j _ =>
      (hf'.1 i j).mul (hf.1 j i)
  · have hu := mul_eq_one_comm.1 (ρ.holonomy_mul_star (FreeGroup.of x))
    have h1 : ∀ {f : ℂ → Matrix (Fin n) (Fin n) ℂ}, IsAdjointDifferential (c 0) ρ f →
        deriv (moebius (markedGenerator (c 0) x)) z • f (moebius (markedGenerator (c 0) x) z) =
          ρ.holonomy (FreeGroup.of x) * f z * star (ρ.holonomy (FreeGroup.of x)) := fun {f} hf => by
      rw [← hf.2.2 x ⟨z, hz⟩, (hasDerivAt_moebius _ hz).deriv, ← moebius_coe]
      rfl
    have h2 := congrArg Matrix.trace (congrArg₂ (· * ·) (h1 hf') (h1 hf))
    simp only [smul_mul_smul_comm, Matrix.trace_smul, smul_eq_mul] at h2
    rw [pow_two, h2]
    have h3 : ∀ R A B S : Matrix (Fin n) (Fin n) ℂ, S * R = 1 →
        (R * A * S * (R * B * S)).trace = (A * B).trace := fun R A B S h => by
      rw [mul_assoc (R * A), ← mul_assoc S, ← mul_assoc S, h, one_mul, mul_assoc R,
        Matrix.trace_mul_comm, mul_assoc A, mul_assoc B, h, mul_one]
    exact h3 _ _ _ _ hu
  · have h1 : ∀ A B : Matrix (Fin n) (Fin n) ℂ, conj (A * B).trace = (star B * star A).trace :=
      fun A B => by
        rw [← star_mul]
        exact (Matrix.trace_conjTranspose _).symm
    simpa only [h1] using hT

end LaszloHitchin
