/-
The quotients of the values of two vacua as functions on the moduli space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Atlas
import Canon.Lemmas.FurtherTheory.Faithful.Sections.Basic
import Canon.Lemmas.FurtherProofs.LaszloLoops.Gluings
import Canon.Lemmas.FurtherProofs.LaszloSection.OrbitVelocity

/-!
# Quotients of vacua

The values of two vacua of one level at the vector of a word that glues a bundle have a quotient
that depends on the class of the bundle only.  When the bundles near every bundle are glued by words
with smooth coefficients, these quotients are smooth functions on the moduli space, which depend
smoothly on the curve.

## Main definitions

* `FurtherProofs.LaszloSection.vacuumRatio`: the quotient of the values of two vacua.
* `FurtherProofs.LaszloSection.HasSmoothWords`: bundles are glued by smooth words.

## Main results

* `FurtherProofs.LaszloSection.vacuumRatio_toModuli`: it is computed by every word.
* `FurtherProofs.LaszloSection.vacuumRatio_regular`: it is smooth.
-/

open FarTopology.ConformalBlocks FurtherTheory.Faithful
open FlatConnection QuantumRep.SUn LaszloRoute LaszloLoops Filter Topology Set
open scoped Manifold ContDiff MatrixGroups Matrix.Norms.L2Operator

noncomputable section

namespace FurtherProofs.LaszloSection

variable {g N : ℕ}

/-- A word that glues a bundle glues every conjugate one. -/
theorem glues_of_toModuli_eq {h : SurfaceGroupExtension g →* SL(2, ℝ)} {ρ ρ' : Rep g N}
    {w : List (RootFactor N)} (hρ : ρ.toModuli = ρ'.toModuli) (hw : Glues h ρ w) :
    Glues h ρ' w := by
  obtain ⟨k, hk⟩ := Quotient.exact hρ.symm
  set u := ConjAct.ofConjAct k
  have hu (x : Fin g × Fin 2) : ρ'.value x * u.1 = u.1 * ρ.value x := by
    have h1 : u * ρ.1 (some x) * u⁻¹ = ρ'.1 (some x) := congrFun (congrArg Subtype.val hk) (some x)
    exact congrArg Subtype.val (mul_inv_eq_iff_eq_mul.1 h1).symm
  have hdet : u.1.det = 1 := (Matrix.mem_specialUnitaryGroup_iff.1 u.2).2
  obtain ⟨A, B, hA, hA1, hAρ, hB, hB0, hAB⟩ := hw
  refine ⟨fun z => u.1 * A z, fun s => u.1 * B s, fun i j => ?_, fun z hz => ?_, fun x z hz => ?_,
    fun i j => ?_, ?_, ?_⟩
  · simp only [Matrix.mul_apply]
    exact DifferentiableOn.fun_sum fun l _ => (hA l j).const_mul _
  · rw [Matrix.det_mul, hdet, hA1 z hz, one_mul]
  · simp only [hAρ x z hz, ← mul_assoc, hu]
  · simp only [Matrix.mul_apply]
    exact Finset.analyticAt_fun_sum _ fun l _ => analyticAt_const.fun_mul (hB l j)
  · rw [Matrix.det_mul, hdet, hB0, one_mul]
  · filter_upwards [hAB] with s hs
    rw [hs, mul_assoc]

/-- A word that glues a bundle of the class `m` on the conjugate of the curve of `h`. -/
def gluingWord (h : SurfaceGroupExtension g →* SL(2, ℝ)) (m : SpecialUnitaryModuli g N 0) :
    List (RootFactor N) :=
  Classical.epsilon fun w => ∃ ρ : Rep g N, ρ.toModuli = m ∧ Glues h ρ w

/-- The quotient of the values of two vacua of one level, as a function of the class. -/
def vacuumRatio (hN : 2 ≤ N) {K : ℕ} (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (φ ψ : Module.Dual ℂ (vacuumModule hN K)) (m : SpecialUnitaryModuli g N 0) : ℂ :=
  φ (loopOrbitVector hN K (gluingWord h m)) / ψ (loopOrbitVector hN K (gluingWord h m))

/-- **The quotient of the values of two vacua** at the vector of any word that glues the bundle. -/
theorem vacuumRatio_toModuli (hN : 2 ≤ N) (hg : 2 ≤ g) {K : ℕ}
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h)
    {φ ψ : Module.Dual ℂ (vacuumModule hN K)} (hφ : φ ∈ vacuaFibre hN K (mirrorMarking h))
    (hψ : ψ ∈ vacuaFibre hN K (mirrorMarking h)) {ρ : Rep g N} {w : List (RootFactor N)}
    (hw : Glues h ρ w) : vacuumRatio hN h φ ψ ρ.toModuli =
      φ (loopOrbitVector hN K w) / ψ (loopOrbitVector hN K w) := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨ρ', hρ', hw'⟩ := Classical.epsilon_spec
    (p := fun w => ∃ ρ' : Rep g N, ρ'.toModuli = ρ.toModuli ∧ Glues h ρ' w) ⟨w, ρ, rfl, hw⟩
  obtain ⟨r, hr, A, B, hAB⟩ := exists_isGluingData hg hh hw
  obtain ⟨r', hr', A', B', hAB'⟩ := exists_isGluingData hg hh (glues_of_toModuli_eq hρ' hw')
  obtain ⟨M, -, χ, hχ, hv⟩ := exists_forall_apply_eq_of_isGluingData hN hg hh hr hr' hAB hAB'
  change φ (loopOrbitVector hN K (gluingWord h ρ.toModuli)) /
    ψ (loopOrbitVector hN K (gluingWord h ρ.toModuli)) = _
  rw [show φ (loopOrbitVector hN K (gluingWord h ρ.toModuli)) = _ from (hv K φ hφ).1,
    show ψ (loopOrbitVector hN K (gluingWord h ρ.toModuli)) = _ from (hv K ψ hψ).1,
    mul_div_mul_left _ _ (pow_ne_zero K hχ)]

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]

variable (N) in
/-- Over the curves of `h t`, `t ∈ U`, the bundles near that of every representation are glued by
words whose coefficients are smooth there. -/
def HasSmoothWords (h : T → SurfaceGroupExtension g →* SL(2, ℝ)) (U : Set T) : Prop :=
  ∀ t₀ ∈ U, ∀ ρ₀ : Rep g N, ∃ L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ ×
      (T × (Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ) → ℂ)),
    (∀ f ∈ L, ContDiffAt ℝ ∞ f.2.2 (t₀, ρ₀.value)) ∧
      ∀ᶠ q : T × Rep g N in 𝓝 (t₀, ρ₀), Glues (h q.1) q.2 (wordAt L (q.1, q.2.value))

/-- A vacuum at each of the curves of `h t`, `t ∈ U`, that depends smoothly on `t`. -/
structure IsVacuaFamily (hN : 2 ≤ N) (K : ℕ) (h : T → SurfaceGroupExtension g →* SL(2, ℝ))
    (U : Set T) (φ : T → Module.Dual ℂ (vacuumModule hN K)) : Prop where
  mem : ∀ t ∈ U, φ t ∈ vacuaFibre hN K (mirrorMarking (h t))
  contDiffOn : ∀ v, ContDiffOn ℝ ∞ (fun t => φ t v) U

section Words

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The values of a smooth family of linear forms at the vectors of a word with smooth coefficients
are smooth. -/
theorem contDiffAt_apply_loopOrbitVector (hN : 2 ≤ N) {K : ℕ}
    {φ : P → Module.Dual ℂ (vacuumModule hN K)} {q : P}
    {V : Set P} (hV : V ∈ 𝓝 q) (hφ : ∀ v, ContDiffOn ℝ ∞ (fun p => φ p v) V)
    {L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (P → ℂ))}
    (hL : ∀ f ∈ L, ContDiffAt ℝ ∞ f.2.2 q) :
    ContDiffAt ℝ ∞ (fun p => φ p (loopOrbitVector hN K (wordAt L p))) q := by
  refine contDiffAt_infty.2 fun n => ?_
  have h1 : ∀ᶠ p in 𝓝 q, ∀ f ∈ {f | f ∈ L}, ContDiffAt ℝ n f.2.2 p :=
    (eventually_all_finite L.finite_toSet).2 fun f hf =>
      ((hL f hf).of_le (by exact_mod_cast le_top)).eventually (by simp)
  obtain ⟨J, hJ, hJo, hqJ⟩ := eventually_nhds_iff.1 (h1.and hV)
  exact ((contDiffOn_apply_family (fun v => ((hφ v).mono fun p hp => (hJ p hp).2).of_le
    (by exact_mod_cast le_top)) (loopOrbitVector_mem_finiteFamilies hN K fun f hf p hp =>
      ((hJ p hp).1 f hf).contDiffWithinAt)).contDiffAt (hJo.mem_nhds hqJ))

end Words

/-- The values of a representation depend continuously on it. -/
theorem continuous_value : Continuous (Rep.value : Rep g N → _) :=
  continuous_pi fun x => continuous_subtype_val.comp
    ((continuous_apply (some x)).comp continuous_subtype_val)

/-- The quotient of two vacua near a bundle is a smooth function of the curve and the values of the
representation. -/
theorem exists_vacuumRatio_eq (hN : 2 ≤ N) (hg : 2 ≤ g) {K : ℕ}
    {h : T → SurfaceGroupExtension g →* SL(2, ℝ)} {U : Set T} (hU : IsOpen U)
    (hh : ∀ t ∈ U, IsTeichmullerPoint (h t)) (hW : HasSmoothWords N h U)
    {φ ψ : T → Module.Dual ℂ (vacuumModule hN K)} (hφ : IsVacuaFamily hN K h U φ)
    (hψ : IsVacuaFamily hN K h U ψ) {t₀ : T} (ht₀ : t₀ ∈ U) {ρ₀ : Rep g N}
    (h0 : ∀ w, Glues (h t₀) ρ₀ w → ψ t₀ (loopOrbitVector hN K w) ≠ 0) :
    ∃ F : T × (Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ) → ℂ, ContDiffAt ℝ ∞ F (t₀, ρ₀.value) ∧
      ∀ᶠ q : T × Rep g N in 𝓝 (t₀, ρ₀),
        vacuumRatio hN (h q.1) (φ q.1) (ψ q.1) q.2.toModuli = F (q.1, q.2.value) := by
  obtain ⟨L, hL, hglue⟩ := hW t₀ ht₀ ρ₀
  have hV : {p : T × (Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ) | p.1 ∈ U} ∈ 𝓝 (t₀, ρ₀.value) :=
    continuous_fst.continuousAt (hU.mem_nhds ht₀)
  have hsm {φ : T → Module.Dual ℂ (vacuumModule hN K)} (hφ : IsVacuaFamily hN K h U φ) :=
    contDiffAt_apply_loopOrbitVector hN (φ := fun p => φ p.1) hV
      (fun v => ContDiffOn.comp (f := Prod.fst) (hφ.contDiffOn v) contDiffOn_fst fun _ hp => hp) hL
  have h1 := (hsm hψ).fun_inv (h0 _ hglue.self_of_nhds)
  refine ⟨_, (hsm hφ).mul h1, ?_⟩
  filter_upwards [hglue, continuous_fst.continuousAt (hU.mem_nhds ht₀)] with q hq hqU
  exact (vacuumRatio_toModuli hN hg (hh _ hqU) (hφ.mem _ hqU) (hψ.mem _ hqU) hq).trans
    (div_eq_mul_inv _ _)

/-- **Quotients of vacua are smooth functions** on the moduli space, which depend smoothly on the
curve and continuously on reducible classes. -/
theorem vacuumRatio_regular (hN : 2 ≤ N) (Q : QuantumModuli g N 0) {K : ℕ}
    {h : T → SurfaceGroupExtension g →* SL(2, ℝ)} {U : Set T} (hU : IsOpen U)
    (hh : ∀ t ∈ U, IsTeichmullerPoint (h t)) (hW : HasSmoothWords N h U)
    {φ ψ : T → Module.Dual ℂ (vacuumModule hN K)} (hφ : IsVacuaFamily hN K h U φ)
    (hψ : IsVacuaFamily hN K h U ψ) {O : Set (SpecialUnitaryModuli g N 0)}
    (h0 : ∀ t ∈ U, ∀ (ρ : Rep g N) w, Glues (h t) ρ w → ρ.toModuli ∈ O →
      ψ t (loopOrbitVector hN K w) ≠ 0) :
    (∀ m ∈ O, ContDiffOn ℝ ∞ (fun t => vacuumRatio hN (h t) (φ t) (ψ t) m) U) ∧
    ContinuousOn (fun q : T × SpecialUnitaryModuli g N 0 =>
      vacuumRatio hN (h q.1) (φ q.1) (ψ q.1) q.2) (U ×ˢ O) ∧
    ContinuousOn (fun q : T × SpecialUnitaryModuli g N 0 =>
      fderiv ℝ (fun t => vacuumRatio hN (h t) (φ t) (ψ t) q.2) q.1) (U ×ˢ O) ∧
    ∀ t ∈ U, ∀ p : IrrTotal Q, Q.proj p.1 ∈ O →
      ContMDiffAt (𝓘(ℝ, T).prod (𝓡 (moduliDim g N + 1))) 𝓘(ℝ, ℂ) ∞ (fun q : T × IrrTotal Q =>
        vacuumRatio hN (h q.1) (φ q.1) (ψ q.1) (Q.proj q.2.1)) (t, p) := by
  have key (t) (ht : t ∈ U) (ρ : Rep g N) (hρ : ρ.toModuli ∈ O) :=
    exists_vacuumRatio_eq hN Q.two_le_genus hU hh hW hφ hψ ht fun w hw => h0 t ht ρ w hw hρ
  have hq : IsOpenQuotientMap fun q : T × Rep g N => (q.1, q.2.toModuli) :=
    IsOpenQuotientMap.id.prodMap isOpenQuotientMap_mk
  have hv : Continuous fun q : T × Rep g N => (q.1, q.2.value) :=
    continuous_fst.prodMk (continuous_value.comp continuous_snd)
  have hsurj : ∀ m : SpecialUnitaryModuli g N 0, ∃ ρ : Rep g N, ρ.toModuli = m :=
    isOpenQuotientMap_mk.surjective
  refine ⟨fun m hm t ht => ?_, fun ⟨t, m⟩ ⟨ht, hm⟩ => ?_, fun ⟨t, m⟩ ⟨ht, hm⟩ => ?_,
    fun t ht p hp => ?_⟩
  · obtain ⟨ρ, rfl⟩ := hsurj m
    obtain ⟨F, hF, hFe⟩ := key t ht ρ hm
    refine ContDiffAt.contDiffWithinAt (ContDiffAt.congr_of_eventuallyEq
      (f := fun s => F (s, ρ.value)) (hF.comp t (contDiffAt_id.prodMk contDiffAt_const)) ?_)
    exact (Continuous.prodMk_left ρ).continuousAt.eventually hFe
  · obtain ⟨ρ, rfl⟩ := hsurj m
    obtain ⟨F, hF, hFe⟩ := key t ht ρ hm
    have h1 : ContinuousAt (fun q : T × Rep g N => F (q.1, q.2.value)) (t, ρ) :=
      hF.continuousAt.comp_of_eq hv.continuousAt rfl
    exact ((hq.continuousAt_comp_iff (x := (t, ρ))).1
      (h1.congr (hFe.mono fun _ => Eq.symm))).continuousWithinAt
  · obtain ⟨ρ, rfl⟩ := hsurj m
    obtain ⟨F, hF, hFe⟩ := key t ht ρ hm
    have h1 : ContinuousAt (fun x => (fderiv ℝ F x).comp (ContinuousLinearMap.inl ℝ T _))
        (t, ρ.value) :=
      ((hF.fderiv_right (m := 0) (by simp)).continuousAt).clm_comp continuousAt_const
    refine ((hq.continuousAt_comp_iff (x := (t, ρ))).1
      ((h1.comp_of_eq hv.continuousAt rfl).congr ?_)).continuousWithinAt
    filter_upwards [hFe.eventually_nhds, hv.continuousAt.eventually
      ((hF.of_le (m := 1) (by simp)).eventually (by simp))] with q hq1 hq2
    have h2 : (fun s => vacuumRatio hN (h s) (φ s) (ψ s) q.2.toModuli) =ᶠ[𝓝 q.1]
        fun s => F (s, q.2.value) := (Continuous.prodMk_left q.2).continuousAt.eventually hq1
    exact (h2.fderiv_eq.trans ((hq2.differentiableAt (by simp)).hasFDerivAt.comp q.1
      (hasFDerivAt_prodMk_left q.1 q.2.value)).fderiv).symm
  · let := Q.charted
    have := Q.isManifold
    obtain ⟨ρ, hρ⟩ := isOpenQuotientMap_toModuli.surjective (Q.projIrr p)
    obtain ⟨V, σ, hV, hpV, hσ, hσV⟩ := IsModuliAtlas.exists_section Q.smooth_iff
      (two_pos.trans_le Q.two_le_genus) ρ
    rw [hρ] at hpV hσ
    have h1 : ContMDiffAt (𝓘(ℝ, T).prod (𝓡 (moduliDim g N + 1))) (𝓡 (moduliDim g N)) ∞
        (fun q : T × IrrTotal Q => Q.projIrr q.2) (t, p) :=
      Q.contMDiff_proj.contMDiffAt.comp (t, p) contMDiffAt_snd
    have h2 : IsSmoothFamilyAt (𝓘(ℝ, T).prod (𝓡 (moduliDim g N + 1)))
        (fun q : T × IrrTotal Q => σ (Q.projIrr q.2)) (t, p) :=
      IsSmoothFamilyAt.comp (f := fun q : T × IrrTotal Q => Q.projIrr q.2) (hσV _ hpV).2 h1
    have h3 : Rep.toModuli ρ.1 = Q.proj p.1 := congrArg Subtype.val hρ
    obtain ⟨F, hF, hFe⟩ := key t ht ρ.1 (h3 ▸ hp)
    have h4 : ContMDiffAt (𝓘(ℝ, T).prod (𝓡 (moduliDim g N + 1))) 𝓘(ℝ, ℂ) ∞
        (fun q : T × IrrTotal Q => F (q.1, Rep.value (σ (Q.projIrr q.2)).1)) (t, p) := by
      have h5 : ContMDiffAt _ _ _ F (t, Rep.value (σ (Q.projIrr p)).1) := hσ ▸ hF.contMDiffAt
      exact h5.comp (t, p) (contMDiffAt_fst.prodMk_space h2.contMDiffAt_values)
    refine h4.congr_of_eventuallyEq ?_
    have h5 : ContinuousAt (fun q : T × IrrTotal Q => (q.1, (σ (Q.projIrr q.2)).1)) (t, p) :=
      continuous_fst.continuousAt.prodMk (continuous_subtype_val.continuousAt.comp h2.continuousAt)
    filter_upwards [h5.eventually (hσ ▸ hFe), h1.continuousAt.eventually (hV.mem_nhds hpV)]
      with q hq hqV
    refine Eq.trans ?_ hq
    rw [show Rep.toModuli (σ (Q.projIrr q.2)).1 = Q.proj q.2.1 from
      congrArg Subtype.val (hσV _ hqV).1]

end FurtherProofs.LaszloSection
