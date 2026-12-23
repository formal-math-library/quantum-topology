/-
Lengths of vacua on the space of unitary representations.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Assembly.QuantumModuli
import Canon.Lemmas.FurtherProofs.LaszloSection.ComparisonFamily
import Canon.Lemmas.FurtherProofs.ThetaMetric.LengthDerivative
import Canon.Lemmas.FurtherProofs.ThetaMetric.VacuumConnection

/-!
# Lengths of vacua

The vacua of level `k` on the conjugate of a compact Riemann surface are the holomorphic sections of
the `k`-th power of the prequantum line bundle over the moduli space of flat unitary bundles.  The
squares of the lengths of these sections are functions of the unitary representations with the
curvature of the power, reducible representations included.

## Main results

* `ThetaMetric.connectionForm_mfderiv`: the connection form of a vacuum along a family.
* `ThetaMetric.exists_vacuumLength`: the lengths.
-/

open FurtherTheory.Faithful FlatConnection LaszloHitchin LaszloLoops LaszloRoute
open QuantumRep.SUn FurtherProofs.LaszloSection Filter Function Set Topology
open scoped ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator

noncomputable section

namespace ThetaMetric

variable {g N k : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {hN : 2 ≤ N}
  {φ : Module.Dual ℂ (vacuumModule hN k)}

/-- The connection form of a vacuum at the velocity of a family of irreducible representations. -/
theorem connectionForm_mfderiv (Q : QuantumModuli g N 0) (hh : IsTeichmullerPoint h)
    (hφ : φ ∈ vacuaFibre hN k (mirrorMarking h)) {S : Type} [NormedAddCommGroup S]
    [NormedSpace ℝ S] {F : S → IrreducibleRep g N 0} {s : S}
    (hF : FurtherTheory.Faithful.IsSmoothFamilyAt 𝓘(ℝ, S) F s) {w : List (RootFactor N)}
    (hw : Glues h (F s).1 w) (h0 : φ (loopOrbitVector hN k w) ≠ 0) {v : S}
    {c : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ}
    (hc : ∀ x i j, HasLineDerivAt ℝ (fun s => Rep.value (F s).1 x i j)
      ((c x * Rep.value (F s).1 x) i j) s v) : letI := Q.charted
    connectionForm Q hN h φ (F s).toModuli
      (mfderiv 𝓘(ℝ, S) (𝓡 (moduliDim g N)) (fun s => (F s).toModuli) s v) =
        vacuumForm hN h φ (Rep.value (F s).1) c := by
  let := Q.charted
  have := Q.isManifold
  have hg := two_pos.trans_le Q.two_le_genus
  obtain ⟨L, hL⟩ := IsModuliAtlas.exists_isTangentMap Q.smooth_iff hg (F s)
  obtain ⟨b, hb, hbL⟩ := exists_velocityCocycle Q.smooth_iff hg hF hL v
  have h1 : c = fun x => b.1 (FreeGroup.of x) := funext fun x => by
    have h2 : c x * Rep.value (F s).1 x = b.1 (FreeGroup.of x) * Rep.value (F s).1 x := by
      ext i j
      refine (hc x i j).unique ?_
      simp only [value_eq_holonomy]
      exact hasDerivAt_pi.1 (hasDerivAt_pi.1 (hb x) i) j
    simpa only [mul_assoc, Rep.value_mul_star, mul_one] using
      congrArg (· * star (Rep.value (F s).1 x)) h2
  rw [hbL, connectionForm_apply Q hN hh hφ hw h0 L hL, h1]

/-- The section of the `k`-th power of the prequantum line bundle that belongs to a vacuum: the
numbers `κ` do not depend on the vacuum. -/
structure IsVacuumSection (Q : QuantumModuli g N 0) (κ : Q.Total → List (RootFactor N) → ℂ)
    (h : SurfaceGroupExtension g →* SL(2, ℝ)) (hk : 0 < k) (φ : Module.Dual ℂ (vacuumModule hN k))
    (F : Q.Total → ℂ) : Prop where
  continuous : Continuous F
  norm_smul : ∀ (c : Circle) p, ‖F (c • p)‖ = ‖F p‖
  eq_mul : ∀ (ρ : Rep g N) w p, Glues h ρ w → Q.proj p = ρ.toModuli →
    F p = κ p w ^ k * φ (loopOrbitVector hN k w)
  ne_zero : ∀ (ρ : Rep g N) w p, Glues h ρ w → Q.proj p = ρ.toModuli →
    φ (loopOrbitVector hN k w) ≠ 0 → F p ≠ 0
  mdifferentiableAt : letI := Q.charted; ∀ p : IrrTotal Q,
    MDifferentiableAt (𝓡 (moduliDim g N + 1)) 𝓘(ℝ, ℂ) (fun q : IrrTotal Q => F q.1) p
  cov_eq : ∀ p : IrrTotal Q, F p.1 ≠ 0 → ∀ v, Q.cov ⟨k, hk⟩ (fun q => F q.1) p v =
    -(connectionForm Q hN h φ (Q.projIrr p) (Q.dproj p v) * F p.1)

/-- **The sections of vacua.** -/
theorem exists_isVacuumSection (Q : QuantumModuli g N 0) (hN : 2 ≤ N) (hh : IsTeichmullerPoint h) :
    ∃ κ : Q.Total → List (RootFactor N) → ℂ, ∀ {k} (hk : 0 < k),
      ∀ φ ∈ vacuaFibre hN k (mirrorMarking h), ∃ F, IsVacuumSection Q κ h hk φ F := by
  let := Q.charted
  obtain ⟨W, κ, hW, h0, hκ⟩ := exists_comparisonOn_univ Q hN (T := ℝ) (h := fun _ => h)
    (fun _ => hh) (fun x i j => contDiff_const) 0
  refine ⟨κ 0, fun {k} hk φ hφ => ?_⟩
  obtain ⟨F, hF, hFκ, hFc⟩ := hκ.exists_section ⟨k, hk⟩ W (fun _ => φ) hW subset_rfl
    ⟨fun _ _ => hφ, fun v => contDiffOn_const⟩
  have h1 (p) : (0, p) ∈ W ×ˢ (Q.proj ⁻¹' univ) := ⟨h0, mem_univ _⟩
  refine ⟨F 0, continuous_iff_continuousAt.2 fun p => ?_, fun c p => ?_,
    fun ρ w p hw hp => hFκ 0 h0 ρ w p hw hp (mem_univ _), fun ρ w p hw hp hφ0 => ?_,
    fun p => (hF.contMDiffAt_right h0 (mem_univ _)).mdifferentiableAt (by simp),
    fun p hp v => hFc 0 h0 p (mem_univ _) hp v⟩
  · exact (hF.continuousOn.continuousAt ((hW.prod isOpen_univ).mem_nhds (h1 p))).comp
      (f := fun p => ((0 : ℝ), p)) (Continuous.prodMk_right _).continuousAt
  · rw [← hF.smul_mul 0 h0 c p (mem_univ _), norm_mul, norm_pow, Circle.norm_coe, one_pow, mul_one]
  · rw [hFκ 0 h0 ρ w p hw hp (mem_univ _)]
    exact mul_ne_zero (pow_ne_zero _ (hκ.ne_zero 0 h0 ρ w p hw hp (mem_univ _))) hφ0

section Section

variable {Q : QuantumModuli g N 0} {κ : Q.Total → List (RootFactor N) → ℂ} {hk : 0 < k}
  {F : Q.Total → ℂ} (hF : IsVacuumSection Q κ h hk φ F) {Λ : Rep g N → ℝ}
  (hΛ : ∀ ρ p, Q.proj p = ρ.toModuli → Λ ρ = ‖F p‖ ^ 2)

include hF hΛ

/-- The square of the length of the section is continuous. -/
theorem IsVacuumSection.continuous_length : Continuous Λ := by
  have h1 (y) : Q.proj (surjInv Q.isQuotientMap_proj.surjective y) = y := surjInv_eq _ y
  have h2 : Continuous fun y => ‖F (surjInv Q.isQuotientMap_proj.surjective y)‖ ^ 2 := by
    refine Q.isQuotientMap_proj.continuous_iff.2 ((hF.continuous.norm.pow 2).congr fun p => ?_)
    obtain ⟨c, hc⟩ := (Q.proj_eq_iff _ _).1 (h1 (Q.proj p)).symm
    rw [comp_apply, ← hc, hF.norm_smul]
    rfl
  exact (h2.comp isOpenQuotientMap_mk.continuous).congr fun ρ => (hΛ ρ _ (h1 _)).symm

/-- The logarithmic derivative of the square of the length along a curve of irreducible
representations. -/
theorem IsVacuumSection.hasFDerivAt_log (hh : IsTeichmullerPoint h)
    (hφ : φ ∈ vacuaFibre hN k (mirrorMarking h)) {c : ℝ → Rep g N} {t : ℝ}
    (hc : ContDiffAt ℝ ∞ (fun s => (c s).value) t)
    (hI : ∀ᶠ s in 𝓝 t, (c s).toModuli ∈ irreducibleModuli g N 0) {w : List (RootFactor N)}
    (hw : Glues h (c t) w) (h0 : φ (loopOrbitVector hN k w) ≠ 0) {β : ℝ →L[ℝ] ℂ}
    (hβ : ∀ v R, (∀ x i j, HasLineDerivAt ℝ (fun s => (c s).value x i j)
      ((R x * (c t).value x) i j) t v) → β v = vacuumForm hN h φ (c t).value R) :
    HasFDerivAt (fun s => Real.log (Λ (c s))) (-2 • Complex.reCLM ∘L β) t := by
  classical
  let := Q.charted
  let G : ℝ → IrreducibleRep g N 0 := fun s =>
    if hs : (c s).toModuli ∈ irreducibleModuli g N 0 then ⟨c s, isIrreducible_of_mk_mem hs⟩
    else ⟨c t, isIrreducible_of_mk_mem hI.self_of_nhds⟩
  have hG : ∀ᶠ s in 𝓝 t, (G s).1 = c s := hI.mono fun s hs => by simp only [G, dif_pos hs]
  have hGt := hG.self_of_nhds
  have hGs : FurtherTheory.Faithful.IsSmoothFamilyAt 𝓘(ℝ) G t := isSmoothFamilyAt_of_values
    fun x => ((contDiffAt_pi.1 hc x).congr_of_eventuallyEq (hG.mono fun s hs =>
      congrArg (fun σ : Rep g N => σ.value x) hs)).contMDiffAt
  have hwG : Glues h (G t).1 w := hGt ▸ hw
  have h1 := hasFDerivAt_log_norm_section (k := ⟨k, hk⟩) (s := fun p : IrrTotal Q => F p.1) hGs
    (b := -β) (ψ := fun s => 2⁻¹ * Real.log (Λ (c s))) (fun p hp => ?_) ?_
  · refine ((h1.const_mul 2).congr_of_eventuallyEq (.of_forall fun s =>
      (mul_inv_cancel_left₀ two_ne_zero _).symm)).congr_fderiv ?_
    ext
    simp
  · have h2 := hF.ne_zero _ w p.1 hwG (congrArg Subtype.val hp) h0
    refine ⟨hF.mdifferentiableAt p, h2, fun u v huv => ?_⟩
    have h3 := hasLineDerivAt_value (ρ := c) (t := t) (fun x i j =>
      (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.contDiff.contDiffAt.comp t
        (contDiffAt_pi.1 hc x)) v
    have h4 := connectionForm_mfderiv Q hh hφ hGs hwG h0 (v := v)
      (c := fun x => velocity c t v (.of x)) fun x i j => by
        rw [hGt]
        exact (h3 x i j).congr_of_eventuallyEq (hG.mono fun s hs =>
          congrArg (fun σ : Rep g N => σ.value x i j) hs)
    rw [hGt] at h4
    rw [hF.cov_eq p h2 u, huv, hp]
    exact (congrArg (fun b => -(b * F p.1)) (h4.trans (hβ v _ h3).symm)).trans (neg_mul _ _).symm
  · filter_upwards [hG] with s hs p hp
    rw [hΛ (c s) p.1 (by rw [← hs]; exact congrArg Subtype.val hp), Real.log_pow]
    push_cast
    ring

end Section

/-- **The lengths of vacua.** -/
theorem exists_vacuumLength (hg : 2 ≤ g) (hN : 2 ≤ N) (hh : IsTeichmullerPoint h) {k : ℕ}
    (hk : 0 < k) :
    ∃ L : Module.Dual ℂ (vacuumModule hN k) → Rep g N → ℝ,
      (∀ φ ∈ vacuaFibre hN k (mirrorMarking h), ∀ φ' ∈ vacuaFibre hN k (mirrorMarking h),
        ∀ ρ w, Glues h ρ w → L φ' ρ * ‖φ (loopOrbitVector hN k w)‖ ^ 2 =
          L φ ρ * ‖φ' (loopOrbitVector hN k w)‖ ^ 2) ∧
      (∀ φ ∈ vacuaFibre hN k (mirrorMarking h), ∀ ρ ρ' : Rep g N, ρ.toModuli = ρ'.toModuli →
        L φ ρ = L φ ρ') ∧
      ∀ φ ∈ vacuaFibre hN k (mirrorMarking h), ∀ {T : Type} [NormedAddCommGroup T]
        [NormedSpace ℝ T] [FiniteDimensional ℝ T] {ρ : T → Rep g N} {t : T}, IsSmoothFamilyAt ρ t →
          ∀ {w}, Glues h (ρ t) w → φ (loopOrbitVector hN k w) ≠ 0 →
            ∃ β, IsLengthAt h k (L φ) ρ t β := by
  obtain ⟨Q⟩ := nonempty_quantumModuli hg (two_pos.trans_le hN) (0 : ZMod N)
  obtain ⟨κ, hκ⟩ := exists_isVacuumSection Q hN hh
  have : NeZero N := ⟨by omega⟩
  -- a point of the circle bundle and a word for every class
  let p₀ : Rep g N → Q.Total := fun ρ => surjInv Q.isQuotientMap_proj.surjective ρ.toModuli
  have hp₀ (ρ) : Q.proj (p₀ ρ) = ρ.toModuli := surjInv_eq _ _
  have hw₀ (ρ : Rep g N) : Glues h ρ (gluingWord h ρ.toModuli) := by
    obtain ⟨w, hw⟩ := exists_glues hg hh ρ
    obtain ⟨ρ', hρ', hw'⟩ := Classical.epsilon_spec
      (p := fun w => ∃ ρ' : Rep g N, ρ'.toModuli = ρ.toModuli ∧ Glues h ρ' w) ⟨w, ρ, rfl, hw⟩
    exact glues_of_toModuli_eq hρ' hw'
  let Λ : Module.Dual ℂ (vacuumModule hN k) → Rep g N → ℝ := fun φ ρ =>
    ‖κ (p₀ ρ) (gluingWord h ρ.toModuli) ^ k *
      φ (loopOrbitVector hN k (gluingWord h ρ.toModuli))‖ ^ 2
  have hΛ {φ F} (hF : IsVacuumSection Q κ h hk φ F) (ρ p) (hp : Q.proj p = ρ.toModuli) :
      Λ φ ρ = ‖F p‖ ^ 2 := by
    obtain ⟨c, hc⟩ := (Q.proj_eq_iff _ _).1 (hp.trans (hp₀ ρ).symm)
    rw [← hF.norm_smul c p, hc, hF.eq_mul ρ _ _ (hw₀ ρ) (hp₀ ρ)]
  refine ⟨Λ, fun φ hφ φ' hφ' ρ w hw => ?_, fun φ _ ρ ρ' hρ => by simp only [Λ, p₀, hρ],
    fun φ hφ T _ _ _ ρ t hρ w hw h0 => ?_⟩
  · obtain ⟨F, hF⟩ := hκ hk φ hφ
    obtain ⟨F', hF'⟩ := hκ hk φ' hφ'
    rw [hΛ hF ρ _ (hp₀ ρ), hΛ hF' ρ _ (hp₀ ρ), hF.eq_mul ρ w _ hw (hp₀ ρ),
      hF'.eq_mul ρ w _ hw (hp₀ ρ), norm_mul, norm_mul]
    ring
  obtain ⟨F, hF⟩ := hκ hk φ hφ
  have hpos (ρ : Rep g N) (w) (hw : Glues h ρ w) : 0 < Λ φ ρ ↔ φ (loopOrbitVector hN k w) ≠ 0 := by
    rw [hΛ hF ρ _ (hp₀ ρ)]
    refine ⟨fun h1 h2 => ?_, fun h1 => by
      have := norm_pos_iff.2 (hF.ne_zero ρ w _ hw (hp₀ ρ) h1)
      positivity⟩
    rw [hF.eq_mul ρ w _ hw (hp₀ ρ), h2, mul_zero, norm_zero, zero_pow two_ne_zero] at h1
    exact h1.false
  have hcont := hF.continuous_length (hΛ hF)
  have hρt := hρ.self_of_nhds
  have hρc : ContinuousAt ρ t :=
    isInducing_value.continuousAt_iff.2 (contDiffAt_value hρt).continuousAt
  have hpos' : ∀ᶠ s in 𝓝 t, 0 < Λ φ (ρ s) :=
    (hcont.continuousAt.comp hρc).eventually (lt_mem_nhds ((hpos _ w hw).2 h0))
  have hform (n : ℕ) := exists_connectionForm (φ := φ) hg hh hφ hρ
    (fun w' hw' => (hpos _ w' hw').1 ((hpos _ w hw).2 h0)) n
  obtain ⟨β, hβ, hβv, hβd⟩ := hform 1
  refine ⟨β, hpos', contDiffAt_infty.2 fun n => ?_, ?_, ?_, hβd one_ne_zero⟩
  · obtain ⟨β', hβ', hβv', -⟩ := hform n
    refine hβ'.congr_of_eventuallyEq ?_
    filter_upwards [hβv, hβv'] with s h1 h2
    exact ContinuousLinearMap.ext fun v => (h1 v).trans (h2 v).symm
  · filter_upwards [hρ, hpos', hβv] with s h1 h2 h3
    exact hasFDerivAt_log_of_irreducible hg hh hφ
      (fun σ w hw h0 => ⟨(hpos σ w hw).2 h0, hcont.continuousAt⟩)
      (fun c t w hc hI hw h0 β hβ => hF.hasFDerivAt_log (hΛ hF) hh hφ hc hI hw h0 hβ) h1 (hw₀ _)
      ((hpos _ _ (hw₀ _)).1 h2) h3
  · filter_upwards [hρ, hpos', hβv] with s h1 h2 h3 u v huv
    rw [h3, h3]
    exact vacuumForm_eq_of_isRotation hg hh hφ h1 (fun w hw => (hpos _ w hw).1 h2) huv

end ThetaMetric
