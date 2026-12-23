/-
Local comparisons of vacua with sections.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.PotentialFrame
import Canon.Lemmas.FurtherProofs.LaszloHitchin.Residue.Velocity
import Canon.Lemmas.FurtherProofs.LaszloSection.ComplexPeriods
import Canon.Lemmas.FurtherProofs.LaszloSection.PairForm
import Canon.Lemmas.FurtherProofs.LaszloSection.SectionFamilies

/-!
# Local comparisons of vacua with sections

Two families of vacua `Ψ`, `Ψ'` of consecutive levels have no zeros over an open set of the moduli
space, and `s` are frames of the prequantum line bundle with the difference of their connection
forms.  Then `(s Ψ / Ψ')ᵏ φ` is a holomorphic section of the `k`-th power of the line bundle for
every vacuum `φ` of level `k`, and its covariant derivative is given by the linear form of `φ`.

## Main results

* `FurtherProofs.LaszloSection.IsVacuaFamily.exists_mul`,
  `FurtherProofs.LaszloSection.IsVacuaFamily.exists_pow`: products and powers of vacua.
* `FurtherProofs.LaszloSection.exists_cov_eq`: the covariant derivative.
* `FurtherProofs.LaszloSection.isComparisonOn`: the quotients `s Ψ / Ψ'` are a local comparison.
-/

open FarTopology.ConformalBlocks FurtherTheory.Faithful FlatConnection LaszloHitchin LaszloLoops
open LaszloRoute QuantumRep.SUn Filter Function Set Topology
open scoped ContDiff Manifold MatrixGroups TensorProduct

noncomputable section

namespace FurtherProofs.LaszloSection

variable {g N : ℕ} {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- **Products of families of vacua.** -/
theorem IsVacuaFamily.exists_mul {hN : 2 ≤ N} {a b K : ℕ} (hK : K = a + b)
    {h : T → SurfaceGroupExtension g →* SL(2, ℝ)} {U : Set T}
    {φ : T → Module.Dual ℂ (vacuumModule hN a)} {ψ : T → Module.Dual ℂ (vacuumModule hN b)}
    (hφ : IsVacuaFamily hN a h U φ) (hψ : IsVacuaFamily hN b h U ψ) :
    ∃ Φ, IsVacuaFamily hN K h U Φ ∧ ∀ t w, Φ t (loopOrbitVector hN K w) =
      φ t (loopOrbitVector hN a w) * ψ t (loopOrbitVector hN b w) := by
  subst hK
  refine ⟨fun t => formProduct hN a b (φ t) (ψ t), ⟨fun t ht =>
    formProduct_mem_vacuaFibre hN (hφ.mem t ht) (hψ.mem t ht), fun v => ?_⟩,
    fun t w => formProduct_loopOrbitVector hN _ _ w⟩
  simp only [formProduct_apply]
  induction tensorHom hN a b v with
  | zero => simpa using contDiffOn_const
  | add x y hx hy => simpa only [map_add] using hx.add hy
  | tmul x y => exact (hφ.contDiffOn x).mul (hψ.contDiffOn y)

/-- **Powers of families of vacua.** -/
theorem IsVacuaFamily.exists_pow {hN : 2 ≤ N} {a : ℕ} {h : T → SurfaceGroupExtension g →* SL(2, ℝ)}
    {U : Set T} {φ : T → Module.Dual ℂ (vacuumModule hN a)} (hφ : IsVacuaFamily hN a h U φ)
    {k : ℕ} (hk : k ≠ 0) : ∃ Φ, IsVacuaFamily hN (k * a) h U Φ ∧
      ∀ t w, Φ t (loopOrbitVector hN (k * a) w) = φ t (loopOrbitVector hN a w) ^ k := by
  induction k with
  | zero => exact absurd rfl hk
  | succ k ih =>
    obtain rfl | hk' := eq_or_ne k 0
    · rw [zero_add, one_mul]
      exact ⟨φ, hφ, fun t w => (pow_one _).symm⟩
    · obtain ⟨Φ, hΦ, h1⟩ := ih hk'
      obtain ⟨Φ', hΦ', h2⟩ := hΦ.exists_mul (Nat.succ_mul k a) hφ
      exact ⟨Φ', hΦ', fun t w => by rw [h2, h1, pow_succ]⟩

/-- **Frames near a point of the circle bundle**, in a chart: the bundles of the representations
below are glued by words, and the logarithmic derivatives of the frames have as periods cocycles of
the tangent vectors below. -/
theorem exists_isFrameSeries_chart (Q : QuantumModuli g N 0) (hN : 2 ≤ N)
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h) (p : IrrTotal Q) :
    letI := Q.charted
    letI e := extChartAt (𝓡 (moduliDim g N + 1)) p
    ∃ (ρ : EuclideanSpace ℝ (Fin (moduliDim g N + 1)) → IrreducibleRep g N 0) (n : WithTop ℕ∞)
      (J : Set _) (L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (_ → ℂ))) (P : _ → _), n ≠ 0 ∧
      e p ∈ J ∧ IsFrameSeries (fun _ => h) (fun x => (ρ x).1) n J L P ∧
      (∀ᶠ x in 𝓝 (e p), (ρ x).toModuli = Q.projIrr (e.symm x)) ∧
      ∀ Λ : (ρ (e p)).tangentCocycles →ₗ[ℝ] EuclideanSpace ℝ (Fin (moduliDim g N)),
        IsTangentMap (ρ (e p)) Λ → ∀ v, ∃ c P', Λ c = Q.dproj p v ∧
          HasMatrixDerivAt (fun x => (P x).1) P' (e p) v ∧
            IsPeriodExpansion h (Rep.value (ρ (e p)).1) (fun x => c.1 (FreeGroup.of x))
              (P' * ((P (e p))⁻¹).1) := by
  let := Q.charted
  have := Q.isManifold
  have hg := two_pos.trans_le Q.two_le_genus
  generalize he : extChartAt (𝓡 (moduliDim g N + 1)) p = e
  obtain ⟨ρ₀, hρ₀⟩ := isOpenQuotientMap_toModuli.surjective (Q.projIrr p)
  obtain ⟨V, σ, hV, hpV, hσ, hσV⟩ := IsModuliAtlas.exists_section Q.smooth_iff hg ρ₀
  rw [hρ₀] at hpV hσ
  have hep : e.symm (e p) = p := he ▸ extChartAt_to_inv p
  have he1 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (moduliDim g N + 1)))
      (𝓡 (moduliDim g N + 1)) ∞ e.symm (e p) := by
    have h1 := (contMDiffOn_extChartAt_symm (I := 𝓡 (moduliDim g N + 1)) (n := ∞) p).contMDiffAt
      (extChartAt_target_mem_nhds p)
    rwa [he] at h1
  have h1 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (moduliDim g N + 1))) (𝓡 (moduliDim g N)) ∞
      (fun x => Q.projIrr (e.symm x)) (e p) := Q.contMDiff_proj.contMDiffAt.comp (e p) he1
  have h2 : IsSmoothFamilyAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (moduliDim g N + 1)))
      (fun x => σ (Q.projIrr (e.symm x))) (e p) :=
    IsSmoothFamilyAt.comp (f := fun x => Q.projIrr (e.symm x)) (hσV _ (by rwa [hep])).2 h1
  have h3 : ∀ᶠ x in 𝓝 (e p), (σ (Q.projIrr (e.symm x))).toModuli = Q.projIrr (e.symm x) := by
    filter_upwards [h1.continuousAt.eventually (hV.mem_nhds (show Q.projIrr (e.symm (e p)) ∈ V by
      rwa [hep]))] with x hx
    exact (hσV _ hx).1
  have hv : ∀ x i j, ContDiffAt ℝ ∞ (fun y => Rep.value (σ (Q.projIrr (e.symm y))).1 x i j)
      (e p) := fun x i j => by
    simpa [Rep.value, IrreducibleRep.holonomy] using (h2 x i j).contDiffAt
  obtain ⟨J, L, P, hJ, hP, hP'⟩ := exists_isFrameSeries Q.two_le_genus hN (h := fun _ => h)
    (ρ := fun x => (σ (Q.projIrr (e.symm x))).1) (.of_forall fun _ => hh)
    (fun x i j => contDiffAt_const) hv 0
  refine ⟨fun x => σ (Q.projIrr (e.symm x)), _, J, L, P, by simp, hJ, hP, h3, fun Λ hΛ v => ?_⟩
  obtain ⟨c, hc, hcΛ⟩ := exists_velocityCocycle Q.smooth_iff hg h2 hΛ v
  obtain ⟨P', hP1⟩ := hP.isMatrixFamily.exists_hasMatrixDerivAt hP.isOpen (by simp) hJ v
  refine ⟨c, P', hcΛ.symm.trans ?_, hP1, hP' v P' hP1 (.of_forall fun _ => rfl) _ fun x i j => ?_⟩
  · have h4 : (fun x => (σ (Q.projIrr (e.symm x))).toModuli) =ᶠ[𝓝 (e p)]
        fun x => Q.projIrr (e.symm x) := h3
    have h5 : MDifferentiableAt (𝓡 (moduliDim g N + 1)) (𝓡 (moduliDim g N)) Q.projIrr p :=
      Q.contMDiff_proj.mdifferentiableAt (by simp)
    rw [h4.mfderiv_eq, (h1.mdifferentiableAt (by simp)).mfderiv, QuantumModuli.dproj, h5.mfderiv,
      he]
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, he, hep, Function.comp_def,
      PartialEquiv.refl_coe, PartialEquiv.refl_symm, id]
    rfl
  · have h4 := hasDerivAt_pi.1 (hasDerivAt_pi.1 (hc x) i) j
    simpa [HasLineDerivAt, Rep.value, IrreducibleRep.holonomy] using h4

/-- The derivative of a function near a point of the circle bundle, in the chart. -/
theorem hasLineDerivAt_comp_extChartAt_symm {Q : QuantumModuli g N 0} {p : IrrTotal Q}
    {f : IrrTotal Q → ℂ} (hf : MDifferentiableAt (𝓡 (moduliDim g N + 1)) 𝓘(ℝ, ℂ) f p)
    (v : EuclideanSpace ℝ (Fin (moduliDim g N + 1))) :
    HasLineDerivAt ℝ (fun x => f ((extChartAt (𝓡 (moduliDim g N + 1)) p).symm x))
      (mfderiv (𝓡 (moduliDim g N + 1)) 𝓘(ℝ, ℂ) f p v)
        (extChartAt (𝓡 (moduliDim g N + 1)) p p) v := by
  let D : EuclideanSpace ℝ (Fin (moduliDim g N + 1)) →L[ℝ] ℂ :=
    mfderiv (𝓡 (moduliDim g N + 1)) 𝓘(ℝ, ℂ) f p
  have h1 : HasFDerivWithinAt (fun x => f ((extChartAt (𝓡 (moduliDim g N + 1)) p).symm x)) D
      (range (𝓡 (moduliDim g N + 1))) (extChartAt (𝓡 (moduliDim g N + 1)) p p) :=
    hf.hasMFDerivAt.2
  rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at h1
  exact h1.hasLineDerivAt v

/-- **The covariant derivative of the section of a vacuum** `φ`, at a point of the circle bundle, is
a multiple of the linear form of `φ` for a gluing of the bundle below, at functions with the periods
of the tangent vectors below. -/
theorem exists_cov_eq (Q : QuantumModuli g N 0) [NeZero N] (hN : 2 ≤ N)
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h) {m : ℕ} {k : ℕ+}
    {Ψ : Module.Dual ℂ (vacuumModule hN m)} (hΨ : Ψ ∈ vacuaFibre hN m (mirrorMarking h))
    {Ψ' : Module.Dual ℂ (vacuumModule hN (m + 1))}
    (hΨ' : Ψ' ∈ vacuaFibre hN (m + 1) (mirrorMarking h))
    (φ : Module.Dual ℂ (vacuumModule hN k)) {O : Set (SpecialUnitaryModuli g N 0)} (hO : IsOpen O)
    (h0 : ∀ (ρ : Rep g N) w, Glues h ρ w → ρ.toModuli ∈ O →
      Ψ (loopOrbitVector hN m w) ≠ 0 ∧ Ψ' (loopOrbitVector hN (m + 1) w) ≠ 0) {s : Q.Total → ℂ}
    (hs : IsPotentialFrame Q O
      (fun m v => connectionForm Q hN h Ψ m v - connectionForm Q hN h Ψ' m v) s) {F : Q.Total → ℂ}
    (hF : ∀ (ρ : Rep g N) w p, Glues h ρ w → Q.proj p = ρ.toModuli → ρ.toModuli ∈ O → F p =
      (s p * Ψ (loopOrbitVector hN m w) / Ψ' (loopOrbitVector hN (m + 1) w)) ^ (k : ℕ) *
        φ (loopOrbitVector hN k w)) {p : IrrTotal Q} (hp : Q.proj p.1 ∈ O)
    (hFp : MDifferentiableAt (𝓡 (moduliDim g N + 1)) 𝓘(ℝ, ℂ) (fun q : IrrTotal Q => F q.1) p) :
    letI := Q.charted
    ∃ (ρ : IrreducibleRep g N 0) (Λ : _ →ₗ[ℝ] _) (w : List (RootFactor N)) (P : _) (a : ℂ),
      ρ.toModuli = Q.projIrr p ∧ IsTangentMap ρ Λ ∧ IsFrameExpansion h (Rep.value ρ.1) w P ∧
        F p.1 = a * φ (loopOrbitVector hN k w) ∧ ∀ v, ∃ c X, Λ c = Q.dproj p v ∧
          IsPeriodExpansion h (Rep.value ρ.1) (fun x => c.1 (FreeGroup.of x)) X ∧
            Q.cov k (fun q => F q.1) p v = -(a * gluingForm hN P w φ ((P⁻¹).1 * X * P.1)) := by
  let := Q.charted
  have := Q.isManifold
  obtain ⟨ρ, n, J, L, P, hn, hJ, hP, hρ, hΛ⟩ := exists_isFrameSeries_chart Q hN hh p
  obtain ⟨Λ, hΛ'⟩ := IsModuliAtlas.exists_isTangentMap Q.smooth_iff (two_pos.trans_le
    Q.two_le_genus) (ρ (extChartAt (𝓡 (moduliDim g N + 1)) p p))
  have hF1 := hasLineDerivAt_comp_extChartAt_symm hFp
  have hs1 := hasLineDerivAt_comp_extChartAt_symm
    ((hs.contMDiffAt p hp).mdifferentiableAt (by simp))
  have hpe : (extChartAt (𝓡 (moduliDim g N + 1)) p).symm
    (extChartAt (𝓡 (moduliDim g N + 1)) p p) = p := extChartAt_to_inv p
  have hO1 : ∀ᶠ x in 𝓝 (extChartAt (𝓡 (moduliDim g N + 1)) p p),
      Q.proj ((extChartAt (𝓡 (moduliDim g N + 1)) p).symm x).1 ∈ O :=
    ((Q.isQuotientMap_proj.continuous.comp continuous_subtype_val).continuousAt.comp
      (continuousAt_extChartAt_symm p)).eventually (hO.mem_nhds (by simpa using hp))
  generalize extChartAt (𝓡 (moduliDim g N + 1)) p = e at *
  have hw : ∀ x ∈ J, Glues h (ρ x).1 (wordAt L x) := fun x hx => by
    obtain ⟨r, A, B, hr, hAB, -⟩ := hP.isFrameExpansion x hx
    exact hAB.isGluingOf hr
  have hρp : (ρ (e p)).toModuli = Q.projIrr p := by rw [hρ.self_of_nhds, hpe]
  have hρO : Rep.toModuli (ρ (e p)).1 ∈ O := by
    have h1 : Rep.toModuli (ρ (e p)).1 = Q.proj p.1 := congrArg Subtype.val hρp
    rwa [h1]
  have h0p := h0 _ _ (hw _ hJ) hρO
  refine ⟨ρ (e p), Λ, wordAt L (e p), P (e p), _, hρp, hΛ', hP.isFrameExpansion _ hJ,
    hF _ _ _ (hw _ hJ) (congrArg Subtype.val hρp).symm hρO, fun v => ?_⟩
  obtain ⟨c, P', hc, hP', hX⟩ := hΛ Λ hΛ' v
  refine ⟨c, _, hc, hX, ?_⟩
  have hgl {K : ℕ} (φ : Module.Dual ℂ (vacuumModule hN K)) :
      gluingForm hN (P (e p)) (wordAt L (e p)) φ (((P (e p))⁻¹).1 * P') =
        gluingForm hN (P (e p)) (wordAt L (e p)) φ
          (((P (e p))⁻¹).1 * (P' * ((P (e p))⁻¹).1) * (P (e p)).1) := by
    have h1 : ((P (e p))⁻¹).1 * (P (e p)).1 = 1 := congrArg Subtype.val (inv_mul_cancel (P (e p)))
    simp only [mul_assoc, h1, mul_one]
  have hv {K : ℕ} {φ : Module.Dual ℂ (vacuumModule hN K)}
      (hφ : φ ∈ vacuaFibre hN K (mirrorMarking h))
      (h0 : φ (loopOrbitVector hN K (wordAt L (e p))) ≠ 0) :
      gluingForm hN (P (e p)) (wordAt L (e p)) φ (((P (e p))⁻¹).1 * P') =
        connectionForm Q hN h φ (Q.projIrr p) (Q.dproj p v) *
          φ (loopOrbitVector hN K (wordAt L (e p))) := by
    rw [hgl, gluingForm_eq_vacuumForm_mul Q.two_le_genus hN hh (Rep.value_mul_star _) hφ
      (hP.isFrameExpansion _ hJ) hX h0, ← hρp, ← hc,
      connectionForm_apply Q hN hh hφ (hw _ hJ) h0 Λ hΛ']
  have hφ1 := hP.hasLineDerivAt_apply_mul hN hn hJ hP' φ
  have hΨ1 := hP.hasLineDerivAt_apply_mul hN hn hJ hP' Ψ
  have hΨ1' := hP.hasLineDerivAt_apply_mul hN hn hJ hP' Ψ'
  rw [hv hΨ h0p.1] at hΨ1
  rw [hv hΨ' h0p.2] at hΨ1'
  rw [← hgl]
  have hs2 := hs.cov_eq p hp v
  have hline : Tendsto (fun τ : ℝ => e p + τ • v) (𝓝 0) (𝓝 (e p)) := by
    have h1 : Continuous fun τ : ℝ => e p + τ • v := by fun_prop
    simpa using h1.tendsto 0
  have h1 : (fun τ : ℝ => F (e.symm (e p + τ • v)).1) =ᶠ[𝓝 0] fun τ =>
      (s (e.symm (e p + τ • v)).1 * Ψ (loopOrbitVector hN m (wordAt L (e p + τ • v))) /
        Ψ' (loopOrbitVector hN (m + 1) (wordAt L (e p + τ • v)))) ^ (k : ℕ) *
          φ (loopOrbitVector hN k (wordAt L (e p + τ • v))) := by
    filter_upwards [hline.eventually (hP.isOpen.mem_nhds hJ), hline.eventually hρ,
      hline.eventually hO1] with τ h2 h3 h4
    have h5 : Rep.toModuli (ρ (e p + τ • v)).1 = Q.proj (e.symm (e p + τ • v)).1 :=
      congrArg Subtype.val h3
    exact hF _ _ _ (hw _ h2) h5.symm (h5 ▸ h4)
  obtain ⟨s', hs'⟩ : ∃ s' : ℂ, s' = mfderiv (𝓡 (moduliDim g N + 1)) 𝓘(ℝ, ℂ)
    (fun q : IrrTotal Q => s q.1) p v := ⟨_, rfl⟩
  obtain ⟨F', hF'⟩ : ∃ F' : ℂ, F' = mfderiv (𝓡 (moduliDim g N + 1)) 𝓘(ℝ, ℂ)
    (fun q : IrrTotal Q => F q.1) p v := ⟨_, rfl⟩
  have hs3 := hs1 v
  have hF3 := hF1 v
  have hFe := hF _ _ _ (hw _ hJ) (congrArg Subtype.val hρp).symm hρO
  rw [← hs'] at hs3
  rw [← hF'] at hF3
  simp only [QuantumModuli.cov, covDeriv, ← hs', ← hF', id] at hs2 ⊢
  have h2 := ((HasDerivAt.fun_mul hs3 hΨ1).fun_div hΨ1' (by simpa using h0p.2)).congr_deriv
    (g' := s p.1 * Ψ (loopOrbitVector hN m (wordAt L (e p))) /
      Ψ' (loopOrbitVector hN (m + 1) (wordAt L (e p))) *
        (transportForm (e p) L (P (e p)) v - Q.θ p v * Complex.I)) (by
      simp only [zero_smul, add_zero, hpe]
      have h3 := h0p.2
      push_cast at hs2 ⊢
      field_simp
      linear_combination Ψ (loopOrbitVector hN m (wordAt L (e p))) * hs2)
  have h3 := ((h2.fun_pow k).fun_mul hφ1).congr_of_eventuallyEq h1 |>.unique hF3
  simp only [zero_smul, add_zero, hpe] at h3
  have h4 := mul_pow_sub_one k.ne_zero (s p.1 * Ψ (loopOrbitVector hN m (wordAt L (e p))) /
      Ψ' (loopOrbitVector hN (m + 1) (wordAt L (e p))))
  rw [← h3, hFe]
  push_cast
  linear_combination (k : ℂ) * (transportForm (e p) L (P (e p)) v - Q.θ p v * Complex.I) *
    φ (loopOrbitVector hN k (wordAt L (e p))) * h4

/-- **Local comparisons**: two families of vacua of consecutive levels without zeros over an open
set of the moduli space and frames with the difference of their connection forms turn the values of
all vacua into holomorphic sections. -/
theorem isComparisonOn (Q : QuantumModuli g N 0) (hN : 2 ≤ N)
    {h : T → SurfaceGroupExtension g →* SL(2, ℝ)} (hh : ∀ t, IsTeichmullerPoint (h t)) {U : Set T}
    (hU : IsOpen U) (hW : HasSmoothWords N h U)
    {m : ℕ} {Ψ : T → Module.Dual ℂ (vacuumModule hN m)}
    {Ψ' : T → Module.Dual ℂ (vacuumModule hN (m + 1))} (hΨ : IsVacuaFamily hN m h U Ψ)
    (hΨ' : IsVacuaFamily hN (m + 1) h U Ψ') {O : Set (SpecialUnitaryModuli g N 0)} (hO : IsOpen O)
    (h0 : ∀ t ∈ U, ∀ (ρ : Rep g N) w, Glues (h t) ρ w → ρ.toModuli ∈ O →
      Ψ t (loopOrbitVector hN m w) ≠ 0 ∧ Ψ' t (loopOrbitVector hN (m + 1) w) ≠ 0)
    {s : T → Q.Total → ℂ} (hs' : IsFrameFamily Q U O
      (fun t m v => connectionForm Q hN (h t) (Ψ t) m v - connectionForm Q hN (h t) (Ψ' t) m v) s)
    (hs₁ : ∀ p, Q.proj p ∈ O → ContDiffOn ℝ ∞ (fun z => s z p) U)
    (hs₂ : ContinuousOn (fun y : T × Q.Total => s y.1 y.2) (U ×ˢ (Q.proj ⁻¹' O)))
    (hs₃ : ContinuousOn (fun y : T × Q.Total => fderiv ℝ (fun z => s z y.2) y.1)
        (U ×ˢ (Q.proj ⁻¹' O))) :
    IsComparisonOn Q hN h hh U O fun t p w =>
      s t p * Ψ t (loopOrbitVector hN m w) / Ψ' t (loopOrbitVector hN (m + 1) w) := by
  have : NeZero N := ⟨by omega⟩
  let := Q.charted
  refine ⟨fun t ht ρ w p hw hp hρ => ?_, fun k V φ hV hVU hφ => ?_⟩
  · have h1 := h0 t ht ρ w hw hρ
    exact div_ne_zero (mul_ne_zero ((hs'.isPotentialFrame t ht).ne_zero p (hp ▸ hρ)) h1.1) h1.2
  obtain ⟨Ψk, hΨk, h1⟩ := IsVacuaFamily.exists_pow (U := V) ⟨fun t ht => hΨ.mem t (hVU ht),
    fun v => (hΨ.contDiffOn v).mono hVU⟩ k.ne_zero
  obtain ⟨Ψk', hΨk', h2⟩ := IsVacuaFamily.exists_pow (U := V) ⟨fun t ht => hΨ'.mem t (hVU ht),
    fun v => (hΨ'.contDiffOn v).mono hVU⟩ k.ne_zero
  obtain ⟨Φ, hΦ, h3⟩ := hΨk.exists_mul (mul_add_one (k : ℕ) m) hφ
  have hne : ∀ t ∈ V, ∀ (ρ : Rep g N) w, Glues (h t) ρ w → ρ.toModuli ∈ O →
      Ψk' t (loopOrbitVector hN _ w) ≠ 0 := fun t ht ρ w hw hρ => by
    rw [h2]
    exact pow_ne_zero _ (h0 t (hVU ht) ρ w hw hρ).2
  obtain ⟨r1, r2, r3, r4⟩ := vacuumRatio_regular hN Q hV (fun t _ => hh t)
    (fun t ht => hW t (hVU ht)) hΦ hΨk' hne
  let F : T → Q.Total → ℂ := fun t p =>
    s t p ^ (k : ℕ) * vacuumRatio hN (h t) (Φ t) (Ψk' t) (Q.proj p)
  have hF (t : T) (ht : t ∈ V) (ρ : Rep g N) (w p) (hw : Glues (h t) ρ w)
      (hp : Q.proj p = ρ.toModuli) : F t p = (s t p * Ψ t (loopOrbitVector hN m w) /
        Ψ' t (loopOrbitVector hN (m + 1) w)) ^ (k : ℕ) * φ t (loopOrbitVector hN k w) := by
    simp only [F]
    rw [hp, vacuumRatio_toModuli hN Q.two_le_genus (hh t) (hΦ.mem t ht) (hΨk'.mem t ht) hw, h2, h3,
      h1, div_pow, mul_pow]
    ring
  have hFs (t : T) (ht : t ∈ V) (p : IrrTotal Q) (hp : Q.proj p.1 ∈ O) :
      ContMDiffAt (𝓘(ℝ, T).prod (𝓡 (moduliDim g N + 1))) 𝓘(ℝ, ℂ) ∞
        (fun q : T × IrrTotal Q => F q.1 q.2.1) (t, p) :=
    (show ContDiffAt ℝ ∞ (fun z : ℂ × ℂ => z.1 ^ (k : ℕ) * z.2) _ by fun_prop).contMDiffAt.comp
      (t, p) ((hs'.contMDiffAt t (hVU ht) p hp).prodMk_space (r4 t ht p hp))
  have hcov (t : T) (ht : t ∈ V) (p : IrrTotal Q) (hp : Q.proj p.1 ∈ O) := exists_cov_eq Q hN (hh t)
    (hΨ.mem t (hVU ht)) (hΨ'.mem t (hVU ht)) (φ t) hO (h0 t (hVU ht))
      (hs'.isPotentialFrame t (hVU ht)) (fun ρ w p hw hp _ => hF t ht ρ w p hw hp) hp
        (((hFs t ht p hp).comp p (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt
          (by simp))
  have hVO : V ×ˢ (Q.proj ⁻¹' O) ⊆ U ×ˢ (Q.proj ⁻¹' O) := prod_mono hVU subset_rfl
  have hπ : ContinuousOn (fun q : T × Q.Total => (q.1, Q.proj q.2)) (V ×ˢ (Q.proj ⁻¹' O)) :=
    continuousOn_fst.prodMk (Q.isQuotientMap_proj.continuous.comp_continuousOn continuousOn_snd)
  refine ⟨F, ⟨?_, fun t ht c p hp => ?_, hFs, fun t ht p hp v w hvw => ?_, ?_⟩,
    fun t ht ρ w p hw hp _ => hF t ht ρ w p hw hp, fun t ht p hp hp0 v => ?_⟩
  · exact ((hs₂.mono hVO).pow k).mul (r2.comp hπ fun q hq => hq)
  · have h4 : Q.proj (c • p) = Q.proj p := ((Q.proj_eq_iff p _).2 ⟨c, rfl⟩).symm
    simp only [F, h4]
    rw [← (hs'.isPotentialFrame t (hVU ht)).smul_mul c p hp]
    ring
  · obtain ⟨ρ, Λ, w', P, a, hρ, hΛ, hP, hFa, hc⟩ := hcov t ht p hp
    obtain ⟨c, X, h4, h5, h6⟩ := hc v
    obtain ⟨c', X', h4', h5', h6'⟩ := hc w
    have h7 := (Q.complexStructureData (h t) (hh t) (Q.projIrr p)).2
    rw [← hρ] at h7
    obtain ⟨H, hH, hH'⟩ := exists_holomorphic_hasPeriods Q.two_le_genus (hh t) hΛ h7 (c := c)
      (c' := c') (by rw [h4', hvw, h4, ← hρ]; rfl)
    have h8 := gluingForm_eq_mul_of_holomorphic Q.two_le_genus hN (hh t) (Rep.value_mul_star _)
      (hφ.mem t ht) hP h5 h5' hH (by rwa [funext (value_eq_holonomy ρ)])
    have h9 := h6'.trans (congrArg (fun b => -(a * b)) h8)
    have h10 := congrArg (Complex.I * ·) h6
    refine h9.trans (Eq.trans ?_ h10.symm)
    ring
  · refine ContinuousOn.congr ((((hs₂.mono hVO).pow k).smul (r3.comp hπ fun q hq => hq)).add
      ((r2.comp hπ fun q hq => hq).smul ((((hs₂.mono hVO).pow (k - 1)).const_smul (k : ℕ)).smul
        (hs₃.mono hVO)))) fun q hq => ?_
    have h6 : DifferentiableAt ℝ (fun t => s t q.2) q.1 :=
      ((hs₁ q.2 hq.2).contDiffAt (hU.mem_nhds (hVU hq.1))).differentiableAt (by simp)
    have h7 := ((r1 _ hq.2).contDiffAt (hV.mem_nhds hq.1)).differentiableAt (by simp)
    simp only [F]
    rw [fderiv_fun_mul (h6.fun_pow k) h7, fderiv_fun_pow _ h6]
    rfl
  · obtain ⟨ρ, Λ, w, P, a, hρ, hΛ, hP, hFa, hc⟩ := hcov t ht p hp
    obtain ⟨c, X, h4, h5, h6⟩ := hc v
    have h7 : φ t (loopOrbitVector hN k w) ≠ 0 := fun h7 => hp0 (by rw [hFa, h7, mul_zero])
    obtain ⟨r, A, B, hr, hAB, -⟩ := id hP
    rw [h6, gluingForm_eq_vacuumForm_mul Q.two_le_genus hN (hh t) (Rep.value_mul_star _)
      (hφ.mem t ht) hP h5 h7, ← h4, ← hρ, connectionForm_apply Q hN (hh t) (hφ.mem t ht)
      (hAB.isGluingOf hr) h7 Λ hΛ, hFa]
    ring

end FurtherProofs.LaszloSection
