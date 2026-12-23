/-
Flat bundles with values in the special unitary group have frames with poles in one orbit.
-/
import Canon.Lemmas.FurtherProofs.LaszloGluing.Surface
import Canon.Lemmas.FurtherProofs.LaszloGluing.Trivialisation
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Families

/-!
# Frames of unitary flat bundles

The flat bundles with values in `SU(N)` on a closed surface are trivial off one point.  We choose a
frame for every one of them, with poles of bounded order, and smooth near a given representation.

## Main definitions

* `UnitaryBundles.IsPolarFrame`: frames with poles.

## Main results

* `UnitaryBundles.exists_isPolarFrame`
-/

noncomputable section

open Set Filter Topology FurtherTheory.Faithful FlatConnection LowDimensionalTopology.TwistedHodge
open QuantumRep.SUn FurtherProofs.LaszloSection LaszloRoute
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped MatrixGroups ContDiff Matrix.Norms.L2Operator UpperHalfPlane

namespace UnitaryBundles

/-- A function whose product with the power of a local coordinate is holomorphic. -/
theorem neg_le_meromorphicOrderAt {f m h : ℂ → ℂ} {z : ℂ} {k : ℕ} (hm : AnalyticAt ℂ m z)
    (hm' : deriv m z ≠ 0) (hh : AnalyticAt ℂ h z)
    (e : ∀ᶠ w in 𝓝[≠] z, h w = (m w - m z) ^ k * f w) :
    MeromorphicAt f z ∧ ((-k : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f z := by
  have h1 : AnalyticAt ℂ (fun w => m w - m z) z := hm.sub analyticAt_const
  have h2 : f =ᶠ[𝓝[≠] z] (fun w => m w - m z) ^ (-k : ℤ) * h := by
    filter_upwards [e, hm.differentiableAt.hasDerivAt.eventually_ne (c := m z) hm'] with w hw hne
    rw [Pi.mul_apply, Pi.pow_apply, hw, zpow_neg, zpow_natCast,
      inv_mul_cancel_left₀ (pow_ne_zero _ (sub_ne_zero.2 hne))]
  have h3 : meromorphicOrderAt (fun w => m w - m z) z = 1 := by
    rw [h1.meromorphicOrderAt_eq, hm.analyticOrderAt_sub_eq_one_of_deriv_ne_zero hm']
    rfl
  refine ⟨((h1.meromorphicAt.zpow _).mul hh.meromorphicAt).congr h2.symm, ?_⟩
  rw [meromorphicOrderAt_congr h2, meromorphicOrderAt_mul (h1.meromorphicAt.zpow _)
    hh.meromorphicAt, meromorphicOrderAt_zpow h1.meromorphicAt, h3, mul_one]
  exact le_add_of_nonneg_right hh.meromorphicOrderAt_nonneg

variable {Γ : Type} [Group Γ] {N : ℕ}

/-- The columns of the matrices `A` are a frame of the flat bundle of `σ` off `D`, with poles of
order at most `k` in `D`. -/
structure IsPolarFrame (j : Γ →* SL(2, ℝ)) (D : Set ℍ)
    (σ : Γ →* Matrix.specialUnitaryGroup (Fin N) ℂ) (k : ℕ) (A : ℂ → Matrix (Fin N) (Fin N) ℂ) :
    Prop where
  apply_smul : ∀ γ (z : ℍ), A ↑(j γ • z) = (σ γ).1 * A z
  det_eq_one : ∀ z : ℍ, z ∉ D → (A z).det = 1
  hasPoles : ∀ a b, HasPoles k fun z : {z // z ∉ D} => A z a b

/-- A larger bound for the poles. -/
theorem IsPolarFrame.mono {j : Γ →* SL(2, ℝ)} {D : Set ℍ}
    {σ : Γ →* Matrix.specialUnitaryGroup (Fin N) ℂ} {k k' : ℕ} {A : ℂ → Matrix (Fin N) (Fin N) ℂ}
    (h : IsPolarFrame j D σ k A) (hk : k ≤ k') : IsPolarFrame j D σ k' A :=
  ⟨h.apply_smul, h.det_eq_one, fun a b => (h.hasPoles a b).mono hk⟩

section

variable {ι : Γ →* SL(2, ℝ)} {ρ : Γ →* Matrix.unitaryGroup (Fin N) ℂ} {q : ℂ} {r : ℝ} {k : ℕ}
  {A B : ℂ → Matrix (Fin N) (Fin N) ℂ} {D : Set ℍ}

/-- Sections with poles at one orbit have poles of bounded order. -/
theorem hasPoles_of_isPolarSection (hι : IsProperCocompact ι) (hq : q ∈ upperHalfPlaneSet)
    (hr : 0 < r) (h : IsPolarSection ι (flatFactor ρ) q r k A B)
    (hD : ∀ (z : ℍ) γ, moebius (ι γ) z = q → z ∈ D) (a b : Fin N) :
    HasPoles k fun z : {z // z ∉ D} => A z a b := by
  have h1 : ∀ z : ℍ, (∀ γ, moebius (ι γ) z ≠ q) → AnalyticAt ℂ (fun z => A z a b) z := fun z hz =>
    ((LaszloRoute.entryCLM a b).analyticAt _).comp
      (Complex.analyticAt_iff_eventually_differentiableAt.2 (by
        filter_upwards [eventually_nhdsWithin_iff.1 (eventually_moebius_ne hι hq z.2)] with w hw
        rcases eq_or_ne w z with rfl | hwz
        exacts [h.differentiableAt _ z.2 hz, h.differentiableAt w (hw hwz).1 (hw hwz).2]))
  refine ⟨fun z => A z a b, fun _ => rfl, fun z hz => h1 z fun γ hγ => hz (hD z γ hγ),
    fun z _ => ?_⟩
  by_cases hz : ∀ γ, moebius (ι γ) z ≠ q
  · exact ⟨(h1 z hz).meromorphicAt, le_trans (WithTop.coe_le_coe.2 (neg_nonpos.2 k.cast_nonneg))
      (h1 z hz).meromorphicOrderAt_nonneg⟩
  push Not at hz
  obtain ⟨γ, rfl⟩ := hz
  have hm : AnalyticAt ℂ (moebius (ι γ)) z := Complex.analyticAt_iff_eventually_differentiableAt.2
    (eventually_of_mem (isOpen_upperHalfPlaneSet.mem_nhds z.2) fun w hw =>
      differentiableAt_moebius _ hw)
  have hm' : deriv (moebius (ι γ)) z ≠ 0 := by
    rw [deriv_moebius_eq _ z.2]
    exact inv_ne_zero (pow_ne_zero 2 (automorphyFactor_ne_zero _ z.2))
  refine neg_le_meromorphicOrderAt hm hm' (h := fun w =>
    (flatFactor ρ γ z * B (moebius (ι γ) w - moebius (ι γ) z)) a b) ?_ ?_
  · exact ((LaszloRoute.entryCLM a b).analyticAt _).comp (analyticAt_const.mul
      ((h.differentiableOn.analyticAt (Metric.ball_mem_nhds 0 hr)).comp_of_eq
        (hm.sub analyticAt_const) (sub_self _)))
  · have h3 : ∀ᶠ w in 𝓝[≠] (z : ℂ), moebius (ι γ) w - moebius (ι γ) z ∈ Metric.ball (0 : ℂ) r :=
      (hm.continuousAt.sub continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
        (by simpa using Metric.ball_mem_nhds (0 : ℂ) hr)
    filter_upwards [h3, hm.differentiableAt.hasDerivAt.eventually_ne (c := moebius (ι γ) z) hm',
      nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds z.2)] with w hw hne hwU
    rw [h.eq_smul _ hw (sub_ne_zero.2 hne), add_sub_cancel, mul_smul_comm,
      ← h.isAutomorphic γ w hwU]
    rfl

end

variable {g : ℕ} [NeZero N] {h : SurfaceGroupExtension g →* SL(2, ℝ)} {D : Set ℍ}

/-- The values of a representation at the generators. -/
def generatorValues (σ : RelatorGroup g →* Matrix.specialUnitaryGroup (Fin N) ℂ)
    (x : Fin g × Fin 2) : Matrix (Fin N) (Fin N) ℂ :=
  (σ (PresentedGroup.of x)).1

/-- Frames near one representation. -/
theorem exists_isPolarFrame_near (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) (hD : D.Nonempty)
    (hDh : ∀ γ z, mirrorHom h γ • z ∈ D ↔ z ∈ D) (τ : LaszloRoute.Rep g N) :
    ∃ (k : ℕ) (A : ℝ × (Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ) → ℂ → Matrix (Fin N) (Fin N) ℂ),
      (∀ᶠ y in 𝓝[univ ×ˢ range Rep.value] (0, τ.value), ∀ σ : LaszloRoute.Rep g N, σ.value = y.2 →
        IsPolarFrame (mirrorHom h) D (surfaceHom σ) k (A y)) ∧
      ∀ z : ℍ, z ∉ D → IsSmoothWithin (fun y : (ℝ × _) × ℂ => A y.1 y.2)
        ((univ ×ˢ range Rep.value) ×ˢ univ) ((0, τ.value), ↑z) := by
  obtain ⟨q, hq⟩ := hD
  have hc := isFactorFamily_surfaceFactor (T := ℝ) (t₀ := 0) (h := fun _ => h) hg (fun _ => hh)
    (fun _ _ _ => contDiffAt_const) τ
  have hP := isProperCocompact_mirrorHom hg hh
  have hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (mirrorHom h γ) z = z → γ = 1 :=
    fun γ z hz => eq_one_of_moebius_eq_self hP (fun _ => isOfFinOrder_relatorGroup hg) hz
  have hqD : ∀ (z : ℍ) γ, moebius (mirrorHom h γ) z = q → z ∈ D := fun z γ hγ =>
    (hDh γ z).1 (UpperHalfPlane.ext ((moebius_coe _ z).symm.trans hγ) ▸ hq)
  obtain ⟨r, hr0, hrU, hr⟩ := exists_radius hc q.2 fun γ => hfree γ _ q.2
  obtain ⟨_, k, _, _, A, B, -, -, hA, hAF⟩ := LaszloRoute.exists_trivialisation hc (by
    rintro ⟨t, _⟩ ⟨-, ρ, rfl⟩
    exact isFlat_surfaceFactor t ρ) (surfaceFactor_eq 0 τ) q.2 hr0 hrU hr hfree 0
  refine ⟨k, A, ?_, fun z hz =>
    (hA.isSmoothNear z z.2 fun γ hγ => hz (hqD z γ hγ)).isSmoothWithin⟩
  filter_upwards [hA.eventually, hAF] with y hy hyF
  obtain ⟨t, _⟩ := y
  rintro σ rfl
  rw [surfaceFactor_eq t σ] at hy
  refine ⟨fun γ z => ?_, fun z hz => (hyF z z.2 fun γ hγ => hz (hqD z γ hγ)).1,
    hasPoles_of_isPolarSection hP q.2 hr0 hy hqD⟩
  rw [← moebius_coe, ← hy.isAutomorphic γ z z.2, ← mul_assoc]
  refine (one_mul _).symm.trans (congrArg (· * _) ?_)
  exact (mul_flatFactor (unitaryHom σ) γ (z : ℂ)).symm

/-- The values of the representation of a tuple. -/
theorem generatorValues_surfaceHom (τ : LaszloRoute.Rep g N) :
    generatorValues (surfaceHom τ) = τ.value :=
  funext fun x => congrArg Subtype.val (surfaceHom_of τ x)

/-- **Frames of all flat bundles**, with poles of bounded order, smooth near one representation. -/
theorem exists_isPolarFrame (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) (hD : D.Nonempty)
    (hDh : ∀ γ z, mirrorHom h γ • z ∈ D ↔ z ∈ D)
    (σ₀ : RelatorGroup g →* Matrix.specialUnitaryGroup (Fin N) ℂ) :
    ∃ (k : ℕ) (A : (RelatorGroup g →* Matrix.specialUnitaryGroup (Fin N) ℂ) → ℂ →
      Matrix (Fin N) (Fin N) ℂ), (∀ σ, IsPolarFrame (mirrorHom h) D σ k (A σ)) ∧
      ∀ z : ℍ, z ∉ D → ∀ a b, IsSmoothIn (fun y : (RelatorGroup g →* _) × ℂ =>
        (generatorValues y.1, y.2)) (σ₀, ↑z) fun y => A y.1 y.2 a b := by
  have : CompactSpace (LaszloRoute.Rep g N) := compactSpace_variety
  choose k A hA hs using exists_isPolarFrame_near (N := N) hg hh hD hDh
  have hc : Continuous (Rep.value : LaszloRoute.Rep g N → _) := continuous_pi fun x =>
    continuous_subtype_val.comp ((continuous_apply (some x)).comp continuous_subtype_val)
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun τ => {σ : LaszloRoute.Rep g N |
    IsPolarFrame (mirrorHom h) D (surfaceHom σ) (k τ) (A τ (0, σ.value))}) fun τ => by
      have h1 : Tendsto (fun σ : LaszloRoute.Rep g N => ((0 : ℝ), σ.value)) (𝓝 τ)
          (𝓝[univ ×ˢ range Rep.value] (0, τ.value)) := tendsto_nhdsWithin_iff.2
        ⟨(continuous_const.prodMk hc).continuousAt, Eventually.of_forall fun σ =>
          ⟨mem_univ _, mem_range_self σ⟩⟩
      filter_upwards [h1.eventually (hA τ)] with σ hσ using hσ σ rfl
  obtain ⟨τ₀, rfl⟩ := surjective_surfaceHom σ₀
  have h2 : ∀ σ : RelatorGroup g →* Matrix.specialUnitaryGroup (Fin N) ℂ, ∃ A',
      IsPolarFrame (mirrorHom h) D σ (max (k τ₀) (t.sup k)) A' ∧
        (IsPolarFrame (mirrorHom h) D σ (k τ₀) (A τ₀ (0, generatorValues σ)) →
          A' = A τ₀ (0, generatorValues σ)) := fun σ => by
    obtain ⟨σ, rfl⟩ := surjective_surfaceHom σ
    rw [generatorValues_surfaceHom]
    by_cases h3 : IsPolarFrame (mirrorHom h) D (surfaceHom σ) (k τ₀) (A τ₀ (0, Rep.value σ))
    · exact ⟨_, h3.mono (le_max_left _ _), fun _ => rfl⟩
    obtain ⟨τ, hτ, hσ⟩ := mem_iUnion₂.1 (ht.ge (mem_univ σ))
    exact ⟨_, hσ.mono ((Finset.le_sup hτ).trans (le_max_right _ _)), fun h4 => (h3 h4).elim⟩
  choose A' hA' hA₀ using h2
  refine ⟨_, A', hA', fun z hz a b => ?_⟩
  obtain ⟨F, hF, e⟩ := hs τ₀ z hz
  have h3 : Tendsto (fun y : (RelatorGroup g →* Matrix.specialUnitaryGroup (Fin N) ℂ) × ℂ =>
      (((0 : ℝ), generatorValues y.1), y.2)) (comap (fun y => (generatorValues y.1, y.2))
        (𝓝 (generatorValues (surfaceHom τ₀), (z : ℂ))))
      (𝓝[(univ ×ˢ range Rep.value) ×ˢ univ] ((0, Rep.value τ₀), ↑z)) := by
    rw [generatorValues_surfaceHom]
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun y => ?_⟩
    · exact (Continuous.tendsto (f := fun v : (Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ) × ℂ =>
        (((0 : ℝ), v.1), v.2)) (by fun_prop) (Rep.value τ₀, (z : ℂ))).comp tendsto_comap
    · obtain ⟨σ, hσ⟩ := surjective_surfaceHom y.1
      exact ⟨⟨mem_univ _, σ, by rw [← hσ, generatorValues_surfaceHom]⟩, mem_univ _⟩
  refine ⟨fun v => LaszloRoute.entryCLM a b (F ((0, v.1), v.2)), ?_, ?_⟩
  · beta_reduce
    rw [generatorValues_surfaceHom]
    exact ((LaszloRoute.entryCLM a b).contDiff.restrict_scalars ℝ).contDiffAt.comp _ <|
      hF.comp (Rep.value τ₀, (z : ℂ)) (f := fun v : (Fin g × Fin 2 → Matrix _ _ ℂ) × ℂ =>
        (((0 : ℝ), v.1), v.2)) (by fun_prop)
  · rw [nhdsWithin_prod_eq] at h3 e
    filter_upwards [h3.eventually e, h3.eventually ((hA τ₀).prod_inl _)] with y h5 h6
    obtain ⟨σ, hσ⟩ := surjective_surfaceHom y.1
    have h7 := h6 σ (by rw [← hσ, generatorValues_surfaceHom])
    rw [hσ] at h7
    rw [hA₀ _ h7]
    exact congrArg (LaszloRoute.entryCLM a b) h5

end UnitaryBundles
