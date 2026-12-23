/-
Families of sections of a line bundle, read in a local section of its circle bundle.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Flatness.Holomorphic
import Canon.Lemmas.FurtherTheory.Faithful.Flatness.Represent
import Canon.Lemmas.FurtherTheory.Faithful.Rigidity.Coefficient

/-!
# Families of sections in a local section

The equation of holomorphic sections and the equation of Hitchin's connection, for a family of
sections of a power of a line bundle, in a local section of the circle bundle.

## Main results

* `FurtherTheory.Faithful.IsLocalSection.isHolomorphic_iff`: holomorphic sections;
* `FurtherTheory.Faithful.IsLocalSection.isHolomorphic_deriv_sub`: the equation of Hitchin's
  connection.
-/

open Filter Module Set QuantumRep.SUn Disproofs
open scoped Manifold Topology ContDiff

noncomputable section

namespace FurtherTheory.Faithful

open smoothGerm

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
  {m n : ℕ} {M P : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
  [IsManifold (𝓡 m) ∞ M] [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin n)) P]
  [IsManifold (𝓡 n) ∞ P] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {r : ℝ → P → P} {π : P → M} {θ : Π p : P, TangentSpace (𝓡 n) p →L[ℝ] ℝ}
  (hc : IsCircleConnection (E := EuclideanSpace ℝ (Fin m)) r π θ) (hn : n = m + 1) {k : ℕ}
  {m₀ : M} {σ : EuclideanSpace ℝ (Fin m) → P} {x₀ : EuclideanSpace ℝ (Fin m)} {t₀ : T}
  (h : IsLocalSection (EuclideanSpace ℝ (Fin n)) π (chartAt _ m₀) σ x₀) {S : T → P → ℂ}
  (hS : ∀ᶠ z : T × EuclideanSpace ℝ (Fin m) in 𝓝 (t₀, x₀),
    ContMDiffAt (𝓘(ℝ, T).prod (𝓡 n)) 𝓘(ℝ, ℂ) ∞ (fun q : T × P => S q.1 q.2) (z.1, σ z.2))
  (hSr : ∀ᶠ z : T × EuclideanSpace ℝ (Fin m) in 𝓝 (t₀, x₀), ∀ τ,
    S z.1 (r τ (σ z.2)) * Complex.exp (k * τ * Complex.I) = S z.1 (σ z.2))

include hc hn hS hSr h

omit [IsManifold (𝓡 m) ∞ M] in
/-- The covariant derivatives of a family of sections. -/
theorem IsLocalSection.covDeriv_eq_fibreCov : ∀ᶠ z in 𝓝 (t₀, x₀), ∀ w v,
    rawDeriv (𝓡 n) (𝓡 m) π (σ z.2) w = rawDeriv (𝓡 m) (𝓡 m) (chartAt _ m₀).symm z.2 v →
      covDeriv (𝓡 n) θ k (S z.1) (σ z.2) w =
        fibreCov (pullForm θ σ) (k * Complex.I) (fun z => S z.1 (σ z.2)) z v := by
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin n)) = finrank ℝ (EuclideanSpace ℝ (Fin m)) + 1 := by
    simp [hn]
  filter_upwards [continuousAt_snd.eventually (h.covDeriv_eq hc.contMDiff_proj θ k), hS, hSr,
    continuousAt_snd.eventually h.contMDiffAt] with z hz hzS hzr hzσ w v hwv
  have hSz : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℂ) (S z.1) (σ z.2) :=
    (ContMDiffAt.comp (g := fun q : T × P => S q.1 q.2) (σ z.2) hzS
      (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  have hSσ : ContDiffAt ℝ ∞ (fun z => S z.1 (σ z.2)) z := (ContMDiffAt.comp
    (g := fun q : T × P => S q.1 q.2) z hzS (contDiffAt_fst.contMDiffAt.prodMk
      (hzσ.comp z contDiffAt_snd.contMDiffAt))).contDiffAt
  rw [hz (S z.1) hSz (fun v => hc.covDeriv_eq_zero hdim hSz hzr) w v hwv]
  exact congrArg (fun L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℂ => L v)
    (frameCov_eq_fibreCov (pullForm θ σ) k (hSσ.differentiableAt (by simp)))

variable {J J' : T → M → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)}
  {ζ : T × EuclideanSpace ℝ (Fin m) → κ → ℂ}
  (hK : IsKaehlerFamilyAt (pullForm θ σ) (chartFamily (chartAt _ m₀) J) ζ (t₀, x₀))
  (b : Module.Basis (κ ⊕ κ) ℝ (EuclideanSpace ℝ (Fin m))) {F Φ : smoothGerm (t₀, x₀)}
  (hFS : IsGermOf F fun z => S z.1 (σ z.2))

omit [DecidableEq κ] in
/-- Complex linear covariant derivatives in a local section. -/
theorem IsLocalSection.isComplexLinearOver_iff : ∀ᶠ z in 𝓝 (t₀, x₀),
    (IsComplexLinearOver (rawDeriv (𝓡 n) (𝓡 m) π (σ z.2)) (J z.1 (π (σ z.2)))
      (covDeriv (𝓡 n) θ k (S z.1) (σ z.2)) ↔ ∀ v,
        fibreCov (pullForm θ σ) (k * Complex.I) (fun z => S z.1 (σ z.2)) z
          (chartFamily (chartAt _ m₀) J z v) =
        Complex.I * fibreCov (pullForm θ σ) (k * Complex.I) (fun z => S z.1 (σ z.2)) z v) := by
  set c := chartAt (EuclideanSpace ℝ (Fin m)) m₀
  have hci : ContMDiffOn (𝓡 m) (𝓡 m) ∞ c.symm c.target := contMDiffOn_chart_symm
  have hcc : ContMDiffOn (𝓡 m) (𝓡 m) ∞ c c.source := contMDiffOn_chart
  have hct : ∀ᶠ x in 𝓝 x₀, x ∈ c.target := c.open_target.mem_nhds h.mem_target
  filter_upwards [h.covDeriv_eq_fibreCov hc hn hS hSr, continuousAt_snd.eventually h.proj,
    continuousAt_snd.eventually hct] with z hz hπ hzt
  have hJ : ∀ v, rawDeriv (𝓡 m) (𝓡 m) c.symm z.2 (chartFamily c J z v) =
      J z.1 (π (σ z.2)) (rawDeriv (𝓡 m) (𝓡 m) c.symm z.2 v) := fun v => by
    rw [rawDeriv_chartFamily hzt, hπ]
  constructor
  · intro hv v
    obtain ⟨w, hw⟩ := hc.surjective_proj (σ z.2) (rawDeriv (𝓡 m) (𝓡 m) c.symm z.2 v)
    obtain ⟨w', hw'⟩ := hc.surjective_proj (σ z.2)
      (rawDeriv (𝓡 m) (𝓡 m) c.symm z.2 (chartFamily c J z v))
    rw [← hz w v hw, ← hz w' _ hw']
    exact hv w w' (hw'.trans ((hJ v).trans (congrArg _ hw.symm)))
  · intro hv w w' hw
    have h1 := rawDeriv_symm_chart hcc hci (c.map_target hzt) (rawDeriv (𝓡 n) (𝓡 m) π (σ z.2) w)
    rw [c.right_inv hzt] at h1
    rw [hz w _ h1.symm, hz w' _ (hw.trans ((congrArg _ h1.symm).trans (hJ _).symm)), hv]

include hFS in
/-- Holomorphic sections in terms of germs. -/
theorem IsLocalSection.isHolomorphic_iff :
    (hK.hitchinFrame b (k * Complex.I) Φ).IsHolomorphic F ↔ ∀ᶠ z in 𝓝 (t₀, x₀),
      IsComplexLinearOver (rawDeriv (𝓡 n) (𝓡 m) π (σ z.2)) (J z.1 (π (σ z.2)))
        (covDeriv (𝓡 n) θ k (S z.1) (σ z.2)) :=
  (hK.isHolomorphic_iff b hFS).trans (eventually_congr
    ((h.isComplexLinearOver_iff hc hn hS hSr).mono fun _ hz => hz.symm))

omit hS hSr in
/-- The powers of a family of holomorphic sections without zeros. -/
theorem IsLocalSection.exists_isUnit {f : T → P → ℂ}
    (hf : ∀ᶠ z : T × EuclideanSpace ℝ (Fin m) in 𝓝 (t₀, x₀),
      ContMDiffAt (𝓘(ℝ, T).prod (𝓡 n)) 𝓘(ℝ, ℂ) ∞ (fun q : T × P => f q.1 q.2) (z.1, σ z.2))
    (hfr : ∀ᶠ z : T × EuclideanSpace ℝ (Fin m) in 𝓝 (t₀, x₀), ∀ τ,
      f z.1 (r τ (σ z.2)) * Complex.exp (τ * Complex.I) = f z.1 (σ z.2)) (hf0 : f t₀ (σ x₀) ≠ 0)
    (hfJ : ∀ᶠ z in 𝓝 (t₀, x₀), IsComplexLinearOver (rawDeriv (𝓡 n) (𝓡 m) π (σ z.2))
      (J z.1 (π (σ z.2))) (covDeriv (𝓡 n) θ 1 (f z.1) (σ z.2))) :
    ∃ F ∈ smoothNear (t₀, x₀), IsUnit F ∧
      (hK.hitchinFrame b (k * Complex.I) Φ).IsHolomorphic F := by
  have hS : ∀ᶠ z : T × EuclideanSpace ℝ (Fin m) in 𝓝 (t₀, x₀), ContMDiffAt (𝓘(ℝ, T).prod (𝓡 n))
      𝓘(ℝ, ℂ) ∞ (fun q : T × P => f q.1 q.2 ^ k) (z.1, σ z.2) := hf.mono fun z hz =>
    (contDiff_id.pow k).contMDiff.contMDiffAt.comp (z.1, σ z.2) hz
  have hSσ : ∀ᶠ z in 𝓝 (t₀, x₀), ContDiffAt ℝ ∞ (fun z => f z.1 (σ z.2) ^ k) z := by
    filter_upwards [hS, continuousAt_snd.eventually h.contMDiffAt] with z hz hzσ
    exact (ContMDiffAt.comp (g := fun q : T × P => f q.1 q.2 ^ k) z hz
      (contDiffAt_fst.contMDiffAt.prodMk (hzσ.comp z contDiffAt_snd.contMDiffAt))).contDiffAt
  refine ⟨smoothGerm.mk _ hSσ.self_of_nhds, ⟨_, hSσ, rfl⟩, isUnit_of_value_ne_zero
    (pow_ne_zero k hf0), ?_⟩
  refine (h.isHolomorphic_iff hc hn (S := fun t p => f t p ^ k) hS ?_ hK b (isGermOf_mk _)).2 ?_
  · filter_upwards [hfr] with z hz τ
    rw [← hz τ, mul_pow, ← Complex.exp_nat_mul, mul_assoc]
  · filter_upwards [hf, hfJ] with z hz hzJ
    exact (isHolomorphicSectionAt_pow ((ContMDiffAt.comp (g := fun q : T × P => f q.1 q.2) (σ z.2)
      hz (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)) hzJ k).2

variable {v : T} (hJ' : ∀ t x u, HasDerivAt (fun τ : ℝ => J (t + τ • v) x u) (J' t x u) 0)
  {u : T → P → ℂ} (hu : ∀ᶠ z : T × EuclideanSpace ℝ (Fin m) in 𝓝 (t₀, x₀),
    ContMDiffAt (𝓘(ℝ, T).prod (𝓡 n)) 𝓘(ℝ, ℂ) ∞ (fun q : T × P => u q.1 q.2) (z.1, σ z.2))
  (hur : ∀ᶠ z : T × EuclideanSpace ℝ (Fin m) in 𝓝 (t₀, x₀), ∀ τ,
    u z.1 (r τ (σ z.2)) * Complex.exp (k * τ * Complex.I) = u z.1 (σ z.2))
  {G : smoothGerm (t₀, x₀)}
  (hGu : IsGermOf G fun z => u z.1 (σ z.2))

include hFS hJ' hu hur hGu in
/-- **The equation of Hitchin's connection** in terms of germs. -/
theorem IsLocalSection.isHolomorphic_deriv_sub
    (hF : (hK.hitchinFrame b (k * Complex.I) Φ).IsHolomorphic F)
    (heq : ∀ᶠ z in 𝓝 (t₀, x₀), SatisfiesDeformationEquation (rawDeriv (𝓡 n) (𝓡 m) π (σ z.2))
      (J z.1 (π (σ z.2))) (J' z.1 (π (σ z.2))) (covDeriv (𝓡 n) θ k (S z.1) (σ z.2))
        (covDeriv (𝓡 n) θ k (u z.1) (σ z.2))) :
    (hK.hitchinFrame b (k * Complex.I) Φ).IsHolomorphic (smoothGerm.deriv (v, 0) F - G) := by
  set c := chartAt (EuclideanSpace ℝ (Fin m)) m₀
  have hct : ∀ᶠ z : T × EuclideanSpace ℝ (Fin m) in 𝓝 (t₀, x₀), z.2 ∈ c.target :=
    continuousAt_snd.eventually (c.open_target.mem_nhds h.mem_target)
  have hd : ∀ᶠ z in 𝓝 (t₀, x₀), DifferentiableAt ℝ (chartFamily c J) z :=
    ((hK.contDiffAt_complexStructure.of_le (m := 1) (by simp)).eventually (by simp)).mono
      fun _ h => h.differentiableAt (by simp)
  refine hF.sub_of_deformation (fun j f => smoothGerm.deriv_comm _ _ _) (hK.deriv_pot b v)
    fun j => ?_
  have h0 : ∀ l, IsGermOf ((hK.hitchinFrame b (k * Complex.I) Φ).J j l)
      fun p => (b.coord l (chartFamily c J p (b j)) : ℂ) := fun l => rfl
  refine (IsGermOf.sum fun l _ => ((hK.isGermOf_deriv_complexStructure b v j l).mul
    (hK.isGermOf_cov b hFS l)).add ((h0 l).mul (hK.isGermOf_cov b hGu l))).ext
      ((hK.isGermOf_cov b hGu j).smul _) ?_
  filter_upwards [h.covDeriv_eq_fibreCov hc hn hS hSr,
    h.covDeriv_eq_fibreCov hc hn hu hur, continuousAt_snd.eventually h.proj, hct, hd, heq]
      with z hz hz' hπ hzt hzd hze
  have hJ : ∀ I : T → M → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m), ∀ v,
      rawDeriv (𝓡 m) (𝓡 m) c.symm z.2 (chartFamily c I z v) =
        I z.1 (π (σ z.2)) (rawDeriv (𝓡 m) (𝓡 m) c.symm z.2 v) := fun I v => by
    rw [rawDeriv_chartFamily hzt, hπ]
  obtain ⟨w, hw⟩ := hc.surjective_proj (σ z.2) (rawDeriv (𝓡 m) (𝓡 m) c.symm z.2 (b j))
  obtain ⟨w', hw'⟩ := hc.surjective_proj (σ z.2)
    (rawDeriv (𝓡 m) (𝓡 m) c.symm z.2 (chartFamily c J z (b j)))
  obtain ⟨w'', hw''⟩ := hc.surjective_proj (σ z.2)
    (rawDeriv (𝓡 m) (𝓡 m) c.symm z.2 (chartFamily c J' z (b j)))
  have key := hze w w' w'' (hw'.trans ((hJ J _).trans (congrArg _ hw.symm)))
    (hw''.trans ((hJ J' _).trans (congrArg _ hw.symm)))
  rw [hz _ _ hw'', hz' _ _ hw', hz' _ _ hw, ← fderiv_chartFamily hJ' hzd,
    apply_eq_sum_coord b _ (fderiv ℝ (chartFamily c J) z (v, 0) (b j)),
    apply_eq_sum_coord b _ (chartFamily c J z (b j)), ← Finset.sum_add_distrib, sub_eq_zero] at key
  exact key

omit hc hn hS hSr h

variable [T2Space M] [FiniteDimensional ℝ T]

include hc h in
/-- Every germ is that of a family of sections. -/
theorem IsLocalSection.exists_family {e : P → ℂ} (he : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ e)
    (her : ∀ τ p, e (r τ p) * Complex.exp (k * τ * Complex.I) = e p) (he0 : e (σ x₀) ≠ 0)
    (hF : F ∈ smoothNear (t₀, x₀)) : ∃ S : T → P → ℂ,
      ContMDiff (𝓘(ℝ, T).prod (𝓡 n)) 𝓘(ℝ, ℂ) ∞ (fun q : T × P => S q.1 q.2) ∧
      (∀ t τ p, S t (r τ p) * Complex.exp (k * τ * Complex.I) = S t p) ∧
      IsGermOf F fun z => S z.1 (σ z.2) := by
  obtain ⟨f, hf, hFf⟩ := hF
  set c := chartAt (EuclideanSpace ℝ (Fin m)) m₀
  have hcc : ContMDiffOn (𝓡 m) (𝓡 m) ∞ c c.source := contMDiffOn_chart
  have hct : ∀ᶠ x in 𝓝 x₀, x ∈ c.target := c.open_target.mem_nhds h.mem_target
  have hc0 : c (c.symm x₀) = x₀ := c.right_inv h.mem_target
  have hcs : c.symm x₀ ∈ c.source := c.map_target h.mem_target
  have heσ : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ (e ∘ σ) x ∧ e (σ x) ≠ 0 := by
    have h1 : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ (e ∘ σ) x :=
      h.contMDiffAt.mono fun x hx => (he.contMDiffAt.comp x hx).contDiffAt
    exact h1.and (h1.self_of_nhds.continuousAt.eventually_ne he0)
  have hq : Tendsto (fun q : T × M => (q.1, c q.2)) (𝓝 (t₀, c.symm x₀)) (𝓝 (t₀, x₀)) := by
    have h1 : ContinuousAt (fun q : T × M => (q.1, c q.2)) (t₀, c.symm x₀) :=
      continuousAt_fst.prodMk (ContinuousAt.comp (f := Prod.snd) (c.continuousAt hcs)
        continuousAt_snd)
    simpa only [hc0] using h1.tendsto
  obtain ⟨G, hG, hGf⟩ := exists_contMDiff_eventuallyEq_of_eventually (I := 𝓘(ℝ, T).prod (𝓡 m))
    (f := fun q : T × M => f (q.1, c q.2) * (e (σ (c q.2)))⁻¹) (x := (t₀, c.symm x₀)) (by
      filter_upwards [hq.eventually hf, hq.eventually (continuousAt_snd.eventually heσ),
        continuousAt_snd.eventually (c.open_source.mem_nhds hcs)] with q hqf hqe hqs
      have h1 : ContDiffAt ℝ ∞ (fun z : T × EuclideanSpace ℝ (Fin m) => f z * (e (σ z.2))⁻¹)
          (q.1, c q.2) :=
        hqf.mul ((ContDiffAt.comp (g := e ∘ σ) (q.1, c q.2) hqe.1 contDiffAt_snd).inv hqe.2)
      exact h1.contMDiffAt.comp q (contMDiffAt_fst.prodMk_space
        ((hcc.contMDiffAt (c.open_source.mem_nhds hqs)).comp q contMDiffAt_snd)))
  refine ⟨fun t p => G (t, π p) * e p, ?_, fun t τ p => ?_, hFf.congr ?_⟩
  · exact contMDiff_complex_mul (hG.comp (contMDiff_fst.prodMk (hc.contMDiff_proj.comp
      contMDiff_snd))) (he.comp contMDiff_snd)
  · rw [mul_assoc, her, ← (hc.proj_eq_iff p (r τ p)).2 ⟨τ, rfl⟩]
  · have h1 : Tendsto (fun z : T × EuclideanSpace ℝ (Fin m) => (z.1, c.symm z.2)) (𝓝 (t₀, x₀))
        (𝓝 (t₀, c.symm x₀)) := (continuousAt_fst.prodMk (ContinuousAt.comp (f := Prod.snd)
          (c.continuousAt_symm h.mem_target) continuousAt_snd)).tendsto
    filter_upwards [h1.eventually hGf, continuousAt_snd.eventually h.proj,
      continuousAt_snd.eventually heσ, continuousAt_snd.eventually hct] with z hz hzπ hze hzt
    rw [hzπ, hz, c.right_inv hzt, inv_mul_cancel_right₀ hze.2]

end FurtherTheory.Faithful

end
