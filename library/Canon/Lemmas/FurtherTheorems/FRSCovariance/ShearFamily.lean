/-
Shears of the tangent space at a point along a function of time.
-/
import Canon.Lemmas.DefectTQFT.Manifold.PointShear
import Canon.Lemmas.Manifold.SupportedPerturbation

/-!
# Shears along a function of time

Let `σ` be a bounded smooth function of time with `σ 0 = 0`.  At an interior point `p` of an
oriented manifold there is a smooth family of diffeomorphisms, supported near `p`, whose
differentials at `p` are the shears `u ↦ u + (σ t * ℓ u) • w`, and which is the identity whenever
`σ` vanishes.

## Main results

* `FurtherTheorems.FRSCovariance.exists_supportedFamily_shear`: in a vector space.
* `FurtherTheorems.FRSCovariance.exists_shear_family`: on a manifold.
-/

open Set Function Filter Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheorems.FRSCovariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Shears in a vector space.**  The family is the identity whenever `σ` vanishes, fixes `c` and
shears the tangent space there by the amount `σ t`. -/
theorem exists_supportedFamily_shear {O : Set E} (hO : IsOpen O) {c : E} (hc : c ∈ O)
    (ℓ : E →L[ℝ] ℝ) {w : E} (hℓ : ℓ w = 0) {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (h0 : σ 0 = 0)
    {S : ℝ} (hS : ∀ t, |σ t| ≤ S) :
    ∃ Θ : ℝ → E → E, IsSupportedFamily O Θ ∧ (∀ t, σ t = 0 → ∀ x, Θ t x = x) ∧
      (∀ t, Θ t c = c) ∧
      ∀ t, HasFDerivAt (Θ t) (ContinuousLinearMap.id ℝ E + (σ t • ℓ).smulRight w) c := by
  obtain ⟨χ, hχ, -, hχ1, K, hK, hKO, hχ0⟩ := exists_contDiff_eq_one_near
    (isCompact_singleton (x := c)) hO (singleton_subset_iff.2 hc)
  let G : ℝ → E → E := fun q x => (q * χ x * ℓ (x - c)) • w
  have hG : ContDiff ℝ ∞ (uncurry G) := by
    unfold Function.uncurry
    fun_prop
  obtain ⟨δ, hδ, hfam⟩ := exists_forall_isSupportedFamily_add (O := O) hG (fun x => by simp [G]) hK
    hKO fun q x hx => by simp [G, hχ0 x hx]
  obtain ⟨N, hN⟩ := exists_nat_gt (S / δ)
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS 0)
  have hN0 : 0 < (N : ℝ) := (div_nonneg hS0 hδ.le).trans_lt hN
  let τ : ℝ → ℝ := fun t => σ t / N
  have hstep : IsSupportedFamily O fun t x => x + G (τ t) x := hfam τ (hσ.div_const _)
    (by simp [τ, h0]) fun t => by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hN0, div_lt_iff₀ hN0]
      calc |σ t| ≤ S := hS t
        _ = δ * (S / δ) := by field_simp
        _ < δ * N := by gcongr
  have hd : ∀ t, HasFDerivAt (fun x => x + G (τ t) x)
      (ContinuousLinearMap.id ℝ E + (τ t • ℓ).smulRight w) c := fun t => by
    have h1 : HasFDerivAt (fun x => x + (τ t * ℓ (x - c)) • w)
        (ContinuousLinearMap.id ℝ E + (τ t • ℓ).smulRight w) c :=
      (hasFDerivAt_id c).add ((((ℓ.hasFDerivAt).comp c ((hasFDerivAt_id c).sub_const c)).const_mul
        (τ t)).smul_const w)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [eventually_nhdsSet_iff_forall.1 hχ1 c rfl] with x hx
    simp [G, hx]
  have key : ∀ n : ℕ, ∃ Θ : ℝ → E → E, IsSupportedFamily O Θ ∧ (∀ t, σ t = 0 → ∀ x, Θ t x = x) ∧
      (∀ t, Θ t c = c) ∧
      ∀ t, HasFDerivAt (Θ t) (ContinuousLinearMap.id ℝ E + ((n * τ t) • ℓ).smulRight w) c := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun _ x => x, IsSupportedFamily.refl O, fun _ _ _ => rfl, fun _ => rfl, fun t => ?_⟩
      refine (hasFDerivAt_id c).congr_fderiv ?_
      simp
    | succ n ih =>
      obtain ⟨Θ, h1, h2, h3, h4⟩ := ih
      refine ⟨_, hstep.comp h1, fun t ht x => ?_, fun t => ?_, fun t => ?_⟩
      · simp [h2 t ht, τ, G, ht]
      · simp [h3, G]
      · have h5 : HasFDerivAt (fun x => x + G (τ t) x)
            (ContinuousLinearMap.id ℝ E + (τ t • ℓ).smulRight w) (Θ t c) := (h3 t).symm ▸ hd t
        refine (h5.comp c (h4 t)).congr_fderiv ?_
        ext u
        simp [hℓ]
        module
  obtain ⟨Θ, h1, h2, h3, h4⟩ := key N
  refine ⟨Θ, h1, h2, h3, fun t => ?_⟩
  have e : (N : ℝ) * τ t = σ t := by simp only [τ]; field_simp
  simpa only [e] using h4 t

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M] [IsManifold I 1 M]

/-- **Shears at a point of a manifold along a function of time.**  The family is the identity
whenever `σ` vanishes and near every point outside `U`; it fixes `p` and shears the tangent space
there by the amount `σ t`. -/
theorem exists_shear_family (o : Manifold.Orientation I M) {p : M} (hp : I.IsInteriorPoint p)
    {U : Set M} (hU : IsOpen U) (hpU : p ∈ U) (ℓ : E →L[ℝ] ℝ) {w : E} (hℓ : ℓ w = 0) {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ ∞ σ) (h0 : σ 0 = 0) {S : ℝ} (hS : ∀ t, |σ t| ≤ S) :
    ∃ ψ : ℝ → M ≃ₘ⟮I, I⟯ M,
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun z : ℝ × M => ψ z.1 z.2) ∧
      (∀ t, σ t = 0 → ψ t = Diffeomorph.refl I M ∞) ∧ (∀ t, o.Preserves o (ψ t)) ∧
      (∀ t, ∀ x ∉ U, ψ t =ᶠ[𝓝 x] id) ∧ (∀ t, ψ t p = p) ∧
      ∀ t (u : E), (mfderiv I I (ψ t) p u : E) = u + (σ t * ℓ u) • w := by
  set e := extChartAt I p with he
  set c : E := e p with hc
  have htarget : e.target ∈ 𝓝 c := by
    have h1 := extChartAt_target_mem_nhdsWithin (I := I) p
    rwa [nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hp)] at h1
  have hpre : e.symm ⁻¹' U ∈ 𝓝 c :=
    (continuousAt_extChartAt_symm p).preimage_mem_nhds
      (hU.mem_nhds (by rwa [extChartAt_to_inv]))
  set W : Set E := interior (e.target ∩ e.symm ⁻¹' U) with hWdef
  have hcW : c ∈ W := mem_interior_iff_mem_nhds.2 (inter_mem htarget hpre)
  have hWt : W ⊆ e.target := interior_subset.trans inter_subset_left
  have hloc : ∀ z ∈ W, IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ e.symm z := fun z hz =>
    isLocalDiffeomorphAt_extChartAt_symm p (interior_mono inter_subset_left hz)
  have hinj : InjOn e.symm W := fun z hz z' hz' h => by
    rw [← e.right_inv (hWt hz), h, e.right_inv (hWt hz')]
  obtain ⟨Θ, hΘ, hΘ0, hΘc, hΘd⟩ :=
    exists_supportedFamily_shear isOpen_interior hcW ℓ hℓ hσ h0 hS
  obtain ⟨-, -, -, C, hC, hCW, hid⟩ := id hΘ
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  obtain ⟨-, -, -, C', hC', hC'W, hid'⟩ := id hΘ'
  have hs1 := contMDiff_implantOn (V := ℝ) isOpen_interior hloc hinj hC hCW hΘ.1 hid
    fun t z hz => hΘ.mapsTo t hz
  have hs2 := contMDiff_implantOn (V := ℝ) isOpen_interior hloc hinj hC' hC'W hΘ'.1 hid'
    fun t z hz => hΘ'.mapsTo t hz
  have hinv' : ∀ {A B : ℝ → E → E} (t : ℝ), IsSupportedFamily W B → (∀ z, A t (B t z) = z) →
      ∀ y, implantOn e.symm W (A t) (implantOn e.symm W (B t) y) = y := by
    intro A B t hB hAB y
    by_cases hy : y ∈ e.symm '' W
    · obtain ⟨z, hz, rfl⟩ := hy
      rw [implantOn_apply hinj _ hz, implantOn_apply hinj _ (hB.mapsTo t hz), hAB]
    · rw [implantOn_of_notMem _ hy, implantOn_of_notMem _ hy]
  let ψ : ℝ → M ≃ₘ⟮I, I⟯ M := fun t =>
    { toFun := implantOn e.symm W (Θ t)
      invFun := implantOn e.symm W (Θ' t)
      left_inv := hinv' t hΘ fun z => (hinv t z).1
      right_inv := hinv' t hΘ' fun z => (hinv t z).2
      contMDiff_toFun := hs1.comp ((contMDiff_const (c := t)).prodMk contMDiff_id)
      contMDiff_invFun := hs2.comp ((contMDiff_const (c := t)).prodMk contMDiff_id) }
  have hψ0 : ∀ t, σ t = 0 → ψ t = Diffeomorph.refl I M ∞ := fun t ht => Diffeomorph.ext fun x =>
    implantOn_of_notMem_image hinj (C := ∅) (h := Θ t) (fun z _ => hΘ0 t ht z) (by simp)
  have hqc : e.symm c = p := by rw [hc, extChartAt_to_inv]
  have hfix : ∀ t, ψ t p = p := fun t => by
    show implantOn e.symm W (Θ t) p = p
    rw [← hqc, implantOn_apply hinj _ hcW, hΘc]
  refine ⟨ψ, hs1, hψ0, o.preserves_of_diffeomorph_family ψ hs1 (hψ0 0 h0), fun t x hx => ?_, hfix,
    fun t u => ?_⟩
  · have hcl : IsClosed (e.symm '' C) := isClosed_image_of_isLocalDiffeomorphAt hloc hC hCW
    have hmem : x ∉ e.symm '' C := by
      rintro ⟨z, hz, rfl⟩
      exact hx (interior_subset (hCW hz)).2
    filter_upwards [hcl.isOpen_compl.mem_nhds hmem] with y hy
    exact implantOn_of_notMem_image hinj (hid t) hy
  · have heq : writtenInExtChartAt I I p (ψ t) =ᶠ[𝓝 c] Θ t := by
      filter_upwards [isOpen_interior.mem_nhds hcW] with y hy
      show extChartAt I (ψ t p) (implantOn e.symm W (Θ t) (e.symm y)) = Θ t y
      rw [hfix t, implantOn_apply hinj _ hy]
      exact e.right_inv (hWt (hΘ.mapsTo t hy))
    have hd : HasMFDerivAt I I (ψ t) p
        (ContinuousLinearMap.id ℝ E + (σ t • ℓ).smulRight w) :=
      ⟨(ψ t).continuous.continuousAt,
        (((hΘd t).congr_of_eventuallyEq heq).hasFDerivWithinAt)⟩
    rw [hd.mfderiv]
    rfl

end FurtherTheorems.FRSCovariance

end
