/-
The solutions of the branch equation are regular zeros.
-/
import Canon.Lemmas.GromovWitten.LocalDegree.ChartSection
import Canon.Lemmas.GromovWitten.LocalDegree.Kernel
import Canon.Lemmas.GromovWitten.LocalDegree.PolarFrame
import Canon.Lemmas.GromovWitten.LocalDegree.RegularZero

/-!
# The solutions of the branch equation

The equations that the pairing with the regular differentials vanishes and that the branch map has
the value given by different numbers have on the polar bundle only regular zeros.  Their solutions
are simple covers of the sphere by smooth curves with these numbers as critical values.  On a fixed
curve the derivative of the branch map is injective, and the critical values can be moved.

## Main results

* `GromovWitten.CurveChart.hasDegreeOneAt_branchMap`: the zeros have degree one, in frames.
* `GromovWitten.isRegularZero_shift`: they are regular zeros.
-/

open Set Filter Topology Function Module
open StableMappingClass.Moduli StableMappingClass.Recon
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten

variable {g n d N r : ℕ} {μ k : Fin n → ℕ} {c : OrbifoldChart d (StableNodalCurve.Moduli g n)}
  {z : ∀ C : StableNodalCurve g n, Fin n → C.carrier → ℂ}

/-- **The branch equation over a chart** has zeros of degree one. -/
theorem CurveChart.hasDegreeOneAt_branchMap (K : CurveChart c) (hg : 2 < 2 * g + n)
    (hd : d + 3 = 3 * g + n) (hz : IsMarkCoordinates (N + 1) z) (hμ : ∀ i, 0 < μ i)
    (hμN : ∀ i, μ i ≤ N) (hμg : 2 * g < 2 + ∑ i, μ i) (hr : r + 2 = 2 * g + n + ∑ i, μ i)
    {β : Fin r → ℂ} (hβ : Injective β) {x₀ : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)}
    {Θ : (Fin d → ℂ) × (∀ i, ℂ × (Fin (μ i - 1) → ℂ)) → Fin (r - 1) → ℂ}
    (hΘ : ∀ᶠ q in 𝓝 (0, x₀), ContinuousAt Θ q)
    (hΘb : ∀ q, framePairing μ K.discs K.normalises (K.param q.1) hz (polarCoordinates q.2) = 0 →
      Θ q = branchMap z (r - 1) (.mk (frameVector (k := k) K.discs K.normalises (K.param q.1) q.2)))
    (h0 : framePairing μ K.discs K.normalises (K.param 0) hz (polarCoordinates x₀) = 0)
    (hb : Θ (0, x₀) = centredPowerSums β) :
    HasDegreeOneAt (fun q : (Fin d → ℂ) × (∀ i, ℂ × (Fin (μ i - 1) → ℂ)) =>
      (framePairing μ K.discs K.normalises (K.param q.1) hz (polarCoordinates q.2),
        Θ q - centredPowerSums β)) (0, x₀) := by
  set F := K.discs
  set hN := K.normalises
  obtain ⟨hC, hx₀, f, c', hf, hc, hcβ⟩ := exists_isSimpleCover_of_branchMap (k := k) hz hμ hμN hr hβ
    h0 ((hΘb (0, x₀) h0).symm.trans hb)
  obtain ⟨ι, hι, hι'⟩ := exists_inverse_polarCoordinates hμ hx₀
  set R : (Fin d → ℂ) → (∀ i, Fin (μ i) → ℂ) →L[ℂ] Fin g → ℂ := fun t =>
    framePairing μ F hN (K.param t) hz
  set p₀ := polarCoordinates x₀
  set b₀ := centredPowerSums β
  have hι₀ : ι p₀ = x₀ := hι.self_of_nhds
  -- the section
  obtain ⟨σ, hσ, hσ'⟩ := exists_section_centredPowerSums hβ
  obtain ⟨ε, ψ, κ, hε, hψ₀, hκ, hψ⟩ := K.exists_section hg (k := r) (by omega) K.param_zero hC
    (z := frameCoordinate F hN z) (fun a i => hz.mdifferentiableAt_frameCoordinate a i)
    (fun a i => hz.frameCoordinate_mark a i) (fun a i => hz.curveDeriv_frameCoordinate_ne_zero a i)
    (m := N) (fun i j hj => (hz.continuousOn_frameCoordinate i hj).continuousAt
      ((isOpen_lt F.paramEquiv.continuous.norm continuous_const).mem_nhds (by simp))) hμN hc hf
  set q : (Fin (r - 1) → ℂ) → Fin r → ℂ := fun b => ε⁻¹ • (σ b - β)
  have hq₀ : q b₀ = 0 := by
    change ε⁻¹ • (σ b₀ - β) = 0
    rw [show σ b₀ = β from hσ, sub_self, smul_zero]
  have hqd : ∀ᶠ b in 𝓝 b₀, DifferentiableAt ℂ q b := hσ'.mono fun b hb =>
    (hb.1.sub_const β).const_smul ε⁻¹
  have hqt : Tendsto q (𝓝 b₀) (𝓝 0) := by
    have := hqd.self_of_nhds.continuousAt.tendsto
    rwa [hq₀] at this
  have hR : ∀ᶠ t in 𝓝 0, ContinuousAt R t := K.eventually_continuousAt_framePairing hz hμN
  -- the branch map on the kernels
  have hfst : Tendsto Prod.fst (𝓝 ((0 : Fin d → ℂ), p₀)) (𝓝 0) := continuous_fst.tendsto _
  have hsnd : Tendsto Prod.snd (𝓝 ((0 : Fin d → ℂ), p₀)) (𝓝 p₀) := continuous_snd.tendsto _
  have hΘι : ∀ t p, polarCoordinates (ι p) = p → R t p = 0 → Θ (t, ι p) =
      branchMap z (r - 1) (.mk (frameVector (k := k) F hN (K.param t) (ι p))) := fun t p hp h =>
    hΘb (t, ι p) (by rw [hp]; exact h)
  have hΘc : ∀ᶠ x in 𝓝 ((0 : Fin d → ℂ), p₀), ContinuousAt (fun x => Θ (x.1, ι x.2)) x := by
    have h1 : Tendsto (fun x : (Fin d → ℂ) × (∀ i, Fin (μ i) → ℂ) => (x.1, ι x.2)) (𝓝 (0, p₀))
        (𝓝 (0, x₀)) := by
      have := hι'.self_of_nhds.1.tendsto
      rw [hι₀] at this
      exact hfst.prodMk_nhds (this.comp hsnd)
    filter_upwards [h1.eventually hΘ, hsnd.eventually hι'] with x h2 h3
    exact ContinuousAt.comp (g := Θ) (f := fun x : (Fin d → ℂ) × (∀ i, Fin (μ i) → ℂ) =>
      (x.1, ι x.2)) h2 (continuousAt_fst.prodMk (h3.1.comp continuousAt_snd))
  have hD : ∀ t p, (∀ᶠ p in 𝓝 p, polarCoordinates (ι p) = p ∧ ∀ i, (ι p i).1 ≠ 0) → R t p = 0 →
      ∀ β' : Fin r → ℂ, Injective β' → Θ (t, ι p) = centredPowerSums β' →
      ∃ D : (∀ i, Fin (μ i) → ℂ) →L[ℂ] Fin (r - 1) → ℂ,
        HasFDerivWithinAt (fun p => Θ (t, ι p)) D {p | R t p = 0} p ∧
          ∀ v, R t v = 0 → D v = 0 → v = 0 := fun t p hp h β' hβ' h' => by
    have h1 := hΘι t p hp.self_of_nhds.1 h
    obtain ⟨D, h2, h3⟩ := exists_hasFDerivWithinAt_branchMap (k := k) hz hμ hμN hr hβ' hp h
      (h1.symm.trans h')
    refine ⟨D, h2.congr_of_eventuallyEq ?_ h1, h3⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hp] with p' h4 h5
    exact hΘι t p' h5.1 h4
  -- the degree in terms of the coefficients
  have key : HasDegreeOneAt (fun x : (Fin d → ℂ) × (∀ i, Fin (μ i) → ℂ) =>
      (R x.1 x.2, Θ (x.1, ι x.2) - b₀)) (0, p₀) := by
    obtain ⟨D, hD₁, hD₂⟩ := hD 0 p₀ (hι'.mono fun p h => h.2) h0 β hβ (by rw [hι₀]; exact hb)
    refine hasDegreeOneAt_of_kernel (R := R) (Φ := fun x => Θ (x.1, ι x.2)) (b₀ := b₀)
      (ψ := fun b => ψ (q b)) (κ := fun b => κ (q b)) ?_ hR (surjective_framePairing hz hC hμg) h0
      hΘc (by rw [hι₀]; exact hb) ?_ hD₁ hD₂ ?_ (by rw [hq₀, hψ₀]) (hκ.comp hqt) ?_
    · have h1 : finrank ℂ (∀ i, Fin (μ i) → ℂ) = ∑ i, μ i := by
        simp only [finrank_pi_fintype, finrank_self, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, mul_one]
      rw [h1, finrank_fin_fun, finrank_fin_fun, finrank_fin_fun]
      omega
    · have h1 : Tendsto (fun x : (Fin d → ℂ) × (∀ i, Fin (μ i) → ℂ) => Θ (x.1, ι x.2)) (𝓝 (0, p₀))
          (𝓝 b₀) := by
        have := hΘc.self_of_nhds.tendsto
        rwa [show Θ ((0, p₀).1, ι (0, p₀).2) = b₀ by rw [hι₀]; exact hb] at this
      filter_upwards [hsnd.eventually (eventually_eventually_nhds.2 hι'), h1.eventually hσ']
        with x h2 h3 h4
      obtain ⟨D, h5, -⟩ := hD x.1 x.2 (h2.mono fun p h => h.2) h4 _ h3.2.1 h3.2.2.symm
      exact h5.differentiableWithinAt
    · filter_upwards [hqt.eventually hψ, hqd] with b h1 h2
      exact h1.1.comp b h2
    · filter_upwards [hqt.eventually hψ, hσ', (hκ.comp hqt).eventually hι'] with b
        ⟨_, _, h1, Φ, x', h2, h3, h4⟩ h5 h6
      have h7 : R (ψ (q b)) (κ (q b)) = 0 := (framePairing_eq_zero_iff hz _).2 ⟨Φ, h3⟩
      refine ⟨h7, (hΘι _ _ h6.2.1 h7).trans ((branchMap_frameVector hz hμ hμN h1 h6.2.2
        (h6.2.1.symm ▸ h3) h2).trans (Eq.trans (congrArg _ (funext fun j => ?_)) h5.2.2))⟩
      rw [h4, hcβ]
      simp [q, hε]
  -- the vectors instead of the coefficients
  obtain ⟨M, hM⟩ := exists_hasStrictFDerivAt_polarCoordinates hμ hx₀
  set G : (Fin d → ℂ) × (∀ i, ℂ × (Fin (μ i - 1) → ℂ)) → (Fin d → ℂ) × (∀ i, Fin (μ i) → ℂ) :=
    fun q => (q.1, polarCoordinates q.2)
  have hGc : Continuous G := continuous_fst.prodMk (continuous_polarCoordinates.comp continuous_snd)
  set M' := (ContinuousLinearEquiv.refl ℂ (Fin d → ℂ)).prodCongr M
  have hG : HasFDerivAt G (M' : _ →L[ℂ] _) (0, x₀) := hasFDerivAt_fst.prodMk
    (HasFDerivAt.comp (f := Prod.snd) ((0 : Fin d → ℂ), x₀) hM.hasFDerivAt hasFDerivAt_snd)
  have hRc : ∀ᶠ x in 𝓝 ((0 : Fin d → ℂ), p₀), ContinuousAt
      (fun x : (Fin d → ℂ) × (∀ i, Fin (μ i) → ℂ) => R x.1 x.2) x :=
    (hfst.eventually hR).mono fun x hx => (hx.comp continuousAt_fst).clm_apply continuousAt_snd
  have hGt : Tendsto G (𝓝 (0, x₀)) (𝓝 (0, p₀)) := hGc.tendsto _
  refine (HasDegreeOneAt.comp_hasFDerivAt (g := G) (y := (0, x₀)) key ?_ hG
    (Eventually.of_forall fun _ => hGc.continuousAt)).congr_snd ?_ ?_ ?_ ?_
  · filter_upwards [hRc, hΘc] with x h1 h2
    exact h1.prodMk (h2.sub continuousAt_const)
  · exact (hGt.eventually hRc).mono fun q hq => hq.comp hGc.continuousAt
  · exact (hGt.eventually hΘc).mono fun q hq => (hq.comp hGc.continuousAt).sub continuousAt_const
  · exact hΘ.mono fun q hq => hq.sub continuousAt_const
  · filter_upwards [(continuous_snd.tendsto ((0 : Fin d → ℂ), x₀)).eventually hι] with q hq _
    simp only [G, hq]

open CurveBundle in
/-- **The solutions of the branch equation are regular zeros.** -/
theorem isRegularZero_shift (hg : 2 < 2 * g + n) (hz : IsMarkCoordinates (N + 1) z)
    (hμ : ∀ i, 0 < μ i) (hμN : ∀ i, μ i ≤ N) (hμg : 2 * g < 2 + ∑ i, μ i)
    (hr : r + 2 = 2 * g + n + ∑ i, μ i) {v s m : ℕ}
    (e₀ : Fin v ≃ Σ i : Fin n, Unit ⊕ Fin (μ i - 1)) (e : Fin s ≃ Fin g ⊕ Fin (r - 1))
    {w : Fin (r - 1) → ℕ} (hw : ∀ _i, 0 < _) (hw' : ∀ _i, 0 < _)
    {hf : ∀ (C C') (e) (he : IsNodalIso C C' e) (v), polarForm hz C'
      (((polarBundle g μ k).reindex e₀).map e he v) =
        ((hodgeBundle g n).dual.power m).map e he (polarForm hz C v)}
    {Φ : ((polarBundle g μ k).reindex e₀).Total → Fin (r - 1) → ℂ} (hΦ : Continuous Φ)
    (hΦb : ∀ C (v : (polarBundle g μ k).fibre C), polarForm hz C v = 0 →
      Φ (.mk v) = branchMap z (r - 1) (.mk v))
    {β : Fin r → ℂ} (hβ : Injective β) {b : Fin (r - 1) → ℂ} (hb : centredPowerSums β = b)
    {x : ((polarBundle g μ k).reindex e₀).Total}
    (hx : Total.map _ hf x ∈ range ((hodgeBundle g n).dual.power m).zeroSection) (hxb : Φ x = b) :
    (((polarBundle g μ k).reindex e₀).orbibundle hw hg).IsRegularZero
      (((((hodgeBundle g n).dual.power m).sum (trivial g n w)).reindex e).orbibundle hw' hg)
      (Total.shift w e _ hf Φ b) x := by
  subst hb
  obtain ⟨b, y, rfl⟩ := CurveBundle.exists_ofChart _ hg x
  let V := (polarBundle g μ k).reindex e₀
  let W := (((hodgeBundle g n).dual.power m).sum (trivial g n w)).reindex e
  let K := curveChart hg b
  let L : (Fin (3 * g + n - 3) → ℂ) × (Fin v → ℂ) → Fin s → ℂ := fun q =>
    W.frame K.discs K.normalises (K.param q.1) (polarForm hz _ ((V.frame K.discs K.normalises
      (K.param q.1)).symm q.2), Φ (V.ofChart K q) - centredPowerSums β)
  -- the two parts of the values
  let A : (Fin s → ℂ) ≃L[ℂ] (Fin g → ℂ) × (Fin (r - 1) → ℂ) := (LinearEquiv.funCongrLeft ℂ ℂ e.symm
    ≪≫ₗ LinearEquiv.sumArrowLequivProdArrow (Fin g) (Fin (r - 1)) ℂ ℂ).toContinuousLinearEquiv
  have hA : ∀ q, A (L q) =
      (framePairing μ K.discs K.normalises (K.param q.1) hz (polarCoordinates (sortByMarks e₀ q.2)),
        Φ (V.ofChart K q) - centredPowerSums β) := fun q => by
    rw [← frame_polarForm (k := k) hz hμ]
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · exact congrArg (Sum.elim _ _) (e.apply_symm_apply (.inl i))
    · exact congrArg (Sum.elim _ _) (e.apply_symm_apply (.inr i))
  have h0 : (0 : Fin (3 * g + n - 3) → ℂ) ∈ V.chartBase K :=
    ⟨(curveAtlas hg b).zero_mem, by rw [K.param_zero]; exact V.zero_mem_domain _ _⟩
  have hV : ∀ᶠ q in 𝓝 ((0 : Fin (3 * g + n - 3) → ℂ), y),
      ContinuousAt (fun q => Φ (V.ofChart K q)) q := by
    have hopen := (V.isOpen_chartBase K).prod (isOpen_univ (X := Fin v → ℂ))
    filter_upwards [hopen.mem_nhds ⟨h0, mem_univ y⟩] with q hq
    exact hΦ.continuousAt.comp ((V.continuousOn_ofChart K).continuousAt (hopen.mem_nhds hq))
  have hAc : ∀ᶠ q in 𝓝 ((0 : Fin (3 * g + n - 3) → ℂ), y), ContinuousAt (fun q => A (L q)) q := by
    rw [funext hA]
    filter_upwards [hV, (continuous_fst.tendsto ((0 : Fin (3 * g + n - 3) → ℂ), y)).eventually
      (K.eventually_continuousAt_framePairing hz hμN)] with q h1 h2
    exact ((h2.comp continuousAt_fst).clm_apply ((continuous_polarCoordinates.comp
      ((sortByMarks e₀).continuous.comp continuous_snd)).continuousAt)).prodMk
        (h1.sub continuousAt_const)
  refine V.isRegularZero_of_frame W hw hw' hg b (L := L)
    (Ψ := Total.shift w e (fun C v => polarForm hz C v) hf Φ (centredPowerSums β)) ?_ ?_
    (Eventually.of_forall fun q => congrArg (Total.mk (V := W))
      (LinearEquiv.symm_apply_apply (W.frame K.discs K.normalises (K.param q.1)) _).symm)
  · refine hAc.mono fun q hq => ?_
    have h1 := A.symm.continuous.continuousAt.comp hq
    simpa only [Function.comp_def, A.symm_apply_apply] using h1
  -- the vectors sorted by the marks
  have hfr : ∀ t (x : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)),
      framePairing μ K.discs K.normalises (K.param t) hz (polarCoordinates x) = 0 ↔
        polarForm hz _ (frameVector (k := k) K.discs K.normalises (K.param t) x) = 0 :=
    fun t x => by rw [← frame_polarForm (k := k) hz hμ, LinearEquiv.map_eq_zero_iff]
  let E := (ContinuousLinearEquiv.refl ℂ (Fin (3 * g + n - 3) → ℂ)).prodCongr (sortByMarks e₀)
  have hE : ∀ q, E.symm (E q) = q := E.symm_apply_apply
  have key := K.hasDegreeOneAt_branchMap (k := k) hg (by omega) hz hμ hμN hμg hr hβ
    (x₀ := sortByMarks e₀ y) (Θ := fun q => Φ (V.ofChart K (E.symm q))) ?_ (fun q hq => ?_)
    ((hfr _ _).2 ((Total.mk_mem_range_zeroSection (V := (hodgeBundle g n).dual.power m)).1 hx))
    ((congrArg (fun q => Φ (V.ofChart K q)) (hE (0, y))).trans hxb)
  · refine HasDegreeOneAt.of_comp A ?_
    rw [funext hA]
    have h1 := HasDegreeOneAt.comp_linear E (x := (0, y)) key
    simp only [hE] at h1
    exact h1
  · have h1 : Tendsto E.symm (𝓝 (0, sortByMarks e₀ y)) (𝓝 (0, y)) := by
      have := E.symm.continuous.tendsto (E (0, y))
      rwa [hE] at this
    exact (h1.eventually hV).mono fun q hq => hq.comp E.symm.continuous.continuousAt
  · refine Eq.trans (congrArg (fun x => Φ (Total.mk (V := V) (frameVector (k := k) K.discs
      K.normalises (K.param q.1) x))) ((sortByMarks e₀).apply_symm_apply q.2)) ?_
    exact hΦb _ _ ((hfr _ _).1 hq)

end GromovWitten
