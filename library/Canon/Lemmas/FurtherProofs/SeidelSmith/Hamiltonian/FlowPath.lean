/-
Hamiltonian isotopies of exact Lagrangian submanifolds are paths of such submanifolds.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.ExactPath
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.ExactPath
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.Flow

/-!
# The path of a Hamiltonian isotopy

The flow of a Hamiltonian with compact support moves a compact exact Lagrangian submanifold of a
regular fibre through such submanifolds.

## Main results

* `SeidelSmith.IsRegularFibre.exists_isCutoffFlow`: the flow is the restriction of a smooth one.
* `SeidelSmith.IsRegularFibre.exists_primitive_flow`: the change of the Liouville form.
* `SeidelSmith.IsRegularFibre.exists_isExactPath`: the path.
-/

open EmbeddedKahler Function Set Topology FurtherTheory.SymplecticKhovanov
open scoped ContDiff InnerProductSpace

noncomputable section

namespace SeidelSmith.IsRegularFibre

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {G : E → W} {Y : Set E} (h : IsRegularFibre G Y)
include h

/-- The flow of a Hamiltonian with compact support is on the fibre that of a field that is cut off,
which is smooth in all variables. -/
theorem exists_isCutoffFlow {H₀ : ℝ → E → ℝ} {Φ : ℝ → E → E} (hΦ : IsHamiltonianFlow Y H₀ Φ) :
    ∃ (H : ℝ → E → ℝ) (χ : E → ℝ) (Θ : ℝ → ℝ → E → E), ContDiff ℝ ∞ (uncurry H) ∧
      IsCutoffFlow G H χ Θ ∧ IsExactHamiltonianIsotopy Y H (Θ 0) ∧
      ∀ y ∈ Y, ∀ s ∈ Icc (0 : ℝ) 1, Φ s y = Θ 0 s y := by
  obtain ⟨H, hH, hΦ⟩ := hΦ.exists_contDiff
  obtain ⟨K, hKY, hK, h0⟩ := hΦ.hasCompactlySupportedPath
  replace hΦ := hΦ.toIsExactHamiltonianIsotopy
  obtain ⟨χ, hχ, hχc, hχs, hχ1⟩ := exists_cutoff h.isOpen_regular hK fun y hy =>
    h.surjective y (hKY hy)
  obtain ⟨Θ, -, hΘ⟩ := h.exists_cutoffFlow (P := ℝ) (H := fun _ => H)
    (hH.comp contDiff_snd) hχ hχc hχs
  have hΘH : IsExactHamiltonianIsotopy Y H (Θ 0 0) :=
    h.isExactHamiltonianIsotopy_cutoffFlow hH (hΘ 0) fun s hs z hz => by
      by_cases hzK : z ∈ K
      · exact .inl (hχ1.self_of_nhdsSet z hzK)
      · refine .inr ?_
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds hzK)] with z' hz' hz''
        exact h0 s hs z' hz' hz''
  refine ⟨H, χ, Θ 0, hH, hΘ 0, hΘH, fun y hy => ?_⟩
  have h1 : ∀ {Φ : ℝ → E → E}, IsExactHamiltonianIsotopy Y H Φ → ∀ s ∈ Icc (0 : ℝ) 1, Φ s y ∈ Y ∧
      HasDerivWithinAt (fun r => Φ r y) ((1 : ℝ) • hamiltonianField G (Φ s y)
        (fderiv ℝ (H s) (Φ s y))) (Icc 0 1) s := fun hΦ s hs => by
    rw [one_smul]
    exact ⟨(hΦ.bijOn s hs).mapsTo hy, h.hasDerivWithinAt_flow hH hΦ hy hs⟩
  exact h.eqOn_of_isSolution hH (χ := fun _ => 1) contDiff_const (h1 hΦ) (h1 hΘH)
    ((hΦ.map_zero y hy).trans (hΘH.map_zero y hy).symm)

/-- The Liouville form changes under a Hamiltonian flow by the differentials of functions that
depend smoothly on the time. -/
theorem exists_primitive_flow {H : ℝ → E → ℝ} (hH : ContDiff ℝ ∞ (uncurry H)) {χ : E → ℝ}
    {Θ : ℝ → ℝ → E → E} (hΘ : IsCutoffFlow G H χ Θ) (hΘH : IsExactHamiltonianIsotopy Y H (Θ 0)) :
    ∃ K : ℝ → E → ℝ, ContDiff ℝ ∞ (uncurry K) ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Y, ∀ v ∈ tangent Y y,
      liouvilleForm (Θ 0 s y) (fderiv ℝ (Θ 0 s) y v) - liouvilleForm y v = fderiv ℝ (K s) y v := by
  have hΘ0 : ContDiff ℝ ∞ (uncurry (Θ 0)) := hΘ.contDiff.comp (contDiff_prodMk_right 0)
  let u : (ℝ × E) × ℝ → E := fun p => Θ 0 (p.1.1 * p.2) p.1.2
  let κ : (ℝ × E) × ℝ → ℝ := fun p => p.1.1 * H (p.1.1 * p.2) (u p)
  have hm : ContDiff ℝ ∞ fun p : (ℝ × E) × ℝ => p.1.1 * p.2 :=
    (contDiff_fst.comp contDiff_fst).mul contDiff_snd
  have hu : ContDiff ℝ ∞ u := hΘ0.comp (hm.prodMk (contDiff_snd.comp contDiff_fst))
  have hκ : ContDiff ℝ ∞ κ :=
    (contDiff_fst.comp contDiff_fst).mul (hH.comp (hm.prodMk hu))
  have hg : ContDiff ℝ ∞ fun p => (⟪u p, fderiv ℝ u p (0, 1)⟫_ℂ).im / 2 + κ p :=
    ((((imInner E).contDiff.comp hu).clm_apply ((hu.fderiv_right (m := ∞) (by simp)).clm_apply
      contDiff_const)).div_const 2).add hκ
  have hI : ContDiff ℝ ∞ fun q => ∫ t in (0 : ℝ)..1,
      ((⟪u (q, t), fderiv ℝ u (q, t) (0, 1)⟫_ℂ).im / 2 + κ (q, t)) :=
    contDiff_iff_contDiffAt.2 fun q =>
      FurtherTheory.Faithful.contDiffAt_integral fun t _ => hg.contDiffAt
  refine ⟨fun s y => ∫ t in (0 : ℝ)..1, ((⟪u ((s, y), t), fderiv ℝ u ((s, y), t) (0, 1)⟫_ℂ).im / 2 +
    κ ((s, y), t)), hI, fun s hs y hy v hv => ?_⟩
  have hud := hu.differentiable (by simp)
  have hΘd := differentiable_of_uncurry hΘ0
  have huv : ∀ t, fderiv ℝ u ((s, y), t) ((0, v), 0) = fderiv ℝ (Θ 0 (s * t)) y v := fun t => by
    rw [FurtherTheory.Faithful.fderiv_left (hud _)]
    exact (fderiv_section (F := fun q => u (q, t))
      (DifferentiableAt.comp (g := u) (s, y) (hud _) (by fun_prop)) v).symm
  have hyv : fderiv ℂ G y v = 0 := (h.mem_tangent_iff hy).1 hv
  have h1 := liouville_sub_eq_fderiv_integral (u := u) (k := κ) (p := (s, y)) (w := (0, v))
    (fun t _ => hu.contDiffAt) (fun t _ => hκ.contDiffAt) fun t ht => by
      have hst : s * t ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hs.1 ht.1, mul_le_one₀ hs.2 ht.1 ht.2⟩
      -- the velocity
      have h1 : fderiv ℝ u ((s, y), t) (0, 1) =
          s • hamiltonianField G (Θ 0 (s * t) y) (fderiv ℝ (H (s * t)) (Θ 0 (s * t) y)) := by
        have hpath : HasDerivAt (fun r : ℝ => ((s, y), r)) ((0 : ℝ × E), (1 : ℝ)) t :=
          (hasDerivAt_const t (s, y)).prodMk (hasDerivAt_id t)
        have h2 := (hΘ.hasDerivAt 0 (s * t) y).scomp t ((hasDerivAt_id t).const_mul s)
        rw [(uniqueDiffOn_Icc zero_lt_one _ hst).eq_deriv _
          (hΘ.hasDerivAt 0 (s * t) y).hasDerivWithinAt (h.hasDerivWithinAt_flow hH hΘH hy hst),
          mul_one] at h2
        exact ((hud _).hasFDerivAt.comp_hasDerivAt t hpath).unique h2
      -- moved tangent vectors are tangent
      have h2 : fderiv ℂ G (Θ 0 (s * t) y) (fderiv ℝ (Θ 0 (s * t)) y v) = 0 :=
        h.fderiv_map_eq_zero h (hΘd _ y)
          (eventually_nhdsWithin_of_forall fun z hz => (hΘH.bijOn _ hst).mapsTo hz) hy hyv
      have h3 : DifferentiableAt ℝ (H (s * t)) (Θ 0 (s * t) y) :=
        differentiable_of_uncurry hH _ _
      rw [h1, huv, ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, Complex.im_ofReal_mul,
        im_inner_hamiltonianField h2,
        FurtherTheory.Faithful.fderiv_left (hκ.differentiable (by simp) _)]
      have h4 := fderiv_section (F := fun q => κ (q, t)) (DifferentiableAt.comp (g := κ) (s, y)
        (hκ.differentiable (by simp) _) (by fun_prop)) v
      refine Eq.trans ?_ h4
      exact (congrArg (fun T : E →L[ℝ] ℝ => T v)
        ((h3.hasFDerivAt.comp y (hΘd _ y).hasFDerivAt).const_mul s).fderiv).symm
  rw [huv, huv, ← fderiv_section (hI.differentiable (by simp) _)] at h1
  rw [← h1]
  have h2 : Θ 0 0 = id := funext fun z => hΘ.self 0 z
  simp [u, liouvilleForm, symplecticForm, h2]

/-- **Hamiltonian isotopies are exact.**  A subset that is isotopic to a compact exact Lagrangian
submanifold is the end of a path of such submanifolds. -/
theorem exists_isExactPath {d : ℕ} {L L' : Set E} (hL : IsCompact L)
    (hLd : HigherBord.IsSubmanifold d L) {k : E → ℝ} (hk : ContDiff ℝ ∞ k)
    (hθ : ∀ y ∈ L, ∀ v ∈ tangent L y, fderiv ℝ k y v = liouvilleForm y v)
    (hLL' : AreHamiltonianIsotopic Y L L') :
    ∃ f, IsExactPath d (fun _ => Y) L f ∧ f 1 '' L = L' := by
  obtain ⟨hLY, H, Φ, hΦ, rfl⟩ := hLL'
  obtain ⟨H, χ, Θ, hH, hΘ, hΘH, hΦΘ⟩ := h.exists_isCutoffFlow hΦ
  obtain ⟨K, hK, hKθ⟩ := h.exists_primitive_flow hH hΘ hΘH
  refine ⟨Θ 0, ⟨hL, hLd, hΘ.contDiff.comp (contDiff_prodMk_right 0), fun y _ => hΘ.self 0 y,
    fun r hr y hy => (hΘH.bijOn r hr).mapsTo (hLY hy), fun r hr => (hΘH.bijOn r hr).injOn.mono hLY,
    fun r _ y _ v _ hv => ?_, fun s y => k y + K s y, (hk.comp contDiff_snd).add hK,
    fun r hr y hy v hv => ?_⟩,
    image_congr fun y hy => (hΦΘ y (hLY hy) 1 (right_mem_Icc.2 zero_le_one)).symm⟩
  · have h1 : (fun z => Θ r 0 (Θ 0 r z)) = id := funext fun z => by rw [hΘ.trans, hΘ.self, id]
    have h2 : ∀ s t, Differentiable ℝ (Θ s t) := fun s t => (hΘ.contDiff.comp
      (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).differentiable (by simp)
    have h3 := congrArg (fun T : E →L[ℝ] E => T v) (fderiv_fun_comp y (h2 r 0 _) (h2 0 r y))
    rw [h1, fderiv_id] at h3
    simpa [hv] using h3
  · rw [fderiv_fun_add (hk.differentiable (by simp) y) (differentiable_of_uncurry hK r y),
      add_apply, hθ y hy v hv,
      ← hKθ r hr y (hLY hy) v (Submodule.span_mono (tangentConeAt_mono hLY) hv)]
    ring

end SeidelSmith.IsRegularFibre
