/-
Smooth paths of maps that are exact near a compact set are Hamiltonian there.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.ExactPath
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.Flow

/-!
# Paths of maps that are exact on a compact set

Let `f r` be a smooth path of diffeomorphisms from a regular fibre to another one that pull the
Liouville form back to a fixed one-form plus differentials, at the points of a compact set `K` only.
Then a Hamiltonian flow of compact support carries `f 0 y` to `f r y`, for `y` in `K`.

## Main results

* `SeidelSmith.IsRegularFibre.exists_flow_of_exact_on`
-/

open EmbeddedKahler Function Set Topology
open scoped ContDiff InnerProductSpace

noncomputable section

namespace SeidelSmith.IsRegularFibre

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {W W' : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup W'] [NormedSpace ℂ W'] [FiniteDimensional ℂ W']
  {G : E → W} {Y : Set E} {G' : E → W'} {Y' : Set E}

/-- **Paths of maps that are exact on a compact set are Hamiltonian there.** -/
theorem exists_flow_of_exact_on (h : IsRegularFibre G Y) (h' : IsRegularFibre G' Y')
    {f g : ℝ → E → E} {κ : ℝ → E → ℝ} (hf : ContDiff ℝ ∞ (uncurry f))
    (hg : ContDiff ℝ ∞ (uncurry g)) (hκ : ContDiff ℝ ∞ (uncurry κ)) (hgf : ∀ r y, g r (f r y) = y)
    (hfg : ∀ r y, f r (g r y) = y) (hfY : ∀ r ∈ Icc (0 : ℝ) 1, MapsTo (f r) Y Y')
    (hgY : ∀ r ∈ Icc (0 : ℝ) 1, MapsTo (g r) Y' Y) {K : Set E} (hK : IsCompact K) (hKY : K ⊆ Y)
    {c : E → E → ℝ} (hθ : ∀ r ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, ∀ v, fderiv ℂ G y v = 0 →
      liouvilleForm (f r y) (fderiv ℝ (f r) y v) - c y v = fderiv ℝ (κ r) y v) :
    ∃ (H : ℝ → E → ℝ) (Θ : ℝ → E → E), IsHamiltonianFlow Y' H Θ ∧
      ∀ y ∈ K, ∀ r ∈ Icc (0 : ℝ) 1, Θ r (f 0 y) = f r y := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hF1 := hf.fderiv_right (m := ∞) (by simp)
  have hκ1 := hκ.fderiv_right (m := ∞) (by simp)
  have hfd := hf.differentiable (by simp)
  have hgd : ∀ r, Differentiable ℝ (g r) := fun r =>
    (hg.comp (contDiff_prodMk_right r)).differentiable (by simp)
  have hfr : ∀ r, Differentiable ℝ (f r) := fun r =>
    (hf.comp (contDiff_prodMk_right r)).differentiable (by simp)
  -- the Hamiltonian
  let ψ : ℝ × E → ℝ := fun q => fderiv ℝ (uncurry κ) q (1, 0) -
    (⟪uncurry f q, fderiv ℝ (uncurry f) q (1, 0)⟫_ℂ).im / 2
  have hψ : ContDiff ℝ ∞ ψ := (hκ1.clm_apply contDiff_const).sub
    ((((imInner E).contDiff.comp hf).clm_apply (hF1.clm_apply contDiff_const)).div_const 2)
  let H : ℝ → E → ℝ := fun r z => ψ (r, g r z)
  have hH : ContDiff ℝ ∞ (uncurry H) := hψ.comp (contDiff_fst.prodMk hg)
  have hvel : ∀ y ∈ K, ∀ r ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s => f s y)
      (hamiltonianField G' (f r y) (fderiv ℝ (H r) (f r y))) (Icc 0 1) r := by
    intro y hy r hr
    have hpath : HasDerivAt (fun s : ℝ => (s, y)) ((1 : ℝ), (0 : E)) r :=
      (hasDerivAt_id r).prodMk (hasDerivAt_const r y)
    have hV : HasDerivAt (fun s => f s y) (fderiv ℝ (uncurry f) (r, y) (1, 0)) r :=
      HasFDerivAt.comp_hasDerivAt_of_eq r (hfd (r, y)).hasFDerivAt hpath rfl
    refine hV.hasDerivWithinAt.congr_deriv (eq_hamiltonianField
      (h'.fderiv_velocity hr hV.hasDerivWithinAt fun s hs => hfY s hs (hKY hy)) fun w' hw' => ?_)
    -- the vector that is moved to `w'`
    set w := fderiv ℝ (g r) (f r y) w' with hw
    have hwT : fderiv ℂ G y w = 0 := by
      have h1 := h'.fderiv_map_eq_zero h (hgd r (f r y))
        (eventually_nhdsWithin_of_forall (hgY r hr)) (hfY r hr (hKY hy)) hw'
      rwa [hgf] at h1
    have hFw : fderiv ℝ (uncurry f) (r, y) (0, w) = w' := by
      rw [← fderiv_section (hfd _)]
      have h1 := congrArg (fun T : E →L[ℝ] E => T w')
        (fderiv_fun_comp (f r y) (hfr r (g r (f r y))) (hgd r (f r y)))
      simp only [hfg, hgf, fderiv_fun_id] at h1
      exact h1.symm
    have h1 := im_inner_velocity hf hκ (x := y) (w := w) (c := c y w) (fun s hs => by
      have h2 := hθ s hs y hy w hwT
      rw [← fderiv_section (hfd _), ← fderiv_section (hκ.differentiable (by simp) _)]
      exact h2) hr
    rw [hFw] at h1
    refine h1.trans ?_
    have h2 := congrArg (fun T : E →L[ℝ] ℝ => T w') (fderiv_fun_comp (f r y)
      ((hψ.comp (contDiff_prodMk_right r)).differentiable (by simp) (g r (f r y))) (hgd r (f r y)))
    rw [hgf] at h2
    exact h2.symm
  -- it is cut off
  obtain ⟨χ, hχ, hχc, -, hχ1⟩ := exists_cutoff isOpen_univ
    ((isCompact_Icc.prod hK).image hf.continuous) (subset_univ _)
  have hH' : ContDiff ℝ ∞ fun p : ℝ × ℝ × E => χ p.2.2 * H p.2.1 p.2.2 :=
    (hχ.comp (contDiff_snd.comp contDiff_snd)).mul (hH.comp contDiff_snd)
  obtain ⟨Φ, -, hΦ⟩ := h'.exists_family_isHamiltonianFlow (P := ℝ)
    (H := fun _ s y => χ y * H s y) hH' (hχc.isCompact.inter_right h'.isClosed) inter_subset_right
    fun _ s _ y hy hyK => by
      rw [image_eq_zero_of_notMem_tsupport fun hy' => hyK ⟨hy', hy⟩, zero_mul]
  have hH0 : ContDiff ℝ ∞ (uncurry fun s y => χ y * H s y) :=
    hH'.comp (contDiff_prodMk_right (0 : ℝ))
  refine ⟨_, Φ 0, hΦ 0, fun y hy => ?_⟩
  have hy0 := hfY 0 h0 (hKY hy)
  refine h'.eqOn_of_isSolution hH0 (χ := fun _ => 1) contDiff_const (fun s hs => ?_)
    (fun s hs => ?_) ((hΦ 0).map_zero _ hy0)
  · rw [one_smul]
    exact ⟨((hΦ 0).bijOn s hs).mapsTo hy0,
      h'.hasDerivWithinAt_flow hH0 (hΦ 0).toIsExactHamiltonianIsotopy hy0 hs⟩
  · have h1 : (fun z => χ z * H s z) =ᶠ[𝓝 (f s y)] H s := by
      filter_upwards [hχ1.filter_mono (nhds_le_nhdsSet
        (mem_image_of_mem (uncurry f) (mk_mem_prod hs hy)))] with z hz
      rw [hz, one_mul]
    rw [one_smul, h1.fderiv_eq]
    exact ⟨hfY s hs (hKY hy), hvel y hy s hs⟩

end SeidelSmith.IsRegularFibre
