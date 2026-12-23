/-
Paths of exact Lagrangian submanifolds of a regular fibre are Hamiltonian isotopies.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.ExactPath
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.ExactPath
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.Jet
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.LeftInverse
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.Natural

/-!
# Exact isotopies

A path of compact exact Lagrangian submanifolds of a regular fibre is the motion of the first one
under the flow of a Hamiltonian with compact support.

## Main results

* `SeidelSmith.IsRegularFibre.exists_flow_of_isExactPath`: the flow.
-/

open EmbeddedKahler Function Set Topology FurtherTheory.SymplecticKhovanov
open scoped ContDiff InnerProductSpace

noncomputable section

namespace SeidelSmith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- **The Hamiltonian of an exact isotopy.**  If a compact submanifold moves and the Liouville form
stays exact on it, then the products of the velocity with all vectors are the derivatives of a
smooth function. -/
theorem exists_hamiltonian_of_isExactPath {d : ℕ} {F : ℝ → Set E} {L : Set E} {f : ℝ → E → E}
    (hf : IsExactPath d F L f) :
    ∃ H : ℝ × E → ℝ, ContDiff ℝ ∞ H ∧ ∀ r ∈ Icc (0 : ℝ) 1, ∀ x ∈ L, ∀ w,
      fderiv ℝ H (r, f r x) (0, w) = (⟪fderiv ℝ (uncurry f) (r, x) (1, 0), w⟫_ℂ).im := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  obtain ⟨k, hk, hθ⟩ := hf.exact
  have hF := hf.contDiff
  have hF1 := hF.fderiv_right (m := ∞) (by simp)
  have hFd := hF.differentiable (by simp)
  -- the points of the submanifold as functions of the moved ones
  obtain ⟨ρ, hρ, hρf⟩ := exists_leftInverse hf.isCompact hf.isSubmanifold
    (isClosed_Icc (a := (0 : ℝ)) (b := 1)) hF hf.injOn fun r hr x hx v hv h0 =>
      hf.injective_fderiv r hr x hx v (Submodule.subset_span hv)
        ((fderiv_section (hFd (r, x)) v).trans h0)
  let V : ℝ × E → E := fun p => fderiv ℝ (uncurry f) p (1, 0)
  have hV : ContDiff ℝ ∞ V := hF1.clm_apply contDiff_const
  let η : ℝ × E → ℝ := fun p => fderiv ℝ (uncurry k) p (1, 0) - (⟪uncurry f p, V p⟫_ℂ).im / 2
  have hη : ContDiff ℝ ∞ η := ((hk.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).sub
    ((((imInner E).contDiff.comp hF).clm_apply hV).div_const 2)
  have hZ : IsClosed ((fun p : ℝ × E => (p.1, uncurry f p)) '' (Icc 0 1 ×ˢ L)) :=
    ((isCompact_Icc.prod hf.isCompact).image (continuous_fst.prodMk hF.continuous)).isClosed
  refine (exists_contDiff_jet (ContinuousLinearMap.inr ℝ ℝ E) hZ (h := fun p => η (p.1, ρ p))
    (ξ := fun p => imInner E (V (p.1, ρ p))) ?_).imp fun H h => ⟨h.1, fun r hr x hx w => ?_⟩
  swap
  · have h1 := congrArg (fun T : E →L[ℝ] ℝ => T w) (h.2 (r, f r x) ⟨(r, x), ⟨hr, hx⟩, rfl⟩).2
    simp only [show ρ (r, f r x) = x from hρf r hr x hx] at h1
    exact h1
  rintro _ ⟨⟨r₀, x₀⟩, ⟨hr₀, hx₀⟩, rfl⟩
  obtain ⟨U, q, hU, hxU, hq, hqL, hq1⟩ := exists_retraction_of_isSubmanifold hf.isSubmanifold hx₀
  let σ : ℝ × E → ℝ × E := fun p => (p.1, q (ρ p))
  have hσ : ContDiffOn ℝ ∞ σ (ρ ⁻¹' U) :=
    contDiff_fst.contDiffOn.prodMk (hq.comp hρ.contDiffOn fun p hp => hp)
  refine ⟨ρ ⁻¹' U, fun p => η (σ p) + imInner E (V (σ p)) (p.2 - uncurry f (σ p)),
    hU.preimage hρ.continuous, ?_, ?_, ?_⟩
  · rw [mem_preimage]
    exact (hρf r₀ hr₀ x₀ hx₀).symm ▸ hxU
  · exact (hη.comp_contDiffOn hσ).add (((imInner E).contDiff.comp_contDiffOn
      (hV.comp_contDiffOn hσ)).clm_apply (contDiff_snd.contDiffOn.sub (hF.comp_contDiffOn hσ)))
  rintro _ ⟨hpU, ⟨⟨r, x⟩, ⟨hr, hx⟩, rfl⟩⟩
  have hρx : ρ (r, uncurry f (r, x)) = x := hρf r hr x hx
  have hσx : σ (r, uncurry f (r, x)) = (r, x) := by
    simp only [σ, hρx, hq1 x (hρx ▸ hpU) hx]
  refine ⟨by simp only [hσx, hρx, sub_self, map_zero, add_zero],
    ContinuousLinearMap.ext fun w => ?_⟩
  -- the retracted points move along the submanifold
  have hU' := (hU.preimage hρ.continuous).mem_nhds hpU
  have hqd : HasFDerivAt (fun p => q (ρ p)) _ (r, uncurry f (r, x)) :=
    (((hq.comp hρ.contDiffOn fun p hp => hp).contDiffAt hU').differentiableAt (by simp)).hasFDerivAt
  set u := fderiv ℝ (q ∘ ρ) (r, uncurry f (r, x)) (0, w) with hu
  have huL : u ∈ tangent L x := by
    have h1 := (hqd.hasFDerivWithinAt (s := ρ ⁻¹' U)).mapsTo_tangent_cone
      (show ((0, w) : ℝ × E) ∈ tangentConeAt ℝ (ρ ⁻¹' U) (r, uncurry f (r, x)) by
        rw [tangentConeAt_of_mem_nhds hU']
        exact mem_univ _)
    simp only [hρx, hq1 x (hρx ▸ hpU) hx] at h1
    refine Submodule.subset_span (tangentConeAt_mono ?_ h1)
    rintro _ ⟨p, hp, rfl⟩
    exact hqL hp
  have hσd : HasFDerivAt σ _ (r, uncurry f (r, x)) := hasFDerivAt_fst.prodMk hqd
  have h1 := (hη.differentiable (by simp) (σ (r, uncurry f (r, x)))).hasFDerivAt.comp _ hσd
  have h2 := (hV.differentiable (by simp) (σ (r, uncurry f (r, x)))).hasFDerivAt.comp _ hσd
  have h3 := (hFd (σ (r, uncurry f (r, x)))).hasFDerivAt.comp _ hσd
  have h4 := h1.add ((imInner E).hasFDerivAt_of_bilinear h2 (hasFDerivAt_snd.sub h3))
  have h5 := im_inner_velocity (x := x) (w := u) (c := 0) hF hk (fun s hs => by
    rw [sub_zero, ← fderiv_section (hFd (s, x)), ← fderiv_section (hk.differentiable (by simp) _)]
    exact hθ s hs x hx u huL) hr
  have h6 := h5.trans (fderiv_section (F := η) (hη.differentiable (by simp) (r, x)) u)
  refine (congrArg (fun T : ℝ × E →L[ℝ] ℝ => T (0, w)) h4.fderiv).trans ?_
  simp only [uncurry_apply_pair] at hσx hρx h6 hu
  simp [hσx, hρx, ← h6, ← hu, V]

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] {G : E → W}
  {Y : Set E} (h : IsRegularFibre G Y)
include h

/-- **Exact isotopies are Hamiltonian.**  A path of compact exact Lagrangian submanifolds of a
regular fibre is the motion of the first one under the flow of a Hamiltonian with compact
support. -/
theorem IsRegularFibre.exists_flow_of_isExactPath {d : ℕ} {L : Set E} {f : ℝ → E → E}
    (hf : IsExactPath d (fun _ => Y) L f) :
    ∃ (H : ℝ → E → ℝ) (Φ : ℝ → E → E), IsHamiltonianFlow Y H Φ ∧
      ∀ r ∈ Icc (0 : ℝ) 1, ∀ x ∈ L, Φ r x = f r x := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  obtain ⟨H, hH, hHf⟩ := exists_hamiltonian_of_isExactPath hf
  have hFd := hf.contDiff.differentiable (by simp)
  -- the function is cut off outside the moved submanifolds
  obtain ⟨χ, hχ, hχc, -, hχ1⟩ := exists_cutoff isOpen_univ
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hf.isCompact |>.image hf.contDiff.continuous)
    (subset_univ _)
  have hH' : ContDiff ℝ ∞ fun p : ℝ × ℝ × E => χ p.2.2 * H p.2 :=
    (hχ.comp (contDiff_snd.comp contDiff_snd)).mul (hH.comp contDiff_snd)
  have hKc : IsCompact (tsupport χ ∩ Y) := hχc.isCompact.inter_right h.isClosed
  have h0 : ∀ s, ∀ y ∈ Y, y ∉ tsupport χ ∩ Y → χ y * H (s, y) = 0 := fun s y hy hyK => by
    rw [image_eq_zero_of_notMem_tsupport fun hy' => hyK ⟨hy', hy⟩, zero_mul]
  obtain ⟨Φ, -, hΦ⟩ := h.exists_family_isHamiltonianFlow (P := ℝ)
    (H := fun _ s y => χ y * H (s, y)) hH' hKc inter_subset_right fun _ s _ => h0 s
  have hH0 : ContDiff ℝ ∞ (uncurry fun s y => χ y * H (s, y)) :=
    hH'.comp (contDiff_prodMk_right (0 : ℝ))
  refine ⟨fun s y => χ y * H (s, y), Φ 0, hΦ 0, fun r hr x hx => ?_⟩
  have hxY : x ∈ Y := hf.zero x hx ▸ hf.mapsTo 0 (left_mem_Icc.2 zero_le_one) hx
  refine h.eqOn_of_isSolution hH0 (χ := fun _ => 1) contDiff_const
    (f := fun s => Φ 0 s x) (g := fun s => f s x)
    (fun s hs => ⟨((hΦ 0).bijOn s hs).mapsTo hxY, ?_⟩) (fun s hs => ⟨hf.mapsTo s hs hx, ?_⟩)
    (((hΦ 0).map_zero x hxY).trans (hf.zero x hx).symm) hr
  · rw [one_smul]
    exact h.hasDerivWithinAt_flow hH0 (hΦ 0).toIsExactHamiltonianIsotopy hxY hs
  have hpath : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : E)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s x)
  have hvel : HasDerivWithinAt (fun s => f s x) (fderiv ℝ (uncurry f) (s, x) (1, 0)) (Icc 0 1) s :=
    HasDerivAt.hasDerivWithinAt (f := uncurry f ∘ fun s => (s, x))
      ((hFd (s, x)).hasFDerivAt.comp_hasDerivAt s hpath)
  have h1 : (fun z => χ z * H (s, z)) =ᶠ[𝓝 (f s x)] fun z => H (s, z) := by
    filter_upwards [hχ1.filter_mono (nhds_le_nhdsSet
      (mem_image_of_mem (uncurry f) (mk_mem_prod hs hx)))] with z hz
    rw [hz, one_mul]
  rw [one_smul, h1.fderiv_eq, ← eq_hamiltonianField
    (h.fderiv_velocity hs hvel fun r hr => hf.mapsTo r hr hx) fun w _ => ?_]
  · exact hvel
  · rw [fderiv_section (hH.differentiable (by simp) _), hHf s hs x hx]

/-- A path of compact exact Lagrangian submanifolds of a regular fibre joins isotopic ones. -/
theorem IsRegularFibre.areHamiltonianIsotopic_of_isExactPath {d : ℕ} {L : Set E} {f : ℝ → E → E}
    (hf : IsExactPath d (fun _ => Y) L f) : AreHamiltonianIsotopic Y L (f 1 '' L) := by
  obtain ⟨H, Φ, hΦ, h1⟩ := h.exists_flow_of_isExactPath hf
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  exact ⟨fun x hx => hf.zero x hx ▸ hf.mapsTo 0 h0 hx, H, Φ, hΦ,
    image_congr fun x hx => h1 1 (right_mem_Icc.2 zero_le_one) x hx⟩

end SeidelSmith
