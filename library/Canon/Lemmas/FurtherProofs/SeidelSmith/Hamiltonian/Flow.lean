/-
Existence and smoothness of Hamiltonian flows on regular fibres.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.AmbientHamiltonian
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.CutoffFlow
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.Tangent

/-!
# Hamiltonian flows on regular fibres

A Hamiltonian with compact support in a regular fibre has a flow, smooth in all variables and in
parameters.  Every Hamiltonian flow agrees near each point of the fibre with the flow of a field
that is cut off, hence is smooth.

## Main results

* `SeidelSmith.IsRegularFibre.exists_contDiff_hamiltonian`: the Hamiltonian may be taken smooth on
  the whole space.
* `SeidelSmith.IsRegularFibre.exists_family_isHamiltonianFlow`: existence.
* `SeidelSmith.IsRegularFibre.exists_eq_cutoffFlow`: the flow near a point.
-/

open EmbeddedKahler Function Set Topology
open scoped ContDiff InnerProductSpace

noncomputable section

namespace SeidelSmith.IsRegularFibre

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {G : E → W} {Y : Set E} (h : IsRegularFibre G Y)
include h

/-- **The Hamiltonian may be taken smooth on the whole space.** -/
theorem exists_contDiff_hamiltonian {H : ℝ → E → ℝ} {Φ : ℝ → E → E}
    (hΦ : IsExactHamiltonianIsotopy Y H Φ) : ∃ H' : ℝ → E → ℝ, ContDiff ℝ ∞ (uncurry H') ∧
      IsExactHamiltonianIsotopy Y H' Φ ∧ ∀ s, EqOn (H' s) (H s) Y := by
  obtain ⟨F, hF, hFH⟩ := h.exists_extension hΦ.contDiffOn
  exact ⟨curry F, hF, hΦ.congr hF.contDiffOn fun s _ => hFH s, hFH⟩

/-- The velocity of a Hamiltonian flow is the Hamiltonian field. -/
theorem hasDerivWithinAt_flow {H : ℝ → E → ℝ} {Φ : ℝ → E → E} (hH : ContDiff ℝ ∞ (uncurry H))
    (hΦ : IsExactHamiltonianIsotopy Y H Φ) {y : E} (hy : y ∈ Y) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun r => Φ r y) (hamiltonianField G (Φ s y) (fderiv ℝ (H s) (Φ s y)))
      (Icc 0 1) s := by
  obtain ⟨V, hV, hd, hw⟩ := hΦ.exists_velocity_of_contDiff hH hy hs
  have hsY : Φ s y ∈ Y := (hΦ.bijOn s hs).mapsTo hy
  rwa [← eq_hamiltonianField ((h.mem_tangent_iff hsY).1 hV) fun w hw' =>
    hw w ((h.mem_tangent_iff hsY).2 hw')]

omit [FiniteDimensional ℂ W] in
/-- A flow that preserves the levels maps the fibre to itself bijectively. -/
theorem bijOn_cutoffFlow {H : ℝ → E → ℝ} {χ : E → ℝ} {Θ : ℝ → ℝ → E → E}
    (hΘ : IsCutoffFlow G H χ Θ) (s t : ℝ) : BijOn (Θ s t) Y Y := by
  have hm : ∀ s t, MapsTo (Θ s t) Y Y := fun s t y hy => by
    rw [h.mem_iff, hΘ.map_eq]
    exact (h.mem_iff y).1 hy
  refine InvOn.bijOn (f' := Θ t s) ⟨fun y _ => ?_, fun y _ => ?_⟩ (hm s t) (hm t s)
  · rw [hΘ.trans, hΘ.self]
  · rw [hΘ.trans, hΘ.self]

/-- The flow of a field that is cut off is the Hamiltonian flow if the function vanishes on the
fibre near all points that are affected. -/
theorem isExactHamiltonianIsotopy_cutoffFlow {H : ℝ → E → ℝ} {χ : E → ℝ} {Θ : ℝ → ℝ → E → E}
    (hH : ContDiff ℝ ∞ (uncurry H)) (hΘ : IsCutoffFlow G H χ Θ)
    (hχ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Y, χ z = 1 ∨ ∀ᶠ z' in 𝓝[Y] z, H s z' = 0) :
    IsExactHamiltonianIsotopy Y H (Θ 0) := by
  refine .of_contDiff h.isSymplecticSubmanifold hH (fun y _ => hΘ.self 0 y)
    (fun s _ => h.bijOn_cutoffFlow hΘ 0 s) fun y hy s hs => ?_
  have hz : Θ 0 s y ∈ Y := (h.bijOn_cutoffFlow hΘ 0 s).mapsTo hy
  refine ⟨hamiltonianField G (Θ 0 s y) (fderiv ℝ (H s) (Θ 0 s y)),
    (h.mem_tangent_iff hz).2 fderiv_hamiltonianField, ?_, fun w hw =>
      im_inner_hamiltonianField ((h.mem_tangent_iff hz).1 hw)⟩
  refine (hΘ.hasDerivAt 0 s y).hasDerivWithinAt.congr_deriv ?_
  rcases hχ s hs _ hz with h1 | h1
  · rw [h1, one_smul]
  · rw [hamiltonianField_congr (ℓ' := 0) fun w hw => ?_, map_zero, smul_zero]
    have h2 := h.fderiv_apply_congr (F := H s) (F' := fun _ => (0 : ℝ))
      ((hH.comp (contDiff_prodMk_right s)).differentiable (by simp) _) (differentiableAt_const _) h1
      hz hw
    simpa using h2

/-- **Hamiltonian flows exist** for families of functions that vanish on the fibre outside one
compact set, and are smooth in all variables. -/
theorem exists_family_isHamiltonianFlow {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {H : P → ℝ → E → ℝ}
    (hH : ContDiff ℝ ∞ fun p : P × ℝ × E => H p.1 p.2.1 p.2.2) {K : Set E} (hK : IsCompact K)
    (hKY : K ⊆ Y) (h0 : ∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Y, y ∉ K → H a s y = 0) :
    ∃ Φ : P → ℝ → E → E, ContDiff ℝ ∞ (fun p : P × ℝ × E => Φ p.1 p.2.1 p.2.2) ∧
      ∀ a, IsHamiltonianFlow Y (H a) (Φ a) := by
  obtain ⟨χ, hχ, hχc, hχs, hχ1⟩ := exists_cutoff h.isOpen_regular hK fun y hy =>
    h.surjective y (hKY hy)
  obtain ⟨Θ, hΘ, hΘa⟩ := h.exists_cutoffFlow hH hχ hχc hχs
  refine ⟨fun a => Θ a 0, hΘ.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)),
    fun a => ⟨h.isExactHamiltonianIsotopy_cutoffFlow (hH.comp (contDiff_prodMk_right a)) (hΘa a)
      fun s hs z hz => ?_, K, hKY, hK, h0 a⟩⟩
  by_cases hzK : z ∈ K
  · exact .inl (hχ1.self_of_nhdsSet z hzK)
  · refine .inr ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds hzK)] with z' hz' hz''
    exact h0 a s hs z' hz' hz''

/-- Curves in the fibre that follow a Hamiltonian field, multiplied by a smooth function, are
determined by their start. -/
theorem eqOn_of_isSolution {H : ℝ → E → ℝ} (hH : ContDiff ℝ ∞ (uncurry H)) {χ : E → ℝ}
    (hχ : ContDiff ℝ ∞ χ) {f g : ℝ → E}
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, f s ∈ Y ∧ HasDerivWithinAt f
      (χ (f s) • hamiltonianField G (f s) (fderiv ℝ (H s) (f s))) (Icc 0 1) s)
    (hg : ∀ s ∈ Icc (0 : ℝ) 1, g s ∈ Y ∧ HasDerivWithinAt g
      (χ (g s) • hamiltonianField G (g s) (fderiv ℝ (H s) (g s))) (Icc 0 1) s)
    (h0 : f 0 = g 0) : EqOn f g (Icc 0 1) := by
  have hH' : ContDiff ℝ ∞ (uncurry fun p : ℝ × E => H p.1) :=
    hH.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  have hX : ContDiffOn ℝ ∞ (fun p : ℝ × E => χ p.2 • hamiltonianField G p.2
      (fderiv ℝ (H p.1) p.2)) (univ ×ˢ {y | Surjective (fderiv ℂ G y)}) :=
    (hχ.comp contDiff_snd).contDiffOn.smul
      ((h.contDiffOn_hamiltonianField_fderiv hH' contDiff_snd).mono fun p hp => hp.2)
  exact SeidelSmith.eqOn_of_isSolution h.isOpen_regular hX
    (fun s hs => ⟨h.surjective _ (hf s hs).1, (hf s hs).2⟩)
    (fun s hs => ⟨h.surjective _ (hg s hs).1, (hg s hs).2⟩) h0

/-- **Hamiltonian flows are smooth.**  Near each point of the fibre a Hamiltonian flow is that of
its field cut off outside a compact set. -/
theorem exists_eq_cutoffFlow {H : ℝ → E → ℝ} {Φ : ℝ → E → E} (hH : ContDiff ℝ ∞ (uncurry H))
    (hΦ : IsExactHamiltonianIsotopy Y H Φ) {y₀ : E} (hy₀ : y₀ ∈ Y) :
    ∃ (χ : E → ℝ) (Θ : ℝ → ℝ → E → E) (N V : Set E), IsCutoffFlow G H χ Θ ∧ IsOpen N ∧
      (∀ z ∈ N, χ z = 1) ∧ IsOpen V ∧ y₀ ∈ V ∧ (∀ y ∈ V, ∀ s ∈ Icc (0 : ℝ) 1, Θ 0 s y ∈ N) ∧
      ∀ y ∈ V, y ∈ Y → ∀ s ∈ Icc (0 : ℝ) 1, Φ s y = Θ 0 s y := by
  have hΦY : ∀ {y}, y ∈ Y → ∀ s ∈ Icc (0 : ℝ) 1, Φ s y ∈ Y := fun hy s hs =>
    (hΦ.bijOn s hs).mapsTo hy
  have hc : ContinuousOn (fun s => Φ s y₀) (Icc 0 1) := fun s hs =>
    (h.hasDerivWithinAt_flow hH hΦ hy₀ hs).continuousWithinAt
  obtain ⟨χ, hχ, hχc, hχs, hχ1⟩ := exists_cutoff h.isOpen_regular
    (isCompact_Icc.image_of_continuousOn hc) (image_subset_iff.2 fun s hs =>
      h.surjective _ (hΦY hy₀ s hs))
  obtain ⟨N, hN, hKN, hN1⟩ := eventually_nhdsSet_iff_exists.1 hχ1
  obtain ⟨Θ, -, hΘ⟩ := h.exists_cutoffFlow (P := ℝ) (H := fun _ => H) (hH.comp contDiff_snd) hχ hχc
    hχs
  replace hΘ := hΘ 0
  have hΘY : ∀ {y}, y ∈ Y → ∀ s, Θ 0 0 s y ∈ Y := fun hy s => (h.bijOn_cutoffFlow hΘ 0 s).mapsTo hy
  have h1 : EqOn (fun s => Φ s y₀) (fun s => Θ 0 0 s y₀) (Icc 0 1) := by
    refine h.eqOn_of_isSolution hH hχ (fun s hs => ⟨hΦY hy₀ s hs, ?_⟩)
      (fun s hs => ⟨hΘY hy₀ s, (hΘ.hasDerivAt 0 s y₀).hasDerivWithinAt⟩) ?_
    · rw [hN1 _ (hKN ⟨s, hs, rfl⟩), one_smul]
      exact h.hasDerivWithinAt_flow hH hΦ hy₀ hs
    · rw [hΘ.self, hΦ.map_zero y₀ hy₀]
  have h2 : ∀ᶠ y in 𝓝 y₀, ∀ s ∈ Icc (0 : ℝ) 1, Θ 0 0 s y ∈ N := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
    have h3 : Continuous fun p : E × ℝ => Θ 0 0 p.2 p.1 :=
      hΘ.contDiff.continuous.comp (by fun_prop : Continuous fun p : E × ℝ => ((0 : ℝ), p.2, p.1))
    exact h3.continuousAt.preimage_mem_nhds (hN.mem_nhds (by
      simp only [← h1 hs]
      exact hKN ⟨s, hs, rfl⟩))
  obtain ⟨V, hV, hVo, hyV⟩ := eventually_nhds_iff.1 h2
  refine ⟨χ, Θ 0, N, V, hΘ, hN, hN1, hVo, hyV, hV, fun y hy hyY => ?_⟩
  refine h.eqOn_of_isSolution hH (χ := fun _ => 1) contDiff_const
    (fun s hs => ⟨hΦY hyY s hs, ?_⟩) (fun s hs => ⟨hΘY hyY s, ?_⟩) ?_
  · rw [one_smul]
    exact h.hasDerivWithinAt_flow hH hΦ hyY hs
  · have h3 := (hΘ.hasDerivAt 0 s y).hasDerivWithinAt (s := Icc 0 1)
    rwa [hN1 _ (hV y hy s hs)] at h3
  · rw [hΘ.self, hΦ.map_zero y hyY]

end SeidelSmith.IsRegularFibre
