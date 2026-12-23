/-
Hamiltonian flows are carried along by symplectic maps, and cut off near compact sets.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.FlowExact
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.Relation

/-!
# Naturality of Hamiltonian flows

A diffeomorphism between regular fibres that keeps the symplectic form carries Hamiltonian flows to
Hamiltonian flows.  A Hamiltonian flow agrees on a compact set with the flow of a Hamiltonian of
compact support.  So Hamiltonian isotopy of maps and of compact subsets is compatible with exact
symplectomorphisms and with composition.

## Main results

* `SeidelSmith.IsRegularFibre.exists_conj_flow`: the flow that is carried along.
* `SeidelSmith.IsRegularFibre.exists_compact_flow`: the flow that is cut off.
* `SeidelSmith.IsRegularFibre.areHamiltonianIsotopicMaps_of_flow`: maps that differ by a Hamiltonian
  flow are isotopic.
* `SeidelSmith.IsRegularFibre.areHamiltonianIsotopicMaps_comp`: composites of isotopic maps.
-/

open EmbeddedKahler Function Set Topology
open scoped ContDiff InnerProductSpace

noncomputable section

namespace SeidelSmith.IsRegularFibre

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {G : E → W} {Y : Set E} (h : IsRegularFibre G Y)
include h

/-- **Cutting off.**  On a compact set a Hamiltonian flow is that of a Hamiltonian of compact
support. -/
theorem exists_compact_flow {H : ℝ → E → ℝ} {Φ : ℝ → E → E} (hΦ : IsExactHamiltonianIsotopy Y H Φ)
    {K : Set E} (hK : IsCompact K) (hKY : K ⊆ Y) :
    ∃ (H' : ℝ → E → ℝ) (Φ' : ℝ → E → E), IsHamiltonianFlow Y H' Φ' ∧
      ∀ y ∈ K, ∀ s ∈ Icc (0 : ℝ) 1, Φ' s y = Φ s y := by
  obtain ⟨H, hH, hΦ, -⟩ := h.exists_contDiff_hamiltonian hΦ
  have hc : ContinuousOn (uncurry Φ) (Icc 0 1 ×ˢ K) :=
    (h.contDiffOn_flow hΦ).continuousOn.mono (prod_mono subset_rfl hKY)
  obtain ⟨χ, hχ, hχc, -, hχ1⟩ := exists_cutoff isOpen_univ
    ((isCompact_Icc.prod hK).image_of_continuousOn hc) (subset_univ _)
  have hH' : ContDiff ℝ ∞ fun p : ℝ × ℝ × E => χ p.2.2 * H p.2.1 p.2.2 :=
    (hχ.comp (contDiff_snd.comp contDiff_snd)).mul (hH.comp contDiff_snd)
  have hKc : IsCompact (tsupport χ ∩ Y) := hχc.isCompact.inter_right h.isClosed
  have h0 : ∀ s, ∀ y ∈ Y, y ∉ tsupport χ ∩ Y → χ y * H s y = 0 := fun s y hy hyK => by
    rw [image_eq_zero_of_notMem_tsupport fun hy' => hyK ⟨hy', hy⟩, zero_mul]
  obtain ⟨Φ', -, hΦ'⟩ := h.exists_family_isHamiltonianFlow (P := ℝ)
    (H := fun _ s y => χ y * H s y) hH' hKc inter_subset_right fun _ s _ => h0 s
  have hH0 : ContDiff ℝ ∞ (uncurry fun s y => χ y * H s y) :=
    hH'.comp (contDiff_prodMk_right (0 : ℝ))
  refine ⟨_, Φ' 0, hΦ' 0, fun y hy => ?_⟩
  refine h.eqOn_of_isSolution hH0 (χ := fun _ => 1) contDiff_const (fun s hs => ?_)
    (fun s hs => ?_) (by rw [(hΦ' 0).map_zero y (hKY hy), hΦ.map_zero y (hKY hy)])
  · rw [one_smul]
    exact ⟨((hΦ' 0).bijOn s hs).mapsTo (hKY hy),
      h.hasDerivWithinAt_flow hH0 (hΦ' 0).toIsExactHamiltonianIsotopy (hKY hy) hs⟩
  · have h1 : (fun z => χ z * H s z) =ᶠ[𝓝 (Φ s y)] H s := by
      filter_upwards [hχ1.filter_mono (nhds_le_nhdsSet
        (mem_image_of_mem (uncurry Φ) (mk_mem_prod hs hy)))] with z hz
      rw [hz, one_mul]
    rw [one_smul, h1.fderiv_eq]
    exact ⟨(hΦ.bijOn s hs).mapsTo (hKY hy), h.hasDerivWithinAt_flow hH hΦ (hKY hy) hs⟩

/-- **Exact symplectomorphisms that differ by a Hamiltonian flow are isotopic**, also if the support
of its function is not compact. -/
theorem areHamiltonianIsotopicMaps_of_flow {f f' : E → E} (hf : IsExactSymplectomorphism Y f)
    {H : ℝ → E → ℝ} {Φ : ℝ → E → E} (hΦ : IsExactHamiltonianIsotopy Y H Φ)
    (h1 : ∀ y ∈ Y, Φ 1 (f y) = f' y) : AreHamiltonianIsotopicMaps Y f f' := by
  have h2 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine ⟨hf, ((h.isExactSymplectomorphism_flow hΦ h2).comp hf).congr h1, fun K hKY hK => ?_⟩
  obtain ⟨H', Φ', hΦ', h3⟩ := h.exists_compact_flow hΦ
    (hK.image_of_continuousOn (hf.contDiffOn.continuousOn.mono hKY))
    ((image_mono hKY).trans hf.bijOn.mapsTo.image_subset)
  exact ⟨H', Φ', hΦ', fun y hy => (h3 _ (mem_image_of_mem f hy) 1 h2).trans (h1 y (hKY hy))⟩

/-- **Naturality.**  A symplectic diffeomorphism between regular fibres carries Hamiltonian flows
to Hamiltonian flows. -/
theorem exists_conj_flow {E' W' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    [FiniteDimensional ℂ E'] [NormedAddCommGroup W'] [NormedSpace ℂ W'] [FiniteDimensional ℂ W']
    {G' : E' → W'} {Y' : Set E'} (h' : IsRegularFibre G' Y') {f : E → E'} {g : E' → E}
    (hf : ContDiffOn ℝ ∞ f Y) (hg : ContDiffOn ℝ ∞ g Y') (hfY : MapsTo f Y Y')
    (hgY : MapsTo g Y' Y) (hinv : InvOn g f Y Y')
    (hω : ∀ y ∈ Y, ∀ v ∈ tangent Y y, ∀ w ∈ tangent Y y,
      symplecticForm (fderivWithin ℝ f Y y v) (fderivWithin ℝ f Y y w) = symplecticForm v w)
    {H : ℝ → E → ℝ} {Φ : ℝ → E → E} (hΦ : IsExactHamiltonianIsotopy Y H Φ) :
    ∃ H' : ℝ → E' → ℝ, IsExactHamiltonianIsotopy Y' H' (fun s z => f (Φ s (g z))) ∧
      ∀ s, ∀ z ∈ Y', H' s z = H s (g z) := by
  obtain ⟨K, hK, hΦ, hKH⟩ := h.exists_contDiff_hamiltonian hΦ
  obtain ⟨F, hF, hFf⟩ := h.exists_contDiff_extension hf
  obtain ⟨Γ, hΓ, hΓg⟩ := h'.exists_contDiff_extension hg
  have hFd := hF.differentiable (by simp)
  have hΓd := hΓ.differentiable (by simp)
  refine ⟨fun s z => K s (Γ z), .of_contDiff h'.isSymplecticSubmanifold
    (hK.comp (contDiff_fst.prodMk (hΓ.comp contDiff_snd))) (fun z hz => ?_) (fun s hs => ?_)
    fun z hz s hs => ?_, fun s z hz => (congrArg (K s) (hΓg z hz)).trans (hKH s (hgY hz))⟩
  · exact (congrArg f (hΦ.map_zero _ (hgY hz))).trans (hinv.2 hz)
  · exact ((hinv.bijOn hfY hgY).comp (hΦ.bijOn s hs)).comp (hinv.symm.bijOn hgY hfY)
  · obtain ⟨V, hV, hd, hw⟩ := hΦ.exists_velocity_of_contDiff hK (hgY hz) hs
    have hp : Φ s (g z) ∈ Y := (hΦ.bijOn s hs).mapsTo (hgY hz)
    have hfp : f (Φ s (g z)) ∈ Y' := hfY hp
    rw [h.mem_tangent_iff hp] at hV
    have hFY : ∀ᶠ y in 𝓝[Y] (Φ s (g z)), F y ∈ Y' :=
      eventually_nhdsWithin_of_forall fun y hy => hFf y hy ▸ hfY hy
    refine ⟨fderiv ℝ F (Φ s (g z)) V, ?_, ?_, fun w' hw' => ?_⟩
    · rw [h'.mem_tangent_iff hfp, ← hFf _ hp]
      exact h.fderiv_map_eq_zero h' (hFd _) hFY hp hV
    · refine ((hFd _).hasFDerivAt.comp_hasDerivWithinAt s hd).congr (fun r hr => ?_) ?_
      · exact (hFf _ ((hΦ.bijOn r hr).mapsTo (hgY hz))).symm
      · exact (hFf _ hp).symm
    · rw [h'.mem_tangent_iff hfp] at hw'
      have hΓp : Γ (f (Φ s (g z))) = Φ s (g z) := (hΓg _ hfp).trans (hinv.1 hp)
      have hKd : DifferentiableAt ℝ (K s) (Γ (f (Φ s (g z)))) :=
        (hK.comp (contDiff_prodMk_right s)).differentiable (by simp) _
      -- the vector that is carried to `w'`
      have hwT : fderiv ℂ G (Φ s (g z)) (fderiv ℝ Γ (f (Φ s (g z))) w') = 0 := by
        have h1 := h'.fderiv_map_eq_zero h (hΓd (f (Φ s (g z))))
          (eventually_nhdsWithin_of_forall fun y hy => hΓg y hy ▸ hgY hy) hfp hw'
        rwa [hΓp] at h1
      have hFw : fderiv ℝ F (Φ s (g z)) (fderiv ℝ Γ (f (Φ s (g z))) w') = w' := by
        have h1 := h'.fderiv_apply_congr (F := F ∘ Γ) (F' := id) (hFd.comp hΓd _)
          differentiableAt_id (eventually_nhdsWithin_of_forall fun y hy => by
            rw [comp_apply, hΓg y hy, hFf _ (hgY hy), hinv.2 hy, id]) hfp hw'
        rwa [fderiv_comp _ (hFd _) (hΓd _), hΓp, fderiv_id] at h1
      have h1 := hω _ hp V ((h.mem_tangent_iff hp).2 hV) _ ((h.mem_tangent_iff hp).2 hwT)
      rw [h.fderivWithin_apply (hFd _) (eventually_nhdsWithin_of_forall hFf) hp hV,
        h.fderivWithin_apply (hFd _) (eventually_nhdsWithin_of_forall hFf) hp hwT, hFw,
        hw _ ((h.mem_tangent_iff hp).2 hwT)] at h1
      have h2 := congrArg (fun L : E' →L[ℝ] ℝ => L w') (fderiv_comp _ hKd (hΓd _))
      rw [hΓp] at h2
      exact h1.trans h2.symm

/-- An exact symplectomorphism carries Hamiltonian flows of compact support to such flows. -/
theorem exists_conj_hamiltonianFlow {f : E → E} (hf : IsExactSymplectomorphism Y f)
    {H : ℝ → E → ℝ} {Φ : ℝ → E → E} (hΦ : IsHamiltonianFlow Y H Φ) :
    ∃ (H' : ℝ → E → ℝ) (Φ' : ℝ → E → E), IsHamiltonianFlow Y H' Φ' ∧
      ∀ y ∈ Y, Φ' 1 (f y) = f (Φ 1 y) := by
  obtain ⟨K, hKY, hK, h0⟩ := hΦ.hasCompactlySupportedPath
  obtain ⟨g, hgY, hinv, hg⟩ := hf.exists_mapsTo_inverse
  have hfY := hf.bijOn.mapsTo
  obtain ⟨H', hH', h1⟩ := h.exists_conj_flow h hf.contDiffOn hg hfY hgY hinv hf.symplecticForm_map
    hΦ.toIsExactHamiltonianIsotopy
  refine ⟨H', _, ⟨hH', f '' K, (image_mono hKY).trans hfY.image_subset,
    hK.image_of_continuousOn (hf.contDiffOn.continuousOn.mono hKY), fun s hs z hz hzK => ?_⟩,
    fun y hy => by rw [hinv.1 hy]⟩
  rw [h1 s z hz, h0 s hs _ (hgY hz) fun hK' => hzK ⟨_, hK', hinv.2 hz⟩]

/-- An exact symplectomorphism that is performed after isotopic maps gives isotopic maps. -/
theorem areHamiltonianIsotopicMaps_comp_left {f f' g : E → E}
    (hf : AreHamiltonianIsotopicMaps Y f f') (hg : IsExactSymplectomorphism Y g) :
    AreHamiltonianIsotopicMaps Y (g ∘ f) (g ∘ f') := by
  refine ⟨hg.comp hf.1, hg.comp hf.2.1, fun K hKY hK => ?_⟩
  obtain ⟨H, Φ, hΦ, h1⟩ := hf.2.2 K hKY hK
  obtain ⟨H', Φ', hΦ', h2⟩ := h.exists_conj_hamiltonianFlow hg hΦ
  exact ⟨H', Φ', hΦ', fun y hy => by
    simp only [comp_apply, h2 _ (hf.1.bijOn.mapsTo (hKY hy)), h1 y hy]⟩

/-- Composites of isotopic maps are isotopic. -/
theorem areHamiltonianIsotopicMaps_comp {f f' g g' : E → E}
    (hf : AreHamiltonianIsotopicMaps Y f f') (hg : AreHamiltonianIsotopicMaps Y g g') :
    AreHamiltonianIsotopicMaps Y (g ∘ f) (g' ∘ f') :=
  (h.areHamiltonianIsotopicMaps_comp_left hf hg.1).trans (hg.comp_right hf.2.1)

/-- Exact symplectomorphisms carry isotopic subsets to isotopic ones. -/
theorem areHamiltonianIsotopic_image_of_isExactSymplectomorphism {L L' : Set E}
    (hL : AreHamiltonianIsotopic Y L L') {f : E → E} (hf : IsExactSymplectomorphism Y f) :
    AreHamiltonianIsotopic Y (f '' L) (f '' L') := by
  obtain ⟨hLY, H, Φ, hΦ, rfl⟩ := hL
  obtain ⟨H', Φ', hΦ', h1⟩ := h.exists_conj_hamiltonianFlow hf hΦ
  exact ⟨(image_mono hLY).trans hf.bijOn.mapsTo.image_subset, H', Φ', hΦ', by
    rw [image_image, image_image, image_congr fun y hy => h1 y (hLY hy)]⟩

end SeidelSmith.IsRegularFibre
