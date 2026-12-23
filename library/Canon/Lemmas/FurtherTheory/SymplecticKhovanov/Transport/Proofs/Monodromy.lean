import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.Loops
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.Monodromy
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.Uniqueness
import Canon.Lemmas.FurtherProofs.SeidelSmith.Braids.LoopProducts

/-!
# The monodromy of loops of configurations

Loops of configurations have monodromies, symplectomorphisms of the fibre of the slice.  Up to
Hamiltonian isotopy they depend on the homotopy class of the loop alone, and products of loops have
the composites as monodromies.

## Main results

* `SeidelSmith.exists_isMonodromy`
* `SeidelSmith.areHamiltonianIsotopicMaps_of_homotopic`
* `SeidelSmith.areHamiltonianIsotopicMaps_comp`
* `SeidelSmith.areHamiltonianIsotopic_image`
-/

open Braid EmbeddedKahler Function FurtherProofs.SeidelSmith Set SymplecticKhovanov
open scoped ContDiff

namespace SeidelSmith

variable {n : ℕ} {μ : Fin (2 * n) → ℂ} {γ γ' : ℝ → Fin (2 * n) → ℂ}
  {a : UnorderedConfigurationSpace (Fin (2 * n)) ℂ} {p p' : Path a a} {Φ Φ' : Slice n → Slice n}

/-- A loop of configurations comes back to its first fibre. -/
theorem fibre_one (hγ : IsCentredLoop μ γ) : fibre n (γ 1) = fibre n (γ 0) :=
  fibre_eq_of_range_eq (hγ.2.2.2 0 (left_mem_Icc.2 zero_le_one)).1
    (hγ.2.2.2 1 (right_mem_Icc.2 zero_le_one)).1 (hγ.2.2.1.trans (congrArg range hγ.2.1.symm))

/-- Naive transport along a loop of configurations is a monodromy. -/
theorem exists_naive_isMonodromy (hn : 1 ≤ n) (hγ : IsCentredLoop μ γ) :
    ∃ T, IsMonodromy (fun s => fibre n (γ s)) T ∧ ∀ y ∈ fibre n μ, ∃ u,
      IsTransportLine (fun s => fibre n (γ s)) 0 u (Icc 0 1) ∧ u 0 = y ∧ u 1 = T y := by
  have h1 := fibre_one hγ
  have h2 := (Transport.isTameFamily_fibreEquation hn).exists_isMonodromy hγ.1
    (fun s hs => (hγ.2.2.2 s hs).1) (by simpa only [Transport.level_fibreEquation hn] using h1)
  rw [← hγ.2.1]
  simpa only [Transport.level_fibreEquation hn] using h2

/-- **Monodromies exist.** -/
theorem exists_isMonodromy (hn : 1 ≤ n) (hγ : IsCentredLoop μ γ) :
    ∃ Φ, IsMonodromy (fun s => fibre n (γ s)) Φ :=
  (exists_naive_isMonodromy hn hγ).imp fun _ h => h.1

/-- The fibre over the start of a loop of configurations is regular. -/
theorem isRegularFibre_of_isCentredLoop (hn : 1 ≤ n) (hγ : IsCentredLoop μ γ) :
    IsRegularFibre (fun y => fibreEquation n (μ, y)) (fibre n μ) := by
  have h := (Transport.isTameFamily_fibreEquation hn).isRegularFibre (b := μ)
    (hγ.2.1 ▸ (hγ.2.2.2 0 (left_mem_Icc.2 zero_le_one)).1)
  rwa [Transport.level_fibreEquation hn] at h

/-- **Monodromies of homotopic loops are isotopic.** -/
theorem areHamiltonianIsotopicMaps_of_homotopic (hn : 1 ≤ n) (hγ : IsCentredLoop μ γ)
    (hγ' : IsCentredLoop μ γ') (hp : HasTrace γ p) (hp' : HasTrace γ' p')
    (hΦ : IsMonodromy (fun s => fibre n (γ s)) Φ) (hΦ' : IsMonodromy (fun s => fibre n (γ' s)) Φ')
    (H : p.Homotopic p') : AreHamiltonianIsotopicMaps (fibre n μ) Φ Φ' := by
  obtain ⟨Γ, hΓ, rfl, rfl, hΓ1, hΓl⟩ := exists_smooth_family hγ hγ' hp hp' H
  rw [fibre_comp_eq_level hn] at hΦ hΦ'
  rw [← Transport.level_fibreEquation hn]
  exact (Transport.isTameFamily_fibreEquation hn).areHamiltonianIsotopicMaps_of_homotopy hΓ
    (fun r hr s hs => ((hΓl r hr).2.2.2 s hs).1) (fun r hr => (hΓl r hr).2.1) (fun r _ => hΓ1 r)
    hΦ hΦ'

/-- Naive transport does not see the speed. -/
theorem isTransportLine_comp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {F F' : ℝ → Set E} {u : ℝ → E} {θ : ℝ → ℝ} {I J : Set ℝ} (hu : IsTransportLine F 0 u J)
    (hθ : Differentiable ℝ θ) (hm : MapsTo θ I J) (hF : ∀ s ∈ I, F' s = F (θ s)) :
    IsTransportLine F' 0 (u ∘ θ) I := fun s hs => by
  obtain ⟨h1, V, hV, ho⟩ := hu _ (hm hs)
  rw [hF s hs]
  refine ⟨h1, deriv θ s • V, hV.scomp s (hθ s).hasDerivAt.hasDerivWithinAt hm, fun w hw => ?_⟩
  have h2 := ho w hw
  simp only [zero_div, Complex.ofReal_zero, zero_smul, add_zero] at h2 ⊢
  rw [← Complex.coe_smul, inner_smul_left, h2, mul_zero]

/-- Naive transport lines are determined by their starts. -/
theorem eq_of_isTransportLine (hn : 1 ≤ n) (hγ : ContDiff ℝ ∞ γ) {r s : ℝ} (hrs : r ≤ s)
    (hi : ∀ t ∈ Icc r s, Injective (γ t)) {u u' : ℝ → Slice n}
    (hu : IsTransportLine (fun s => fibre n (γ s)) 0 u (Icc r s))
    (hu' : IsTransportLine (fun s => fibre n (γ s)) 0 u' (Icc r s)) (h : u r = u' r) :
    u s = u' s := by
  have ht := Transport.isTameFamily_fibreEquation hn
  obtain ⟨φ, hφ⟩ := ht.exists_isEvolution (isCompact_Icc.image hγ.continuous)
    (image_subset_iff.2 hi) (b := fun p : ℝ × ℝ => γ p.2) (hγ.comp contDiff_snd) (σ := fun _ => 0)
    contDiff_const ordConnected_Icc (S := univ) fun _ _ s hs => mem_image_of_mem γ hs
  rw [fibre_comp_eq_level hn, ht.isTransportLine_iff hi] at hu hu'
  have hs := right_mem_Icc.2 hrs
  rw [hφ.unique 0 (mem_univ _) r s Subset.rfl u hu s hs,
    hφ.unique 0 (mem_univ _) r s Subset.rfl u' hu' s hs, h]

/-- **Monodromies of products are composites**, up to isotopy. -/
theorem areHamiltonianIsotopicMaps_comp (hn : 1 ≤ n) {γ'' : ℝ → Fin (2 * n) → ℂ} {p'' : Path a a}
    {Φ'' : Slice n → Slice n} (hγ : IsCentredLoop μ γ) (hγ' : IsCentredLoop μ γ')
    (hγ'' : IsCentredLoop μ γ'') (hp : HasTrace γ p) (hp' : HasTrace γ' p')
    (hp'' : HasTrace γ'' p'') (hΦ : IsMonodromy (fun s => fibre n (γ s)) Φ)
    (hΦ' : IsMonodromy (fun s => fibre n (γ' s)) Φ')
    (hΦ'' : IsMonodromy (fun s => fibre n (γ'' s)) Φ'') (H : p''.Homotopic (p.trans p')) :
    AreHamiltonianIsotopicMaps (fibre n μ) (Φ' ∘ Φ) Φ'' := by
  obtain ⟨κ, τ, hκ, -, hκ1, hκ2, hq⟩ := exists_isCentredLoop_trans hγ hγ'
  obtain ⟨T, hT, hTu⟩ := exists_naive_isMonodromy hn hγ
  obtain ⟨T', hT', hTu'⟩ := exists_naive_isMonodromy hn hγ'
  obtain ⟨S, hS, hSu⟩ := exists_naive_isMonodromy hn hκ
  have hρ : Differentiable ℝ Real.smoothTransition :=
    Real.smoothTransition.contDiff.differentiable (n := 1) (by simp)
  have hρI : ∀ s, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hTe : IsExactSymplectomorphism (fibre n μ) T := by simpa only [hγ.2.1] using hT.2.1
  -- along the product of the loops the naive transports follow each other
  have hST : EqOn S (T' ∘ T) (fibre n μ) := fun y hy => by
    have hTy : T y ∈ fibre n μ := hTe.bijOn.mapsTo hy
    obtain ⟨w, hw, rfl, hw1⟩ := hSu y hy
    obtain ⟨u, hu, hu0, hu1⟩ := hTu _ hy
    obtain ⟨u', hu', hu0', hu1'⟩ := hTu' _ hTy
    have hwI : ∀ {r s : ℝ}, Icc r s ⊆ Icc 0 1 →
        IsTransportLine (fun s => fibre n (κ s)) 0 w (Icc r s) := fun h s hs => by
      obtain ⟨h1, V, hV, ho⟩ := hw s (h hs)
      exact ⟨h1, V, hV.mono h, ho⟩
    have h1 : w (1 / 2) = T (w 0) := by
      have h2 := eq_of_isTransportLine hn hκ.1 (r := 0) (s := 1 / 2) (by norm_num)
        (fun t ht => (hκ.2.2.2 t ⟨ht.1, ht.2.trans (by norm_num)⟩).1)
        (hwI (Icc_subset_Icc_right (by norm_num)))
        (isTransportLine_comp (θ := fun s => Real.smoothTransition (2 * s)) hu
          (hρ.comp (by fun_prop)) (fun s _ => hρI _) fun s hs => by rw [hκ1 s hs.2])
        (by simp [hu0])
      simpa [hu1] using h2
    have h2 := eq_of_isTransportLine hn hκ.1 (r := 1 / 2) (s := 1) (by norm_num)
      (fun t ht => (hκ.2.2.2 t ⟨by linarith [ht.1], ht.2⟩).1)
      (hwI (Icc_subset_Icc_left (by norm_num)))
      (isTransportLine_comp (θ := fun s => Real.smoothTransition (2 * s - 1)) hu'
        (hρ.comp (by fun_prop)) (fun s _ => hρI _) fun s hs => by
          have h3 := (hγ'.2.2.2 _ (hρI (2 * s - 1))).1
          rw [hκ2 s hs.1]
          exact fibre_eq_of_range_eq h3 (h3.comp τ.injective) (τ.surjective.range_comp _))
      (by simpa [hu0'] using h1)
    rw [← hw1, h2]
    norm_num [hu1']
  obtain ⟨q, hqκ⟩ := exists_hasTrace_loop (a := a) hκ (hγ.2.1 ▸ p.source ▸ hp 0)
  have hY := isRegularFibre_of_isCentredLoop hn hγ
  have h1 := areHamiltonianIsotopicMaps_of_homotopic hn hγ hγ hp hp hΦ hT (.refl p)
  have h2 := areHamiltonianIsotopicMaps_of_homotopic hn hγ' hγ' hp' hp' hΦ' hT' (.refl p')
  have h3 := areHamiltonianIsotopicMaps_of_homotopic hn hκ hγ'' hqκ hp'' hS hΦ''
    ((hq hp hp' hqκ).trans H.symm)
  exact (hY.areHamiltonianIsotopicMaps_comp h1 h2).trans (h3.congr hST fun _ _ => rfl)

/-- **The monodromy carries the Lagrangian to its transport**, up to isotopy. -/
theorem areHamiltonianIsotopic_image (hn : 1 ≤ n) {β : BraidGroup n} (D : InvariantData n β)
    (hΦ : IsMonodromy (fun s => fibre n (D.loop s)) Φ) :
    AreHamiltonianIsotopic (fibre n fun k => (D.points k : ℂ))
      ((fun x => D.transport x (1 + D.rescaling)) '' D.lagrangian) (Φ '' D.lagrangian) := by
  have hl := D.isBraidLoop.1
  have hU := D.isRescaledTransport
  rw [fibre_comp_eq_level hn] at hΦ hU
  have h := (Transport.isTameFamily_fibreEquation hn).areHamiltonianIsotopic_monodromy hl.1
    (fun s hs => (hl.2.2.2 s hs).1) hU (L := D.lagrangian) (fun y hy => ⟨by
      rw [Transport.level_fibreEquation hn, hl.2.1]
      exact D.floer.isGradedLagrangian_fst.1 hy, D.norm_sq_le_radius y hy⟩) hΦ
  rwa [Transport.level_fibreEquation hn, hl.2.1] at h

end SeidelSmith
