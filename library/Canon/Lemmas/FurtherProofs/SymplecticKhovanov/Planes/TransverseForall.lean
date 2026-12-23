/-
A Hamiltonian isotopy that makes a submanifold transverse to finitely many others.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.TransverseIsotopy

/-!
# Transverse position to finitely many submanifolds

In a regular fibre one Hamiltonian isotopy with compact support carries a compact submanifold of
half the dimension into transverse position to each of finitely many others, as almost all small
parameters do so for each of them.

## Main results

* `SymplecticKhovanov.eventually_transverse`: almost all small parameters give transverse position.
* `SymplecticKhovanov.exists_transverse_isotopy_forall`
-/

open EmbeddedKahler Filter Function HigherBord MeasureTheory Module SeidelSmith Set Topology
open scoped ContDiff

namespace SymplecticKhovanov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {d : ℕ}

/-- **Almost all small parameters give transverse position**, for a family of maps that starts at
the identity and whose velocities fill a space of dimension `2d` around the closed submanifold `L₀`.
-/
theorem eventually_transverse {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P] (m : Measure P) [m.IsAddHaarMeasure]
    {Φ : P × E → E} (hΦ : ContDiff ℝ ∞ Φ) (h0 : ∀ x, Φ (0, x) = x) {L₀ L₁ : Set E}
    (h₀ : IsSubmanifold d L₀) (h₁ : IsSubmanifold d L₁) (hc₀ : IsClosed L₀) (hc₁ : IsCompact L₁)
    (hT : ∀ x ∈ L₀ ∩ L₁, ∃ T : Submodule ℝ E, finrank ℝ T = 2 * d ∧ tangent L₀ x ≤ T ∧
      ∀ v ∈ T, ∃ b, fderiv ℝ Φ (0, x) (b, 0) = v) :
    ∀ᶠ a in 𝓝 0 ⊓ ae m, ∀ x ∈ L₁, Φ (a, x) ∈ L₀ → ∀ v ∈ tangent L₁ x,
      fderiv ℝ Φ (a, x) (0, v) ∈ tangent L₀ (Φ (a, x)) → v = 0 := by
  have key : ∀ x ∈ L₁, {z : P × E | z.2 ∈ L₁ → Φ z ∈ L₀ → ∀ v ∈ tangent L₁ z.2,
      fderiv ℝ Φ z (0, v) ∈ tangent L₀ (Φ z) → v = 0} ∈ (𝓝 0 ⊓ ae m) ×ˢ 𝓝 x := by
    intro x hx
    have hle : (𝓝 (0 : P) ⊓ ae m) ×ˢ 𝓝 x ≤ 𝓝 (0, x) := by
      rw [nhds_prod_eq]
      exact prod_mono_left _ inf_le_left
    by_cases hx₀ : x ∈ L₀
    · obtain ⟨T, hT₁, hT₂, hT₃⟩ := hT x ⟨hx₀, hx⟩
      obtain ⟨N, hN, hxN, hnull⟩ :=
        exists_nhds_null_not_transverse m hΦ h0 h₀ h₁ ⟨hx₀, hx⟩ hT₁ hT₂ hT₃
      filter_upwards [hle (hN.mem_nhds hxN), (tendsto_fst.mono_right inf_le_right).eventually
        (measure_eq_zero_iff_ae_notMem.1 hnull)] with z hz hz' h₂ h₃ v hv hv'
      by_contra hne
      exact hz' ⟨z, ⟨hz, h₂, h₃, v, hv, hv', hne⟩, rfl⟩
    · filter_upwards [hle ((hc₀.isOpen_compl.preimage hΦ.continuous).mem_nhds
        (show Φ (0, x) ∉ L₀ by rwa [h0]))] with z hz _ h
      exact absurd h hz
  obtain ⟨s, hs, t, ht, hst⟩ := mem_prod_iff.1 (hc₁.mem_prod_nhdsSet_of_forall key)
  filter_upwards [hs] with a ha x hx
  exact hst (mk_mem_prod ha (subset_of_mem_nhdsSet ht hx)) hx

/-- **A Hamiltonian isotopy makes a submanifold transverse to finitely many others.** -/
theorem exists_transverse_isotopy_forall {W I : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] [Finite I] {G : E → W} {Y T : Set E} {X : I → Set E}
    (hY : IsRegularFibre G Y) (hd : finrank ℂ E = d + finrank ℂ W) (hT : IsSubmanifold d T)
    (hTc : IsCompact T) (hTY : T ⊆ Y) (hX : ∀ i, IsSubmanifold d (X i))
    (hXc : ∀ i, IsCompact (X i)) :
    ∃ (H : E → ℝ) (Φ : ℝ → E → E), IsHamiltonianFlow Y (fun _ => H) Φ ∧
      ContDiff ℝ ∞ (uncurry Φ) ∧ (∀ y, Φ 0 y = y) ∧ (∀ s t y, Φ (s + t) y = Φ s (Φ t y)) ∧
      ∀ i, ∀ y ∈ Φ 1 '' T ∩ X i, tangent (Φ 1 '' T) y ⊓ tangent (X i) y = ⊥ := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  obtain ⟨χ, Θ, hΘ, hΘ0, hΘ1, hΘa, hH, hv⟩ := hY.exists_linearFlow hTc hTY
  let Ψ : ℝ → (E →L[ℝ] ℝ) × E → E := fun s p => Θ s p.1 p.2
  have hΨ (s : ℝ) : ContDiff ℝ ∞ (Ψ s) := hΘ.comp (contDiff_const.prodMk contDiff_id)
  have hΨd (s : ℝ) (p) : HasFDerivAt (Ψ s) (fderiv ℝ (Ψ s) p) p :=
    ((hΨ s).differentiable (by simp) p).hasFDerivAt
  have hi (ℓ) : LeftInverse (Θ (-1) ℓ) (Θ 1 ℓ) := fun y => by rw [← hΘa, neg_add_cancel, hΘ1]
  have hslice (s : ℝ) (ℓ x) : HasFDerivAt (Θ s ℓ)
      ((fderiv ℝ (Ψ s) (ℓ, x)).comp (ContinuousLinearMap.inr ℝ (E →L[ℝ] ℝ) E)) x :=
    (hΨd s (ℓ, x)).comp x (hasFDerivAt_prodMk_right ℓ x)
  have hcomp (p : (E →L[ℝ] ℝ) × E) (b v) :
      fderiv ℝ (Ψ (-1)) (p.1, Ψ 1 p) (b, fderiv ℝ (Ψ 1) p (b, v)) = v := by
    have h1 := (hΨd (-1) (p.1, Ψ 1 p)).comp p (hasFDerivAt_fst.prodMk (hΨd 1 p))
    have h2 : Ψ (-1) ∘ (fun q => (q.1, Ψ 1 q)) = Prod.snd := funext fun q => hi q.1 q.2
    rw [h2] at h1
    exact congrArg (fun A : (E →L[ℝ] ℝ) × E →L[ℝ] E => A (b, v)) (h1.unique hasFDerivAt_snd)
  have hvel (x) (hx : x ∈ T) (v) (hxv : v ∈ tangent Y x) :
      ∃ b, fderiv ℝ (Ψ (-1)) (0, x) (b, 0) = v := by
    obtain ⟨b, hb⟩ := hv x hx (-v) (neg_mem hxv)
    have h1 := hcomp (0, x) b 0
    have h2 : fderiv ℝ (Ψ (-1)) (0, x) (0, v) = v := congrArg (fun A : E →L[ℝ] E => A v)
      ((hslice (-1) 0 x).unique ((hasFDerivAt_id x).congr_of_eventuallyEq
        (Eventually.of_forall (hΘ0 (-1)))))
    refine ⟨b, ?_⟩
    have h3 : Ψ 1 (0, x) = x := hΘ0 1 x
    have h4 : fderiv ℝ (Ψ 1) (0, x) (b, 0) = -v := hb
    rw [h3, h4] at h1
    calc fderiv ℝ (Ψ (-1)) (0, x) (b, 0)
        = fderiv ℝ (Ψ (-1)) (0, x) (b, -v) + fderiv ℝ (Ψ (-1)) (0, x) (0, v) := by
          rw [← map_add]
          simp
      _ = v := by rw [h1, h2, zero_add]
  let _ : MeasurableSpace (E →L[ℝ] ℝ) := borel _
  have : BorelSpace (E →L[ℝ] ℝ) := ⟨rfl⟩
  let m : Measure (E →L[ℝ] ℝ) := Measure.addHaar
  have : (𝓝 0 ⊓ ae m).NeBot :=
    inf_neBot_iff.2 fun _ hs _ ht =>
      inter_comm _ _ ▸ (Measure.dense_of_ae ht).inter_nhds_nonempty hs
  obtain ⟨ℓ, hℓ⟩ := (eventually_all.2 fun i => eventually_transverse m (hΨ (-1)) (hΘ0 (-1)) hT (hX i)
    hTc.isClosed (hXc i) fun x hx => ⟨tangent Y x, hY.finrank_tangent hd (hTY hx.1),
      Submodule.span_mono (tangentConeAt_mono hTY), hvel x hx.1⟩).exists
  have hs : ContDiff ℝ ∞ (uncurry fun s => Θ s ℓ) :=
    hΘ.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
  refine ⟨fun y => χ y * ℓ y, fun s => Θ s ℓ, hH ℓ, hs, hΘ1 ℓ, fun s t => hΘa s t ℓ,
    ?_⟩
  have hd1 (t v) : fderiv ℝ (Ψ (-1)) (ℓ, Θ 1 ℓ t) (0, fderiv ℝ (Θ 1 ℓ) t v) = v := by
    rw [(hslice 1 ℓ t).fderiv]
    exact hcomp (ℓ, t) 0 v
  obtain ⟨-, hTt⟩ := FurtherTheory.SymplecticKhovanov.isSubmanifold_image hTc hT
    (hs.comp (contDiff_const.prodMk contDiff_id)) (hi ℓ).injective.injOn fun t _ v _ hv0 => by
      have h := hd1 t v
      rw [show fderiv ℝ (Θ 1 ℓ) t v = 0 from hv0] at h
      exact h.symm.trans (map_zero _)
  rintro i _ ⟨⟨t, ht, rfl⟩, hti⟩
  rw [eq_bot_iff]
  rintro w ⟨hw, hwi⟩
  rw [SetLike.mem_coe] at hw hwi
  obtain ⟨v, hvt, rfl⟩ := (hTt t ht).le hw
  have h1 : Ψ (-1) (ℓ, Θ 1 ℓ t) = t := hi ℓ t
  refine hℓ i _ hti (by rwa [h1]) _ hwi ?_
  rw [h1]
  exact (hd1 t v).symm ▸ hvt

end SymplecticKhovanov
