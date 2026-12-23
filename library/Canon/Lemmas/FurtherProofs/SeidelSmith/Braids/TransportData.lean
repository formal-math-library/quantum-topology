/-
The transport of a Lagrangian along a loop of configurations: gradings and Floer data.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Gradings.Volume
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.Loops
import Canon.Lemmas.FurtherProofs.SeidelSmith.FibreManifold
import Canon.Lemmas.FurtherProofs.SeidelSmith.FloerDataExists
import Canon.Lemmas.FurtherProofs.SeidelSmith.RegularPathExists

/-!
# Gradings and Floer data along a loop of configurations

A compact exact Lagrangian submanifold of a smooth fibre, diffeomorphic to a product of
two-spheres, has a grading.  It is carried along every loop of centred configurations by a rescaled
transport, the grading continues along the transport, and the Lagrangian and its image have Floer
data.

## Main result

* `SeidelSmith.exists_transport_floerData`
-/

open EmbeddedKahler Function HigherBord Module Set Topology FurtherTheory.SymplecticKhovanov
open FurtherProofs.SeidelSmith SymplecticKhovanov
open scoped ContDiff InnerProductSpace Manifold

namespace SeidelSmith

variable {n : ℕ}

/-- **Gradings and Floer data along a loop.**  Let `L` be a compact exact Lagrangian submanifold of
the fibre over a configuration of `2n` distinct points, diffeomorphic to a product of `n`
two-spheres, and let `γ` be a loop of centred configurations.  Then `L` has a grading, a rescaled
transport along `γ` is defined on `L`, the grading continues along it to a grading of the image, and
there are Floer data for `L` and its image. -/
theorem exists_transport_floerData (hn : 1 ≤ n) {μ : Fin (2 * n) → ℂ} (hμ : Injective μ)
    {L : Set (Slice n)} (hL : IsCompactExactLagrangian (fibre n μ) L) (hLS : IsSpherePower n L)
    {γ : ℝ → Fin (2 * n) → ℂ} (hγ : IsCentredLoop μ γ) :
    ∃ (θ : Slice n → ℝ) (c τ : ℝ) (U : Slice n → ℝ → Slice n) (Θ : Slice n → ℝ → ℝ)
      (θ' : Slice n → ℝ),
      IsGrading (fibreVolume n) L θ ∧ IsRescaledTransport (fun s => fibre n (γ s)) c τ U ∧
        (∀ y ∈ L, ‖y‖ ^ 2 / 4 ≤ c) ∧ ContinuousOn (uncurry Θ) (L ×ˢ Icc 0 (1 + τ)) ∧
        (∀ y ∈ L, Θ y 0 = θ y) ∧
        (∀ y ∈ L, ∀ s ∈ Icc 0 (1 + τ), HasSquaredPhase (fibreVolume n (U y s))
          (tangent ((fun x => U x s) '' L) (U y s)) (Circle.exp (2 * Real.pi * Θ y s))) ∧
        (∀ y ∈ L, θ' (U y (1 + τ)) = Θ y (1 + τ)) ∧
        Nonempty (FloerData (fibre n μ) (fibreVolume n) L θ ((fun x => U x (1 + τ)) '' L) θ') := by
  have hd := finrank_slice_eq_add n
  have hη := isVolumeFormOn_fibre hn hμ
  obtain ⟨G, hG⟩ : ∃ G : Slice n → Fin (2 * n - 1) → ℂ, IsRegularFibre G (fibre n μ) :=
    ⟨_, isRegularFibre_fibre hn hμ⟩
  obtain ⟨-, hLY, hLc, ⟨d, hLs, hLd⟩, hLω, k, hk, hkL⟩ := hL
  obtain ⟨hsc, hlp⟩ := simplyConnected_of_isSpherePower hLS
  obtain ⟨y₀⟩ : Nonempty L := inferInstance
  obtain rfl : d = 2 * n := by
    have h1 := hLd y₀ y₀.2
    rw [hG.finrank_tangent hd (hLY y₀.2)] at h1
    omega
  have hLT : ∀ y, tangent L y ≤ tangent (fibre n μ) y := fun y =>
    Submodule.span_mono (tangentConeAt_mono hLY)
  -- the grading of the Lagrangian
  obtain ⟨θ, hθ⟩ := exists_isGrading hLs (η := fibreVolume n)
    (hη.1.mono fun p hp => ⟨hLY hp.1, fun i => hLT _ (hp.2 i)⟩)
    fun y hy v hv hvT => hG.apply_ne_zero hd hη (hLY hy) hv (fun i => hLT y (hvT i))
      fun i j => hLω y hy _ (hvT i) _ (hvT j)
  have hg : IsGradedLagrangian (fibre n μ) (fibreVolume n) L θ :=
    ⟨hLY, hLs, hLω, ⟨univ, k, isOpen_univ, subset_univ _, hk.contDiffOn, hkL⟩, hθ⟩
  -- the transport
  obtain ⟨c, τ, U, g, hU, hc, hUs, hUc, hUd⟩ := exists_transport hn hγ hLc hLY
  have hLγ : L ⊆ fibre n (γ 0) := hγ.2.1 ▸ hLY
  have hτ : 0 ≤ 1 + τ := by linarith [hU.rescaling_pos]
  have hend : 1 + τ ∈ Icc 0 (1 + τ) := right_mem_Icc.2 hτ
  have hUi : ∀ s ∈ Icc 0 (1 + τ), ∀ y ∈ L, ∀ v ∈ tangent L y,
      fderiv ℝ (fun y => U y s) y v = 0 → v = 0 := fun s hs y hy v hv hv0 => by
    rw [← fderiv_leftInverse (hUs s hs).1 (hUs s hs).2.1 (hUs s hs).2.2.1 hy hv, hv0, map_zero]
  have hUinj : ∀ s ∈ Icc 0 (1 + τ), InjOn (fun y => U y s) L := fun s hs y hy z hz h => by
    rw [← (hUs s hs).2.2.1 y hy, ← (hUs s hs).2.2.1 z hz]
    exact congrArg (g s) h
  have hUe : ∀ s ∈ Icc 0 (1 + τ), ∃ k : Slice n → ℝ, ContDiff ℝ ∞ k ∧ ∀ y ∈ L, ∀ v ∈ tangent L y,
      liouvilleForm (U y s) (fderiv ℝ (fun y => U y s) y v) = fderiv ℝ k y v := fun s hs => by
    obtain ⟨-, -, -, r, k', hk', hkU⟩ := hUs s hs
    refine ⟨fun y => r * k y + k' y, (contDiff_const.mul hk).add hk', fun y hy v hv => ?_⟩
    rw [hkU y hy v (hLT y hv), ← hkL y hy v hv, fderiv_fun_add
      ((hk.differentiable (by simp) y).const_mul r) (hk'.differentiable (by simp) y),
      fderiv_const_mul (hk.differentiable (by simp) y)]
    rfl
  have hUY : ∀ s ∈ Icc 0 (1 + τ), ∃ ν : Fin (2 * n) → ℂ, Injective ν ∧ ∀ y ∈ L,
      U y s ∈ fibre n ν := fun s hs => by
    rcases le_total s 1 with h | h
    · exact ⟨γ s, (hγ.2.2.2 s ⟨hs.1, h⟩).1, fun y hy =>
        (hU.isTransportLine y (hLγ hy) (hc y hy) s ⟨hs.1, h⟩).1⟩
    · exact ⟨γ 1, (hγ.2.2.2 1 (right_mem_Icc.2 zero_le_one)).1, fun y hy =>
        (hU.isLiouvilleLine y (hLγ hy) (hc y hy) s ⟨h, hs.2⟩).1⟩
  have hF : fibre n (γ 1) = fibre n μ :=
    fibre_eq_of_range_eq hμ (hγ.2.2.2 1 (right_mem_Icc.2 zero_le_one)).1 hγ.2.2.1
  have hUL : MapsTo (fun y => U y (1 + τ)) L (fibre n μ) := fun y hy =>
    hF ▸ (hU.isLiouvilleLine y (hLγ hy) (hc y hy) (1 + τ)
      ⟨by linarith [hU.rescaling_pos], le_rfl⟩).1
  -- the grading continued along the transport
  obtain ⟨Θ, hΘ, hΘ0, hΘp⟩ := exists_continued_grading hLc hLs hτ (f := fun s y => U y s)
    (fun s hs => (hUs s hs).1) hUinj hUi hUc hUd (continuousOn_fibreVolume n)
    (fun s hs y hy v hv hvT => by
      obtain ⟨ν, hν, hUν⟩ := hUY s hs
      obtain ⟨k', hk', hkL'⟩ := hUe s hs
      have hG' := isRegularFibre_fibre hn hν
      have hvY : ∀ i, v i ∈ tangent (fibre n ν) (U y s) := fun i =>
        Submodule.span_mono (tangentConeAt_mono (by
          rintro _ ⟨z, hz, rfl⟩
          exact hUν z hz)) (hvT i)
      obtain ⟨h1, h2⟩ := mem_tangent_fibre_iff hn hν (hUν y hy)
      refine ⟨⟨h1, fun i => (h2 _).1 (hvY i)⟩, hG'.apply_ne_zero hd (isVolumeFormOn_fibre hn hν)
        (hUν y hy) hv hvY fun i j => ?_⟩
      have h3 := (isSubmanifold_image hLc hLs (hUs s hs).1 (hUinj s hs) (hUi s hs)).2 y hy
      have hvT' := fun i => h3 ▸ hvT i
      obtain ⟨a, ha, hai⟩ := hvT' i
      obtain ⟨b, hb, hbj⟩ := hvT' j
      rw [← hai, ← hbj]
      exact symplecticForm_eq_zero_of_exact hLs (hUs s hs).1 hk' hkL' hy ha hb) hθ.1
    fun y hy => by
      have h1 : ∀ y ∈ L, U y 0 = y := fun y hy => hU.start y (hLγ hy) (hc y hy)
      rw [image_congr h1, image_id', h1 y hy]
      exact hθ.2 y hy
  have hg' : IsGradedLagrangian (fibre n μ) (fibreVolume n)
      ((fun y => U y (1 + τ)) '' L) ((fun y => Θ y (1 + τ)) ∘ g (1 + τ)) := by
    obtain ⟨k', hk', hkL'⟩ := hUe _ hend
    exact isGradedLagrangian_image hLc hLs (hUs _ hend).1 (hUs _ hend).2.1 (hUs _ hend).2.2.1 hUL
      hk' hkL' (hΘ.comp (f := fun y => (y, 1 + τ)) (by fun_prop) fun y hy => ⟨hy, hend⟩)
      fun y hy => hΘp y hy _ hend
  obtain ⟨M, i1, i2, -, i3, ι, hι, hr⟩ := exists_isKahlerEmbedding_fibre hn hμ
  obtain ⟨F⟩ := nonempty_floerData hG hd hι hr hη hg hg' hLc
    (hLc.image (hUs _ hend).1.continuous) fun L' θ' hL' hc' ht' => by
      rw [← hr] at hg hL'
      exact exists_isRegularPath hι hg hL' hLc hc' ht'
  exact ⟨θ, c, τ, U, Θ, (fun y => Θ y (1 + τ)) ∘ g (1 + τ), hθ, hU, hc, hΘ, hΘ0, hΘp,
    fun y hy => congrArg (fun z => Θ z (1 + τ)) ((hUs _ hend).2.2.1 y hy), ⟨F⟩⟩

end SeidelSmith
