import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.Composition

/-!
# The image of a Lagrangian submanifold under rescaled transport

Rescaled transport along a path carries a graded exact Lagrangian submanifold to one that is joined
to it over this path, with the grading continued along the transport.

## Main results

* `FurtherTheory.SymplecticKhovanov.areJoined_image_of_isRescaledTransport`
-/

open Set Function EmbeddedKahler SeidelSmith.Transport
open scoped ContDiff InnerProductSpace

namespace FurtherTheory.SymplecticKhovanov

variable {B E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {G : B × E → W}

/-- A line in one member, run through at another speed. -/
theorem isLine_comp_speed' {b : B} {u : ℝ → E} {a σ : ℝ} (hσ : 0 ≤ σ)
    (hu : IsLine G (fun _ => b) (-1) u (Icc a (a + σ))) :
    IsLine G (fun _ => b) (-σ) (fun s => u (a + σ * s)) (Icc 0 1) := fun s hs => by
  have hm : MapsTo (fun s => a + σ * s) (Icc 0 1) (Icc a (a + σ)) := fun s hs =>
    ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  obtain ⟨h1, V, hV, ho⟩ := hu _ (hm hs)
  refine ⟨h1, σ • V, ?_, fun v hv => ?_⟩
  · have h2 : HasDerivWithinAt (fun s => a + σ * s) σ (Icc 0 1) s := by
      simpa using (((hasDerivAt_id s).const_mul σ).const_add a).hasDerivWithinAt
    exact hV.scomp s h2 hm
  · have h2 : σ • V + ((-σ / 2 : ℝ) : ℂ) • u (a + σ * s) =
        (σ : ℂ) • (V + ((-1 / 2 : ℝ) : ℂ) • u (a + σ * s)) := by
      rw [← Complex.coe_smul σ V]
      push_cast
      module
    rw [h2, inner_smul_left, ho v hv, mul_zero]

variable [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] [FiniteDimensional ℂ E]
  [FiniteDimensional ℂ W] {O : Set B} {d : ℕ} {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {L : Set E}
  {a a' : E → ℝ} {β : ℝ → B} {c τ : ℝ} {U : E → ℝ → E} {θ : E → ℝ → ℝ}

/-- **The image under rescaled transport is joined to the submanifold** over the path. -/
theorem areJoined_image_of_isRescaledTransport (hG : IsTameFamily G O) (hη : IsVolumeFamily G O η)
    (hβ : ContDiff ℝ ∞ β) (hO : ∀ s ∈ Icc (0 : ℝ) 1, β s ∈ O)
    (hL : IsExactPath d (fun _ => level G (β 0)) L fun _ => id)
    (hU : IsRescaledTransport (fun s => level G (β s)) c τ U) (hc : ∀ y ∈ L, ‖y‖ ^ 2 / 4 ≤ c)
    (hθ : ContinuousOn (uncurry θ) (L ×ˢ Icc 0 (1 + τ)))
    (hp : ∀ y ∈ L, ∀ s ∈ Icc 0 (1 + τ), HasSquaredPhase (η (U y s)) (tangent ((U · s) '' L) (U y s))
      (Circle.exp (2 * Real.pi * θ y s)))
    (ha : ∀ y ∈ L, θ y 0 = a y) (ha' : ∀ y ∈ L, a' (U y (1 + τ)) = θ y (1 + τ)) :
    AreJoined η (fun r => level G (β r)) L a ((U · (1 + τ)) '' L) a' := by
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hτ := hU.rescaling_pos
  -- the path is run through up to the time `r`
  let b : ℝ × ℝ → B := fun q => β (q.1 * q.2)
  have hb : ContDiff ℝ ∞ b := hβ.comp (by fun_prop)
  have hbO : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, b (r, s) ∈ O := fun r hr s hs =>
    hO _ ⟨mul_nonneg hr.1 hs.1, mul_le_one₀ hr.2 hs.1 hs.2⟩
  let σ : ℝ → ℝ := fun r => r * τ
  have hσ : ContDiff ℝ ∞ σ := by fun_prop
  have hK : IsCompact (b '' Icc 0 1 ×ˢ Icc 0 1) :=
    (isCompact_Icc.prod isCompact_Icc).image hb.continuous
  have hKO : b '' Icc 0 1 ×ˢ Icc 0 1 ⊆ O := image_subset_iff.2 fun p hp => hbO p.1 hp.1 p.2 hp.2
  obtain ⟨φ, hφ⟩ := hG.exists_isEvolution hK hKO hb hσ (S := Icc 0 1) ordConnected_Icc
    fun r hr s hs => mem_image_of_mem b ⟨hr, hs⟩
  obtain ⟨ψ, hψ⟩ := hG.exists_isEvolution hK hKO (b := fun p : ℝ × ℝ => b (p.1, 1))
    (hb.comp (f := fun p : ℝ × ℝ => (p.1, (1 : ℝ))) (by fun_prop)) hσ.neg (S := Icc 0 1)
    (ordConnected_Icc (a := (0 : ℝ)) (b := 1)) fun r hr s _ => mem_image_of_mem b ⟨hr, h11⟩
  have hb1 : ∀ s, b (1, s) = β s := fun s => congrArg β (one_mul s)
  have hσ1 : σ 1 = τ := one_mul τ
  have hL0 : L ⊆ level G (β 0) := hL.mapsTo 0 h00
  -- the transport consists of evolutions
  have u1 : ∀ y ∈ L, ∀ s ∈ Icc (0 : ℝ) 1, U y s = φ 1 0 s y := fun y hy s hs => by
    have h1 := (hG.isTransportLine_iff hO).1 (hU.isTransportLine y (hL0 hy) (hc y hy))
    rw [hφ.unique 1 h11 0 1 Subset.rfl (U y) (by simpa only [hb1, hσ1] using h1) s hs,
      hU.start y (hL0 hy) (hc y hy)]
  have u2 : ∀ y ∈ L, ∀ s ∈ Icc (0 : ℝ) 1, U y (1 + τ * s) = ψ 1 0 s (φ 1 0 1 y) :=
    fun y hy s hs => by
      have h1 := isLine_comp_speed' hτ.le (hG.isLine_of_isLiouvilleLine (hO 1 h11)
        (hU.isLiouvilleLine y (hL0 hy) (hc y hy)))
      rw [hψ.unique 1 h11 0 1 Subset.rfl (fun s => U y (1 + τ * s))
        (by simpa only [hb1, hσ1] using h1) s hs, mul_zero, add_zero, u1 y hy 1 h11]
  have u3 : ∀ y ∈ L, U y (1 + τ) = ψ 1 0 1 (φ 1 0 1 y) := fun y hy => by
    rw [← u2 y hy 1 h11, mul_one]
  -- the gradings
  have hI : ∀ s ∈ Icc (0 : ℝ) 1, s ∈ Icc 0 (1 + τ) := fun s hs => ⟨hs.1, by linarith [hs.2]⟩
  have hI' : ∀ s ∈ Icc (0 : ℝ) 1, 1 + τ * s ∈ Icc 0 (1 + τ) := fun s hs =>
    ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  have hA : IsGradingAlong η L (φ 1 0) θ :=
    IsGradingAlong.congr (f := fun s y => U y s) ⟨hθ.mono (prod_mono_right hI),
      fun y hy s hs => hp y hy s (hI s hs)⟩ fun s hs y hy => (u1 y hy s hs).symm
  have hA' : IsGradingAlong η (φ 1 0 1 '' L) (ψ 1 0) fun z s => θ (φ 1 1 0 z) (1 + τ * s) := by
    refine ⟨hθ.comp (f := fun p : E × ℝ => (φ 1 1 0 p.1, 1 + τ * p.2)) ?_ ?_, ?_⟩
    · have h2 := (hφ.contDiff_map 1 1 0).continuous
      fun_prop
    · rintro ⟨_, s⟩ ⟨⟨y, hy, rfl⟩, hs⟩
      exact ⟨by simpa only [hφ.map_map] using hy, hI' s hs⟩
    · rintro _ ⟨y, hy, rfl⟩ s hs
      have h2 : ψ 1 0 s '' (φ 1 0 1 '' L) = (U · (1 + τ * s)) '' L := by
        rw [image_image]
        exact image_congr fun y hy => (u2 y hy s hs).symm
      rw [h2, ← u2 y hy s hs, hφ.map_map]
      exact hp y hy _ (hI' s hs)
  have hg : IsGrading η L a := by
    refine ⟨(hθ.comp (f := fun y => (y, (0 : ℝ))) (by fun_prop) fun y hy => ⟨hy, hI 0 h00⟩).congr
      fun y hy => (ha y hy).symm, fun y hy => ?_⟩
    have h1 : ∀ y ∈ L, U y 0 = y := fun y hy => hU.start y (hL0 hy) (hc y hy)
    have h2 := hp y hy 0 (hI 0 h00)
    rwa [image_congr h1, image_id', h1 y hy, ha y hy] at h2
  -- at the time `0` nothing moves
  have hb0 : ∀ s t, b (0, s) = b (0, t) := fun s t => by simp only [b, zero_mul]
  have hLb : ∀ s, L ⊆ level G (b (0, s)) := fun s => by simpa only [b, zero_mul] using hL0
  have e0 : ∀ s ∈ Icc (0 : ℝ) 1, EqOn (φ 0 0 s) id L := fun s hs =>
    (eqOn_evolution hφ h00 (zero_mul _) (fun s _ => hb0 s 0) hs).mono (hLb 0)
  have e1 : ∀ s ∈ Icc (0 : ℝ) 1, EqOn (ψ 0 0 s) id L := fun s hs =>
    (eqOn_evolution hψ h00 (by simp [σ]) (fun _ _ => rfl) hs).mono (hLb 1)
  have j0 : AreJoined η (fun r => level G (b (r, 0))) L a L a :=
    (areJoined_self hL hg).congr fun r _ => by simp only [b, mul_zero]
  have j1 := j0.transport hη hG hσ hφ hbO (isGradingAlong_of_eqOn hg e0) (fun _ _ => rfl) hA ha
    (a₁ := a) (a₁' := fun z => θ (φ 1 1 0 z) 1) (fun y hy => congrArg _ (e0 1 h11 hy)) fun y _ => by
      rw [hφ.map_map]
  rw [(e0 1 h11).image_eq, image_id] at j1
  have j2 := AreJoined.transport (b := fun p : ℝ × ℝ => b (p.1, 1)) j1 hη hG hσ.neg hψ
    (fun r hr _ _ => hbO r hr 1 h11) (isGradingAlong_of_eqOn hg e1) (fun _ _ => rfl)
    hA' (fun z _ => by rw [mul_zero, add_zero]) (a₁ := a) (a₁' := a')
    (fun y hy => congrArg _ (e1 1 h11 hy)) (by
      rintro _ ⟨y, hy, rfl⟩
      rw [← u3 y hy, ha' y hy, hφ.map_map, mul_one])
  rw [(e1 1 h11).image_eq, image_id, image_image,
    image_congr fun y hy => (u3 y hy).symm] at j2
  exact j2.congr fun r _ => by simp only [b, mul_one]

end FurtherTheory.SymplecticKhovanov
