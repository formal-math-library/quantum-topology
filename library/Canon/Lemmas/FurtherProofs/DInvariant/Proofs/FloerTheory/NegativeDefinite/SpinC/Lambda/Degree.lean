import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Geometry.SameLower
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Lambda.Band
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Lambda.Transport
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Data.Rat.Star
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-!
# The degree on a disc from the values

Two glued data with one map on `M` are joined over a loop of the exterior by the path back along
the first homotopy and forth along the second.  When the loop bounds a disc in `N` the lift over
the disc of the first upper map, carried along the path, differs from that of the second by a
factor whose turns are half the difference of the values of the two structures on the band.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.TraceModel.exists_winds_half_sub`:
  the degree. -/

open Module Set Function Metric AlgebraicTopology FloerAnalysis FloerAnalysis.SpinClass EulerVect
  PoleDegree Bundle

open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.TraceModel

open _root_.FloerTheory.NegativeDefinite _root_.FloerTheory.NegativeDefinite.SpinC
  _root_.FloerTheory.NegativeDefinite.SpinC.TraceModel

open FurtherProofs.DInvariant

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X} {g : Metric4 X}
  {M N : Type} [TopologicalSpace M] [TopologicalSpace N] [T1Space M] {D : TraceModel X M N}
  {P₀ P₁ : Finset (ℝ × M)} {F₀ : D.JoinData (P₀ : Set (ℝ × M))}
  {F₁ : D.JoinData (P₁ : Set (ℝ × M))}
  {hP₀ : ∀ q ∈ P₀, q.2 ∉ D.core → (𝓡∂ 4).IsInteriorPoint (D.phasePoint q)}
  {hP₁ : ∀ q ∈ P₁, q.2 ∉ D.core → (𝓡∂ 4).IsInteriorPoint (D.phasePoint q)}

/-- **The degree is half the difference of the values.** -/
theorem exists_winds_half_sub
    (ha : F₀.lowerMap = F₁.lowerMap) (hup : D.upper.IsPositive oX)
    (hinj : ∀ y ∉ D.core, Injective (D.transfer y))
    {ψ₀ ψ₁ : singularCochain X ℚ 2}
    {η₀ : singularCochain (pairOfFields oX g (gluedFields F₀ hP₀)).Pairs ℚ 1}
    {η₁ : singularCochain (pairOfFields oX g (gluedFields F₁ hP₁)).Pairs ℚ 1}
    (h₀ : IsPairPrimitive (pairOfFields oX g (gluedFields F₀ hP₀)) ψ₀ η₀)
    (h₁ : IsPairPrimitive (pairOfFields oX g (gluedFields F₁ hP₁)) ψ₁ η₁)
    {l : C(Circle, M)} {hl : ∀ z, l z ∉ D.core} (hl₀ : ∀ z σ, (σ, l z) ∉ P₀)
    (hl₁ : ∀ z σ, (σ, l z) ∉ P₁) {z₀ z₁ : ℚ}
    (hend : ∀ u : C(unitInterval × Circle, ℝ × ℂ),
      (∀ z (r : ℝ), u (0, z) ≠ r • F₀.lowerMap (l z)) →
      ∀ u' : C(unitInterval × Circle, ℝ × ℂ), (∀ z, u' (0, z) = u (0, z)) →
      loopValue η₀ ((D.lowerSection (pairOfFields oX g (gluedFields F₀ hP₀)) (D.band l hl)
          (fun q => (band_spec q).1.1) (band_notMem F₀ hP₀ hl₀) u).comp
            ⟨fun z => ((0 : unitInterval), z), by fun_prop⟩) - z₀ =
        loopValue η₁ ((D.lowerSection (pairOfFields oX g (gluedFields F₁ hP₁)) (D.band l hl)
          (fun q => (band_spec q).1.1) (band_notMem F₁ hP₁ hl₁) u').comp
            ⟨fun z => ((0 : unitInterval), z), by fun_prop⟩) - z₁)
    {jN : C(N, X)} {ξ₀ ξ₁ : singularCochain N ℚ 1}
    (hξ₀ : singularCoboundary ℚ N ℚ 1 ξ₀ = singularCochainMap ℚ ℚ 2 jN ψ₀)
    (hξ₁ : singularCoboundary ℚ N ℚ 1 ξ₁ = singularCochainMap ℚ ℚ 2 jN ψ₁)
    {d : C(closedBall (0 : ℂ) 1, N)}
    (hdN : ∀ a, jN (d a) ∈ D.upper.domain ∧ D.upper.time (jN (d a)) = 0 ∧
      D.upper.base (jN (d a)) = d a)
    (htop : ∀ z, jN (d (discRim z)) = D.band l hl (1, z))
    (hout₀ : ∀ a, jN (d a) ∉ (gluedFields F₀ hP₀).points)
    (hout₁ : ∀ a, jN (d a) ∉ (gluedFields F₁ hP₁).points)
    {s₀ s₁ : closedBall (0 : ℂ) 1 → ℂ × ℂ} (hs₀ : Continuous s₀)
    (hs₀n : ∀ a, IsSpinor (F₀.upperMap (d a)) (s₀ a) ∧ s₀ a ≠ 0) (hs₁ : Continuous s₁)
    (hs₁n : ∀ a, IsSpinor (F₁.upperMap (d a)) (s₁ a) ∧ s₁ a ≠ 0)
    {S : ℝ → ℝ → ℂ × ℂ} (hS : ContinuousOn (uncurry S) (Icc 0 1 ×ˢ univ))
    (hSp : ∀ τ ∈ Icc (0 : ℝ) 1, Periodic (S τ) (2 * π))
    (hSn : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ θ, IsSpinor (D.transfer (l (Circle.exp θ))
      (F₀.backForth F₁ (2 * τ - 1) (l (Circle.exp θ)))) (S τ θ) ∧ S τ θ ≠ 0)
    (hS0 : ∀ θ, S 0 θ = s₀ (discRim (Circle.exp θ)))
    {C : singularChain (unitInterval × Circle) 2}
    (hC : singularChainBoundary _ 2 C =
      Finsupp.single (SingularSimplex.ofPath
        (loopPath ⟨fun z => ((1 : unitInterval), z), by fun_prop⟩)) 1 -
      Finsupp.single (SingularSimplex.ofPath
        (loopPath ⟨fun z => ((0 : unitInterval), z), by fun_prop⟩)) 1) :
    ∃ k : ℤ, Winds (fun θ => spinorFactor (s₁ (discRim (Circle.exp θ))) (S 1 θ)) k ∧
      2 * (k : ℚ) =
        (loopValue ξ₀ (d.comp discRim) - z₀ -
          Finsupp.linearCombination ℤ ψ₀ (singularChainPush 2 (D.band l hl) C)) -
        (loopValue ξ₁ (d.comp discRim) - z₁ -
          Finsupp.linearCombination ℤ ψ₁ (singularChainPush 2 (D.band l hl) C)) := by
  classical
  -- the path of maps over the loop
  set E : Finset M := P₀.image Prod.snd ∪ P₁.image Prod.snd
  have hlE : ∀ z, l z ∈ (D.core ∪ (E : Set M))ᶜ := fun z h => by
    rcases h with h | h
    · exact hl z h
    · simp only [E, Finset.coe_union, Finset.coe_image, mem_union, mem_image, Finset.mem_coe] at h
      rcases h with ⟨q, hq, e⟩ | ⟨q, hq, e⟩
      exacts [hl₀ z q.1 (e ▸ hq), hl₁ z q.1 (e ▸ hq)]
  obtain ⟨hpc, hp0⟩ := backForth_spec F₀ F₁ ha (E := E)
    (fun q hq => Or.inl (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hq)))
    (fun q hq => Or.inl (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq)))
  set B : ℝ → Circle → ℝ × ℂ := fun τ z => F₀.backForth F₁ (2 * τ - 1) (l z) with hB
  have hu : ∀ {τ : ℝ}, τ ∈ Icc (0 : ℝ) 1 → 2 * τ - 1 ∈ Icc (-1 : ℝ) 1 := fun hτ =>
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hBc : ContinuousOn (uncurry B) (Icc 0 1 ×ˢ univ) :=
    hpc.comp (f := fun p : ℝ × Circle => (2 * p.1 - 1, l p.2))
      (Continuous.continuousOn (by fun_prop)) fun p hp => ⟨hu hp.1, hlE p.2⟩
  have hB0 : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ z, B τ z ≠ 0 := fun τ hτ z =>
    hp0 _ (hu hτ) _ (hl z) fun h => hlE z (Or.inr h)
  -- a lift of the path and a field never parallel to it
  obtain ⟨t, ht, htn⟩ := exists_lift_circle
    (F₀.continuous_lowerMap.comp l.continuous) fun z => F₀.lowerMap_ne_zero _
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hBhalf : ∀ z, B (1 / 2) z = F₀.lowerMap (l z) := fun z => by
    simp only [hB, JoinData.backForth]
    norm_num [F₀.joining_zero _ (hl z)]
  obtain ⟨Sb, hSb, hSbn, -⟩ := exists_lift_family_circle hBc hB0 hhalf ht
    fun z => by rw [hBhalf]; exact htn z
  set W : ℝ → Circle → ℝ × ℂ := fun τ z => spinorRotation (Sb (τ, z)) (0, 1) with hW
  have hWc : ContinuousOn (uncurry W) (Icc 0 1 ×ˢ univ) := by
    have h1 : Continuous fun s : ℂ × ℂ => spinorRotation s (0, 1) := by
      simp only [spinorRotation_apply]
      fun_prop
    exact h1.comp_continuousOn hSb
  have hWn : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ z (r : ℝ), W τ z ≠ r • B τ z := fun τ hτ z r e => by
    have hz : normal (Sb (τ, z)) (B τ z) = 0 := by
      obtain ⟨e1, e2⟩ := (hSbn τ hτ z).1
      rw [normal_eq]
      push_cast at e1 e2
      linear_combination (Sb (τ, z)).1 * e2 - (Sb (τ, z)).2 * e1
    have h2 := congrArg (normal (Sb (τ, z))) e
    rw [normal_smul, hz, mul_zero, hW, normal, spinorRotation_conj] at h2
    have hN : (Complex.normSq (Sb (τ, z)).1 + Complex.normSq (Sb (τ, z)).2) ^ 2 ≠ 0 :=
      pow_ne_zero _ (normSq_add_pos (hSbn τ hτ z).2).ne'
    simp only [Prod.smul_snd, smul_eq_zero, one_ne_zero, or_false] at h2
    exact hN h2
  -- the phase on the band
  have hph : ∀ q : unitInterval × Circle, D.phase (D.band l hl q) ∈ Icc (0 : ℝ) 1 ∧
      (1 - D.phase (D.band l hl q)) / 2 ∈ Icc (0 : ℝ) 1 ∧
      (1 + D.phase (D.band l hl q)) / 2 ∈ Icc (0 : ℝ) 1 := fun q => by
    have h := D.phase_mem (D.band l hl q)
    exact ⟨h, ⟨by linarith [h.2], by linarith [h.1]⟩, ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  have hphc : Continuous fun q : unitInterval × Circle => D.phase (D.band l hl q) := by
    simp only [(band_spec _).2.2]
    fun_prop
  let Y₀ : C(unitInterval × Circle, ℝ × ℂ) :=
    ⟨fun q => W ((1 - D.phase (D.band l hl q)) / 2) q.2,
      hWc.comp_continuous (f := fun q => ((1 - D.phase (D.band l hl q)) / 2, q.2))
        (((continuous_const.sub hphc).div_const 2).prodMk continuous_snd)
        fun q => ⟨(hph q).2.1, mem_univ _⟩⟩
  let Y₁ : C(unitInterval × Circle, ℝ × ℂ) :=
    ⟨fun q => W ((1 + D.phase (D.band l hl q)) / 2) q.2,
      hWc.comp_continuous (f := fun q => ((1 + D.phase (D.band l hl q)) / 2, q.2))
        (((continuous_const.add hphc).div_const 2).prodMk continuous_snd)
        fun q => ⟨(hph q).2.2, mem_univ _⟩⟩
  have hY₀ : ∀ q (r : ℝ), Y₀ q ≠ r • F₀.joining (D.phase (D.band l hl q)) (l q.2) := fun q r => by
    have e : B ((1 - D.phase (D.band l hl q)) / 2) q.2 =
        F₀.joining (D.phase (D.band l hl q)) (l q.2) := by
      simp only [hB, JoinData.backForth]
      rw [if_pos (by linarith [(hph q).1.1])]
      congr 1
      ring
    exact e ▸ hWn _ (hph q).2.1 q.2 r
  have hY₁ : ∀ q (r : ℝ), Y₁ q ≠ r • F₁.joining (D.phase (D.band l hl q)) (l q.2) := fun q r => by
    have e : B ((1 + D.phase (D.band l hl q)) / 2) q.2 =
        F₁.joining (D.phase (D.band l hl q)) (l q.2) := by
      simp only [hB, JoinData.backForth]
      split <;> rename_i h
      · rw [show D.phase (D.band l hl q) = 0 by linarith [(hph q).1.1]]
        norm_num [F₀.joining_zero _ (hl q.2), F₁.joining_zero _ (hl q.2), ha]
      · congr 1
        ring
    exact e ▸ hWn _ (hph q).2.2 q.2 r
  have hph0 : ∀ z, D.phase (D.band l hl (0, z)) = 0 := fun z => by
    rw [(band_spec _).2.2]
    norm_num
  have hph1 : ∀ z, D.phase (D.band l hl (1, z)) = 1 := fun z => by
    rw [(band_spec _).2.2]
    norm_num
  have hbottom := hend Y₀ (fun z r => by
    have h := hY₀ (0, z) r
    rwa [hph0, F₀.joining_zero _ (hl z)] at h) Y₁ fun z => by
      show W _ z = W _ z
      rw [hph0]
      norm_num
  -- the turns at the top
  set c : ℝ → Circle := fun θ => Circle.exp θ with hc
  have hexp : Continuous c := Circle.exp.continuous
  have hper : Periodic c (2 * π) := Circle.periodic_exp
  have htr : Continuous fun z => D.transfer (l z) :=
    D.continuousOn_transfer.comp_continuous l.continuous hl
  set y : ℝ → ℝ → ℝ × ℂ := fun τ θ => D.transfer (l (c θ)) (W τ (c θ)) with hy
  have hyc : ContinuousOn (uncurry y) (Icc 0 1 ×ˢ univ) :=
    ((htr.comp (hexp.comp continuous_snd)).continuousOn).clm_apply
      (hWc.comp (f := fun p : ℝ × ℝ => (p.1, c p.2)) (Continuous.continuousOn (by fun_prop))
        fun p hp => ⟨hp.1, mem_univ _⟩)
  have hyp : ∀ τ ∈ Icc (0 : ℝ) 1, Periodic (y τ) (2 * π) := fun τ _ θ => by
    simp only [hy, hper θ]
  have hy0 : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ θ (r : ℝ), y τ θ ≠ r • D.transfer (l (c θ)) (B τ (c θ)) :=
    fun τ hτ θ r e => hWn τ hτ (c θ) r (hinj _ (hl _) (e.trans ((D.transfer (l (c θ))).map_smul r _).symm))
  have hΨ0 : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ θ, D.transfer (l (c θ)) (B τ (c θ)) ≠ 0 := fun τ hτ θ e =>
    hB0 τ hτ (c θ) (hinj _ (hl _) (e.trans (map_zero _).symm))
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hrim : ∀ θ, D.across (l (c θ)) = d (discRim (c θ)) := fun θ => by
    obtain ⟨⟨hlow, hu'⟩, hb, -⟩ := band_spec (D := D) (hl := hl) (1, c θ)
    rw [← (hdN (discRim (c θ))).2.2, htop, D.base_eq _ ⟨hlow, hu'⟩, hb]
  have hlift₁ : ∀ θ, IsSpinor (D.transfer (l (c θ)) (B 1 (c θ))) (s₁ (discRim (c θ))) ∧
      s₁ (discRim (c θ)) ≠ 0 := fun θ => by
    have e : D.transfer (l (c θ)) (B 1 (c θ)) = F₁.upperMap (d (discRim (c θ))) := by
      rw [← hrim, ← F₁.joining_one _ (hl _)]
      simp only [hB, JoinData.backForth]
      norm_num
    exact e ▸ hs₁n _
  have hcy : ∀ τ ∈ Icc (0 : ℝ) 1, Continuous (y τ) := fun τ hτ =>
    hyc.comp_continuous (f := fun θ : ℝ => (τ, θ)) (continuous_const.prodMk continuous_id)
      fun θ => ⟨hτ, mem_univ _⟩
  have hn₀ : ∀ {s : ℝ → ℂ × ℂ} {τ : ℝ}, τ ∈ Icc (0 : ℝ) 1 → Continuous s → Periodic s (2 * π) →
      (∀ θ, IsSpinor (D.transfer (l (c θ)) (B τ (c θ))) (s θ) ∧ s θ ≠ 0) →
      ∃ m, Winds (fun θ => normal (s θ) (y τ θ)) m := fun {s τ} hτ hs hsp hsn =>
    exists_winds (Continuous.comp' (f := fun θ : ℝ => (s θ, y τ θ))
        (g := fun q : (ℂ × ℂ) × (ℝ × ℂ) => normal q.1 q.2) continuous_normal
        (hs.prodMk (hcy τ hτ)))
      (fun θ => normal_ne_zero (hΨ0 τ hτ θ) (hsn θ).1 (hsn θ).2 (hy0 τ hτ θ))
      fun θ => by simp only [hsp θ, hyp τ hτ θ]
  have hrimc : Continuous fun θ : ℝ => discRim (c θ) := discRim.continuous.comp hexp
  obtain ⟨m₀, hm₀⟩ := hn₀ h0m (s := fun θ => S 0 θ)
    (by rw [show (fun θ => S 0 θ) = fun θ => s₀ (discRim (c θ)) from funext hS0]
        exact hs₀.comp hrimc) (hSp 0 h0m) fun θ => hSn 0 h0m θ
  obtain ⟨m₁, hm₁⟩ := hn₀ h1m (s := fun θ => s₁ (discRim (c θ))) (hs₁.comp hrimc)
    (fun θ => by simp only [hper θ]) hlift₁
  obtain ⟨k, hk, hkw⟩ := exists_winds_spinorFactor_of_turns
    (Ψ := fun τ θ => D.transfer (l (c θ)) (B τ (c θ))) hΨ0 hS hSp hSn hyc hyp hy0
    (hs₁.comp hrimc) (fun θ => by simp only [Function.comp_apply, hper θ]) hlift₁ hm₀ hm₁
  refine ⟨k, hkw, ?_⟩
  have hv₀ := loopValue_band_eq h₀ hup hl₀ hY₀ hξ₀ hdN htop hout₀ hs₀ hs₀n (m := m₀) (by
    refine (funext fun θ => ?_ : (fun θ => normal (s₀ (discRim (c θ)))
      (D.transfer (l (c θ)) (Y₀ (1, c θ)))) = _) ▸ hm₀
    show normal (s₀ _) (D.transfer _ (W _ _)) = _
    rw [hph1, hS0]
    norm_num [hy]
    rfl) hC z₀
  have hv₁ := loopValue_band_eq h₁ hup hl₁ hY₁ hξ₁ hdN htop hout₁ hs₁ hs₁n (m := m₁) (by
    refine (funext fun θ => ?_ : (fun θ => normal (s₁ (discRim (c θ)))
      (D.transfer (l (c θ)) (Y₁ (1, c θ)))) = _) ▸ hm₁
    show normal (s₁ _) (D.transfer _ (W _ _)) = _
    rw [hph1]
    norm_num [hy]) hC z₁
  have hk' : (m₀ : ℚ) = 2 * k + m₁ := by exact_mod_cast hk
  linarith

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.TraceModel

end
