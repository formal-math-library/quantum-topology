/-
Flattening and transport of resolutions.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.Motion

/-!
# Flattening and transport of resolutions

A graded resolution in one fibre that is exact for a potential becomes a resolution in another fibre
for the flat form: Moser's theorem makes the potential flat, and transport along a path of
configurations leads to the other fibre.  One diffeomorphism of the slice does this for all
resolutions.

## Main results

* `SeidelSmith.IsMoserFamily.isPotentialMotion`: Moser's theorem as a motion.
* `SymplecticKhovanov.isPotentialMotion_of_isEvolution`: transport as a motion.
* `SymplecticKhovanov.exists_isResolution_planesImage`
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov Function Module Set
open FurtherProofs.SeidelSmith SeidelSmith SeidelSmith.Transport
open scoped ContDiff InnerProductSpace

noncomputable section

namespace SymplecticKhovanov

section Motions

variable {B E W : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup W] [NormedSpace ℂ W]
  [FiniteDimensional ℂ W] {G : B × E → W} {O : Set B} {b₀ : B} {N : ℝ} {Ψ : E → ℝ}
  {g g' : ℝ → E → E}

/-- **Moser's theorem**, as a motion from a potential to the flat one. -/
theorem _root_.SeidelSmith.IsMoserFamily.isPotentialMotion
    (hg : IsMoserFamily G (fun _ => b₀) (Icc 0 1) N (potentialSegment N Ψ) g g')
    (h : IsTameFamily G O) (hb₀ : b₀ ∈ O) :
    IsPotentialMotion G (fun _ => b₀) (fun r => potentialSegment N Ψ (1 - r))
      (fun r y => g (1 - r) (g' 1 y)) fun r y => g 1 (g' (1 - r) y) := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hr {r : ℝ} (h : r ∈ Icc (0 : ℝ) 1) : 1 - r ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.2 h.2, sub_le_self 1 h.1⟩
  obtain ⟨κ, hκ, he⟩ := hg.exact
  have hgd := differentiable_of_uncurry hg.contDiff
  have hgd' := differentiable_of_uncurry hg.contDiff_inverse
  have hg1 : ContDiff ℝ ∞ (g 1) := hg.contDiff.comp (contDiff_prodMk_right 1)
  have hg1' : ContDiff ℝ ∞ (g' 1) := hg.contDiff_inverse.comp (contDiff_prodMk_right 1)
  have hs : ContDiff ℝ ∞ fun q : ℝ × E => 1 - q.1 := contDiff_const.sub contDiff_fst
  have hu : ContDiff ℝ ∞ fun q : ℝ × E => (1 - q.1, g' 1 q.2) := hs.prodMk (hg1'.comp contDiff_snd)
  refine ⟨hg.contDiff.comp hu, hg1.comp (hg.contDiff_inverse.comp (hs.prodMk contDiff_snd)),
    fun r y => ?_, fun r y => ?_, fun y => ?_, fun r h =>
      (hg.mapsTo _ (hr h)).comp (hg.mapsTo_inverse 1 h1),
    fun r y => κ (1 - r) (g' 1 y) - κ 1 (g' 1 y), (hκ.comp hu).sub
      (hκ.comp (contDiff_const.prodMk (hg1'.comp contDiff_snd))), fun r h' y hy v hv => ?_⟩
  · simp only [hg.left_inverse, hg.right_inverse]
  · simp only [hg.left_inverse, hg.right_inverse]
  · simp only [sub_zero, hg.right_inverse]
  · have h2 : g' 1 y ∈ level G b₀ := hg.mapsTo_inverse 1 h1 hy
    have h3 : slope G (b₀, g' 1 y) (fderiv ℝ (g' 1) y v) = 0 := (h.mem_tangent_iff hb₀ h2 _).1
      (fderiv_mem_tangent (hgd' 1 y) (hg.mapsTo_inverse 1 h1) ((h.mem_tangent_iff hb₀ hy v).2 hv))
    have h4 := he _ (hr h') _ h2 _ h3
    have h5 := he 1 h1 _ h2 _ h3
    rw [hg.right_inverse, fderiv_fderiv_of_leftInverse (hgd 1) (hgd' 1) (hg.right_inverse 1)] at h5
    have hκd (r : ℝ) := (differentiable_of_uncurry hκ r (g' 1 y)).hasFDerivAt.comp y
      (hgd' 1 y).hasFDerivAt
    have h6 : HasFDerivAt (fun y => κ (1 - r) (g' 1 y) - κ 1 (g' 1 y)) _ y :=
      (hκd (1 - r)).sub (hκd 1)
    have h7 : fderiv ℝ (fun y => g (1 - r) (g' 1 y)) y v =
        fderiv ℝ (g (1 - r)) (g' 1 y) (fderiv ℝ (g' 1) y v) :=
      congrArg (fun T : E →L[ℝ] E => T v) (fderiv_fun_comp y (hgd _ _) (hgd' 1 y))
    rw [h6.fderiv, h7, h4, sub_zero, h5, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply]
    ring

omit [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℂ E] [FiniteDimensional ℂ W] in
/-- **Transport**, as a motion for the flat potentials. -/
theorem isPotentialMotion_of_isEvolution {c : ℝ → B} {φ : ℝ → ℝ → ℝ → E → E}
    (hφ : IsEvolution G (fun q : ℝ × ℝ => c q.2) (fun _ => 0) univ (Icc 0 1) φ) :
    IsPotentialMotion G c (fun _ y => 1 * ‖y‖ ^ 2 / 4) (fun r => φ 0 0 r) fun r => φ 0 r 0 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨κ, hκ, he⟩ := hφ.exists_primitive contDiff_const ordConnected_Icc
  refine ⟨hφ.contDiff.comp (f := fun q : ℝ × E => (0, 0, q.1, q.2)) (by fun_prop),
    hφ.contDiff.comp (f := fun q : ℝ × E => (0, q.1, 0, q.2)) (by fun_prop),
    fun r y => hφ.map_map 0 0 r y, fun r y => hφ.map_map 0 r 0 y, fun y => hφ.self 0 0 y,
    fun r hr y hy => hφ.mem 0 trivial 0 h0 r hr y hy, fun r => κ 0 0 r,
    hκ.comp (f := fun q : ℝ × E => (0, 0, q.1, q.2)) (by fun_prop), fun r hr y hy v hv => ?_⟩
  have h1 := he 0 trivial 0 h0 r hr y hy v hv
  rw [potentialForm_flat, potentialForm_flat, one_mul, one_mul, ← h1]
  simp [liouvilleForm, symplecticForm]

end Motions

/-- A resolution that is exact for the flat potential is one for the flat form. -/
theorem IsPotentialResolution.isResolution {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {d N : ℕ} {Y : Set E}
    {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {K : Set E} {a : E → ℝ} {L : (Fin N → Bool) → Set E}
    {b : (Fin N → Bool) → E → ℝ} {V : Set (PlaneSpace E N)} {θ : PlaneSpace E N → ℝ} {r : ℝ}
    (h : IsPotentialResolution Y η (fun y => 1 * ‖y‖ ^ 2 / 4) 1 K a L b V θ r) :
    IsResolution Y η K a L b V θ r := by
  obtain ⟨k, hk, he⟩ := h.isExactFor
  have h1 : ∀ p ∈ V, ∀ v ∈ tangent V p, liouvilleForm p v = fderiv ℝ k p v := fun p hp v hv => by
    rw [← he p hp v hv, potentialForm_planePotential, potentialForm_flat, one_mul, one_mul]
    · exact liouvilleForm_withLp p v
    · exact ((contDiff_const.mul (contDiff_norm_sq ℂ)).div_const 4).differentiable (n := 1)
        (by simp)
  refine ⟨h.toIsTrace, h.toIsTraceGrading, h.subset, h.isSubmanifold, fun p hp v hv w hw => ?_,
    ⟨univ, k, isOpen_univ, subset_univ _, hk.contDiffOn, fun p hp v hv => (h1 p hp v hv).symm⟩,
    h.isGrading⟩
  have h2 := symplecticForm_eq_zero_of_exact h.isSubmanifold contDiff_id hk (fun p hp v hv => by
    rw [fderiv_id]
    exact h1 p hp v hv) hp hv hw
  rwa [fderiv_id] at h2

/-- Gradings that continue along the same maps agree at the end if they agree at the beginning. -/
theorem eqOn_of_isGradedPotentialPath {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {d : ℕ} {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {F : ℝ → Set E} {Φ : ℝ → E → ℝ} {K : Set E}
    {f : ℝ → E → E} {a b a' b' : E → ℝ}
    (h : ∃ A, IsGradedPotentialPath η F Φ K f A ∧ (∀ y ∈ K, A y 0 = a y) ∧
      ∀ y ∈ K, a' (f 1 y) = A y 1)
    (h' : ∃ A, IsGradedPotentialPath η F Φ K f A ∧ (∀ y ∈ K, A y 0 = b y) ∧
      ∀ y ∈ K, b' (f 1 y) = A y 1) (hab : EqOn a b K) : EqOn a' b' (f 1 '' K) := by
  obtain ⟨A, hA, hA0, hA1⟩ := h
  obtain ⟨B, hB, hB0, hB1⟩ := h'
  rintro _ ⟨y, hy, rfl⟩
  rw [hA1 y hy, hB1 y hy]
  exact IsGradingAlong.eq (f := f) ⟨hA.continuousOn, hA.hasSquaredPhase⟩
    ⟨hB.continuousOn, hB.hasSquaredPhase⟩ (fun z hz => by rw [hA0 z hz, hB0 z hz, hab hz]) hy
    (right_mem_Icc.2 zero_le_one)

variable {m : ℕ} {x y : UnorderedConfigurationSpace (Fin (2 * m)) ℂ} {p : Path x y}

/-- **Flattening and transport**: one diffeomorphism for all resolutions.  The relation `T K a a'`
says that the grading `a` of `K` becomes the grading `a'` of the image. -/
theorem exists_isResolution_planesImage (hm : 1 ≤ m) {c : ℝ → Fin (2 * m) → ℂ} (hc : ContDiff ℝ ∞ c)
    (hp : HasTrace c p) {Φ : Slice m → ℝ}
    (hΦ : IsPotentialFamily (fibreEquation m) (fun _ : ℝ => c 0) (Icc 0 1) 1 fun _ => Φ) {N₁ : ℝ}
    (hN : 0 < N₁) :
    ∃ (φ φ' : Slice m → Slice m) (T : Set (Slice m) → (Slice m → ℝ) → (Slice m → ℝ) → Prop),
      (ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ φ' ∧ LeftInverse φ' φ) ∧
      (∀ {K a b a' b'}, T K a a' → T K b b' → EqOn a b K → EqOn a' b' (φ '' K)) ∧
      (∀ {K a a'}, T K a a' → LinkedAlong p K a (φ '' K) a' ∧
        IsExactPath (2 * m) (fun _ => fibre m (c 1)) (φ '' K) fun _ => id) ∧
      ∀ {N : ℕ} {K : Set (Slice m)} {a : Slice m → ℝ} {L : (Fin N → Bool) → Set (Slice m)}
        {b : (Fin N → Bool) → Slice m → ℝ} {W : Set (PlaneSpace (Slice m) N)}
        {θ : PlaneSpace (Slice m) N → ℝ} {r : ℝ}, IsTrace (2 * m) K L W r →
        W ⊆ overPlanes (fibre m (c 0)) N → IsExactFor (planePotential Φ N₁) W →
        IsGrading (planeVolume N (fibreVolume m)) W θ → IsTraceGrading K a L b θ r →
        (IsCompact K ∧ HigherBord.IsSubmanifold (2 * m) K) →
        (∀ S, IsCompact (L S) ∧ HigherBord.IsSubmanifold (2 * m) (L S)) →
        ∃ a' b' θ' r', IsResolution (fibre m (c 1)) (fibreVolume m) (φ '' K) a' (fun S => φ '' L S)
            b' (planesImage φ (√N₁) W) θ' r' ∧ T K a a' ∧ ∀ S, T (L S) (b S) (b' S) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hcO : ∀ r ∈ Icc (0 : ℝ) 1, c r ∈ {μ | Injective μ} := fun r hr => (hp ⟨r, hr⟩).1
  have hG := isTameFamily_fibreEquation hm
  have hS : IsPotentialFamily (fibreEquation m) (fun _ : ℝ => c 0) (Icc 0 1) 1
      (potentialSegment 1 Φ) :=
    (isPotentialFamily_flat one_pos).convex hΦ contDiff_id fun _ h => h
  have hS' : IsPotentialFamily (fibreEquation m) (fun _ : ℝ => c 0) (Icc 0 1) 1
      fun r => potentialSegment 1 Φ (1 - r) :=
    hS.comp (ι := fun r : ℝ => 1 - r) (by fun_prop) fun r hr =>
      ⟨sub_nonneg.2 hr.2, sub_le_self 1 hr.1⟩
  obtain ⟨g, g', hg, -⟩ := hS.exists_isMoserFamily hG contDiff_const isCompact_Icc fun _ _ =>
    hcO 0 h0
  obtain ⟨ψ, hψ⟩ := hG.exists_isEvolution (isCompact_Icc.image hc.continuous)
    (image_subset_iff.2 hcO) (b := fun q : ℝ × ℝ => c q.2) (hc.comp contDiff_snd) (σ := fun _ => 0)
    contDiff_const (S := univ) ordConnected_Icc fun q _ s hs => mem_image_of_mem _ hs
  have hA := hg.isPotentialMotion hG (hcO 0 h0)
  have hB := isPotentialMotion_of_isEvolution hψ
  have e1 : potentialSegment 1 Φ (1 - 0) = Φ := funext fun y => by simp [potentialSegment]
  have e2 : potentialSegment 1 Φ (1 - 1) = fun y => 1 * ‖y‖ ^ 2 / 4 := funext fun y => by
    simp [potentialSegment]
  have hι : ContDiff ℝ ∞ fun q : Slice m => ((1 : ℝ), q) := contDiff_prodMk_right 1
  refine ⟨fun y => ψ 0 0 1 (g (1 - 1) (g' 1 y)), fun y => g 1 (g' (1 - 1) (ψ 0 1 0 y)),
    fun K a a₂ => ∃ a₁ : Slice m → ℝ,
    (∃ A, IsGradedPotentialPath (fibreVolume m) (fun _ => level (fibreEquation m) (c 0))
      (fun r => potentialSegment 1 Φ (1 - r)) K (fun r y => g (1 - r) (g' 1 y)) A ∧
      (∀ y ∈ K, A y 0 = a y) ∧ ∀ y ∈ K, a₁ (g (1 - 1) (g' 1 y)) = A y 1) ∧
    ∃ A, IsGradedPotentialPath (fibreVolume m) (fun r => level (fibreEquation m) (c r))
      (fun _ y => 1 * ‖y‖ ^ 2 / 4) ((fun y => g (1 - 1) (g' 1 y)) '' K) (fun r => ψ 0 0 r) A ∧
      (∀ y ∈ (fun y => g (1 - 1) (g' 1 y)) '' K, A y 0 = a₁ y) ∧
      ∀ y ∈ (fun y => g (1 - 1) (g' 1 y)) '' K, a₂ (ψ 0 0 1 y) = A y 1,
    ⟨(hB.contDiff.comp hι).comp (hA.contDiff.comp hι),
      (hA.contDiff_inverse.comp hι).comp (hB.contDiff_inverse.comp hι), fun y => ?_⟩, ?_, ?_, ?_⟩
  · simp only [hψ.map_map, hg.left_inverse, hg.right_inverse]
  · rintro K a b a' b' ⟨a₁, H₁, H₂⟩ ⟨b₁, H₁', H₂'⟩ hab
    have h := eqOn_of_isGradedPotentialPath H₂ H₂' (eqOn_of_isGradedPotentialPath H₁ H₁' hab)
    rwa [image_image] at h
  · -- the parts are linked to their images
    rintro K a a₂ ⟨a₁, H₁, H₂⟩
    simp only [level_fibreEquation hm] at H₁ H₂
    obtain ⟨A, hA, hA0, hA1⟩ := H₁
    obtain ⟨A', hA', hA0', hA1'⟩ := H₂
    have hf := hA'.member h1
    obtain ⟨k, hk, he⟩ := hf.exact
    rw [image_image] at hf he
    have l₁ : LinkedAlong (Path.refl x) K a ((fun y => g (1 - 1) (g' 1 y)) '' K) a₁ :=
      ⟨fun _ => c 0, Path.refl x, _, _, A, contDiff_const, fun _ => by simpa using hp 0, .refl _,
        hS', hA, hA0, rfl, hA1⟩
    have l₂ : LinkedAlong p ((fun y => g (1 - 1) (g' 1 y)) '' K) a₁
        ((fun y => ψ 0 0 1 (g (1 - 1) (g' 1 y))) '' K) a₂ :=
      ⟨c, p, _, _, A', hc, hp, .refl _, isPotentialFamily_flat one_pos, hA', hA0',
        image_image _ _ _, hA1'⟩
    exact ⟨(l₁.trans l₂).of_homotopic (.refl_trans p), { hf with
      exact := ⟨k, hk, fun r hr z hz v hv => (he r hr z hz v hv).symm ▸
        ((potentialForm_flat 1 _ _).trans (one_mul _)).symm⟩ }⟩
  · intro N K a L b W θ r hW hWY he hθ hab hK hL
    have hd := finrank_slice_eq_add m
    have hν := isVolumeFamily_fibreEquation hm
    have hV : IsPotentialResolution (level (fibreEquation m) (c 0)) (fibreVolume m)
        (potentialSegment 1 Φ (1 - 0)) N₁ K a L b W θ r := by
      rw [e1, level_fibreEquation hm]
      exact ⟨hW, hab, hWY, he, hθ, hK, hL⟩
    obtain ⟨a₁, b₁, θ₁, hV₁, hK₁, hL₁⟩ := hA.exists_isPotentialResolution hG hd hν
      (fun _ _ => hcO 0 h0) hS' hN hV (Real.sqrt_pos.2 hN)
    rw [e2, Real.sq_sqrt hN.le, div_self hN.ne'] at hV₁
    obtain ⟨a₂, b₂, θ₂, hV₂, hK₂, hL₂⟩ := hB.exists_isPotentialResolution hG hd hν hcO
      (isPotentialFamily_flat one_pos) one_pos hV₁ one_pos
    rw [one_pow, div_one, level_fibreEquation hm] at hV₂
    have h2 := hV₂.isResolution
    simp only [image_image] at h2
    have h3 : planesImage (ψ 0 0 1) 1 (planesImage (fun y => g (1 - 1) (g' 1 y)) (√N₁) W) =
        planesImage (fun y => ψ 0 0 1 (g (1 - 1) (g' 1 y))) (√N₁) W :=
      (image_image _ _ _).trans (image_congr fun q _ =>
        WithLp.ofLp_injective 2 (Prod.ext rfl (one_smul ℝ (√N₁ • q.snd))))
    exact ⟨a₂, b₂, θ₂, _, h3 ▸ h2, ⟨a₁, hK₁, hK₂⟩, fun S => ⟨b₁ S, hL₁ S, hL₂ S⟩⟩

end SymplecticKhovanov
