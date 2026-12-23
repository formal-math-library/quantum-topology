/-
A submanifold over the planes and its push along a flow that turns the planes.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Invariance
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PlaneBox
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PlaneFlow
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.RealEdges

/-!
# A submanifold and its push

A submanifold of the product with planes, which lies on the axes far out, and its push along a
Hamiltonian flow that turns the planes there are a confined pair.  Far out the fourth powers of the
coordinates of the planes are holomorphic along a disc, and of constant argument on each edge.

## Main results

* `SeidelSmith.IsDiscBetween.norm_le_of_real_edges`: functions that are real on the edges of a disc.
* `SeidelSmith.IsTamedStructure.isConfinedPair`: exact submanifolds whose discs stay in a compact
  subset.
* `SymplecticKhovanov.exists_isConfinedPair_push`: the submanifold and its push.
-/

open EmbeddedKahler Function Set SeidelSmith HeegaardFloer Metric FloerAnalysis
open FurtherTheory.SymplecticKhovanov
open scoped Manifold ContDiff Topology InnerProductSpace

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {x y : X} {u : C(closedBall (0 : ℂ) 1, X)}

/-- **Functions that are real on the edges of a disc.**  Let a function on the manifold be
holomorphic where it is large, and there real on the two submanifolds, up to constant factors.  Then
it is bounded along discs. -/
theorem IsDiscBetween.norm_le_of_real_edges (hu : IsDiscBetween Tα Tβ J x y u)
    (hT : IsStraightPair (d := d) Tα Tβ) (hJ : Orientation.IsTamedPath Tα Tβ J) {f : X → ℂ}
    (hf : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ f) {ρ : ℝ}
    (hol : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, ρ < ‖f p‖ → ∀ v : TangentSpace 𝓘(ℝ, Fin d → ℂ) p,
      derivAt f p (J s p v) = Complex.I * derivAt f p v) {c c' : ℂ} (hc : c ≠ 0) (hc' : c' ≠ 0)
    (hα : ∀ p ∈ Tα, ρ < ‖f p‖ → (c * f p).im = 0) (hβ : ∀ p ∈ Tβ, ρ < ‖f p‖ → (c' * f p).im = 0)
    (hx : ‖f x‖ < ρ) (hy : ‖f y‖ < ρ) (z : closedBall (0 : ℂ) 1) : ‖f (u z)‖ ≤ ρ := by
  have hsol := isStripSolution_stripForm hJ.1.1 hu.isWhitneyDisk hu.isHolomorphicDisk
    (hT.smooth_disc hJ hu.left_mem hu.right_mem hu.isWhitneyDisk hu.isHolomorphicDisk).1
  set g : ℂ → ℂ := fun w => f (stripForm u (w.re, w.im)) with hg
  have hg' : g = (f ∘ stripForm u) ∘ Complex.equivRealProdCLM := rfl
  have hs : ContDiffOn ℝ ∞ (f ∘ stripForm u) (Icc (0 : ℝ) 1 ×ˢ univ) :=
    (hf.comp_contMDiffOn (hsol.contMDiffOn.mono (by simp))).contDiffOn
  have hgs : ContDiffOn ℝ 1 g {w | w.re ∈ Icc (0 : ℝ) 1} :=
    ((hs.comp Complex.equivRealProdCLM.contDiff.contDiffOn fun w hw => ⟨hw, mem_univ _⟩).of_le
      (by simp))
  have hgd : ∀ w : ℂ, w.re ∈ Ioo (0 : ℝ) 1 → ρ < ‖g w‖ → DifferentiableAt ℂ g w := by
    intro w hw hlt
    have h1 : (Icc (0 : ℝ) 1 ×ˢ univ : Set (ℝ × ℝ)) ∈ 𝓝 (w.re, w.im) :=
      prod_mem_nhds (Icc_mem_nhds hw.1 hw.2) Filter.univ_mem
    have h2 := StripDisc.fderiv_comp_equation (A := Complex.I • ContinuousLinearMap.id ℝ ℂ)
      (((hsol.contMDiffOn.mono (by simp)).contMDiffAt h1).mdifferentiableAt (by simp))
      ((hf _).mdifferentiableAt (by simp)) (hol w.re (Ioo_subset_Icc_self hw) _ hlt)
      (hsol.equation (w.re, w.im) ⟨mem_univ _, hw, mem_univ _⟩)
    have h3 : DifferentiableAt ℝ (f ∘ stripForm u) (Complex.equivRealProdCLM w) :=
      (hs.contDiffAt h1).differentiableAt (by simp)
    refine differentiableAt_complex_iff_differentiableAt_real.2
      ⟨h3.comp w Complex.equivRealProdCLM.differentiableAt, ?_⟩
    rw [hg', fderiv_comp w h3 Complex.equivRealProdCLM.differentiableAt,
      ContinuousLinearEquiv.fderiv]
    have h4 : fderiv ℝ (f ∘ stripForm u) (w.re, w.im) (1, 0) +
      Complex.I * fderiv ℝ (f ∘ stripForm u) (w.re, w.im) (0, 1) = 0 := h2
    change fderiv ℝ (f ∘ stripForm u) (w.re, w.im) (Complex.I.re, Complex.I.im) =
      Complex.I * fderiv ℝ (f ∘ stripForm u) (w.re, w.im) ((1 : ℂ).re, (1 : ℂ).im)
    simp only [Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]
    linear_combination (-Complex.I) * h4 + fderiv ℝ (f ∘ stripForm u) (w.re, w.im) (0, 1) *
      Complex.I_mul_I
  obtain ⟨S, hS⟩ := StripDisc.exists_mapsTo_halfStrip_bot hu.isWhitneyDisk
    ((hf.continuous.norm.continuousAt (x := x)).preimage_mem_nhds (Iio_mem_nhds hx))
  obtain ⟨S', hS'⟩ := StripDisc.exists_mapsTo_halfStrip_top hu.isWhitneyDisk
    ((hf.continuous.norm.continuousAt (x := y)).preimage_mem_nhds (Iio_mem_nhds hy))
  have hend (w : ℂ) (hw : w.re ∈ Icc (0 : ℝ) 1) (hle : max S S' ≤ |w.im|) : ‖g w‖ ≤ ρ := by
    obtain h | h := le_total 0 w.im
    · rw [abs_of_nonneg h] at hle
      exact (hS' (x := (w.re, w.im)) ⟨hw, (le_max_right _ _).trans hle⟩).le
    · rw [abs_of_nonpos h] at hle
      have h1 := hS (x := (w.re, -w.im)) ⟨hw, (le_max_left _ _).trans hle⟩
      simp only [neg_neg] at h1
      exact h1.le
  have key (w : ℂ) (hw : w.re ∈ Icc (0 : ℝ) 1) : ‖g w‖ ≤ ρ :=
    SymplecticKhovanov.norm_le_of_real_edges hgs ((norm_nonneg _).trans hx.le) hgd hc' hc
      (fun w hw => hβ _ (by simpa [hw] using hsol.edge_zero w.im (mem_univ _)))
      (fun w hw => hα _ (by simpa [hw] using hsol.edge_one w.im (mem_univ _))) hend hw
  refine StripPath.denseRange_stripPoint.induction_on (p := fun z => ‖f (u z)‖ ≤ ρ) z
    (isClosed_le (hf.continuous.comp u.continuous).norm continuous_const) fun q => ?_
  exact StripPath.stripArc_eq_stripForm u q.1 q.2 ▸ key ⟨q.2, q.1⟩ q.2.2

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {M : Type} [TopologicalSpace M]
  [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {ι : M → E} {C K : Set M}
  {L₀ L₁ : Set E} {k₀ k₁ : E → ℝ} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}

/-- The Liouville form is half of the symplectic form. -/
theorem half_imInner_apply (y v : E) : ((1 / 2 : ℝ) • imInner E) y v = liouvilleForm y v := by
  rw [liouvilleForm, symplecticForm, smul_apply, smul_apply, imInner_apply, smul_eq_mul,
    one_div_mul_eq_div]

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] in
/-- The exterior derivative of the Liouville form is the symplectic form. -/
theorem taming_half_imInner (e : M → E) {x : M} (A : TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ]
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x) (a : TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    taming e ((1 / 2 : ℝ) • imInner E) A a =
      symplecticForm (derivAt e x a) (derivAt e x (A a)) := by
  let θ : E →L[ℝ] E →L[ℝ] ℝ := (1 / 2 : ℝ) • imInner E
  have hθ (y v : E) : θ y v = liouvilleForm y v := half_imInner_apply y v
  change curl θ (e x) _ _ = _
  rw [curl, θ.fderiv, hθ, hθ, liouvilleForm, liouvilleForm, symplecticForm, symplecticForm,
    im_inner_symm (derivAt e x a)]
  ring

variable (hι : IsKahlerEmbedding (d := d) ι)
include hι

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] in
/-- A primitive of the Liouville form on a subset of the space is one on its preimage. -/
theorem isExactSubset_of_primitive (hk₀ : ContDiff ℝ ∞ k₀)
    (hL₀ : ∀ y ∈ L₀, ∀ v ∈ tangent L₀ y, fderiv ℝ k₀ y v = liouvilleForm y v) :
    IsExactSubset (d := d) ι (ι ⁻¹' L₀) := by
  refine ⟨k₀ ∘ ι, hk₀.contMDiff.comp hι.1.contMDiff, fun m hm v hv => ?_⟩
  have h1 : HasMFDerivAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℝ) (k₀ ∘ ι) m
      ((fderiv ℝ k₀ (ι m)).comp (differentialAt (d := d) ι m)) :=
    ((hk₀.differentiable (by simp) _).hasFDerivAt.hasMFDerivAt).comp m
      ((hι.1.contMDiff m).mdifferentiableAt (by simp)).hasMFDerivAt
  rw [← hL₀ _ hm _ (differentialAt_mem_tangent hι hv), derivAt, h1.mfderiv]
  rfl

/-- **Two exact submanifolds whose discs stay in a compact subset are a confined pair.** -/
theorem IsTamedStructure.isConfinedPair [FiniteDimensional ℂ E] (hJ : IsTamedStructure ι C J)
    (hs : IsStraightPair (d := d) (ι ⁻¹' L₀) (ι ⁻¹' L₁)) (hc₀ : IsClosed L₀) (hc₁ : IsClosed L₁)
    (hfin : (ι ⁻¹' L₀ ∩ ι ⁻¹' L₁).Finite) (hk₀ : ContDiff ℝ ∞ k₀) (hk₁ : ContDiff ℝ ∞ k₁)
    (hL₀ : ∀ y ∈ L₀, ∀ v ∈ tangent L₀ y, fderiv ℝ k₀ y v = liouvilleForm y v)
    (hL₁ : ∀ y ∈ L₁, ∀ v ∈ tangent L₁ y, fderiv ℝ k₁ y v = liouvilleForm y v) (hK : IsCompact K)
    (hdisc : Orientation.IsTamedPath (ι ⁻¹' L₀) (ι ⁻¹' L₁) J → ∀ x y u,
      IsDiscBetween (ι ⁻¹' L₀) (ι ⁻¹' L₁) J x y u → ∀ z, u z ∈ K) :
    IsConfinedPair (ι ⁻¹' L₀) (ι ⁻¹' L₁) J ι ((1 / 2 : ℝ) • imInner E) k₀ k₁ K := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have hJt : Orientation.IsTamedPath (ι ⁻¹' L₀) (ι ⁻¹' L₁) J := hJ.isTamedPath hι
    ((isExactSubset_of_primitive hι hk₀ hL₀).inducedForm_eq_zero hι hs.flattened_fst)
    ((isExactSubset_of_primitive hι hk₁ hL₁).inducedForm_eq_zero hι hs.flattened_snd)
  have hemb : Topology.IsClosedEmbedding ι := ⟨hι.1.isEmbedding, hι.2.1⟩
  let θ : E →L[ℝ] E →L[ℝ] ℝ := (1 / 2 : ℝ) • imInner E
  have hprim : ∀ {L : Set E} {k : E → ℝ},
      (∀ y ∈ L, ∀ v ∈ tangent L y, fderiv ℝ k y v = liouvilleForm y v) →
      IsPrimitiveOn θ k (ι '' (ι ⁻¹' L)) := fun {L k} hk y hy w hw => by
    have hy' := image_preimage_subset ι L hy
    exact (half_imInner_apply y w).trans
      (hk y hy' w (Submodule.subset_span (tangentConeAt_mono (image_preimage_subset ι L) hw))).symm
  exact {
    straight := hs
    tamedPath := hJt
    isClosed_fst := hc₀.preimage hemb.continuous
    isClosed_snd := hc₁.preimage hemb.continuous
    finite_inter := hfin
    contMDiff := hι.1.contMDiff
    isClosedEmbedding := hemb
    injective_mfderiv := injective_mfderiv_of_isKahlerEmbedding hι
    contDiff_form := θ.contDiff
    contDiff_fst := hk₀
    contDiff_snd := hk₁
    isPrimitiveOn_fst := hprim hL₀
    isPrimitiveOn_snd := hprim hL₁
    isCompact := hK
    taming_pos := fun s hs x _ a ha =>
      (hJ.pos s hs x a ha).trans_eq (taming_half_imInner ι _ a).symm
    mem_of_disc := fun x hx y hy u hu hol => hdisc hJt x y u ⟨hx, hy, hu, hol⟩ }

end

end SeidelSmith

namespace SymplecticKhovanov

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] {G : E → W}
  {d N : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {ι : M → E} {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ}
  {V : Set (PlaneSpace E N)} {θ : PlaneSpace E N → ℝ} {H : PlaneSpace E N → ℝ}
  {Φ : ℝ × PlaneSpace E N → PlaneSpace E N} {F : ℝ → M × (Fin N → ℂ) → M × (Fin N → ℂ)}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] in
/-- The fourth power of a coordinate of the planes, and its derivative. -/
theorem hasMFDerivAt_plane_pow (k : Fin N) (p : M × (Fin N → ℂ)) :
    HasMFDerivAt 𝓘(ℝ, Fin (d + N) → ℂ) 𝓘(ℝ, ℂ) (fun p : M × (Fin N → ℂ) => (p.2 k) ^ 4) p
      ((((4 * (p.2 k) ^ 3) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ)
        k).restrictScalars ℝ).comp (joinSplitting d N).snd) := by
  have h1 : HasFDerivAt (fun ζ : Fin N → ℂ => (ζ k) ^ 4) ((4 * (p.2 k) ^ 3) •
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) k) p.2 := by
    simpa using (hasFDerivAt_apply (𝕜 := ℂ) k p.2).pow 4
  exact (h1.restrictScalars ℝ).hasMFDerivAt.comp p (hasMFDerivAt_joinSnd p)

/-- **A submanifold and its push are a confined pair.** -/
theorem exists_isConfinedPair_push (hY : IsRegularFibre G (range ι))
    (hι : IsKahlerEmbedding (d := d) ι) {s : ℝ} (hs : 0 < s)
    (hV : IsGradedLagrangian (overPlanes (range ι) N) (planeVolume N η) V θ) (hVc : IsClosed V)
    (hVb : Bornology.IsBounded (WithLp.fst '' V)) {C : Set M} (hC : IsCompact C) {R : ℝ}
    (hV4 : ∀ p ∈ V, ∀ k, s * R ≤ ‖p.snd k‖ → ((p.snd k) ^ 4).im = 0)
    (hH : ContDiff ℝ ∞ H)
    (hΦ : IsLevelFlow (fun p : PlaneSpace E N => G p.fst) (overPlanes (range ι) N) H Φ)
    (hFΦ : ∀ t p, planesEmbedding s N ι (F t p) = Φ (t, planesEmbedding s N ι p))
    {S : Set ℂ} (hF : IsPlaneFlow (d := d) (planesEmbedding s N ι) C S R 1 F) {σ : ℝ}
    (hT : IsStraightPair (d := d + N) (F (-σ) '' (planesEmbedding s N ι ⁻¹' V))
      (planesEmbedding s N ι ⁻¹' V))
    (hfin : (F (-σ) '' (planesEmbedding s N ι ⁻¹' V) ∩ planesEmbedding s N ι ⁻¹' V).Finite)
    {B : Set M} (hB : IsCompact B) {R' : ℝ} :
    ∃ gα gβ : PlaneSpace E N → ℝ, ∃ B' : Set (M × (Fin N → ℂ)),
      ∀ K : EndomorphismPath 𝓘(ℝ, Fin (d + N) → ℂ) (M × (Fin N → ℂ)),
        IsTamedStructure (planesEmbedding s N ι) {p | p.1 ∈ B ∧ ∀ k, ‖p.2 k‖ ≤ R'} K →
        IsConfinedPair (F (-σ) '' (planesEmbedding s N ι ⁻¹' V)) (planesEmbedding s N ι ⁻¹' V) K
          (planesEmbedding s N ι) ((1 / 2 : ℝ) • imInner (PlaneSpace E N)) gα gβ B' := by
  set κ : M × (Fin N → ℂ) → PlaneSpace E N := planesEmbedding s N ι with hκ_def
  have hκ : IsKahlerEmbedding (d := d + N) κ := isKahlerEmbedding_planesEmbedding hs hι
  have hinj : Injective κ := hκ.1.isEmbedding.injective
  have hinv (t : ℝ) (y : PlaneSpace E N) : Φ (t, Φ (-t, y)) = y := by
    rw [← hΦ.add, add_neg_cancel, hΦ.zero]
  have hFV (p) (hp : p ∈ κ ⁻¹' ((fun y => Φ (-σ, y)) '' V)) : κ (F σ p) ∈ V := by
    obtain ⟨y, hy, hyp⟩ := hp
    rwa [hFΦ, ← hyp, hinv]
  have hVκ : V ⊆ range κ := hV.1.trans (range_planesEmbedding hs.ne').ge
  have hpush : F (-σ) '' (κ ⁻¹' V) = κ ⁻¹' ((fun y => Φ (-σ, y)) '' V) := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨κ p, hp, (hFΦ _ _).symm⟩
    · rintro ⟨y, hy, hyq⟩
      obtain ⟨p, rfl⟩ := hVκ hy
      exact ⟨p, hy, hinj ((hFΦ _ _).trans hyq)⟩
  obtain ⟨k, hk, hkV⟩ := exists_contDiff_primitive hV hVc
  obtain ⟨k', hk', hkV'⟩ := hΦ.exists_primitive_image (hY.overPlanes N) hH (-σ) hV.1 hk hkV
  have hcl : IsClosed ((fun y => Φ (-σ, y)) '' V) := by
    rw [image_eq_preimage_of_inverse (g := fun y => Φ (σ, y)) (hinv σ)
      fun y => by simpa using hinv (-σ) y]
    exact hVc.preimage (hΦ.contDiff.continuous.comp (by fun_prop))
  -- the box
  have hιc : Topology.IsClosedEmbedding ι := ⟨hι.1.isEmbedding, hι.2.1⟩
  obtain ⟨ρ, hρ⟩ := ((((hB.union hC).image hιc.continuous).isBounded).union hVb).exists_norm_le
  obtain ⟨R₀, hR₀⟩ := (hfin.image fun p => ‖p.2‖).bddAbove
  refine ⟨k', k, planeBox N ι ρ (max (max R' R) (max 0 R₀ + 1)), fun K hK => ?_⟩
  rw [hpush] at hT hfin ⊢
  have hI (v : Fin (d + N) → ℂ) : (joinEquiv d N).symm (Complex.I • v) =
      Complex.I • (joinEquiv d N).symm v :=
    (joinEquiv d N).symm_apply_eq.2 (by rw [joinEquiv_smul, (joinEquiv d N).apply_symm_apply])
  refine hK.isConfinedPair hκ hT hcl hVc hfin hk' hk hkV' hkV (isCompact_planeBox hιc)
    fun hKt x y u hu z => ⟨?_, fun j => ?_⟩
  · refine norm_disc_le (ι := fun p : M × (Fin N → ℂ) => ι p.1) (D := fun p =>
      (differentialAt ι p.1).comp (joinSplitting d N).fst) (fun p => ?_) (fun p v => ?_)
      hu.isHolomorphicDisk.1 (fun z hz hlt => (hu.isHolomorphicDisk.2 z hz).trans ?_)
      (fun z hz => ?_) z
    · exact ((hι.1.contMDiff p.1).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
        (hasMFDerivAt_joinFst p)
    · exact (congrArg (fun w : (Fin d → ℂ) × (Fin N → ℂ) => differentialAt ι p.1 w.1)
        (hI v)).trans (hι.2.2 _ _)
    · rw [hK.eq_complexStructure _ (MultiplicityPositive.stripCoordinate_mem_Icc hz) _ fun hp =>
        hlt.not_ge (hρ _ (.inl (mem_image_of_mem ι (.inl hp.1))))]
    · obtain h | h := (le_total 0 (z : ℂ).re).imp (hu.isWhitneyDisk.2.2.1 z hz)
        (hu.isWhitneyDisk.2.2.2 z hz)
      · by_cases hzC : (u z).1 ∈ C
        · exact hρ _ (.inl (mem_image_of_mem ι (.inr hzC)))
        · rw [← hF.fst_eq σ (u z) (.inl hzC)]
          exact hρ _ (.inr (mem_image_of_mem WithLp.fst (hFV _ h)))
      · exact hρ _ (.inr (mem_image_of_mem WithLp.fst h))
  · set ρ' := max (max R' R) (max 0 R₀ + 1) with hρ'
    have hρ0 : 0 ≤ ρ' := ((le_max_left 0 R₀).trans (lt_add_one _).le).trans (le_max_right _ _)
    have hlt (ζ : ℂ) (h : ρ' ^ 4 < ‖ζ ^ 4‖) : ρ' < ‖ζ‖ :=
      lt_of_pow_lt_pow_left₀ 4 (norm_nonneg ζ) (by rwa [norm_pow] at h)
    have hx (x) (hx : x ∈ κ ⁻¹' ((fun y => Φ (-σ, y)) '' V) ∩ κ ⁻¹' V) :
        ‖(x.2 j) ^ 4‖ < ρ' ^ 4 := by
      rw [norm_pow]
      refine pow_lt_pow_left₀ ?_ (norm_nonneg _) (by norm_num)
      have h1 := (norm_le_pi_norm x.2 j).trans (hR₀ (mem_image_of_mem _ (hpush ▸ hx)))
      exact h1.trans_lt (((le_max_right _ _).trans_lt (lt_add_one _)).trans_le (le_max_right _ _))
    have hreal (ζ : ℂ) : (((s : ℂ) * ζ) ^ 4).im = 0 → (ζ ^ 4).im = 0 := fun h => by
      rw [mul_pow, ← Complex.ofReal_pow, Complex.im_ofReal_mul] at h
      exact (mul_eq_zero.1 h).resolve_left (by positivity)
    have h1 := hu.norm_le_of_real_edges hT hKt (f := fun p => (p.2 j) ^ 4) (ρ := ρ' ^ 4)
      (c := Complex.exp (-(σ : ℂ) * Complex.I) ^ 4) (c' := 1) ?_ ?_ (by simp) one_ne_zero ?_ ?_
      (hx x hu.left_mem) (hx y hu.right_mem) z
    · rw [norm_pow] at h1
      exact le_of_pow_le_pow_left₀ (by norm_num) hρ0 h1
    · exact ((contDiff_apply ℝ ℂ j).pow 4).contMDiff.comp (contMDiff_snd.comp contMDiff_ofJoined)
    · intro t ht p hp v
      rw [hK.eq_complexStructure t ht p fun h => ((le_max_left R' R).trans
        (le_max_left _ _)).not_gt ((hlt _ hp).trans_le (h.2 j)), SeidelSmith.derivAt,
        (hasMFDerivAt_plane_pow (d := d) j p).mfderiv]
      have h2 := congrArg (fun w : (Fin d → ℂ) × (Fin N → ℂ) => 4 * (p.2 j) ^ 3 * w.2 j) (hI v)
      refine h2.trans ?_
      exact mul_left_comm _ _ _
    · intro p hp hpj
      have h2 := (hlt _ hpj).le.trans' ((le_max_right R' R).trans (le_max_left _ _))
      have h3 := hF.snd_eq_exp σ p j h2
      rw [Pi.one_apply, mul_one] at h3
      rw [← mul_pow, ← h3]
      refine hreal _ (hV4 _ (hFV p hp) j ?_)
      change _ ≤ ‖s • (F σ p).2 j‖
      rw [norm_smul, h3, norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul,
        Real.norm_of_nonneg hs.le]
      exact mul_le_mul_of_nonneg_left h2 hs.le
    · intro p hp hpj
      have h2 := (hlt _ hpj).le.trans' ((le_max_right R' R).trans (le_max_left _ _))
      rw [one_mul]
      refine hreal _ (hV4 _ hp j ?_)
      change _ ≤ ‖s • p.2 j‖
      rw [norm_smul, Real.norm_of_nonneg hs.le]
      exact mul_le_mul_of_nonneg_left h2 hs.le

end SymplecticKhovanov
