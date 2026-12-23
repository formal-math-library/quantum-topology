/-
Sequences of solutions of quadratic equations of Dirac type whose coefficients move.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.Quadratic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.SupLimits
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Quadratic equations with coefficients that move

Let functions `v n` solve quadratic equations on a framed manifold of dimension four, whose terms of
first order tend to an operator of Dirac type and whose other coefficients converge, with all
derivatives on compact sets.  If the functions are bounded in `L²_1`, small in `L⁴` near each point
and converge in `L²`, and the right sides converge in every order, then so do the functions.

## Main results

* `FurtherProofs.MonopoleKnot.exists_sobolevSize_succ_le_of_near`: linear equations near those of
  Dirac type gain one derivative.
* `FurtherProofs.MonopoleKnot.tendsto_sobolevSize_of_moving`: convergence in every order.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Pointwise
open Set Manifold MeasureTheory Module Filter
open FurtherProofs.PropertyP (IsDiracSymbol)

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] {ι : Type*} [Fintype ι]
  {e : ι → (x : M) → TangentSpace I x} {K K' : Set M}

section Apply

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- Coefficients act with their uniform norm. -/
theorem sobolevSize_apply_le (he : IsLocalFrameOn I E ∞ e univ) (hK : IsCompact K) {k : ℕ}
    {A : M → V →L[ℝ] W} (hA : ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ A) {f : M → V}
    (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) :
    sobolevSize e K k (fun x ↦ A x (f x)) ≤ supSize e K k A * sobolevSize e K k f := by
  refine (sobolevSize_bilin_le he hK (.id ℝ (V →L[ℝ] W)) hA hf).trans (mul_le_of_le_one_left' ?_)
  rw [← enorm_one (G := ℝ)]
  exact enorm_le_iff_norm_le.2 (by simpa using ContinuousLinearMap.norm_id_le)

omit [T2Space M] in
/-- The norm of a difference. -/
theorem sobolevSize_sub_le (he : IsLocalFrameOn I E ∞ e univ) {k : ℕ} {f g : M → W}
    (hf : ContMDiff I 𝓘(ℝ, W) ∞ f) (hg : ContMDiff I 𝓘(ℝ, W) ∞ g) :
    sobolevSize e K k (fun x ↦ f x - g x) ≤ sobolevSize e K k f + sobolevSize e K k g := by
  induction k generalizing f g with
  | zero =>
    exact eLpNorm_sub_le hf.continuous.aestronglyMeasurable hg.continuous.aestronglyMeasurable
      one_le_two
  | succ k ih =>
    have hd {u : M → W} (hu : ContMDiff I 𝓘(ℝ, W) ∞ u) (i : ι) :=
      contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hu
    have h (i : ι) : frameDeriv e i (fun x ↦ f x - g x) =
        fun x ↦ frameDeriv e i f x - frameDeriv e i g x := foldr_frameDeriv_sub he hf hg [i]
    simp only [sobolevSize_succ, h]
    refine (add_le_add (ih hf hg) (Finset.sum_le_sum fun i _ ↦ ih (hd hf i) (hd hg i))).trans_eq ?_
    rw [Finset.sum_add_distrib]
    exact add_add_add_comm _ _ _ _

end Apply

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [DecidableEq ι] {γ : ι → V →L[ℝ] W}

/-- **Linear equations near those of Dirac type** gain one derivative. -/
theorem exists_sobolevSize_succ_le_of_near (hE : finrank ℝ E = 4) (he : IsLocalFrameOn I E ∞ e univ)
    (hγ : IsDiracSymbol γ) (B : V' →L[ℝ] V →L[ℝ] W) (hK : IsCompact K) (hK' : IsCompact K')
    (h : K ⊆ interior K') {S : Set (M → V')} (hS : ∀ f ∈ S, ContMDiff I 𝓘(ℝ, V') ∞ f)
    (hsmall : IsEquiSmall e K' S) (k : ℕ) {D : ℝ≥0}
    (hD : ∀ f ∈ S, sobolevSize e K' (k + 1) f ≤ D) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ∃ C : ℝ≥0, ∀ A : ι → M → V →L[ℝ] W,
      (∀ i, ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ (A i)) →
      (∀ i, supSize e K' k (fun x ↦ A i x - γ i) ≤ ε) → ∀ f ∈ S, ∀ v, ContMDiff I 𝓘(ℝ, V) ∞ v →
        sobolevSize e K (k + 1) v ≤ C * (sobolevSize e K' k v +
          sobolevSize e K' k fun x ↦ ∑ i, A i x (frameDeriv e i v x) + B (f x) (v x)) := by
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  have hei (i : ι) := contMDiff_totalSpace_of_isLocalFrameOn he i
  obtain ⟨L, hL, hKL, hLK⟩ := exists_compact_between hK isOpen_interior h
  have hLK' := hLK.trans interior_subset
  obtain ⟨χ, hχ1, hχ0, -⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior I (n := (⊤ : ℕ∞)) hK.isClosed hKL
  have hχs : ContMDiff I 𝓘(ℝ) ∞ χ := χ.contMDiff
  have hχL : tsupport χ ⊆ L := closure_minimal (Function.support_subset_iff'.2 hχ0) hL.isClosed
  have hd (i : ι) := contMDiff_frameDeriv (hei i) hχs
  obtain ⟨C₀, hC₀⟩ := exists_sobolevSize_succ_le hE he hγ (Z := fun _ ↦ 0) contMDiff_const B hL hK'
    hLK hS hsmall k hD
  obtain ⟨C₁, hC₁⟩ := exists_sobolevSize_apply_le he hK'
    (hχs.smul (contMDiff_const (c := ContinuousLinearMap.id ℝ W))) k
  obtain ⟨C₂, hC₂⟩ := exists_sobolevSize_apply_le he hK'
    (hχs.smul (contMDiff_const (c := ContinuousLinearMap.id ℝ V))) k
  choose C₃ hC₃ using fun i ↦ exists_sobolevSize_apply_le he hK'
    ((hd i).smul (contMDiff_const (c := γ i))) k
  choose C₄ hC₄ using fun i ↦ exists_sobolevSize_apply_le he hK'
    ((hd i).smul (contMDiff_const (c := -ContinuousLinearMap.id ℝ V))) k
  set ε : ℝ≥0 := (2 * (C₀ * Fintype.card ι + 1))⁻¹ with hε
  refine ⟨ε, by positivity, 2 * (C₀ * (C₂ + (C₁ + ∑ i, (C₃ i + ε * C₄ i)))),
    fun A hA hAγ f hf v hv ↦ ?_⟩
  have hv' (i : ι) := contMDiff_frameDeriv (hei i) hv
  set s : M → W := fun x ↦ ∑ i, A i x (frameDeriv e i v x) + B (f x) (v x)
  have hs : ContMDiff I 𝓘(ℝ, W) ∞ s :=
    (contMDiff_finsetSum fun i _ ↦ contMDiff_bilin (.id ℝ (V →L[ℝ] W)) (hA i) (hv' i)).add
      (contMDiff_bilin B (hS f hf) hv)
  set w : M → V := fun x ↦ χ x • v x
  have hw : ContMDiff I 𝓘(ℝ, V) ∞ w := hχs.smul hv
  have hwL : tsupport w ⊆ L := (closure_mono (Function.support_smul_subset_left χ v)).trans hχL
  have hdw (i : ι) (x : M) : frameDeriv e i w x = χ x • frameDeriv e i v x +
      frameDeriv e i χ x • v x :=
    frameDeriv_fun_smul e i (hχs.mdifferentiableAt (by simp)) (hv.mdifferentiableAt (by simp))
  set X := sobolevSize e L (k + 1) w
  set a := sobolevSize e K' k v
  set b := sobolevSize e K' k s
  have hX : X ≠ ⊤ := (sobolevSize_lt_top he hL hw).ne
  -- the derivatives of `v` under the cut-off
  have h1 (i : ι) : sobolevSize e K' k (fun x ↦ χ x • frameDeriv e i v x) ≤ X + C₄ i * a := by
    have h2 : (fun x ↦ χ x • frameDeriv e i v x) = fun x ↦ frameDeriv e i w x +
        (frameDeriv e i χ x • (-ContinuousLinearMap.id ℝ V)) (v x) := funext fun x ↦ by
      simp [hdw]
    rw [h2]
    refine (sobolevSize_add_le he (contMDiff_frameDeriv (hei i) hw) ?_).trans
      (add_le_add ((sobolevSize_frameDeriv_le i).trans_eq ?_) (hC₄ i v hv))
    · exact contMDiff_bilin (.id ℝ (V →L[ℝ] V)) ((hd i).smul contMDiff_const) hv
    · rw [← sobolevSize_univ_of_tsupport_subset (hwL.trans hLK'),
        sobolevSize_univ_of_tsupport_subset hwL]
  have h2 : (fun x ↦ ∑ i, γ i (frameDeriv e i w x) + (0 : V →L[ℝ] W) (w x) + B (f x) (w x)) =
      fun x ↦ χ x • s x + ∑ i, ((frameDeriv e i χ x • γ i) (v x) -
        (A i x - γ i) (χ x • frameDeriv e i v x)) := funext fun x ↦ by
    simp only [hdw, s, w, map_add, map_smul, smul_add, Finset.sum_add_distrib, Finset.smul_sum,
      _root_.sub_apply, _root_.smul_apply, Finset.sum_sub_distrib, _root_.zero_apply, smul_sub,
      smul_zero]
    abel
  have h3 := hC₀ f hf w hw
  rw [h2] at h3
  have h4 (i : ι) : ContMDiff I 𝓘(ℝ, W) ∞ fun x ↦ (frameDeriv e i χ x • γ i) (v x) :=
    contMDiff_bilin (.id ℝ (V →L[ℝ] W)) ((hd i).smul contMDiff_const) hv
  have h5 (i : ι) : ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ fun x ↦ A i x - γ i := (hA i).sub contMDiff_const
  have h6 (i : ι) : ContMDiff I 𝓘(ℝ, V) ∞ fun x ↦ χ x • frameDeriv e i v x := hχs.smul (hv' i)
  have h7 (i : ι) := contMDiff_bilin (.id ℝ (V →L[ℝ] W)) (h5 i) (h6 i)
  have h8 : X ≤ C₀ * (C₂ * a + (C₁ * b + ∑ i, (C₃ i * a + ε * (X + C₄ i * a)))) := by
    refine h3.trans (mul_le_mul_right (add_le_add (hC₂ v hv) ?_) _)
    refine (sobolevSize_add_le he (hχs.smul hs) (contMDiff_finsetSum fun i _ ↦
      (h4 i).sub (h7 i))).trans (add_le_add (hC₁ s hs) ?_)
    refine (sobolevSize_sum_le he _ fun i ↦ (h4 i).sub (h7 i)).trans
      (Finset.sum_le_sum fun i _ ↦ ?_)
    exact (sobolevSize_sub_le he (h4 i) (h7 i)).trans (add_le_add (hC₃ i v hv)
      ((sobolevSize_apply_le he hK' (h5 i) (h6 i)).trans (mul_le_mul' (hAγ i) (h1 i))))
  have h9 : X ≤ (C₀ * (C₂ + (C₁ + ∑ i, (C₃ i + ε * C₄ i))) : ℝ≥0) * (a + b) + X / 2 := by
    have h10 : ∑ i, (C₃ i * a + ε * (X + C₄ i * a)) =
        (∑ i, (C₃ i + ε * C₄ i) : ℝ≥0) * a + Fintype.card ι * (ε * X) := by
      push_cast
      rw [Finset.sum_mul, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h11 : C₀ * Fintype.card ι * ε ≤ 2⁻¹ := by
      rw [hε, mul_inv, mul_left_comm, ← div_eq_mul_inv]
      exact mul_le_of_le_one_right' (div_le_one_of_le₀ le_self_add (by positivity))
    rw [h10] at h8
    calc X ≤ _ := h8
      _ = C₀ * (C₂ * a + (C₁ * b + (∑ i, (C₃ i + ε * C₄ i) : ℝ≥0) * a)) +
          (C₀ * Fintype.card ι * ε : ℝ≥0) * X := by push_cast; ring
      _ ≤ C₀ * (C₂ * (a + b) + (C₁ * (a + b) + (∑ i, (C₃ i + ε * C₄ i) : ℝ≥0) * (a + b))) +
          X / 2 := by
        rw [div_eq_mul_inv, mul_comm X]
        gcongr
        exacts [le_self_add, le_add_self, le_self_add, by simpa using ENNReal.coe_le_coe.2 h11]
      _ = _ := by push_cast; ring
  refine ((sobolevSize_le_sum he hK.measurableSet {()} (w := fun _ ↦ w) (fun _ _ ↦ hw)
    (fun y hy ↦ ⟨(), by simp, ?_⟩) (k + 1)).trans_eq ?_).trans (?_ : X ≤ _)
  · filter_upwards [hχ1.filter_mono (nhds_le_nhdsSet hy)] with z hz
    simp [w, hz]
  · simpa using sobolevSize_univ_of_tsupport_subset hwL (k + 1)
  · have h12 := (ENNReal.add_le_add_iff_right (ENNReal.div_ne_top hX two_ne_zero)).1
      ((ENNReal.add_halves X).trans_le h9)
    rw [ENNReal.div_le_iff two_ne_zero ENNReal.ofNat_ne_top] at h12
    exact h12.trans_eq (by push_cast; ring)

omit [T2Space M] [FiniteDimensional ℝ V] [FiniteDimensional ℝ V'] [BoundarylessManifold I M]
  [SigmaCompactSpace M] [DecidableEq ι] in
/-- Bounded coefficients preserve families which are small in `L⁴` near each point. -/
theorem IsEquiSmall.apply_of_le {S : Set (M → V)} (h : IsEquiSmall e K S) (hK : K ⊆ interior K')
    {T : Set (M → V →L[ℝ] V')} {C : ℝ≥0} (hT : ∀ a ∈ T, supSize e K' 0 a ≤ C) :
    IsEquiSmall e K (image2 (fun a f x ↦ a x (f x)) T S) := fun x hx ε hε ↦ by
  obtain ⟨U, hU, hf⟩ := h x hx (ε / (C + 1)) (by positivity)
  obtain ⟨O, hO, hOo, hxO⟩ := mem_nhds_iff.1 (inter_mem hU (mem_interior_iff_mem_nhds.1 (hK hx)))
  refine ⟨O, hOo.mem_nhds hxO, ?_⟩
  rintro _ ⟨a, ha, f, hfS, rfl⟩
  calc _ ≤ (C + 1 : ℝ≥0) * eLpNorm f 4 ((frameVolume e).restrict O) :=
        eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul ((ae_restrict_iff' hOo.measurableSet).2
          (ae_of_all _ fun y hy ↦ ((a y).le_opNNNorm _).trans (mul_le_mul_left
            ((ENNReal.coe_le_coe.1 ((enorm_le_supSize (k := 0) (hO hy).2).trans (hT a ha))).trans
              le_self_add) _))) 4
    _ ≤ (C + 1 : ℝ≥0) * (ε / (C + 1) : ℝ≥0) := by
        gcongr
        exact (eLpNorm_mono_measure f (Measure.restrict_mono (hO.trans inter_subset_left)
          le_rfl)).trans (hf f hfS)
    _ = ε := by rw [← ENNReal.coe_mul, mul_div_cancel₀ _ (by positivity)]

omit [DecidableEq ι] in
set_option maxSynthPendingDepth 3 in
/-- The terms of a quadratic equation are bounded by the uniform norms of the coefficients. -/
theorem exists_sobolevSize_terms_le (hE : finrank ℝ E = 4) (he : IsLocalFrameOn I E ∞ e univ)
    (hK : IsCompact K) (hK' : IsCompact K') (h : K ⊆ interior K') (k : ℕ) (D : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (A : ι → M → V →L[ℝ] W) (Z : M → V →L[ℝ] W) (q : M → V →L[ℝ] V →L[ℝ] W)
      (f : M → V), (∀ i, ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ (A i)) →
      ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ Z → ContMDiff I 𝓘(ℝ, V →L[ℝ] V →L[ℝ] W) ∞ q →
      ContMDiff I 𝓘(ℝ, V) ∞ f → sobolevSize e K' (k + 1) f ≤ D →
      ContMDiff I 𝓘(ℝ, W) ∞ (fun x ↦ ∑ i, A i x (frameDeriv e i f x) + Z x (f x) +
        q x (f x) (f x)) ∧
      sobolevSize e K k (fun x ↦ ∑ i, A i x (frameDeriv e i f x) + Z x (f x) + q x (f x) (f x)) ≤
        C * (∑ i, supSize e K' (k + 1) (A i) + supSize e K' (k + 1) Z +
          supSize e K' (k + 1) q) := by
  obtain ⟨C, hC⟩ := exists_sobolevSize_bilin_le hE he (.id ℝ (V →L[ℝ] W)) hK hK' h k
  have hKK' := h.trans interior_subset
  refine ⟨D + C * D * D, fun A Z q f hA hZ hq hf hfD ↦ ?_⟩
  have hei (i : ι) := contMDiff_totalSpace_of_isLocalFrameOn he i
  have hf' (i : ι) := contMDiff_frameDeriv (hei i) hf
  have h1 (i : ι) := contMDiff_bilin (.id ℝ (V →L[ℝ] W)) (hA i) (hf' i)
  have h2 := contMDiff_bilin (.id ℝ (V →L[ℝ] W)) hZ hf
  have h3 : ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ fun x ↦ q x (f x) :=
    contMDiff_bilin (.id ℝ (V →L[ℝ] V →L[ℝ] W)) hq hf
  have h4 := contMDiff_bilin (.id ℝ (V →L[ℝ] W)) h3 hf
  have h5 := (contMDiff_finsetSum (t := Finset.univ) fun i _ ↦ h1 i)
  refine ⟨(h5.add h2).add h4, ?_⟩
  have h6 (g : M → V) (hg : sobolevSize e K k g ≤ sobolevSize e K (k + 1) f)
      (A : M → V →L[ℝ] W) : supSize e K k A * sobolevSize e K k g ≤ D * supSize e K' (k + 1) A := by
    rw [mul_comm]
    exact mul_le_mul' ((hg.trans (sobolevSize_mono hKK')).trans hfD)
      ((supSize_mono hKK').trans supSize_le_succ)
  calc _ ≤ ∑ i, D * supSize e K' (k + 1) (A i) + D * supSize e K' (k + 1) Z +
        C * (supSize e K' (k + 1) q * D) * D := by
        refine (sobolevSize_add_le he (h5.add h2) h4).trans (add_le_add ((sobolevSize_add_le he h5
          h2).trans (add_le_add ((sobolevSize_sum_le he _ h1).trans (Finset.sum_le_sum fun i _ ↦
            ?_)) ?_)) ?_)
        · exact (sobolevSize_apply_le he hK (hA i) (hf' i)).trans
            (h6 _ (sobolevSize_frameDeriv_le i) _)
        · exact (sobolevSize_apply_le he hK hZ hf).trans (h6 _ sobolevSize_le_succ _)
        · refine (hC _ _ h3 hf).trans ?_
          gcongr
          exact (sobolevSize_apply_le he hK' hq hf).trans (mul_le_mul' le_rfl hfD)
    _ = D * (∑ i, supSize e K' (k + 1) (A i) + supSize e K' (k + 1) Z) +
          C * D * D * supSize e K' (k + 1) q := by
        rw [← Finset.mul_sum]
        ring
    _ ≤ _ := by
        push_cast
        rw [add_mul]
        exact add_le_add (mul_le_mul' le_rfl le_self_add) (mul_le_mul' le_rfl le_add_self)

omit [MeasurableSpace E] [BorelSpace E] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [SigmaCompactSpace M] [DecidableEq ι] in
set_option maxSynthPendingDepth 3 in
/-- The derivatives of a solution of a quadratic equation solve a linear equation. -/
theorem sum_apply_frameDeriv_frameDeriv (he : IsLocalFrameOn I E ∞ e univ) {A : ι → M → V →L[ℝ] W}
    {Z : M → V →L[ℝ] W} {q : M → V →L[ℝ] V →L[ℝ] W} {f : M → V}
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ (A i)) (hZ : ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ Z)
    (hq : ContMDiff I 𝓘(ℝ, V →L[ℝ] V →L[ℝ] W) ∞ q) (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) (j : ι) (x : M) :
    ∑ i, A i x (frameDeriv e i (frameDeriv e j f) x) +
        ((q x).flip (f x) + q x (f x)) (frameDeriv e j f x) =
      frameDeriv e j (fun y ↦ ∑ i, A i y (frameDeriv e i f y) + Z y (f y) + q y (f y) (f y)) x -
        (∑ i, frameDeriv e j (A i) x (frameDeriv e i f x) + frameDeriv e j Z x (f x) +
          frameDeriv e j q x (f x) (f x) + (Z x (frameDeriv e j f x) +
            ∑ i, A i x (∑ l, structureFunction he j i l x • frameDeriv e l f x))) := by
  have hei (i : ι) := contMDiff_totalSpace_of_isLocalFrameOn he i
  have hf' (i : ι) := contMDiff_frameDeriv (hei i) hf
  have h1 (i : ι) : ContMDiff I 𝓘(ℝ, W) ∞ fun x ↦ A i x (frameDeriv e i f x) :=
    contMDiff_bilin (.id ℝ (V →L[ℝ] W)) (hA i) (hf' i)
  have h2 : ContMDiff I 𝓘(ℝ, W) ∞ fun x ↦ Z x (f x) := contMDiff_bilin (.id ℝ (V →L[ℝ] W)) hZ hf
  have h3 : ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ fun x ↦ q x (f x) :=
    contMDiff_bilin (.id ℝ (V →L[ℝ] V →L[ℝ] W)) hq hf
  have h4 : ContMDiff I 𝓘(ℝ, W) ∞ fun x ↦ q x (f x) (f x) :=
    contMDiff_bilin (.id ℝ (V →L[ℝ] W)) h3 hf
  have h5 : ContMDiff I 𝓘(ℝ, W) ∞ fun x ↦ ∑ i, A i x (frameDeriv e i f x) :=
    contMDiff_finsetSum fun i _ ↦ h1 i
  have h6 (i : ι) : frameDeriv e j (fun y ↦ A i y (frameDeriv e i f y)) x =
      frameDeriv e j (A i) x (frameDeriv e i f x) + A i x (frameDeriv e j (frameDeriv e i f) x) :=
    frameDeriv_fun_bilin e j (.id ℝ (V →L[ℝ] W)) ((hA i).mdifferentiableAt (by simp))
      ((hf' i).mdifferentiableAt (by simp))
  have h7 : frameDeriv e j (fun y ↦ Z y (f y)) x =
      frameDeriv e j Z x (f x) + Z x (frameDeriv e j f x) :=
    frameDeriv_fun_bilin e j (.id ℝ (V →L[ℝ] W)) (hZ.mdifferentiableAt (by simp))
      (hf.mdifferentiableAt (by simp))
  have h8 : frameDeriv e j (fun y ↦ q y (f y)) x =
      frameDeriv e j q x (f x) + q x (frameDeriv e j f x) :=
    frameDeriv_fun_bilin e j (.id ℝ (V →L[ℝ] V →L[ℝ] W)) (hq.mdifferentiableAt (by simp))
      (hf.mdifferentiableAt (by simp))
  have h9 : frameDeriv e j (fun y ↦ q y (f y) (f y)) x =
      frameDeriv e j (fun y ↦ q y (f y)) x (f x) + q x (f x) (frameDeriv e j f x) :=
    frameDeriv_fun_bilin e j (.id ℝ (V →L[ℝ] W)) (h3.mdifferentiableAt (by simp))
      (hf.mdifferentiableAt (by simp))
  have h11 : ContMDiff I 𝓘(ℝ, W) ∞ fun x ↦ ∑ i, A i x (frameDeriv e i f x) + Z x (f x) := h5.add h2
  rw [frameDeriv_fun_add e j (h11.mdifferentiableAt (by simp)) (h4.mdifferentiableAt (by simp)),
    frameDeriv_fun_add e j (h5.mdifferentiableAt (by simp)) (h2.mdifferentiableAt (by simp)),
    frameDeriv_finsetSum e j _ fun i _ ↦ (h1 i).mdifferentiableAt (by simp)]
  have h10 (i : ι) : frameDeriv e i (frameDeriv e j f) x = frameDeriv e j (frameDeriv e i f) x -
      ∑ l, structureFunction he j i l x • frameDeriv e l f x := by
    rw [← frameDeriv_frameDeriv_sub he j i hf x, sub_sub_cancel]
  simp only [h6, h7, h8, h9, h10, map_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    _root_.add_apply, ContinuousLinearMap.flip_apply]
  abel

set_option maxSynthPendingDepth 3 in
/-- **Solutions of quadratic equations with coefficients that move** converge in every order, if
they are bounded in `L²_1`, small in `L⁴` near each point and converge in `L²`, the right sides
converge in every order, and the coefficients converge to those of an equation of Dirac type. -/
theorem tendsto_sobolevSize_of_moving (hE : finrank ℝ E = 4) (he : IsLocalFrameOn I E ∞ e univ)
    (hγ : IsDiracSymbol γ) {U : Set M} (hU : IsOpen U)
    {A : ℕ → ι → M → V →L[ℝ] W} {Z : ℕ → M → V →L[ℝ] W} {q : ℕ → M → V →L[ℝ] V →L[ℝ] W}
    (hA : ∀ n i, ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ (A n i))
    (hZ : ∀ n, ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ (Z n))
    (hq : ∀ n, ContMDiff I 𝓘(ℝ, V →L[ℝ] V →L[ℝ] W) ∞ (q n))
    (hAγ : ∀ k, ∀ K ⊆ U, IsCompact K → ∀ i,
      Tendsto (fun n ↦ supSize e K k (fun x ↦ A n i x - γ i)) atTop (𝓝 0))
    (hZ' : ∀ k, ∀ K ⊆ U, IsCompact K → IsSupCauchy e K k Z)
    (hq' : ∀ k, ∀ K ⊆ U, IsCompact K → IsSupCauchy e K k q) {v : ℕ → M → V}
    {s : ℕ → M → W} (hv : ∀ n, ContMDiff I 𝓘(ℝ, V) ∞ (v n))
    (hs : ∀ n x, s n x = ∑ i, A n i x (frameDeriv e i (v n) x) + Z n x (v n x) +
      q n x (v n x) (v n x))
    (hsmall : ∀ K ⊆ U, IsCompact K → IsEquiSmall e K (range v))
    (h1 : ∀ K ⊆ U, IsCompact K → ∃ D : ℝ≥0, ∀ n, sobolevSize e K 1 (v n) ≤ D)
    (hv0 : ∀ K ⊆ U, IsCompact K →
      Tendsto (fun p : ℕ × ℕ ↦ sobolevSize e K 0 (v p.1 - v p.2)) atTop (𝓝 0))
    (hs' : ∀ k, ∀ K ⊆ U, IsCompact K →
      Tendsto (fun p : ℕ × ℕ ↦ sobolevSize e K k (s p.1 - s p.2)) atTop (𝓝 0))
    (k : ℕ) (hK : IsCompact K) (hKU : K ⊆ U) :
    Tendsto (fun p : ℕ × ℕ ↦ sobolevSize e K k (v p.1 - v p.2)) atTop (𝓝 0) := by
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  have hei (i : ι) := contMDiff_totalSpace_of_isLocalFrameOn he i
  have hA' (k : ℕ) (K : Set M) (hKU : K ⊆ U) (hK : IsCompact K) (i : ι) :
      IsSupCauchy e K k fun n ↦ A n i :=
    IsSupClose.isSupCauchy he (fun n ↦ hA n i) (g := fun _ ↦ γ i) contMDiff_const (hAγ k K hKU hK i)
  have hsm (n : ℕ) : ContMDiff I 𝓘(ℝ, W) ∞ (s n) := by
    rw [funext (hs n)]
    exact ((contMDiff_finsetSum fun i _ ↦ contMDiff_bilin (.id ℝ (V →L[ℝ] W)) (hA n i)
      (contMDiff_frameDeriv (hei i) (hv n))).add (contMDiff_bilin (.id ℝ (V →L[ℝ] W)) (hZ n)
        (hv n))).add (contMDiff_bilin (.id ℝ (V →L[ℝ] W)) (contMDiff_bilin
          (.id ℝ (V →L[ℝ] V →L[ℝ] W)) (hq n) (hv n)) (hv n))
  -- the coefficients of the linear equations
  set Q : ℕ → M → V →L[ℝ] V →L[ℝ] W := fun n x ↦ (q n x).flip
  have hQ (n : ℕ) : ContMDiff I 𝓘(ℝ, V →L[ℝ] V →L[ℝ] W) ∞ (Q n) :=
    ((ContinuousLinearMap.flipₗᵢ ℝ V V W).toContinuousLinearEquiv.contDiff
      (n := ∞)).contMDiff.comp (hq n)
  have hQ' (k : ℕ) (K : Set M) (hKU : K ⊆ U) (hK : IsCompact K) : IsSupCauchy e K k Q :=
    (hq' k K hKU hK).clm he hq
      (ContinuousLinearMap.flipₗᵢ ℝ V V W).toContinuousLinearEquiv.toContinuousLinearMap
  suffices key : ∀ k, (∀ K ⊆ U, IsCompact K →
        Tendsto (fun p : ℕ × ℕ ↦ sobolevSize e K k (v p.1 - v p.2)) atTop (𝓝 0)) ∧
      ∀ K ⊆ U, IsCompact K → ∃ D : ℝ≥0, ∀ n, sobolevSize e K (k + 1) (v n) ≤ D from
    (key k).1 K hKU hK
  intro k
  induction k with
  | zero => exact ⟨hv0, h1⟩
  | succ k ih =>
    obtain ⟨ihc, ihb⟩ := ih
    -- the linear estimate
    have hest : ∀ K ⊆ U, IsCompact K → ∃ K' ⊆ U, IsCompact K' ∧ ∃ (N : ℕ) (C : ℝ≥0), ∀ m ≥ N, ∀ n w,
        ContMDiff I 𝓘(ℝ, V) ∞ w → sobolevSize e K (k + 1) w ≤ C * (sobolevSize e K' k w +
          sobolevSize e K' k fun x ↦ ∑ i, A m i x (frameDeriv e i w x) +
            (Q m x (v n x) + q m x (v m x)) (w x)) := by
      intro K hKU hK
      by_contra hG
      obtain ⟨K', hK', hKK', hK'U⟩ := exists_compact_between hK hU hKU
      obtain ⟨K'', hK'', hKK'', hK''U⟩ := exists_compact_between hK' hU hK'U
      obtain ⟨D, hD⟩ := ihb K' hK'U hK'
      obtain ⟨a, ha⟩ := (hQ' (k + 1) K' hK'U hK').exists_le he hQ hK'
      obtain ⟨b, hb⟩ := (hq' (k + 1) K' hK'U hK').exists_le he hq hK'
      obtain ⟨a', ha'⟩ := (hQ' 0 K'' hK''U hK'').exists_le he hQ hK''
      obtain ⟨b', hb'⟩ := (hq' 0 K'' hK''U hK'').exists_le he hq hK''
      have hQv (m n : ℕ) : ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ fun x ↦ Q m x (v n x) :=
        contMDiff_bilin (.id ℝ (V →L[ℝ] V →L[ℝ] W)) (hQ m) (hv n)
      have hqv (m n : ℕ) : ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ fun x ↦ q m x (v n x) :=
        contMDiff_bilin (.id ℝ (V →L[ℝ] V →L[ℝ] W)) (hq m) (hv n)
      obtain ⟨ε, hε, C, hC⟩ := exists_sobolevSize_succ_le_of_near hE he hγ (.id ℝ (V →L[ℝ] W)) hK
        hK' hKK' (S := image2 (fun a f x ↦ a x (f x)) (range Q) (range v) +
          image2 (fun a f x ↦ a x (f x)) (range q) (range v)) (by
            rintro _ ⟨_, ⟨_, ⟨m, rfl⟩, _, ⟨n, rfl⟩, rfl⟩, _, ⟨_, ⟨m', rfl⟩, _, ⟨n', rfl⟩, rfl⟩, rfl⟩
            exact (hQv m n).add (hqv m' n'))
        (((hsmall K' hK'U hK').apply_of_le hKK'' (forall_mem_range.2 ha')).add
          ((hsmall K' hK'U hK').apply_of_le hKK'' (forall_mem_range.2 hb')) (by
            rintro _ ⟨_, ⟨m, rfl⟩, _, ⟨n, rfl⟩, rfl⟩
            exact (hQv m n).continuous) (by
            rintro _ ⟨_, ⟨m, rfl⟩, _, ⟨n, rfl⟩, rfl⟩
            exact (hqv m n).continuous)) k (D := a * D + b * D) (by
            rintro _ ⟨_, ⟨_, ⟨m, rfl⟩, _, ⟨n, rfl⟩, rfl⟩, _, ⟨_, ⟨m', rfl⟩, _, ⟨n', rfl⟩, rfl⟩, rfl⟩
            refine (sobolevSize_add_le he (hQv m n) (hqv m' n')).trans ?_
            push_cast
            exact add_le_add ((sobolevSize_apply_le he hK' (hQ m) (hv n)).trans
              (mul_le_mul' (ha m) (hD n))) ((sobolevSize_apply_le he hK' (hq m') (hv n')).trans
                (mul_le_mul' (hb m') (hD n'))))
      obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_all.2 fun i ↦
        (hAγ k K' hK'U hK' i).eventually (ge_mem_nhds (ENNReal.coe_pos.2 hε)))
      exact hG ⟨K', hK'U, hK', N, C, fun m hm n w hw ↦ hC (A m) (hA m) (hN m hm) _
        ⟨_, ⟨_, ⟨m, rfl⟩, _, ⟨n, rfl⟩, rfl⟩, _, ⟨_, ⟨m, rfl⟩, _, ⟨m, rfl⟩, rfl⟩, rfl⟩ w hw⟩
    have hc : ∀ K ⊆ U, IsCompact K →
        Tendsto (fun p : ℕ × ℕ ↦ sobolevSize e K (k + 1) (v p.1 - v p.2)) atTop (𝓝 0) := by
      intro K hKU hK
      obtain ⟨L, hLU, hL, N, C, hC⟩ := hest K hKU hK
      obtain ⟨L', hL', hLL', hL'U⟩ := exists_compact_between hL hU hLU
      obtain ⟨D, hD⟩ := ihb L' hL'U hL'
      obtain ⟨C', hC'⟩ := exists_sobolevSize_terms_le (V := V) (W := W) hE he hL hL' hLL' k D
      obtain ⟨z, hz⟩ := (hZ' k L hLU hL).exists_le he hZ hL
      have h0 := (ihc L hLU hL).add ((hs' k L hLU hL).add ((ENNReal.Tendsto.const_mul
        (a := (C' : ℝ≥0∞)) (((tendsto_finsetSum Finset.univ fun i _ ↦ hA' (k + 1) L' hL'U hL' i).add
          (hZ' (k + 1) L' hL'U hL')).add (hq' (k + 1) L' hL'U hL')) (.inr ENNReal.coe_ne_top)).add
            (ENNReal.Tendsto.const_mul (a := (z : ℝ≥0∞)) (ihc L hLU hL) (.inr ENNReal.coe_ne_top))))
      simp only [Finset.sum_const_zero, add_zero, mul_zero] at h0
      refine tendsto_zero_of_le_mul (C := C) ENNReal.coe_ne_top h0 ?_
      filter_upwards [eventually_ge_atTop (N, 0)] with p hp
      refine (hC p.1 hp.1 p.2 (v p.1 - v p.2) ((hv p.1).sub (hv p.2))).trans (mul_le_mul' le_rfl
        (add_le_add le_rfl ?_))
      have h2 : (fun x ↦ ∑ i, A p.1 i x (frameDeriv e i (v p.1 - v p.2) x) +
          (Q p.1 x (v p.2 x) + q p.1 x (v p.1 x)) ((v p.1 - v p.2) x)) =
          fun x ↦ (s p.1 - s p.2) x - ((∑ i, (A p.1 i - A p.2 i) x (frameDeriv e i (v p.2) x) +
            (Z p.1 - Z p.2) x (v p.2 x) + (q p.1 - q p.2) x (v p.2 x) (v p.2 x)) +
              Z p.1 x ((v p.1 - v p.2) x)) := funext fun x ↦ by
        have h3 (i : ι) : frameDeriv e i (v p.1 - v p.2) x =
            frameDeriv e i (v p.1) x - frameDeriv e i (v p.2) x :=
          congrFun (foldr_frameDeriv_sub he (hv p.1) (hv p.2) [i]) x
        simp only [h3, Pi.sub_apply, hs, map_sub, Finset.sum_sub_distrib, _root_.add_apply,
          _root_.sub_apply, ContinuousLinearMap.flip_apply, Q]
        abel
      rw [h2]
      obtain ⟨h4, h5⟩ := hC' (fun i ↦ A p.1 i - A p.2 i) (Z p.1 - Z p.2) (q p.1 - q p.2) (v p.2)
        (fun i ↦ (hA _ i).sub (hA _ i)) ((hZ _).sub (hZ _)) ((hq _).sub (hq _)) (hv _) (hD _)
      have h6 := contMDiff_bilin (.id ℝ (V →L[ℝ] W)) (hZ p.1) ((hv p.1).sub (hv p.2))
      refine (sobolevSize_sub_le he ((hsm p.1).sub (hsm p.2)) (h4.add h6)).trans (add_le_add le_rfl
        ((sobolevSize_add_le he h4 h6).trans (add_le_add h5 ?_)))
      exact (sobolevSize_apply_le he hL (hZ _) ((hv _).sub (hv _))).trans
        (mul_le_mul' (hz _) le_rfl)
    refine ⟨hc, fun K hKU hK ↦ ?_⟩
    obtain ⟨L, hLU, hL, N, C, hC⟩ := hest K hKU hK
    obtain ⟨L', hL', hLL', hL'U⟩ := exists_compact_between hL hU hLU
    obtain ⟨D₀, hD₀⟩ := ihb K hKU hK
    obtain ⟨D, hD⟩ := ihb L' hL'U hL'
    obtain ⟨C', hC'⟩ := exists_sobolevSize_terms_le (V := V) (W := W) hE he hL hL' hLL' k D
    obtain ⟨B, hB⟩ := exists_sobolevSize_le_of_tendsto he hL hsm (hs' (k + 1) L hLU hL)
    choose a ha using fun i ↦ (hA' (k + 2) L' hL'U hL' i).exists_le he (fun n ↦ hA n i) hL'
    obtain ⟨z, hz⟩ := (hZ' (k + 2) L' hL'U hL').exists_le he hZ hL'
    obtain ⟨b, hb⟩ := (hq' (k + 2) L' hL'U hL').exists_le he hq hL'
    choose c hc' using fun j i l ↦ exists_sobolevSize_apply_le he hL
      ((contMDiff_structureFunction he j i l).smul (contMDiff_const
        (c := ContinuousLinearMap.id ℝ V))) k
    obtain ⟨B', hB'⟩ : ∃ B' : ℝ≥0, ∀ n ≥ N, sobolevSize e K (k + 2) (v n) ≤ B' := by
      refine ⟨D₀ + ∑ j, C * (D + (B + (C' * (∑ i, a i + z + b) +
        (z * D + ∑ i, a i * ∑ l, c j i l * D)))), fun n hn ↦ ?_⟩
      rw [sobolevSize_succ]
      push_cast
      refine add_le_add (hD₀ n) (Finset.sum_le_sum fun j _ ↦ ?_)
      have hv' (i : ι) := contMDiff_frameDeriv (hei i) (hv n)
      refine (hC n hn n _ (hv' j)).trans (mul_le_mul' le_rfl (add_le_add
        ((sobolevSize_frameDeriv_le j).trans ((sobolevSize_mono (hLL'.trans interior_subset)).trans
          (hD n))) ?_))
      have h2 := funext (sum_apply_frameDeriv_frameDeriv he (hA n) (hZ n) (hq n) (hv n) j)
      simp only [← hs] at h2
      rw [h2]
      have hLL := hLL'.trans interior_subset
      have hvD (l : ι) : sobolevSize e L k (frameDeriv e l (v n)) ≤ D :=
        (sobolevSize_frameDeriv_le l).trans ((sobolevSize_mono hLL).trans (hD n))
      obtain ⟨h3, h4⟩ := hC' (fun i ↦ frameDeriv e j (A n i)) (frameDeriv e j (Z n))
        (frameDeriv e j (q n)) (v n) (fun i ↦ contMDiff_frameDeriv (hei j) (hA n i))
        (contMDiff_frameDeriv (hei j) (hZ n)) (contMDiff_frameDeriv (hei j) (hq n)) (hv n) (hD n)
      have h5 := contMDiff_bilin (.id ℝ (V →L[ℝ] W)) (hZ n) (hv' j)
      have h6 (i l : ι) : ContMDiff I 𝓘(ℝ, V) ∞ fun x ↦
          structureFunction he j i l x • frameDeriv e l (v n) x :=
        (contMDiff_structureFunction he j i l).smul (hv' l)
      have h7 (i : ι) := contMDiff_finsetSum (t := Finset.univ) fun l _ ↦ h6 i l
      have h8 (i : ι) := contMDiff_bilin (.id ℝ (V →L[ℝ] W)) (hA n i) (h7 i)
      have h9 := contMDiff_finsetSum (t := Finset.univ) fun i _ ↦ h8 i
      refine (sobolevSize_sub_le he (contMDiff_frameDeriv (hei j) (hsm n)) (h3.add (h5.add
        h9))).trans (add_le_add ((sobolevSize_frameDeriv_le j).trans (hB n))
          ((sobolevSize_add_le he h3 (h5.add h9)).trans (add_le_add (h4.trans (mul_le_mul' le_rfl
            (add_le_add (add_le_add (Finset.sum_le_sum fun i _ ↦ (supSize_frameDeriv_le j).trans
              (ha i n)) ((supSize_frameDeriv_le j).trans (hz n)))
                ((supSize_frameDeriv_le j).trans (hb n))))) ((sobolevSize_add_le he h5 h9).trans
                  (add_le_add ?_ ?_)))))
      · exact (sobolevSize_apply_le he hL (hZ n) (hv' j)).trans (mul_le_mul' (((supSize_mono
          hLL).trans (supSize_le_succ.trans supSize_le_succ)).trans (hz n)) (hvD j))
      · exact (sobolevSize_sum_le he _ h8).trans (Finset.sum_le_sum fun i _ ↦
          (sobolevSize_apply_le he hL (hA n i) (h7 i)).trans (mul_le_mul' (((supSize_mono
            hLL).trans (supSize_le_succ.trans supSize_le_succ)).trans (ha i n))
              ((sobolevSize_sum_le he _ (h6 i)).trans (Finset.sum_le_sum fun l _ ↦
                (hc' j i l _ (hv' l)).trans (mul_le_mul' le_rfl (hvD l))))))
    lift ∑ n ∈ Finset.range N, sobolevSize e K (k + 2) (v n) to ℝ≥0 using
      (ENNReal.sum_lt_top.2 fun n _ ↦ sobolevSize_lt_top he hK (hv n)).ne with R hR
    refine ⟨R + B', fun n ↦ ?_⟩
    rw [ENNReal.coe_add]
    rcases lt_or_ge n N with hn | hn
    · exact (Finset.single_le_sum (f := fun n ↦ sobolevSize e K (k + 2) (v n)) (fun _ _ ↦ zero_le)
        (Finset.mem_range.2 hn)).trans (hR.symm.trans_le le_self_add)
    · exact (hB' n hn).trans le_add_self

end FurtherProofs.MonopoleKnot
