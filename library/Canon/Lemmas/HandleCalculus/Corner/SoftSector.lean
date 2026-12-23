/-
An opened sector is the region under a smooth maximum.
-/
import Canon.Lemmas.HandleCalculus.Corner.Graph
import Canon.Lemmas.HandleCalculus.Corner.SoftMax
import Canon.Lemmas.HandleCalculus.Corner.TubeMap
import Mathlib.Analysis.Complex.Isometry

/-!
# Sectors smoothed by a maximum

The sector `c` is where two linear forms `sectorForm c` are not positive.  Putting their smooth
maximum for the maximum gives a smooth domain.  A diffeomorphism of the manifold carries it to
the opened piece of the sector.

* `HandleCalculus.mem_sector_iff`: the forms.
* `HandleCalculus.softenedPiece`: the piece with its corner smoothed.
* `HandleCalculus.IsSectorTube.exists_diffeomorph_softenedPiece`: it is diffeomorphic to the opened
  piece.
-/

open Set Function Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus

/-- A vertical shift which moves one graph to another that agrees with it far away. -/
theorem exists_graph_diffeomorph {φ₁ φ₂ : ℝ → ℝ} (h₁ : ContDiff ℝ ∞ φ₁) (h₂ : ContDiff ℝ ∞ φ₂)
    {R : ℝ} (hR : ∀ u, R ≤ |u| → φ₁ u = φ₂ u) :
    ∃ (ψ : EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓡 2, 𝓡 2⟯ EuclideanSpace ℝ (Fin 2)) (R' : ℝ),
      (∀ w, R' ≤ ‖w‖ → ψ w = w) ∧ ∀ w, φ₂ (ψ w 0) ≤ ψ w 1 ↔ φ₁ (w 0) ≤ w 1 := by
  set δ : ℝ → ℝ := fun u => φ₂ u - φ₁ u with hδ
  have hδs : ContDiff ℝ ∞ δ := h₂.sub h₁
  have hδ0 : ∀ u, R ≤ |u| → δ u = 0 := fun u hu => by simp [hδ, hR u hu]
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -|R|) (b := |R|)).exists_bound_of_continuousOn
    (((hδs.continuous.norm.max h₁.continuous.norm))).continuousOn
  set A := max C 0 + 1
  have hA : 0 < A := by positivity
  have hbd : ∀ u, |δ u| < A ∧ (δ u ≠ 0 → |φ₁ u| < A) := fun u => by
    by_cases hu : |u| ≤ |R|
    · have h := hC u ⟨by linarith [(abs_le.1 hu).1], (abs_le.1 hu).2⟩
      simp only [Real.norm_eq_abs] at h
      rw [abs_of_nonneg ((abs_nonneg _).trans (le_max_left _ _))] at h
      have := le_max_left C 0
      exact ⟨by linarith [(le_max_left _ _).trans h], fun _ => by linarith [(le_max_right _ _).trans h]⟩
    · have h0 := hδ0 u ((le_abs_self R).trans (le_of_lt (not_le.1 hu)))
      exact ⟨by rw [h0, abs_zero]; exact hA, fun h => absurd h0 h⟩
  obtain ⟨K, hK0, hK⟩ := exists_abs_deriv_smoothTransition_le
  set W := (K + 1) * (2 * A) with hW
  have hWpos : 0 < W := by positivity
  -- the cut off in the vertical coordinate
  set χ : ℝ → ℝ := fun v =>
    Real.smoothTransition ((v + 2 * A + W) / W) - Real.smoothTransition ((v - 2 * A) / W)
  have hχs : ContDiff ℝ ∞ χ :=
    (Real.smoothTransition.contDiff.comp (((contDiff_id.add contDiff_const).add
      contDiff_const).div_const _)).sub
        (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))
  have hχ1 : ∀ v, |v| ≤ 2 * A → χ v = 1 := fun v hv => by
    obtain ⟨a, b⟩ := abs_le.1 hv
    simp only [χ]
    rw [Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hWpos]; linarith),
      Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hWpos.le), sub_zero]
  have hχ0 : ∀ v, 2 * A + W ≤ |v| → χ v = 0 := fun v hv => by
    simp only [χ]
    rcases le_abs.1 hv with h | h
    · rw [Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hWpos]; linarith),
        Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hWpos]; linarith), sub_self]
    · rw [Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith) hWpos.le),
        Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith) hWpos.le), sub_self]
  set g : ℝ × ℝ → ℝ := fun p => p.2 + χ p.2 * δ p.1 with hg
  have hgs : ContDiff ℝ ∞ g :=
    contDiff_snd.add ((hχs.comp contDiff_snd).mul (hδs.comp contDiff_fst))
  have hpos : ∀ u v, 0 < deriv (fun t => g (u, t)) v := fun u v => by
    have hd : HasDerivAt (fun t => g (u, t)) (1 + deriv χ v * δ u) v :=
      (hasDerivAt_id v).add (((hχs.differentiable (by simp) v).hasDerivAt.mul_const (δ u)) :
        HasDerivAt (fun t => χ t * δ u) _ v)
    have hsT : ∀ a, HasDerivAt (fun t => Real.smoothTransition ((t + a) / W))
        (deriv Real.smoothTransition ((v + a) / W) * (1 / W)) v := fun a =>
      ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable one_ne_zero
        _).hasDerivAt.comp v (((hasDerivAt_id v).add_const a).div_const W)
    have hχd : HasDerivAt χ (deriv Real.smoothTransition ((v + (2 * A + W)) / W) * (1 / W) -
        deriv Real.smoothTransition ((v + -(2 * A)) / W) * (1 / W)) v := by
      refine ((hsT _).sub (hsT _)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
      simp only [χ, Pi.sub_apply]
      ring_nf
    have hb : |deriv χ v| ≤ 2 * K * (1 / W) := by
      rw [hχd.deriv, ← sub_mul, abs_mul, abs_of_pos (one_div_pos.2 hWpos)]
      refine mul_le_mul_of_nonneg_right ?_ (one_div_pos.2 hWpos).le
      have a1 := hK ((v + (2 * A + W)) / W)
      have a2 := hK ((v + -(2 * A)) / W)
      have a3 := abs_sub (deriv Real.smoothTransition ((v + (2 * A + W)) / W))
        (deriv Real.smoothTransition ((v + -(2 * A)) / W))
      linarith
    rw [hd.deriv]
    have hlt : |deriv χ v * δ u| < 1 := by
      rw [abs_mul]
      calc |deriv χ v| * |δ u| ≤ 2 * K * (1 / W) * A :=
            mul_le_mul hb (hbd u).1.le (abs_nonneg _) (by positivity)
        _ = K / (K + 1) := by rw [hW]; field_simp
        _ < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith [(abs_lt.1 hlt).1]
  have hfar : ∀ u v, 2 * A + W ≤ |v| → g (u, v) = v := fun u v hv => by simp [hg, hχ0 v hv]
  have hbij : ∀ u, Bijective fun v => g (u, v) := fun u => by
    refine ⟨(strictMono_of_deriv_pos (hpos u)).injective,
      (hgs.continuous.comp (by fun_prop)).surjective ?_ ?_⟩
    · refine Filter.tendsto_atTop_mono' _ ?_ Filter.tendsto_id
      filter_upwards [Filter.eventually_ge_atTop (2 * A + W)] with v hv
      exact (hfar u v (hv.trans (le_abs_self v))).ge
    · refine Filter.tendsto_atBot_mono' _ ?_ Filter.tendsto_id
      filter_upwards [Filter.eventually_le_atBot (-(2 * A + W))] with v hv
      exact (hfar u v (le_abs.2 (Or.inr (by linarith)))).le
  set h : ℝ × ℝ → ℝ := fun p => (Equiv.ofBijective _ (hbij p.1)).symm p.2
  have hgh : ∀ u v, g (u, h (u, v)) = v := fun u v =>
    (Equiv.ofBijective _ (hbij u)).apply_symm_apply v
  have hhg : ∀ u v, h (u, g (u, v)) = v := fun u v =>
    (Equiv.ofBijective _ (hbij u)).symm_apply_apply v
  have hhs : ContDiff ℝ ∞ h := contDiff_fibrewiseInverse hgs hpos hgh hhg
  have hpair : ∀ {k : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ k →
      ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 2) => (!₂[w 0, k (w 0, w 1)] : EuclideanSpace ℝ (Fin 2)) := by
    intro k hk
    refine contDiff_euclidean.2 fun i => ?_
    have h0 : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 2) => w 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    have h1 : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 2) => w 1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    fin_cases i
    · simpa using h0
    · exact hk.comp (h0.prodMk h1)
  refine ⟨⟨⟨fun w => !₂[w 0, g (w 0, w 1)], fun w => !₂[w 0, h (w 0, w 1)], fun w => ?_,
    fun w => ?_⟩, (hpair hgs).contMDiff, (hpair hhs).contMDiff⟩,
      |R| + (2 * A + W), fun w hw => ?_, fun w => ?_⟩
  · ext i; fin_cases i <;> simp [hhg]
  · ext i; fin_cases i <;> simp [hgh]
  · have hh : g (w 0, w 1) = w 1 := by
      rcases le_or_gt |R| |w 0| with h0 | h0
      · simp [hg, hδ0 _ ((le_abs_self R).trans h0)]
      · refine hfar _ _ ?_
        have h2 : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [sq_abs]
        have h3 : ‖w‖ ≤ |w 0| + |w 1| := by
          nlinarith [norm_nonneg w, abs_nonneg (w 0), abs_nonneg (w 1), sq_abs (w 0), sq_abs (w 1)]
        linarith
    show (!₂[w 0, g (w 0, w 1)] : EuclideanSpace ℝ (Fin 2)) = w
    ext i; fin_cases i <;> simp [hh]
  · show φ₂ ((!₂[w 0, g (w 0, w 1)] : EuclideanSpace ℝ (Fin 2)) 0) ≤
      (!₂[w 0, g (w 0, w 1)] : EuclideanSpace ℝ (Fin 2)) 1 ↔ _
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have e : φ₂ (w 0) = g (w 0, φ₁ (w 0)) := by
      rcases eq_or_ne (δ (w 0)) 0 with h0 | h0
      · simp [hg, h0]; simpa [hδ, sub_eq_zero] using h0
      · simp only [hg, hχ1 _ (by linarith [(hbd (w 0)).2 h0]), one_mul, hδ]
        ring
    rw [e]
    exact (strictMono_of_deriv_pos (hpos (w 0))).le_iff_le

/-- The two linear forms of the sector `c`: `-v + u / √3` and `-v - u / √3` in the coordinates in
which its bisector is vertical. -/
def sectorForm (c : Fin 3) (w : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ :=
  (-upright c w 1 + upright c w 0 / √3, -upright c w 1 - upright c w 0 / √3)

/-- The sector is where both forms are not positive. -/
theorem mem_sector_iff (c : Fin 3) (w : EuclideanSpace ℝ (Fin 2)) :
    w ∈ Trisection.sector c ↔ (sectorForm c w).1 ≤ 0 ∧ (sectorForm c w).2 ≤ 0 := by
  have hsec : Trisection.sector c =
      arcCone (π / 6 - uprightAngle c) (5 * π / 6 - uprightAngle c) := by
    rw [sector_eq_arcCone, uprightAngle]
    congr 1 <;> ring
  rw [hsec, ← upright_mem_arcCone c, sub_add_cancel, sub_add_cancel,
    show (5 : ℝ) * π / 6 = π - π / 6 by ring, mem_arcCone_symm_iff (by positivity)
      (by linarith [Real.pi_pos]), Real.sin_pi_div_six, Real.cos_pi_div_six, sectorForm]
  have h3 : (0 : ℝ) < √3 := by positivity
  constructor
  · rintro ⟨a, b⟩
    constructor
    · have : upright c w 0 / √3 ≤ upright c w 1 := by
        rw [div_le_iff₀ h3]; linarith
      linarith
    · have : -upright c w 0 / √3 ≤ upright c w 1 := by
        rw [div_le_iff₀ h3]; linarith
      simp only [neg_div] at this
      linarith
  · rintro ⟨a, b⟩
    have a' : upright c w 0 / √3 ≤ upright c w 1 := by linarith
    have b' : -upright c w 0 / √3 ≤ upright c w 1 := by rw [neg_div]; linarith
    rw [div_le_iff₀ h3] at a' b'
    constructor <;> linarith

variable {S : Type*} {M : Type*} {Φ : S × EuclideanSpace ℝ (Fin 2) → M}

/-- The piece `c` with the maximum of its two forms smoothed. -/
def softenedPiece (Φ : S × EuclideanSpace ℝ (Fin 2) → M) (T : Fin 3 → Set M) (c : Fin 3) (ε : ℝ) :
    Set M :=
  T c \ range Φ ∪ Φ '' {q | softMax ε (sectorForm c q.2).1 (sectorForm c q.2).2 ≤ 0}

variable [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [CompactSpace S]
  [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  {T : Fin 3 → Set M}

/-- **The smoothed piece is diffeomorphic to the opened piece.** -/
theorem IsSectorTube.exists_diffeomorph_softenedPiece (h : IsSectorTube T Φ) (c : Fin 3) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ e : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M, e '' softenedPiece Φ T c ε = openedPiece Φ T c := by
  have hi := h.isOpenEmbedding.injective
  -- from the opened piece to the one above `graphFun`
  obtain ⟨e₁, he₁⟩ := exists_diffeomorph_smoothing h.isOpenEmbedding h.isLocalDiffeomorph
    (A := T c) (a := π / 6 - uprightAngle c) (b := 5 * π / 6 - uprightAngle c)
    (P := (sectorFamily c).symm) (Q := graphFamily c) (d := uprightAngle c) (s₀ := 0)
    (by rw [h.preimage_eq, sector_eq_arcCone]; simp only [uprightAngle]; congr 2 <;> ring)
    (fun s hs => by
      rw [graphFamily_right, rayAngle_of_nonpos hs.le]
      apply (sectorFamily c).strictMono s |>.injective
      simp only [AngleFamily.apply_symm_apply]
      rw [sectorFamily, AngleFamily.ofProfile_of_le _ hs.le,
        sectorProfile_eq c ⟨by linarith, by linarith [Real.pi_pos]⟩, uprightAngle]
      ring)
    (fun s hs => by
      rw [graphFamily_left, rayAngle_of_nonpos hs.le]
      apply (sectorFamily c).strictMono s |>.injective
      simp only [AngleFamily.apply_symm_apply]
      rw [sectorFamily, AngleFamily.ofProfile_of_le _ hs.le,
        sectorProfile_eq c ⟨by linarith [Real.pi_pos], by linarith⟩, uprightAngle]
      ring)
  -- from that graph to the graph of the smooth absolute value
  obtain ⟨R₁, -, hR₁⟩ := exists_graphFun_eq
  obtain ⟨ψ₀, R', hψfar, hψ⟩ := exists_graph_diffeomorph (φ₁ := fun u => softAbs ε (u / √3))
    (φ₂ := graphFun) ((contDiff_softAbs ε).comp (contDiff_id.div_const _)) contDiff_graphFun
    (R := max R₁ (ε * √3)) fun u hu => by
      have h3 : (0 : ℝ) < √3 := by positivity
      rw [hR₁ u (le_of_max_le_left hu), softAbs_eq_abs hε (by
        rw [abs_div, abs_of_pos h3, le_div_iff₀ h3]; exact le_of_max_le_right hu), abs_div,
        abs_of_pos h3]
  let L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (planeEquiv.symm.trans ((rotation (Circle.exp (uprightAngle c))).trans
      planeEquiv)).toContinuousLinearEquiv
  have hL : ∀ w, L w = upright c w := fun w => by
    simp [L, upright, Circle.coe_exp]
  set ψ := (L.toDiffeomorph.trans ψ₀).trans L.symm.toDiffeomorph
  have hψw : ∀ w, upright c (ψ w) = ψ₀ (upright c w) := fun w => by
    rw [← hL, ← hL]
    simp [ψ]
  have hψR : ∀ w, R' ≤ ‖w‖ → ψ w = w := fun w hw => L.injective (by
    rw [hL, hL, hψw, hψfar _ (by rwa [norm_upright])])
  refine ⟨(tubeMapDiffeomorph h.isOpenEmbedding h.isLocalDiffeomorph ψ hψR).trans e₁, ?_⟩
  have hstep : tubeMap Φ ψ '' softenedPiece Φ T c ε = tubeBend Φ (graphFamily c) '' T c := by
    rw [tubeBend_image hi]
    have hinv : LeftInverse (tubeMap Φ ψ.symm) (tubeMap Φ ψ) :=
      tubeMap_leftInverse hi fun w => ψ.symm_apply_apply w
    have hinv' : RightInverse (tubeMap Φ ψ.symm) (tubeMap Φ ψ) :=
      tubeMap_leftInverse hi fun w => ψ.apply_symm_apply w
    rw [congrFun (image_eq_preimage_of_inverse hinv hinv') _]
    ext x
    by_cases hx : x ∈ range Φ
    · obtain ⟨⟨y, w⟩, rfl⟩ := hx
      rw [mem_preimage, mem_preimage, tubeMap_apply hi, tubeBend_apply _ hi, ← mem_preimage,
        ← mem_preimage (f := Φ) (s := T c), h.preimage_eq]
      simp only [mem_prod, mem_univ, true_and]
      rw [bendPlane_graphFamily_mem_iff]
      have hback : upright c (ψ.symm w) = ψ₀.symm (upright c w) := by
        rw [← ψ₀.symm_apply_apply (upright c (ψ.symm w)), ← hψw, ψ.apply_symm_apply]
      constructor
      · rintro (⟨-, hno⟩ | ⟨q, hq, e⟩)
        · exact absurd (mem_range_self _) hno
        · rw [hi e] at hq
          have h1 := (hψ (ψ₀.symm (upright c w))).2
          rw [ψ₀.apply_symm_apply, ← hback] at h1
          refine h1 ?_
          simp only [mem_ofPred_eq, sectorForm, softMax] at hq
          ring_nf at hq ⊢
          linarith
      · intro hw
        have h1 := (hψ (ψ₀.symm (upright c w))).1
        rw [ψ₀.apply_symm_apply, ← hback] at h1
        refine Or.inr ⟨_, ?_, rfl⟩
        have h2 := h1 hw
        simp only [mem_ofPred_eq, sectorForm, softMax]
        ring_nf at h2 ⊢
        linarith
    · rw [mem_preimage, mem_preimage, tubeMap_of_notMem hx, tubeBend_of_notMem _ hx]
      exact ⟨fun h' => h'.elim (fun h'' => h''.1) fun ⟨q, _, e⟩ => absurd ⟨q, e⟩ hx,
        fun h' => Or.inl ⟨h', hx⟩⟩
  rw [Diffeomorph.coe_trans, image_comp, coe_tubeMapDiffeomorph, hstep, he₁, openedPiece,
    tubeBend_image hi]
  congr 1
  funext x
  apply (Function.LeftInverse.injective (tubeBend_symm_tubeBend (sectorFamily c) hi) :
    Injective (tubeBend Φ (sectorFamily c).symm))
  rw [tubeBend_symm_tubeBend (sectorFamily c).symm hi, symm_tubeBend_tubeBend (sectorFamily c) hi]

end HandleCalculus

end
