/-
The collar of a core which the bend makes of the unit circle.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.Bend.Embeddings
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.Bend.Profile

/-!
# A tube and its collar

Near the unit circle the bend of a thickened punctured plane is a small tube about the core.  A
tube of a node which is a narrowing of `T` is moved to it: the tube is narrowed and the others
squeezed, its angle and normal coordinate are reflected, it is turned and stretched linearly, and
finally moved to the bend, which is close to linear.

## Main definitions

* `HandleCalculus.Cerf.collarTube T a ε c η μ`.

## Main results

* `HandleCalculus.Cerf.eqvGen_sameHandles_collar`.
-/

noncomputable section

open Set Filter Metric Function
open scoped Manifold ContDiff Topology ComplexConjugate

namespace HandleCalculus.Cerf

/-- The tube about the core which the bend makes of the unit circle and its squeezed disc. -/
def collarTube {α : Type*} (T : ℝ × ℂ → α) (a ε : ℝ) (c : ℂ) (η μ : ℝ) (p : ℝ × ℂ) : α :=
  T (a + ε * p.1, c * bend η μ (1 + (squeeze p.2).re / 8, (squeeze p.2).im / 8))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

omit [IsManifold (𝓡 4) ∞ M] in
/-- A node with a tube which narrows `T` is joined by isotopies and changes of parameters of the
tubes to the node with the others squeezed and the collar in its place. -/
theorem eqvGen_sameHandles_collar {N : Node M} (hN : N.IsRegular) {T : ℝ × ℂ → M}
    (hT : IsTubeSystem N.level fun _ : Fin 1 => T) {j : Fin N.count} {l : ℝ} (hl : 0 < l)
    (hl1 : l ≤ 1) (hj : ∀ s w, N.tube j (s, w) = T (s, shrinkDisc l w)) {δ : ℝ} (hδ : 0 < δ)
    (hav : ∀ k, k ≠ j → ∀ s w t z, ‖w‖ ≤ 2 → ‖z‖ < δ → N.tube k (s, w) ≠ T (t, z))
    {c : ℂ} (hc : c ≠ 0) {η : ℝ} (hη : 0 < η) (hcη : 8 * η * ‖c‖ ≤ δ) {μ : ℝ} (hμ : |μ| ≤ 1)
    (hμ0 : μ ≠ 0) {a ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    (N.withTube (Function.update (fun k p => N.tube k (p.1, squeeze p.2)) j
        (collarTube T a ε c η μ))).IsRegular ∧
      Relation.EqvGen
        (fun A B : Node M => A.IsRegular ∧ B.IsRegular ∧ (A.IsTubeIsotopy B ∨ A.IsReparam B))
        N (N.withTube (Function.update (fun k p => N.tube k (p.1, squeeze p.2)) j
          (collarTube T a ε c η μ))) := by
  obtain ⟨σ, hσ, d₀, hd₀, hd₀1, hσd⟩ : ∃ σ : ℂ → ℂ, (σ = id ∨ σ = conj) ∧
      ∃ d₀ : ℝ, 0 < d₀ * (μ / 2) ∧ |d₀| = 1 ∧ ∀ z, σ z = stretchIm d₀ z := by
    rcases hμ0.lt_or_gt with h | h
    · exact ⟨conj, .inr rfl, -1, by linarith, by norm_num,
        fun z => Complex.ext (by simp [stretchIm]) (by simp [stretchIm])⟩
    · exact ⟨id, .inl rfl, 1, by linarith, by norm_num, fun z => by simp [stretchIm]⟩
  obtain ⟨l₀, hl₀, hl₀1, hl₀δ⟩ : ∃ l₀ : ℝ, 0 < l₀ ∧ l₀ ≤ 1 ∧ 4 * l₀ ≤ δ :=
    ⟨min 1 (δ / 4), lt_min one_pos (by linarith), min_le_left _ _,
      by linarith [min_le_right 1 (δ / 4)]⟩
  set γ₁ : ℂ := c * η / 8 with hγ₁
  have hγ₁0 : γ₁ ≠ 0 := by simp [γ₁, hc, hη.ne']
  have hK := hN.isTubeSystem
  -- the tube narrowed inside itself, the others squeezed
  have hA : AreIsotopicTubes N.level N.tube
      (innerTubes N.tube T j 0 1 fun z => (l / l) • shrinkDisc l (l₀ • z)) := by
    have hsm := contDiff_squeezeMix
    set b : Fin N.count → ℝ → ℝ := fun k u => if k = j then 1 - (1 - l₀) * u else 1 with hb
    have hbpos : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, 0 < b k u := fun k u hu => by
      simp only [b]; split_ifs
      · nlinarith [hu.1, hu.2]
      · norm_num
    set χ := Real.smoothTransition
    have hχ : ∀ u, χ u ∈ Icc (0 : ℝ) 1 := fun u =>
      ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
    have hbs : ∀ k, ContDiff ℝ ∞ (b k) := fun k => by
      by_cases h : k = j
      · simp only [b, if_pos h]; fun_prop
      · simp only [b, if_neg h]; fun_prop
    refine ⟨fun u k p => N.tube k (p.1, b k (χ u) • squeezeMix (1 - χ u) (χ u) p.2),
      fun k => ?_, fun u => ?_, ?_, ?_⟩
    · have hs : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ =>
          (q.2.1, b k (χ q.1) • squeezeMix (1 - χ q.1) (χ q.1) q.2.2) := by
        have hu : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => χ q.1 :=
          Real.smoothTransition.contDiff.comp contDiff_fst
        exact contDiff_snd.fst.prodMk (((hbs k).comp hu).smul
          (hsm.comp (((contDiff_const.sub hu).prodMk hu).prodMk contDiff_snd.snd)))
      exact (hK.contMDiff k).comp (contMDiff_triple_of_contDiff hs)
    · obtain ⟨h0, h1⟩ := hχ u
      have hg : ContDiff ℝ ∞ (squeezeMix (1 - χ u) (χ u)) :=
        hsm.comp ((contDiff_const (c := (1 - χ u, χ u))).prodMk contDiff_id)
      have h := hK.comp_normals (fun _ => 0) (ε := fun _ => 1) (fun _ => .inl rfl)
        (g := fun k w => b k (χ u) • squeezeMix (1 - χ u) (χ u) w) (fun k => hg.const_smul _)
        (fun k => (smul_right_injective ℂ (hbpos k _ ⟨h0, h1⟩).ne').comp
          (injective_squeezeMix (sub_nonneg.2 h1) h0 (by linarith))) fun k w => by
          refine Eq.mpr (congrArg (fun L : ℂ →L[ℝ] ℂ => Injective L)
            ((hg.differentiable (by simp) w).hasFDerivAt.const_smul (b k (χ u))).fderiv) ?_
          exact (smul_right_injective ℂ (hbpos k _ ⟨h0, h1⟩).ne').comp
            (injective_fderiv_squeezeMix (sub_nonneg.2 h1) h0 (by linarith) w)
      simpa using h
    · funext k p
      have : b k 0 = 1 := by simp [b]
      simp [χ, this, squeezeMix]
    · funext k p
      rcases eq_or_ne k j with rfl | h
      · simp [χ, innerTubes, b, hj, squeeze, div_self hl.ne']
      · simp [χ, innerTubes, b, h, squeeze]
  -- opened up
  set κ : ℝ → ℝ := fun u => √(l ^ 2 + u * (1 - l ^ 2))
  have hκ : ∀ u ∈ Icc (0 : ℝ) 1, l ≤ κ u ∧ κ u ≤ 1 := fun u hu => by
    have h1 : 0 ≤ 1 - l ^ 2 := by nlinarith
    exact ⟨(Real.le_sqrt hl.le (by positivity [hu.1])).2
        (le_add_of_nonneg_right (mul_nonneg hu.1 h1)),
      Real.sqrt_le_one.2 (by nlinarith [hu.2])⟩
  have hB := areIsotopicTubes_innerTubes hK hT (a := 0) (ε := 1) (.inl rfl) hav
    (G := fun u z => (l / κ u) • shrinkDisc (κ u) (l₀ • z))
    (fun u hu z => by
      have hk0 : 0 < κ u := hl.trans_le (hκ u hu).1
      have hk : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => κ q.1) (u, z) :=
        (contDiffAt_const.add (contDiffAt_fst.mul contDiffAt_const)).sqrt
          (Real.sqrt_pos.1 hk0).ne'
      exact (contDiffAt_const.div hk hk0.ne').smul
        (ContDiffAt.comp (g := fun p : ℝ × ℂ => shrinkDisc p.1 p.2) (u, z)
          (contDiffAt_shrinkDisc (q := (κ u, l₀ • z)) (pow_le_one₀ hk0.le (hκ u hu).2))
          (hk.prodMk (contDiffAt_snd.const_smul l₀))))
    fun u hu => isNormalEmbedding_shrinkDisc hl (hκ u hu).1 (hκ u hu).2 hl₀ (by linarith)
  have hκ0 : κ 0 = l := by simp [κ, Real.sqrt_sq hl.le]
  have hκ1 : κ 1 = 1 := by simp [κ]
  simp only [hκ0, hκ1, shrinkDisc_one, div_one] at hB
  -- reflected
  have hΛ : ((l * l₀ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have hΛn : ‖((l * l₀ : ℝ) : ℂ)‖ < δ / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    nlinarith
  have hC : (N.withTube (innerTubes N.tube T j 0 1 fun z => l • l₀ • z)).IsReparam
      (N.withTube (innerTubes N.tube T j a ε fun z => ((l * l₀ : ℝ) : ℂ) * stretchIm d₀ z)) := by
    refine ⟨rfl, rfl, Equiv.refl _, fun k => ?_⟩
    by_cases h : k = j
    · refine ⟨a, ε, σ, hε, hσ, fun s w => ?_⟩
      have hsq : squeeze (σ w) = σ (squeeze w) := by
        rcases hσ with rfl | rfl
        · rfl
        · simp [squeeze, squeezeMix, Complex.real_smul]
      show innerTubes N.tube T j a ε (fun z => ((l * l₀ : ℝ) : ℂ) * stretchIm d₀ z) k (s, w) =
        innerTubes N.tube T j 0 1 (fun z => l • l₀ • z) k (a + ε * s, σ w)
      simp [innerTubes, h, hsq, ← hσd, Complex.real_smul, mul_assoc]
    · refine ⟨0, 1, id, .inl rfl, .inl rfl, fun s w => ?_⟩
      show innerTubes N.tube T j a ε (fun z => ((l * l₀ : ℝ) : ℂ) * stretchIm d₀ z) k (s, w) =
        innerTubes N.tube T j 0 1 (fun z => l • l₀ • z) k (0 + 1 * s, id w)
      unfold innerTubes
      simp only [zero_add, one_mul, id]
      exact (congrFun (Function.update_of_ne h _ _) _).trans
        (congrFun (Function.update_of_ne h _ _) _).symm
  -- turned and stretched
  have hpath : ∀ u ∈ Icc (0 : ℝ) 1, (1 - u) * d₀ + u * (μ / 2) ≠ 0 ∧
      |(1 - u) * d₀ + u * (μ / 2)| ≤ 1 := fun u hu => by
    refine ⟨fun h => ?_, ?_⟩
    · have h' : (1 - u) * (d₀ * d₀) + u * (d₀ * (μ / 2)) = 0 := by linear_combination d₀ * h
      rw [← sq, ← sq_abs, hd₀1] at h'
      rw [one_pow, mul_one] at h'
      have h2 := mul_nonneg hu.1 hd₀.le
      have hu1 : u = 1 := by linarith [hu.2]
      rw [hu1] at h'
      linarith
    · have h1 : |μ / 2| ≤ 1 := by rw [abs_div, abs_two]; linarith
      refine abs_le.2 ⟨?_, ?_⟩ <;>
        nlinarith [hu.1, hu.2, abs_le.1 h1, abs_le.1 hd₀1.le]
  have hγ₁n : ‖γ₁‖ < δ / 2 := by
    simp [γ₁, abs_of_pos hη]
    nlinarith
  have hD := areIsotopicTubes_innerTubes hK hT (a := a) hε hav
    (G := fun u z => Complex.exp ((1 - u) • Complex.log ((l * l₀ : ℝ) : ℂ) + u • Complex.log γ₁) *
      stretchIm ((1 - u) * d₀ + u * (μ / 2)) z)
    (fun u _ z => (ContDiff.mul
      ((((contDiff_const.sub contDiff_fst).smul contDiff_const).add
        (contDiff_fst.smul contDiff_const)).cexp)
      (contDiff_stretchIm.comp ((((contDiff_const.sub contDiff_fst).mul contDiff_const).add
        (contDiff_fst.mul contDiff_const)).prodMk contDiff_snd))).contDiffAt)
    fun u hu => by
      refine isNormalEmbedding_stretch (hpath u hu).1 (hpath u hu).2 (Complex.exp_ne_zero _) ?_
      have hlt : (1 - u) * Real.log ‖((l * l₀ : ℝ) : ℂ)‖ + u * Real.log ‖γ₁‖ < Real.log (δ / 2) :=
        convex_Iio (Real.log (δ / 2)) (Real.log_lt_log (norm_pos_iff.2 hΛ) hΛn)
          (Real.log_lt_log (norm_pos_iff.2 hγ₁0) hγ₁n) (sub_nonneg.2 hu.2) hu.1 (by ring)
      have := Real.exp_lt_exp.2 hlt
      rw [Real.exp_log (by positivity)] at this
      rw [Complex.norm_exp, Complex.add_re, Complex.smul_re, Complex.smul_re, Complex.log_re,
        Complex.log_re, smul_eq_mul, smul_eq_mul]
      linarith
  simp only [sub_zero, sub_self, one_smul, zero_smul, add_zero, zero_add, one_mul, zero_mul,
    Complex.exp_log hΛ, Complex.exp_log hγ₁0] at hD
  -- moved to the bend
  have hcη0 : c * η ≠ 0 := mul_ne_zero hc (Complex.ofReal_ne_zero.2 hη.ne')
  have hμ2 : μ / 2 ≠ 0 ∧ |μ / 2| ≤ 1 :=
    ⟨div_ne_zero hμ0 two_ne_zero, by rw [abs_div, abs_two]; linarith⟩
  have hE := areIsotopicTubes_innerTubes hK hT (a := a) hε hav
    (G := fun u z => c * η * (stretchIm (μ / 2) z / 8 +
      u • (collarBend (stretchIm (μ / 2) z / 8) - stretchIm (μ / 2) z / 8)))
    (fun u _ z => by
      have hv : ContDiff ℝ ∞ fun q : ℝ × ℂ => stretchIm (μ / 2) q.2 / 8 :=
        (contDiff_stretchIm.comp (contDiff_const.prodMk contDiff_snd)).div_const 8
      exact (contDiff_const.mul
        (hv.add (contDiff_fst.smul ((contDiff_collarBend.comp hv).sub hv)))).contDiffAt)
    fun u hu => isNormalEmbedding_collarBend hμ2.1 hμ2.2 hcη0 (by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hη.le]
      nlinarith [norm_nonneg c]) hu
  have hend : innerTubes N.tube T j a ε (fun z => c * η * (stretchIm (μ / 2) z / 8 +
      (1 : ℝ) • (collarBend (stretchIm (μ / 2) z / 8) - stretchIm (μ / 2) z / 8))) =
      Function.update (fun k p => N.tube k (p.1, squeeze p.2)) j (collarTube T a ε c η μ) := by
    unfold innerTubes
    congr 1
    funext p
    show T _ = T _
    congr 2
    have hz := norm_squeeze_lt p.2
    set z := squeeze p.2
    simp only [one_smul, add_sub_cancel]
    rw [bend_of_le η μ (by linarith [(abs_le.1 (Complex.abs_re_le_norm z)).2]), collarBend]
    simp [stretchIm]
    ring_nf
  have hstart : (fun z => c * η * (stretchIm (μ / 2) z / 8 +
      (0 : ℝ) • (collarBend (stretchIm (μ / 2) z / 8) - stretchIm (μ / 2) z / 8))) =
      fun z => γ₁ * stretchIm (μ / 2) z := by
    funext z
    simp [γ₁]
    ring
  rw [hend, hstart] at hE
  obtain ⟨g₁, g₁', m₁⟩ := Node.isTubeIsotopy_of_areIsotopicTubes hN hA
  obtain ⟨g₂, g₂', m₂⟩ := Node.isTubeIsotopy_of_areIsotopicTubes hN hB
  obtain ⟨g₃, g₃', m₃⟩ := Node.isTubeIsotopy_of_areIsotopicTubes hN hD
  obtain ⟨g₄, g₄', m₄⟩ := Node.isTubeIsotopy_of_areIsotopicTubes hN hE
  exact ⟨g₄', .trans _ _ _ (.rel _ _ ⟨g₁, g₁', .inl m₁⟩) (.trans _ _ _
    (.rel _ _ ⟨g₂, g₂', .inl m₂⟩) (.trans _ _ _ (.rel _ _ ⟨g₂', g₃, .inr hC⟩)
      (.trans _ _ _ (.rel _ _ ⟨g₃, g₃', .inl m₃⟩) (.rel _ _ ⟨g₄, g₄', .inl m₄⟩))))⟩

end HandleCalculus.Cerf

end
