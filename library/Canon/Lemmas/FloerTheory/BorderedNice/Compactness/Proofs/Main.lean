/-
Compactness of the curves of a cell at the complex structure.
-/
import Canon.Lemmas.BorderedFloer.Strips.Assembly.OrbitSpace
import Canon.Lemmas.FloerTheory.BorderedNice.Compactness.Dilatation
import Canon.Lemmas.FloerTheory.BorderedNice.Compactness.Model
import Canon.Lemmas.FloerTheory.BorderedNice.Compactness.Translation
import Canon.Lemmas.FloerTheory.BorderedNice.Compactness.Uniqueness
import Canon.Lemmas.FloerTheory.BorderedNice.Existence.Proofs.HolomorphicCell

/-!
# Compactness at the complex structure

For a structure near the constant one at multiplication by `i` every curve of a cell has, up to a
translation of the strip, its tautological map near that of a given curve of the constant
structure: the models converge to a holomorphic one with the same edge values, which is that of the
given curve once the heights at the centre agree.

## Main results

* `FloerTheory.BorderedNice.Cell.exists_isDiscParam`: the parametrisation.
* `FloerTheory.BorderedNice.eventually_exists_translate_mem`: the compactness.
-/

open Set Filter Topology Metric HeegaardFloer BorderedFloer SymmetricProductSpace
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.BorderedNice

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {n : H.Surface → ℤ}

/-- The closed disc of a cell has a parametrisation holomorphic inside. -/
theorem Cell.exists_isDiscParam (C : Cell H x y ρs n) : ∃ Φ, C.IsDiscParam Φ := by
  obtain ⟨G, ψ, hc, hi, hball, hclosed, hhol, -⟩ := C.exists_param
  exact ⟨G, hc, hclosed ▸ hi.bijOn_image,
    hball ▸ (hi.mono ball_subset_closedBall).bijOn_image, hhol.1⟩

/-- **Compactness at the complex structure.**  The curves of a cell for the structures near the
constant one at multiplication by `i` lie, up to translation, near each curve of that one. -/
theorem eventually_exists_translate_mem {V : Set H.Surface} (j : H.structuresSplitOver V)
    (hj : ∀ s a (v : ℂ), ((j : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) s a v : ℂ) = Complex.I * v)
    (C : Cell H x y ρs n)
    {w₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (h₀ : w₀ ∈ Strips.tautMaps H (j.1) x y n ρs)
    {O : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)} (hO : O ∈ 𝓝 w₀) :
    ∀ᶠ K : H.structuresSplitOver V in 𝓝 j, ∀ w ∈ Strips.tautMaps H (K.1) x y n ρs,
      ∃ τ, FloerAnalysis.translate τ w ∈ O := by
  obtain ⟨Φ, hΦ⟩ := C.exists_isDiscParam
  obtain ⟨X, _, _, Pm, Pp, E, u, v, hc₀, hn₀, hw₀⟩ := h₀
  have := hc₀.source.1
  have := hc₀.source.2
  set F := C.cornerSet Φ
  have hF : F.Finite := hΦ.finite_cornerSet
  have hF1 : F ⊆ sphere 0 1 := sep_subset _ _
  have hg : ContinuousOn (C.edgeValue Φ) (sphere 0 1 \ F) := hΦ.continuousOn_edgeValue
  have hg01 : ∀ z ∈ sphere (0 : ℂ) 1 \ F, C.edgeValue Φ z = 0 ∨ C.edgeValue Φ z = 1 := fun z _ => by
    unfold Cell.edgeValue
    split_ifs <;> simp
  -- the model of the given curve
  obtain ⟨f₀, hf₀, hre₀, hend₀, hread₀⟩ := C.exists_model hΦ hc₀ hn₀ j.2 hw₀ (ε := 0) (by norm_num)
    fun a _ s _ ξ => by
      simp only [hj s a ξ]
      simp
  rw [mul_zero] at hf₀
  have hd₀ : DifferentiableOn ℂ f₀ (ball 0 1) := differentiableOn_of_almost_zero hf₀
  have hends₀ : ∀ p ∈ F, ∀ M, ∀ᶠ z in 𝓝[closedBall 0 1 \ F] p,
      C.cornerSign Φ p * (f₀ z).im < M := fun p hp M =>
    eventually_im_lt hF hF1 hd₀ hf₀.continuousOn hf₀.re_mem hg01 hf₀.re_edge hp
      (hΦ.frequently_edgeValue hp).1 (hΦ.frequently_edgeValue hp).2 (C.cornerSign_cases Φ p)
      (hend₀ p hp) M
  obtain ⟨p₀, hp₀⟩ : F.Nonempty := by
    have hm := C.corner_mem (j := 0) (Nat.zero_le _)
    obtain ⟨z, hz, e⟩ := hΦ.exists_mem_sphere (.inl (C.corners_subset_edges hm).1)
    exact ⟨z, hz, e.symm ▸ hm⟩
  obtain ⟨w₁, hw₁, hne⟩ : ∃ w₁ ∈ ball (0 : ℂ) 1, f₀ w₁ ≠ f₀ 0 := by
    by_contra! hconst
    obtain ⟨z₀, he₀, hz₀⟩ :=
      ((hΦ.frequently_edgeValue hp₀).1.and_eventually eventually_mem_nhdsWithin).exists
    obtain ⟨z₁, he₁, hz₁⟩ :=
      ((hΦ.frequently_edgeValue hp₀).2.and_eventually eventually_mem_nhdsWithin).exists
    have hcl : ∀ z ∈ sphere (0 : ℂ) 1 \ F, f₀ z = f₀ 0 := fun z hz =>
      EqOn.of_subset_closure (fun w hw => hconst w hw) hf₀.continuousOn continuousOn_const
        (fun w hw => ⟨ball_subset_closedBall hw, fun h =>
          (mem_ball_zero_iff.1 hw).ne (mem_sphere_zero_iff_norm.1 (hF1 h))⟩)
        ((closure_ball (0 : ℂ) one_ne_zero).symm ▸ sdiff_subset)
        ⟨sphere_subset_closedBall hz.1, hz.2⟩
    have h0 := hf₀.re_edge z₀ hz₀
    have h1 := hf₀.re_edge z₁ hz₁
    rw [hcl z₀ hz₀, he₀] at h0
    rw [hcl z₁ hz₁, he₁] at h1
    linarith
  -- a bad sequence
  by_contra hbad
  have hex : ∀ m : ℕ, ∃ (w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus))
      (f : ℂ → ℂ), IsDiscModel F (C.edgeValue Φ) (3 * (1 / (16 * (m + 1)))) f ∧
        (∀ z ∈ ball (0 : ℂ) 1, (f z).re ∈ Ioo (0 : ℝ) 1) ∧
        (∀ p ∈ F, IsEndAt f (C.cornerSign Φ p) p) ∧ IsReadBy (x.1 ∩ y.1) Φ w f ∧
        ∀ τ, FloerAnalysis.translate τ w ∉ O := by
    intro m
    obtain ⟨K, hK, hdil⟩ := ((not_eventually.1 hbad).and_eventually
      (eventually_dilatation_le j hj ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
        C.continuousOn) (show (0 : ℝ) < 1 / (16 * (m + 1)) by positivity))).exists
    push Not at hK
    obtain ⟨w, ⟨X', _, _, Pm', Pp', E', u', v', hc, hn, hw⟩, hout⟩ := hK
    have := hc.source.1
    have := hc.source.2
    obtain ⟨f, hf, hre, hend, hread⟩ := C.exists_model hΦ hc hn K.2 hw
      (ε := 1 / (16 * (m + 1))) (one_div_le_one_div_of_le (by norm_num)
        (by nlinarith [Nat.cast_nonneg (α := ℝ) m])) hdil
    exact ⟨w, f, hf, hre, hend, hread, hout⟩
  choose w f hf hre hend hread hout using hex
  -- translated so that the heights at the centre agree
  set τ : ℕ → ℝ := fun m => (f m 0).im - (f₀ 0).im
  set f' : ℕ → ℂ → ℂ := fun m z => f m z - τ m * Complex.I
  set e : ℕ → ℝ := fun m => 3 * (1 / (16 * (m + 1)))
  have hf' : ∀ m, IsDiscModel F (C.edgeValue Φ) (e m) (f' m) := fun m => (hf m).sub_mul_I (τ m)
  have he4 : ∀ m, e m ≤ 1 / 4 := fun m => by
    simp only [e]
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have he : Tendsto e atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (3 / 16)
    rw [mul_zero] at h
    refine h.congr fun m => ?_
    simp only [e]
    field_simp
  obtain ⟨φ, f₁, hφ, hlim, hc₁, hd₁, hre₁, hg₁⟩ := exists_subseq_tendsto_model hF.isClosed hF1 hg
    hg01 he he4 hf' (B := |(f₀ 0).im|) fun m => by simp [f', τ]
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 \ F := ⟨mem_closedBall_self zero_le_one, fun h => by
    simpa using hF1 h⟩
  have hlim0 : (f₁ 0).im = (f₀ 0).im := tendsto_nhds_unique
    ((Complex.continuous_im.tendsto _).comp (hlim.tendsto_at h0))
    (by simp [f', τ, Function.comp_def])
  have heq : EqOn f₁ f₀ (closedBall 0 1 \ F) :=
    IsDiscModel.eq_of_im_eq hF hF1 hc₁ hd₁ hre₁ hg₁ hf₀ hd₀ hlim0
  have hcorner : ∀ p ∈ F, ∀ z : closedBall (0 : ℂ) 1,
      (z : ℂ) = -(C.cornerSign Φ p) * Complex.I → Φ p ∈ points (w₀ z) := by
    intro p hp z hz
    obtain ⟨w', hw', -, -, hbot, htop⟩ :=
      (Strips.isSimpleCurve_of_isCurve hc₀).exists_isTautological
    have hval : w₀ z = diskExtension w' (z : ℂ) := by
      rw [hw'.unique hw₀, FloerAnalysis.StripDisc.diskExtension_apply z.2]
    rw [hval, hz]
    unfold Cell.cornerSign
    split_ifs with hx
    · simpa using (hbot.2 _).2 hx.1
    · simpa using (htop.2 _).2 (hp.2.resolve_left hx).1
  have hmain : Tendsto (fun m => FloerAnalysis.translate (τ (φ m)) (w (φ m))) atTop (𝓝 w₀) :=
    tendsto_of_isReadBy hΦ.continuousOn hF hg01 hF1 (fun m => he4 (φ m)) (fun m => hf' (φ m))
      hd₀ hf₀.continuousOn hw₁ (mem_ball_self one_pos) hne hre₀ (hlim.congr_right heq)
      (fun p _ => C.cornerSign_cases Φ p) (fun m p hp => (hend (φ m) p hp).sub_mul_I _) hends₀
      (fun m => (hread (φ m)).translate (hre (φ m)) _) hread₀ hcorner (dense_nodup hc₀ hw₀)
  obtain ⟨m, hm⟩ := (hmain.eventually_mem hO).exists
  exact hout (φ m) _ hm

end FloerTheory.BorderedNice
