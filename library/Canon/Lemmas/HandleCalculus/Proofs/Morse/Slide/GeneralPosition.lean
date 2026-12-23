/-
Tubes in a level moved off given cores.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Crossings.Level
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Crossings.Regular
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.IsotopicTubes

/-!
# General position of tubes in a level

The normal coordinates at which tubes in a three-dimensional level meet finitely many circles form
a null set.  So a translate and narrowing of the tubes inside themselves is off the circles: the
isotopy to it stays in every set which has the tubes.

## Main results

* `HandleCalculus.Cerf.exists_areIsotopicTubes_off`.
-/

noncomputable section

open Set Filter Metric Function Real MeasureTheory Manifold
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

section ThreeManifold

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {m k : ℕ} {T : Fin m → ℝ × ℂ → N} {τ : Fin k → ℝ × ℂ → N}

/-- The normal coordinates at which tubes meet given circles form a null set. -/
theorem addHaar_coordsOfCircles (hT : IsTubes T) (hτ : IsTubes τ) (i : Fin m) (a : Fin k) :
    volume {w : ℂ | ∃ s t, T i (s, w) = τ a (t, 0)} = 0 := by
  set f : ℝ × ℝ → N := fun p => τ a (p.2, 0)
  have hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ f :=
    (hτ.contMDiff a).comp ((contDiff_snd.contMDiff).prodMk contMDiff_const)
  refine measure_mono_null ?_ (addHaar_criticalValues hT hf i)
  rintro w ⟨s, t, h⟩
  refine ⟨(0, t), ⟨⟨(s, w), h⟩, fun hb => ?_⟩, normalPart_eq hT (q := (s, w)) h⟩
  have h0 : fderiv ℝ (normalPart T f i) (0, t) (1, 0) = 0 := by
    by_cases hd : DifferentiableAt ℝ (normalPart T f i) (0, t)
    · refine (hd.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        ((hasDerivAt_id _).prodMk (hasDerivAt_const (0 : ℝ) t))).unique
          ((hasDerivAt_const (0 : ℝ) (normalPart T f i (0, t))).congr_of_eventuallyEq
            (Eventually.of_forall fun u => ?_))
      simp [normalPart, f]
    · simp [fderiv_zero_of_not_differentiableAt hd]
  simpa using congrArg Prod.fst (hb.1 (h0.trans (map_zero _).symm))

end ThreeManifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] {g : M → ℝ} {c : ℝ} {m n : ℕ} {S : Set M}
  {K : Fin n → ℝ × ℂ → M} {T : Fin m → ℝ × ℂ → M}

/-- Tubes in a regular level are isotopic, in any set of the level which has them, to tubes off
given cores. -/
theorem exists_areIsotopicTubes_off (hg : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ g)
    (hc : ∀ x, g x = c → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) g x ≠ 0) (hK : IsTubeSystem (g ⁻¹' {c}) K)
    (hS : S ⊆ g ⁻¹' {c}) (hT : IsTubeSystem S T) :
    ∃ T₁, AreIsotopicTubes S T T₁ ∧ IsTubeSystem (S \ tubeCores K) T₁ := by
  have hZ := isRegularZeroSet_levelFun hg hc
  let _ := hZ.chartedSpace
  have := hZ.isManifold
  obtain ⟨τ, hτ, rfl⟩ := exists_isTubes_of_isTubeSystem hZ hK
  obtain ⟨U, hU, rfl⟩ := exists_isTubes_of_isTubeSystem hZ (hT.mono hS)
  obtain ⟨w, hwA⟩ : ∃ w : ℂ, ∀ i a, w ∉ {v | ∃ s t, U i (s, v) = τ a (t, 0)} := by
    by_contra! h
    refine (measure_ball_pos volume (0 : ℂ) one_pos).ne' (measure_mono_null
      (fun w _ => mem_iUnion₂.2 (h w)) ?_)
    exact measure_iUnion_null fun i => measure_iUnion_null fun a =>
      addHaar_coordsOfCircles hU hτ i a
  set A := ⋃ a, range fun t : ℝ => τ a (t, 0)
  have hev : ∀ᶠ v in 𝓝 w, ∀ y ∈ (univ : Set (Fin m)) ×ˢ Icc 0 (2 * π),
      U y.1 (y.2, v) ∉ A := by
    refine (isCompact_univ.prod isCompact_Icc).eventually_forall_of_forall_eventually fun y _ => ?_
    obtain ⟨i, s⟩ := y
    have hij : ∀ᶠ z : ℂ × Fin m × ℝ in 𝓝 (w, i, s), z.2.1 = i :=
      ((continuous_fst.comp continuous_snd).tendsto _).eventually (p := fun v => v = i)
        (by rw [nhds_discrete]; exact rfl)
    have hop : IsOpen {z : ℂ × Fin m × ℝ | U i (z.2.2, z.1) ∉ A} :=
      (isCompact_circles hτ).isClosed.isOpen_compl.preimage ((hU.contMDiff i).continuous.comp
        (by fun_prop : Continuous fun z : ℂ × Fin m × ℝ => (z.2.2, z.1)))
    have hmem : U i (s, w) ∉ A := fun h => by
      obtain ⟨a, t, ht⟩ := mem_iUnion.1 h
      exact hwA i a ⟨s, t, ht.symm⟩
    filter_upwards [hij, hop.mem_nhds (x := (w, i, s)) hmem] with z hz hz'
    rw [hz]
    exact hz'
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  -- the translates and narrowings
  set σ := smoothTransition
  set φ : ℝ → ℂ → ℂ := fun u v => squeezeMix (1 - σ u) (σ u * (ρ / 2)) v + σ u • w
  have h1 : ∀ u, 0 ≤ 1 - σ u := fun u => sub_nonneg.2 (smoothTransition.le_one u)
  have h2 : ∀ u, 0 ≤ σ u * (ρ / 2) := fun u =>
    mul_nonneg (smoothTransition.nonneg u) (half_pos hρ).le
  have h3 : ∀ u, 0 < 1 - σ u + σ u * (ρ / 2) := fun u => by
    rcases eq_or_lt_of_le (h1 u) with h | h
    · rw [← h, show σ u = 1 by linarith]; linarith
    · linarith [h2 u]
  have hφ : ContDiff ℝ ∞ fun q : ℝ × ℂ => φ q.1 q.2 := by
    have hσ : ContDiff ℝ ∞ fun q : ℝ × ℂ => σ q.1 := smoothTransition.contDiff.comp contDiff_fst
    exact (contDiff_squeezeMix.comp (((contDiff_const.sub hσ).prodMk
      (hσ.mul contDiff_const)).prodMk contDiff_snd)).add (hσ.smul contDiff_const)
  have hφi : ∀ u, Injective (φ u) := fun u v v' e => by
    simp only [φ] at e
    exact injective_squeezeMix (h1 u) (h2 u) (h3 u) (add_right_cancel e)
  have hφd : ∀ u v, Injective (fderiv ℝ (φ u) v) := fun u v => by
    have h := injective_fderiv_squeezeMix (h1 u) (h2 u) (h3 u) v
    have e : fderiv ℝ (φ u) v = fderiv ℝ (squeezeMix (1 - σ u) (σ u * (ρ / 2))) v :=
      fderiv_add_const (σ u • w)
    rw [e]
    exact h
  have hφs : ∀ u, ContDiff ℝ ∞ (φ u) := fun u =>
    hφ.comp (f := fun v : ℂ => (u, v)) ((contDiff_const (c := u)).prodMk contDiff_id)
  have hH : ∀ u, IsTubeSystem S fun i p => (U i (p.1, φ u p.2) : M) := fun u =>
    hT.comp_normal (hφs u) (hφi u) (hφd u)
  refine ⟨_, ⟨fun u i p => (U i (p.1, φ u p.2) : M), fun i => ?_, hH, ?_, rfl⟩,
    { hH 1 with mem := fun i p => ⟨(hH 1).mem i p, fun h => ?_⟩ }⟩
  · exact (hT.contMDiff i).comp (f := fun q : ℝ × ℝ × ℂ => (q.2.1, φ q.1 q.2.2))
      ((contMDiff_fst.comp contMDiff_snd).prodMk (hφ.contMDiff.comp
        (f := fun q : ℝ × ℝ × ℂ => (q.1, q.2.2))
        (contMDiff_fst.prodMk_space (contMDiff_snd.comp contMDiff_snd))))
  · funext i p
    simp [φ, σ, squeezeMix]
  · obtain ⟨a, t, ht⟩ := mem_iUnion.1 h
    obtain ⟨l, hl⟩ := exists_add_int_mem_Icc p.1
    have hv : φ 1 p.2 ∈ ball w ρ := by
      simp only [φ, σ, smoothTransition.one, sub_self, one_mul, one_smul, mem_ball_iff_norm,
        add_sub_cancel_right]
      linarith [norm_squeezeMix_zero_lt (half_pos hρ) p.2]
    refine hball _ hv (i, _) ⟨mem_univ _, hl⟩ ?_
    rw [apply_add_int (hU.periodic i)]
    exact mem_iUnion.2 ⟨a, t, Subtype.ext ht⟩

end HandleCalculus.Cerf

end
