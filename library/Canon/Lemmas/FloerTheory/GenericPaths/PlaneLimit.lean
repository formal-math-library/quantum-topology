/-
Limits of curves on the plane at a point through which no sphere passes.
-/
import Canon.Lemmas.FloerTheory.GenericPaths.PlaneBubble
import Canon.Lemmas.FloerTheory.GenericPaths.PlaneCurves

/-!
# Curves near a point without spheres

Curves on the plane of structures converging to the complex structure, of bounded energy, that
either start at `x₀` with little energy on the unit square or tend to `x₀` off the origin, have a
subsequence that tends to `x₀` locally uniformly, when no sphere of the complex
structure passes through `x₀`: the limit is constant, and a concentration would leave a bubble.

## Main results

* `FloerTheory.GenericPaths.exists_subseq_tendsto_const`: the statement.
-/

open Set Function Filter Metric
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerTheory.GenericPaths

open FloerAnalysis HeegaardFloer Symplectic.GromovCompactness

variable {X : Type*} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {e : X → W}

/-- Smooth convergence gives convergence of the points, locally uniformly. -/
theorem tendstoLocallyUniformlyOn_of_tendstoSmoothlyOn {S U : Set (ℝ × ℝ)}
    {v : ℕ → ℝ × ℝ → X} {w : ℝ × ℝ → X} (h : TendstoSmoothlyOn e S U v w) :
    TendstoLocallyUniformlyOn (fun n x => e (v n x)) (fun x => e (w x)) atTop (U ∩ S) := by
  have h0 := (continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) W).isometry.uniformContinuous
    |>.comp_tendstoLocallyUniformlyOn (h 0)
  simpa [Function.comp_def, iteratedFDerivWithin_zero_eq_comp] using h0

variable {d : ℕ} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [T2Space X] [FiniteDimensional ℝ W]
  {Ω : X → W →L[ℝ] W →L[ℝ] ℝ}
  {J : Option ℕ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- **No concentration at a point without spheres.** -/
theorem exists_subseq_tendsto_const (h : IsCurveSetting ∅ e Ω J)
    (hJ : J none = complexStructure (d := d) X) {x₀ : X}
    (hconst : ∀ u v : ℂ → X, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) u →
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
      u 0 = x₀ → ∀ z, u z = x₀) :
    ∃ ħ > 0, ∀ (κ : ℕ → ℕ), Tendsto κ atTop atTop → ∀ (v : ℕ → ℝ × ℝ → X),
      (∀ n, IsHolomorphicOn ∅ (J (some (κ n))) univ univ (v n)) → ∀ A : ℝ,
      (∀ n, energyOn Ω e univ (v n) univ ≤ ENNReal.ofReal A) →
      ((∀ n, v n 0 = x₀ ∧ energyOn Ω e univ (v n) (closedBall 0 1) ≤ ENNReal.ofReal ħ) ∨
        ∀ x ≠ 0, Tendsto (fun n => e (v n x)) atTop (𝓝 (e x₀))) →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        TendstoLocallyUniformlyOn (fun n x => e (v (ψ n) x)) (fun _ => e x₀) atTop univ := by
  obtain ⟨ħ₀, hħ₀, hbubble⟩ := exists_nonconstant_plane_of_isBubbleSeq h
  obtain ⟨ħ₁, hħ₁, hlimit⟩ := h.exists_subseq_limit
  refine ⟨ħ₁ / 4, by linarith, fun κ hκ v hv A hA hcase => ?_⟩
  obtain ⟨ψ, B, w, hψ, -, hw, hconv, hwE, hmass⟩ := hlimit univ (Or.inl rfl) κ hκ univ isOpen_univ
    (fun _ => univ) v hv
    (fun z _ => ⟨1, one_pos, Eventually.of_forall fun _ => subset_univ _⟩) A hA
  have hwfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hwE
  have hinj : Injective e := h.target.isClosedEmbedding.injective
  have hpt : ∀ x ∉ B, Tendsto (fun n => e (v (ψ n) x)) atTop (𝓝 (e (w x))) := fun x hx =>
    (tendstoLocallyUniformlyOn_of_tendstoSmoothlyOn hconv).tendsto_at ⟨⟨trivial, hx⟩, trivial⟩
  have hwx : ∀ x, w x = x₀ := by
    rcases hcase with hcase | hcase
    · -- little energy at the origin keeps the limit there
      have h0 : (0 : ℝ × ℝ) ∉ B := fun h0 => by
        obtain ⟨m, hm, hball⟩ := hmass 0 h0
        obtain ⟨δ, hδ, hev⟩ := hball (ħ₁ / 4) (by linarith)
        obtain ⟨n, hn⟩ := (hev (min δ 1) ⟨lt_min hδ one_pos, min_le_left _ _⟩).exists
        have := ENNReal.toReal_le_of_le_ofReal (by linarith : 0 ≤ ħ₁ / 4)
          ((energyOn_mono (closedBall_subset_closedBall (min_le_right δ 1))).trans
            (hcase (ψ n)).2)
        linarith [(abs_le.1 hn).1]
      refine eq_of_finite_energy h hJ hconst hw hwfin (Or.inl (hinj (tendsto_nhds_unique
        (hpt 0 h0) ?_)))
      exact tendsto_const_nhds.congr fun n => congrArg e (hcase (ψ n)).1.symm
    · have hd : Dense ((insert 0 B : Finset (ℝ × ℝ)) : Set (ℝ × ℝ))ᶜ := by
        rw [compl_eq_univ_sdiff]
        exact dense_univ.sdiff_finset _
      have heq : EqOn w (fun _ => x₀) ((insert 0 B : Finset (ℝ × ℝ)) : Set (ℝ × ℝ))ᶜ := by
        intro x hx
        simp only [mem_compl_iff, Finset.mem_coe, Finset.mem_insert, not_or] at hx
        exact hinj (tendsto_nhds_unique (hpt x hx.2) ((hcase x hx.1).comp hψ.tendsto_atTop))
      exact congrFun (Continuous.ext_on hd
        (by simpa [continuousOn_univ] using hw.contMDiffOn.continuousOn) continuous_const heq)
  have hB : B = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun z hz => ?_
    obtain ⟨m, hm, hmz⟩ := hmass z hz
    obtain ⟨S', ρ, hin, -, hseq⟩ := exists_isBubbleSeq_translate
      (J := J ∘ Option.map (κ ∘ ψ)) (u := w) (B := B) (D := fun _ => univ)
      (f := fun n => v (ψ n)) (Or.inl rfl) (mem_univ z) one_pos (fun n => hv (ψ n))
      (fun _ => subset_univ _)
      (fun n => ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        ((energyOn_mono (subset_univ _)).trans (hA (ψ n))))
      hw (by rwa [compl_eq_univ_sdiff]) hmz (hħ₁.trans_le hm)
    obtain rfl := hin (by simp [scalingCentres_univ])
    obtain ⟨f, hf, hfE, hftend, ζ, hζ⟩ := hbubble (min ħ₀ ħ₁)
      ⟨lt_min hħ₀ hħ₁, min_le_left _ _⟩ (κ ∘ ψ) (hκ.comp hψ.tendsto_atTop) _ _ _ _ hseq
      ((min_le_right _ _).trans hm)
    simp only [comp_apply, hwx] at hftend hζ
    exact hζ (eq_of_finite_energy h hJ hconst hf hfE (Or.inr hftend) ζ)
  subst hB
  exact ⟨ψ, hψ, ((tendstoLocallyUniformlyOn_of_tendstoSmoothlyOn hconv).mono
    fun x _ => by simp).congr_right fun x _ => congrArg e (hwx x)⟩

end FloerTheory.GenericPaths
