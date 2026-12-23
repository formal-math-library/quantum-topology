/-
Spheres of bounded energy near a complex structure shrink to a point without spheres.
-/
import Canon.Lemmas.FloerTheory.GenericPaths.SphereSequence

/-!
# Spheres that shrink to a point

Almost complex structures tend to the complex structure of a compact manifold, and each has a
holomorphic sphere through one point, of energy below one bound.  Scaled so that little of the
energy sits near the point, both charts of the spheres tend to it when the complex structure has
only constant spheres there.  So every neighbourhood of the point contains one of the spheres.

## Main results

* `FurtherTheory.FloerNaturality.exists_range_subset_of_spheres`: the sphere.
-/

open MeasureTheory Set Function Filter Metric HeegaardFloer FloerAnalysis FloerTheory.GenericPaths
  Symplectic.GromovCompactness
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [T2Space X] [CompactSpace X]
  (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
    fun x : X => TangentSpace 𝓘(ℝ, Fin d → ℂ) x)

/-- **Spheres shrink.**  The spheres `u n`, `v n`, glued by `ζ ↦ 1/ζ`, are holomorphic for almost
complex structures that tend to the complex structure, begin at `x₀` and have energy at most `a`.
If the complex structure has only constant spheres through `x₀`, then one of them stays in the
given neighbourhood of `x₀`. -/
theorem exists_range_subset_of_spheres {J : ℕ → EndomorphismField 𝓘(ℝ, Fin d → ℂ) X}
    (hJ : ∀ n, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) fun _ => J n)
    (hlim : Tendsto J atTop (𝓝 (complexStructure X))) {x₀ : X}
    (hconst : ∀ u v : ℂ → X, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) u →
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
      u 0 = x₀ → ∀ z, u z = x₀)
    {u v : ℕ → ℂ → X} (hglue : ∀ n, ∀ ζ : ℂ, ζ ≠ 0 → u n ζ = v n ζ⁻¹) (hu₀ : ∀ n, u n 0 = x₀)
    (hhol : ∀ n, ∀ f ∈ ({u n, v n} : Set (ℂ → X)), ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ f ∧
      ∀ ζ : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) f ζ Complex.I =
        J n (f ζ) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) f ζ (1 : ℂ)))
    {a : ℝ≥0} (henergy : ∀ n, energy G univ (v n) ≤ a) {O : Set X} (hO : O ∈ 𝓝 x₀) :
    ∃ n, range (v n) ⊆ O := by
  obtain ⟨N, m, e, Ω, h⟩ := exists_isCurveSetting_of_tendsto hJ
    ComplexStructurePath.isAlmostComplexPath_smul_I hlim
  obtain ⟨C, hC, hcmp⟩ := exists_energyOn_le_energy G h.target.contMDiff h.continuous_form
  obtain ⟨ħ, hħ, hlimit⟩ := exists_subseq_tendsto_const h rfl hconst
  set A := structuresWithLimit (fun k => J (k + N)) (complexStructure X)
  set φ := Complex.equivRealProdCLM.symm
  -- the two charts as curves on the plane, with one energy bound
  have hcurve : ∀ n, ∀ f ∈ ({u (n + N), v (n + N)} : Set (ℂ → X)),
      IsHolomorphicOn ∅ (A (some n)) univ univ (f ∘ φ) := fun n f hf =>
    isHolomorphicOn_plane (fun x w => (hJ (n + N)).1 0 (left_mem_Icc.2 zero_le_one) x w)
      (hhol _ f hf).1 (hhol _ f hf).2
  have hgl : ∀ n, ∀ x : ℝ × ℝ, x ≠ 0 → u (n + N) (φ x) = v (n + N) (φ (planeInv x)) :=
    fun n x hx => by
      rw [planeInv_eq_inv, ContinuousLinearEquiv.symm_apply_apply]
      exact hglue _ _ fun h0 => hx (φ.injective (h0.trans (map_zero φ).symm))
  have hEv : ∀ n, energyOn Ω e univ (v (n + N) ∘ φ) univ ≤ ENNReal.ofReal (C * a) := fun n => by
    refine (hcmp _ (hhol _ _ (mem_insert_of_mem _ rfl)).1).trans ?_
    rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_coe_nnreal]
    exact mul_le_mul' le_rfl (henergy _)
  have hEu : ∀ n, energyOn Ω e univ (u (n + N) ∘ φ) univ ≤ ENNReal.ofReal (C * a) := fun n => by
    rw [energyOn_planeInv (w := u (n + N) ∘ φ) (Or.inl rfl)
      (hcurve n _ (mem_insert_of_mem _ rfl)) h.target.contMDiff h.form_self (hgl n)
      MeasurableSet.univ fun _ _ _ => mem_univ _]
    exact (energyOn_mono (subset_univ _)).trans (hEv n)
  -- the scales
  have hscale : ∀ n, ∃ r > 0,
      energyOn Ω e univ (u (n + N) ∘ φ) (closedBall 0 r) ≤ ENNReal.ofReal ħ := fun n => by
    obtain ⟨r, hr, -, hlt⟩ := exists_small_setLIntegral_closedBall (U := univ) (z₀ := (0 : ℝ × ℝ))
      (f := fun x => ENNReal.ofReal (energyDensity Ω e univ (u (n + N) ∘ φ) x)) one_pos
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((energyOn_mono (subset_univ _)).trans (hEu n)))
      (ENNReal.ofReal_pos.2 hħ).ne'
    exact ⟨r, hr, hlt.le⟩
  choose r hr hrE using hscale
  have hscaled : ∀ {s : ℝ} {f : ℝ × ℝ → X} {B : Set (ℝ × ℝ)}, 0 < s → MeasurableSet B →
      energyOn Ω e univ (f ∘ affineMap 0 s) B = energyOn Ω e univ f (affineMap 0 s '' B) :=
    fun hs hB => energyOn_comp_affine hs isOpen_univ (fun _ _ => Iff.rfl) uniqueDiffOn_univ
      uniqueDiffOn_univ MeasurableSet.univ hB (subset_univ _)
  have hbound : ∀ {s : ℝ} {f : ℝ × ℝ → X}, 0 < s →
      energyOn Ω e univ f univ ≤ ENNReal.ofReal (C * a) →
      energyOn Ω e univ (f ∘ affineMap 0 s) univ ≤ ENNReal.ofReal (C * a) := fun hs hf => by
    rw [hscaled hs MeasurableSet.univ]
    exact (energyOn_mono (subset_univ _)).trans hf
  have hhol' : ∀ {s : ℝ} {F : EndomorphismField 𝓘(ℝ, Fin d → ℂ) X} {f : ℝ × ℝ → X}, 0 < s →
      IsHolomorphicOn ∅ F univ univ f → IsHolomorphicOn ∅ F univ univ (f ∘ affineMap 0 s) :=
    fun hs hf => hf.comp_affine hs.ne' isOpen_univ (mapsTo_univ _ _) fun _ _ => Iff.rfl
  set P : ℕ → ℝ × ℝ → X := fun n => (u (n + N) ∘ φ) ∘ affineMap 0 (r n)
  set Q : ℕ → ℝ × ℝ → X := fun n => (v (n + N) ∘ φ) ∘ affineMap 0 (r n)⁻¹
  have hPQ : ∀ n x, x ≠ 0 → Q n x = P n (planeInv x) := fun n x hx => by
    simp only [P, Q, comp_apply, affineMap, zero_add]
    rw [hgl n _ (smul_ne_zero (hr n).ne' fun h0 => hx (planeInv_eq_zero.1 h0)), planeInv_smul,
      planeInv_planeInv]
  -- both tend to `x₀`
  obtain ⟨ψ, hψ, hP⟩ := hlimit id tendsto_id P
    (fun n => hhol' (hr n) (hcurve n _ (mem_insert _ _))) (C * a) (fun n => hbound (hr n) (hEu n))
    (Or.inl fun n => by
      refine ⟨by simp [P, affineMap, hu₀], ?_⟩
      rw [hscaled (hr n) measurableSet_closedBall, affineMap_image_closedBall (hr n), mul_one,
        show affineMap (0 : ℝ × ℝ) (r n) 0 = 0 by simp [affineMap]]
      exact hrE n)
  obtain ⟨χ, hχ, hQ⟩ := hlimit ψ hψ.tendsto_atTop (fun n => Q (ψ n))
    (fun n => hhol' (inv_pos.2 (hr _)) (hcurve _ _ (mem_insert_of_mem _ rfl))) (C * a)
    (fun n => hbound (inv_pos.2 (hr _)) (hEv _))
    (Or.inr fun x hx => (hP.tendsto_at (mem_univ (planeInv x))).congr fun n =>
      congrArg e (hPQ (ψ n) x hx).symm)
  obtain ⟨η, hη, hnear⟩ : ∃ η > 0, ∀ y, dist (e y) (e x₀) < η → y ∈ O := by
    rw [h.target.isClosedEmbedding.isInducing.nhds_eq_comap] at hO
    obtain ⟨T, hT, hTO⟩ := hO
    obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 hT
    exact ⟨η, hη, fun y hy => hTO (hball hy)⟩
  have hunif : ∀ {f : ℕ → ℝ × ℝ → X},
      TendstoLocallyUniformlyOn (fun n x => e (f n x)) (fun _ => e x₀) atTop univ →
        ∀ᶠ n in atTop, ∀ x ∈ closedBall (0 : ℝ × ℝ) 1, f n x ∈ O := fun hf => by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1
      ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_closedBall 0 1)).1
        (hf.mono (subset_univ _))) η hη] with n hn x hx
    exact hnear _ (by rw [dist_comm]; exact hn x hx)
  obtain ⟨n, hn₁, hn₂⟩ := ((hχ.tendsto_atTop.eventually (hunif hP)).and (hunif hQ)).exists
  set k := ψ (χ n)
  refine ⟨k + N, ?_⟩
  rintro _ ⟨ζ, rfl⟩
  set y : ℝ × ℝ := r k • Complex.equivRealProdCLM ζ
  have hy : Q k y = v (k + N) ζ := by
    simp only [Q, y, comp_apply, affineMap, zero_add, inv_smul_smul₀ (hr k).ne', φ,
      ContinuousLinearEquiv.symm_apply_apply]
  rw [← hy]
  rcases le_or_gt ‖y‖ 1 with h1 | h1
  · exact hn₂ y (mem_closedBall_zero_iff.2 h1)
  · rw [hPQ k y (norm_pos_iff.1 (zero_lt_one.trans h1))]
    exact hn₁ (planeInv y) (mem_closedBall_zero_iff.2
      ((norm_planeInv_le y).trans (inv_le_one_of_one_le₀ h1.le)))

end FurtherTheory.FloerNaturality
