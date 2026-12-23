/-
No spheres through a generator accumulate at the complex structure.
-/
import Canon.Lemmas.FloerTheory.GenericPaths.PlaneLimit
import Canon.Lemmas.FloerTheory.GenericPaths.SphereEnergy
import Canon.Lemmas.FloerTheory.GenericPaths.TamedSetting
import Canon.Lemmas.FloerAnalysis.EN.RiemannianMetric
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Taming

/-!
# Sequences of spheres of structures converging to the complex structure

Spheres of the positive class through `x₀`, for nearly symmetric structures converging to the
complex structure, have bounded energy.  Scaled so that little of it sits near `x₀`, both charts
tend uniformly to `x₀` when no sphere of the complex structure passes through `x₀`; but they meet
the divisor of every point, and `x₀` does not.

## Main results

* `FloerTheory.GenericPaths.planeInv_smul`: the inversion and scalings.
* `FloerTheory.GenericPaths.not_forall_exists_isUnitSphere`: there is no such sequence.
-/

open MeasureTheory Set Function Filter Metric
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FloerTheory.GenericPaths

open FloerAnalysis HeegaardFloer Symplectic.GromovCompactness
open SymmetricProductSpace (points mk_surjective mem_points_mk)

/-- The inversion of the plane turns a scaling into the inverse one. -/
theorem planeInv_smul (r : ℝ) (y : ℝ × ℝ) : planeInv (r • y) = r⁻¹ • planeInv y := by
  apply Complex.equivRealProdCLM.symm.injective
  simp [planeInv_eq_inv, Complex.real_smul, mul_comm]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] [ConnectedSpace S] {d : ℕ} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}

/-- **No spheres accumulate.**  Nearly symmetric structures that converge to the complex
structure do not all have a sphere of the positive class through a tuple of distinct points
through which the complex structure has only constant spheres. -/
theorem not_forall_exists_isUnitSphere (hV : IsOpen V)
    (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V)
    (hg : IsInvariantI g)
    {J : ℕ → EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hJ : ∀ n, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g fun _ => J n)
    (hA : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g fun _ =>
      complexStructure (d := d) (SymmetricProductSpace S d))
    (hlim : Tendsto J atTop (𝓝 (complexStructure (SymmetricProductSpace S d))))
    {x₀ : SymmetricProductSpace S d} (hnd : (points x₀).Nodup)
    (hconst : ∀ u v : ℂ → SymmetricProductSpace S d, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) u →
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
      u 0 = x₀ → ∀ z, u z = x₀) {z : S} :
    ¬ ∀ n, ∃ u v, FloerAnalysis.GenericPaths.IsUnitSphere SymmetricProductSpace.mk z (J n) u v ∧
      u 0 = x₀ := by
  intro hsph
  choose u v huv hu0 using hsph
  have : CompactSpace (SymmetricProductSpace S d) :=
    ⟨(mk_surjective (S := S) (d := d)).range_eq ▸ isCompact_range (ContinuousMap.continuous _)⟩
  obtain ⟨N, m, e, Ω, h⟩ := exists_isCurveSetting_of_tendsto (fun n => (hJ n).1) hA.1 hlim
  set A := complexStructure (d := d) (SymmetricProductSpace S d)
  set J' : ℕ → EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) :=
    fun k => J (k + N)
  -- one taming constant
  have hmem : ∀ k : OnePoint ℕ,
      IsNearlySymmetricPathFor SymmetricProductSpace.mk V g (constantPaths J' A k) := fun k =>
    forall_structuresWithLimit
      (p := fun F => IsNearlySymmetricPathFor SymmetricProductSpace.mk V g fun _ => F)
      (fun n => hJ (n + N)) hA k
  have hcont : Continuous (constantPaths J' A) := by
    refine (OnePoint.continuous_iff_from_nat _).2 ?_
    exact ((@continuous_induced_dom
      (EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
      (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
      (fun F _ => F) (smoothPathTopology 𝓘(ℝ, Fin d → ℂ))).tendsto A).comp
        (hlim.comp (tendsto_add_atTop_nat N))
  set Q₀ : Set (PathSpace.Family (Fin d → ℂ) (SymmetricProductSpace S d)) :=
    {P | IsNearlySymmetricPathFor SymmetricProductSpace.mk V g P}
  have hsub : Continuous fun k : OnePoint ℕ => (⟨constantPaths J' A k, hmem k⟩ : Q₀) :=
    hcont.subtype_mk _
  have hact := (PathSpace.continuous_action (Q := Q₀)
    fun P hP x => PathCoefficients.contDiffOn_coefficients hP.1.2 x).comp
      ((hsub.comp continuous_fst).prodMk
        (continuous_const (y := (⟨0, left_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1)))
        |>.prodMk (continuous_snd (X := OnePoint ℕ)
          (Y := TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))))
  obtain ⟨G⟩ := exists_riemannianMetric (E := Fin d → ℂ) (M := SymmetricProductSpace S d)
  obtain ⟨C, hC, htame⟩ := exists_isTamedField_of_isCompact g G hV hdiag hg isCompact_univ
    (J := fun k : OnePoint ℕ => constantPaths J' A k 0) hact.continuousOn
    (fun k _ => (hmem k).2.1 0 (left_mem_Icc.2 zero_le_one))
    fun k _ => (hmem k).2.2 0 (left_mem_Icc.2 zero_le_one)
  obtain ⟨K, hK⟩ := exists_energy_le_of_sphere G hg
  obtain ⟨C₁, hC₁, hcmp⟩ := exists_energyOn_le_energy G h.target.contMDiff h.continuous_form
  -- the two charts on the plane
  set φ := Complex.equivRealProdCLM.symm
  have hcurve : ∀ n, ∀ f ∈ ({u (n + N), v (n + N)} : Set C(ℂ, SymmetricProductSpace S d)),
      IsHolomorphicOn ∅ (structuresWithLimit J' A (some n)) univ univ (f ∘ φ) := fun n f hf =>
    isHolomorphicOn_plane (fun x w => (hJ (n + N)).1.1 0 (left_mem_Icc.2 zero_le_one) x w)
      ((huv (n + N)).2.1 f hf).1 ((huv (n + N)).2.1 f hf).2
  have hU : ∀ n, IsHolomorphicOn ∅ (structuresWithLimit J' A (some n)) univ univ
      (u (n + N) ∘ φ) := fun n => hcurve n _ (mem_insert _ _)
  have hV' : ∀ n, IsHolomorphicOn ∅ (structuresWithLimit J' A (some n)) univ univ
      (v (n + N) ∘ φ) := fun n => hcurve n _ (mem_insert_of_mem _ rfl)
  have hglue : ∀ n, ∀ x : ℝ × ℝ, x ≠ 0 → u (n + N) (φ x) = v (n + N) (φ (planeInv x)) :=
    fun n x hx => by
      rw [planeInv_eq_inv, ContinuousLinearEquiv.symm_apply_apply]
      exact (huv (n + N)).1 _ fun h0 => hx (φ.injective (h0.trans (map_zero φ).symm))
  set a : ℝ := C₁ * C * K
  have hEv : ∀ n, energyOn Ω e univ (v (n + N) ∘ φ) univ ≤ ENNReal.ofReal a := fun n => by
    refine (hcmp _ ((huv (n + N)).2.1 _ (mem_insert_of_mem _ rfl)).1).trans ?_
    have hb := hK V C.toNNReal (J (n + N)) z hV hdiag
      (by rw [Real.coe_toNNReal C hC.le]; exact htame ((n : ℕ) : OnePoint ℕ) trivial)
      ((hJ (n + N)).2.1 0 (left_mem_Icc.2 zero_le_one)) _ _ (huv (n + N)) (by rwa [hu0])
    refine (mul_le_mul' le_rfl hb).trans_eq ?_
    rw [ENNReal.ofReal_mul (mul_nonneg hC₁ hC.le), ENNReal.ofReal_mul hC₁,
      ENNReal.ofReal_coe_nnreal, ← mul_assoc]
    rfl
  have hEu : ∀ n, energyOn Ω e univ (u (n + N) ∘ φ) univ ≤ ENNReal.ofReal a := fun n => by
    rw [energyOn_planeInv (w := u (n + N) ∘ φ) (Or.inl rfl) (hV' n) h.target.contMDiff
      h.form_self (hglue n)
      MeasurableSet.univ fun _ _ _ => mem_univ _]
    exact (energyOn_mono (subset_univ _)).trans (hEv n)
  -- the scales
  obtain ⟨ħ, hħ, hlimit⟩ := exists_subseq_tendsto_const h rfl hconst
  have hscale : ∀ n, ∃ r > 0,
      energyOn Ω e univ (u (n + N) ∘ φ) (closedBall 0 r) ≤ ENNReal.ofReal ħ := fun n => by
    obtain ⟨r, hr, -, hlt⟩ := exists_small_setLIntegral_closedBall (U := univ) (z₀ := (0 : ℝ × ℝ))
      (f := fun x => ENNReal.ofReal (energyDensity Ω e univ (u (n + N) ∘ φ) x)) one_pos
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((energyOn_mono (subset_univ _)).trans (hEu n)))
      (ENNReal.ofReal_pos.2 hħ).ne'
    exact ⟨r, hr, hlt.le⟩
  choose r hr hrE using hscale
  set P : ℕ → ℝ × ℝ → SymmetricProductSpace S d :=
    fun n => (u (n + N) ∘ φ) ∘ affineMap 0 (r n)
  set Q : ℕ → ℝ × ℝ → SymmetricProductSpace S d :=
    fun n => (v (n + N) ∘ φ) ∘ affineMap 0 (r n)⁻¹
  have hPQ : ∀ n x, x ≠ 0 → Q n x = P n (planeInv x) := fun n x hx => by
    simp only [P, Q, comp_apply, affineMap, zero_add]
    rw [hglue n _ (smul_ne_zero (hr n).ne' fun h0 => hx (planeInv_eq_zero.1 h0)), planeInv_smul,
      planeInv_planeInv]
  have hscaled : ∀ {s : ℝ} {f : ℝ × ℝ → SymmetricProductSpace S d} {A : Set (ℝ × ℝ)}, 0 < s →
      MeasurableSet A → energyOn Ω e univ (f ∘ affineMap 0 s) A =
        energyOn Ω e univ f (affineMap 0 s '' A) := fun hs hA =>
    energyOn_comp_affine hs isOpen_univ (fun _ _ => Iff.rfl) uniqueDiffOn_univ uniqueDiffOn_univ
      MeasurableSet.univ hA (subset_univ _)
  have hhol : ∀ {s : ℝ} {F : EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
      {f : ℝ × ℝ → SymmetricProductSpace S d}, 0 < s → IsHolomorphicOn ∅ F univ univ f →
      IsHolomorphicOn ∅ F univ univ (f ∘ affineMap 0 s) := fun hs hf =>
    hf.comp_affine hs.ne' isOpen_univ (mapsTo_univ _ _) fun _ _ => Iff.rfl
  -- both charts tend to `x₀`
  obtain ⟨ψ, hψ, hPlim⟩ := hlimit id tendsto_id P (fun n => hhol (hr n) (hU n)) a
    (fun n => by
      rw [hscaled (hr n) MeasurableSet.univ]
      exact (energyOn_mono (subset_univ _)).trans (hEu n))
    (Or.inl fun n => by
      refine ⟨by simp [P, affineMap, hu0], ?_⟩
      rw [hscaled (hr n) measurableSet_closedBall, affineMap_image_closedBall (hr n), mul_one,
        show affineMap (0 : ℝ × ℝ) (r n) 0 = 0 by simp [affineMap]]
      exact hrE n)
  obtain ⟨χ, hχ, hQlim⟩ := hlimit ψ hψ.tendsto_atTop (fun n => Q (ψ n))
    (fun n => hhol (inv_pos.2 (hr _)) (hV' _)) a
    (fun n => by
      rw [hscaled (inv_pos.2 (hr _)) MeasurableSet.univ]
      exact (energyOn_mono (subset_univ _)).trans (hEv _))
    (Or.inr fun x hx => (hPlim.tendsto_at (mem_univ (planeInv x))).congr fun n =>
      congrArg e (hPQ (ψ n) x hx).symm)
  -- a neighbourhood of `x₀` off the divisor of a point `w`
  obtain ⟨w, hw0⟩ := exists_notMem_points x₀
  obtain ⟨η, hη, hnear⟩ : ∃ η > 0, ∀ y, dist (e y) (e x₀) < η → w ∉ points y := by
    have hO := (isClosed_setOf_mem_points w).isOpen_compl.mem_nhds hw0
    rw [h.target.isClosedEmbedding.isInducing.nhds_eq_comap] at hO
    obtain ⟨T, hT, hTO⟩ := hO
    obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 hT
    exact ⟨η, hη, fun y hy => hTO (hball hy)⟩
  have hunif : ∀ {f : ℕ → ℝ × ℝ → SymmetricProductSpace S d},
      TendstoLocallyUniformlyOn (fun n x => e (f n x)) (fun _ => e x₀) atTop univ →
        ∀ᶠ n in atTop, ∀ x ∈ closedBall (0 : ℝ × ℝ) 1, dist (e (f n x)) (e x₀) < η :=
    fun hf => by
      have := Metric.tendstoUniformlyOn_iff.1
        ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_closedBall 0 1)).1
          (hf.mono (subset_univ _))) η hη
      exact this.mono fun n hn x hx => by rw [dist_comm]; exact hn x hx
  obtain ⟨n, hn₁, hn₂⟩ := ((hχ.tendsto_atTop.eventually (hunif hPlim)).and (hunif hQlim)).exists
  -- but the second chart meets the divisor
  set k := ψ (χ n)
  obtain ⟨ζ, hpz⟩ := exists_mem_points_of_sphere (huv (k + N)).1 (huv (k + N)).2.2 (w := w)
    (by rwa [hu0])
  set y : ℝ × ℝ := r k • Complex.equivRealProdCLM ζ
  have hy : Q k y = v (k + N) ζ := by
    simp only [Q, y, comp_apply, affineMap, zero_add, inv_smul_smul₀ (hr k).ne', φ,
      ContinuousLinearEquiv.symm_apply_apply]
  rcases le_or_gt ‖y‖ 1 with h1 | h1
  · exact hnear _ (hn₂ y (mem_closedBall_zero_iff.2 h1)) (hy.symm ▸ hpz)
  · have hy0 : y ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans h1)
    refine hnear _ (hn₁ (planeInv y) (mem_closedBall_zero_iff.2
      ((norm_planeInv_le y).trans (inv_le_one_of_one_le₀ h1.le)))) ?_
    rwa [← hPQ k y hy0, hy]

end FloerTheory.GenericPaths
