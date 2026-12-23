/-
The chords of a three-manifold in a Euclidean space near the strata of the configurations.
-/
import Canon.Lemmas.FurtherNotions.StratumCoordinates.Reparametrisation

/-!
# Chords near a stratum

For a three-manifold in a Euclidean space the chord between two points of a configuration is, near a
point of a stratum, a product of scales times a vector that does not vanish there.  So the length of
the chord extends to the compactification, though it is not smooth where the points coincide.

## Main results

* `FurtherNotions.StratumCoordinates.exists_chord_eq_smul`: the chord.
* `FurtherNotions.StratumCoordinates.extendsToCompactification_norm_chord`: its length.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Manifold Jacobi.PointClusters Gauge.AxelrodSinger
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.StratumCoordinates

variable {m : ℕ} {M : Type*} {𝒮 : Finset (Finset (Fin m))} {x : Fin m → M}
  {u : ↥𝒮 → Fin m → E3}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {f : M → V}

/-- The chord between two points of an immersed manifold: near a stratum it is a scale times a
vector that is not zero at the stratum. -/
theorem exists_chord_eq_smul (h : IsStratumPoint 𝒮 x u) {c : Fin m → M}
    (hc : ∀ i, x i ∈ (chartAt E3 (c i)).source) (hceq : ∀ i j, x i = x j → c i = c j)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f) (hinj : Function.Injective f)
    (hd : ∀ p, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, V) f p)) {i j : Fin m} (hij : i ≠ j) :
    ∃ (s : StratumParameters 𝒮 → ℝ) (K : StratumParameters 𝒮 → V),
      K (fun i => extChartAt (𝓡 3) (c i) (x i), u, 0) ≠ 0 ∧
      ∀ᶠ q in 𝓝 ((fun i => extChartAt (𝓡 3) (c i) (x i), u, 0) : StratumParameters 𝒮),
        ContDiffAt ℝ ∞ s q ∧ ContDiffAt ℝ ∞ K q ∧ ((∀ S, 0 < q.2.2 S) → 0 < s q) ∧
          f (stratumCoordinates c q j) - f (stratumCoordinates c q i) = s q • K q := by
  have hsrc : ∀ i, x i ∈ (extChartAt (𝓡 3) (c i)).source := fun i => by
    rw [extChartAt_source]
    exact hc i
  set p : Fin m → E3 := fun i => extChartAt (𝓡 3) (c i) (x i)
  have hpx : ∀ i, (extChartAt (𝓡 3) (c i)).symm (p i) = x i := fun i =>
    (extChartAt (𝓡 3) (c i)).left_inv (hsrc i)
  have hpt : ∀ i, p i ∈ (extChartAt (𝓡 3) (c i)).target := fun i =>
    (extChartAt (𝓡 3) (c i)).map_source (hsrc i)
  let g : Fin m → E3 → V := fun i z => f ((extChartAt (𝓡 3) (c i)).symm z)
  have hg : ∀ i, ∀ᶠ z in 𝓝 (p i), ContDiffAt ℝ ∞ (g i) z := fun i => by
    filter_upwards [(isOpen_extChartAt_target (c i)).mem_nhds (hpt i)] with z hz
    exact ((hf _).comp z ((contMDiffOn_extChartAt_symm (c i)).contMDiffAt
      ((isOpen_extChartAt_target (c i)).mem_nhds hz))).contDiffAt
  have hgd : ∀ i v, fderiv ℝ (g i) (p i) v = 0 → v = 0 := by
    intro i v hv
    have h1 : MDifferentiableAt 𝓘(ℝ, E3) (𝓡 3) (extChartAt (𝓡 3) (c i)).symm (p i) :=
      ((contMDiffOn_extChartAt_symm (n := ∞) (c i)).contMDiffAt
        ((isOpen_extChartAt_target (c i)).mem_nhds (hpt i))).mdifferentiableAt (by simp)
    have h2 : fderiv ℝ (g i) (p i) v = mfderiv (𝓡 3) 𝓘(ℝ, V) f
        ((extChartAt (𝓡 3) (c i)).symm (p i))
          (mfderiv 𝓘(ℝ, E3) (𝓡 3) (extChartAt (𝓡 3) (c i)).symm (p i) v) := by
      rw [← mfderiv_eq_fderiv]
      exact (DFunLike.congr_fun (((hf _).mdifferentiableAt (by simp)).hasMFDerivAt.comp (p i)
        h1.hasMFDerivAt).mfderiv v :)
    have h3 := (isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 3) (hpt i)).injective
    rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h3
    exact (injective_iff_map_eq_zero _).1 h3 v
      ((injective_iff_map_eq_zero _).1 (hd _) _ (h2.symm.trans hv))
  have hdisp : ∀ i, ∀ᶠ q : StratumParameters 𝒮 in 𝓝 (p, u, 0),
      ContDiffAt ℝ ∞ (fun q => stratumDisplacement q i) q := fun i => by
    filter_upwards [isOpen_screenDomain.mem_nhds (mem_screenDomain h p 0)] with q hq
    exact (contDiffOn_stratumDisplacement i).contDiffAt (isOpen_screenDomain.mem_nhds hq)
  have hd₀ : ∀ i, stratumDisplacement ((p, u, 0) : StratumParameters 𝒮) i = p i := fun i =>
    stratumDisplacement_stratum h (y := p) (fun a b e => by simp only [p, hceq a b e, e]) i
  have htend : ∀ i, Tendsto (fun q : StratumParameters 𝒮 => stratumDisplacement q i) (𝓝 (p, u, 0))
      (𝓝 (p i)) := fun i => by
    have h1 := (hdisp i).self_of_nhds.continuousAt
    rwa [ContinuousAt, hd₀] at h1
  have hgq : ∀ i, ∀ᶠ q : StratumParameters 𝒮 in 𝓝 (p, u, 0),
      ContDiffAt ℝ ∞ (fun q => g i (stratumDisplacement q i)) q := fun i =>
    (((htend i).eventually (hg i)).and (hdisp i)).mono fun q hq =>
      ContDiffAt.comp (g := g i) (f := fun q => stratumDisplacement q i) q hq.1 hq.2
  by_cases hx : x i = x j
  · obtain ⟨A, U, hU, hfac, hne⟩ := exists_stratum_factor h hij hx
    have hg2 : ∀ᶠ r in 𝓝 (p i, p i), ContDiffAt ℝ ∞ (fun r : E3 × E3 => g i r.2) r :=
      ((continuous_snd.tendsto (p i, p i)).eventually (hg i)).mono fun r hr =>
        hr.comp r contDiffAt_snd
    obtain ⟨H, W, hH, hWo, haW, hquot, hzero⟩ := Hadamard.exists_twoPointQuotient hg2
    refine ⟨fun q => scaleProduct q.2.2 A,
      fun q => H (stratumDisplacement q i, scaleProduct q.2.2 A, U q), fun h0 => ?_, ?_⟩
    · have h1 : H (p i, 0, U (p, u, 0)) = 0 := by
        rw [← scaleProduct_zero A, ← hd₀ i]
        exact h0
      rw [hzero _ _ haW] at h1
      exact hne p (hgd i _ h1)
    · have hs := (contDiff_scaleProduct (𝒮 := 𝒮) A).continuous.tendsto (p, u, 0)
      have hUc : ContinuousAt U (p, u, 0) :=
        hU.continuousOn.continuousAt (isOpen_screenDomain.mem_nhds (mem_screenDomain h p 0))
      have hW : ∀ᶠ q : StratumParameters 𝒮 in 𝓝 (p, u, 0),
          (stratumDisplacement q i, stratumDisplacement q i) ∈ W ∧
          (stratumDisplacement q i, stratumDisplacement q i + scaleProduct q.2.2 A • U q) ∈ W := by
        refine (((htend i).prodMk_nhds (htend i)).eventually (hWo.mem_nhds haW)).and
          (((htend i).prodMk_nhds (htend j)).eventually (hWo.mem_nhds ?_) |>.mono fun q hq => ?_)
        · rwa [show p j = p i by simp only [p, hceq i j hx, hx]]
        · rwa [← hfac]
      filter_upwards [hdisp i, isOpen_screenDomain.mem_nhds (mem_screenDomain h p 0), hW] with
        q hq hqs hqW
      refine ⟨(contDiff_scaleProduct A).contDiffAt, hH.contDiffAt.comp q (hq.prodMk
        ((contDiff_scaleProduct A).contDiffAt.prodMk (hU.contDiffAt
          (isOpen_screenDomain.mem_nhds hqs)))), fun hpos => Finset.prod_pos fun T _ => ?_, ?_⟩
      · split_ifs
        exacts [hpos T, one_pos]
      · refine Eq.trans ?_ (hquot _ _ _ hqW.1 hqW.2).symm
        show f ((extChartAt (𝓡 3) (c j)).symm (stratumDisplacement q j)) -
          f ((extChartAt (𝓡 3) (c i)).symm (stratumDisplacement q i)) = _
        rw [hfac, ← hceq i j hx]
  · refine ⟨fun _ => 1, fun q => g j (stratumDisplacement q j) - g i (stratumDisplacement q i),
      ?_, ?_⟩
    · beta_reduce
      rw [hd₀, hd₀]
      show f ((extChartAt (𝓡 3) (c j)).symm (p j)) - f ((extChartAt (𝓡 3) (c i)).symm (p i)) ≠ 0
      rw [hpx, hpx, sub_ne_zero]
      exact fun e => hx (hinj e).symm
    · filter_upwards [hgq i, hgq j] with q hqi hqj
      exact ⟨contDiffAt_const, hqj.sub hqi, fun _ => one_pos, (one_smul ℝ _).symm⟩

/-- The length of the chord between two points of a three-manifold in a Euclidean space, a form of
degree zero, extends to the compactification. -/
theorem extendsToCompactification_norm_chord [T2Space M] {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [CompleteSpace W] {f : M → W} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, W) ∞ f)
    (hinj : Function.Injective f) (hd : ∀ p, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, W) f p))
    {ι : Type*} [IsEmpty ι] (i j : Fin m) :
    ExtendsToCompactification
      fun (x : Fin m → M) (_ : ι → (i : Fin m) → TangentSpace (𝓡 3) (x i)) =>
        ‖f (x j) - f (x i)‖ := by
  refine ⟨fun x _ => ⟨AlternatingMap.constOfIsEmpty ℝ _ ι ‖f (x j) - f (x i)‖, fun w => rfl⟩,
    fun 𝒮 x u h c hc hceq => ?_⟩
  rcases eq_or_ne i j with rfl | hij
  · exact ⟨univ, univ_mem, fun _ => ⟨0, contDiffOn_const, fun q _ _ => by simp⟩⟩
  obtain ⟨s, K, hK, hev⟩ := exists_chord_eq_smul h hc hceq hf hinj hd hij
  obtain ⟨N, hN, hNo, hq₀⟩ := eventually_nhds_iff.1
    (hev.and (hev.self_of_nhds.2.1.continuousAt.eventually_ne hK))
  refine ⟨N, hNo.mem_nhds hq₀, fun _ => ⟨fun q => s q * ‖K q‖, fun q hq =>
    ((hN q hq).1.1.mul ((hN q hq).1.2.1.norm ℝ (hN q hq).2)).contDiffWithinAt, fun q hq hpos => ?_⟩⟩
  show s q * ‖K q‖ = ‖f (stratumCoordinates c q j) - f (stratumCoordinates c q i)‖
  rw [(hN q hq).1.2.2.2, norm_smul, Real.norm_of_nonneg ((hN q hq).1.2.2.1 hpos).le]

end FurtherNotions.StratumCoordinates

end
